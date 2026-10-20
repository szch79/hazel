/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/
module

public meta import Lean
public meta import Lean.Linter
public meta import Lean.Meta.Tactic.TryThis
public meta import Hazel.Util

/-!
# Dot notation linter

Flags prefix calls `Ns.f ... x ...` that could be written `x.f ...`.  For
example, `List.length l` could be written as `l.length`.

A call is flagged when `x.f` would elaborate to the same term.  The check
mirrors the two rules Lean applies to dot notation:

- `x.f` looks up `f` in the namespace of the head of the type of `x`,
  unfolding definitions until some namespace has it (`resolveLVal`).  The
  linter uses the type of `x` as written, before any coercion the call
  inserted, and with the implicit arguments of `x` that the call solved from
  its expected type left unknown, as they are in `x.f`.
- `x.f` passes `x` to the first parameter whose declared type is headed by
  that namespace, skipping parameters bound by named arguments
  (`addLValArg`).  The linter requires this to be the explicit parameter
  that `x` fills in the call.

Only calls written in prefix form are checked: pipelines (`|>`, `<|`, `$`),
`@f` calls and other notations are not.  `x.f` elaborates `x` without an
expected type, which the `InfoTree` cannot show, so receivers whose syntax
kind is in `skippedReceiverKindsRef` are never flagged.  By default these are
the forms that need an expected type, such as `do` blocks and anonymous
constructors.  A notation that passes the expected type on to its operands,
such as `^` or `+`, is skipped when those operands are, as listed in
`receiverOperandsRef`, so `2 ^ k` is skipped like `2`.  For the same reason,
a local variable bound without a type annotation is never flagged: its type
may have been inferred from the call.
-/

meta section

open Lean Meta Elab Command Linter Server Hazel.Util

/-- Suggest dot notation where applicable. -/
public register_option linter.hazel.style.preferDotNotation : Bool := {
  defValue := false
  descr := "suggest dot notation where applicable"
}

namespace Hazel.Style.PreferDotNotation

/-! ## Configuration -/

/--
Syntax kinds of receivers that are never flagged.  `x.f` elaborates `x`
without an expected type, so a receiver that needs one cannot be moved in
front of the dot.  The default lists every such form: `do`, `by`, `fun`,
`nofun` and `nomatch` blocks, anonymous constructors, `.ctor` shorthand,
structure instances, coercion arrows, holes, `sorry`, and numeric literals
(which default to `Nat`).  Parentheses around a receiver are looked through,
and an application headed by one of these kinds, such as `.some 1`, is
skipped too, as is a notation built from them (see `receiverOperandsRef`).
Extend in your project's init module:

```
meta initialize
  Hazel.Style.PreferDotNotation.skippedReceiverKindsRef.modify
    (· ++ #[``termIfThenElse, ``termDepIfThenElse, ``Lean.Parser.Term.match])
```
-/
public initialize skippedReceiverKindsRef : IO.Ref (Array SyntaxNodeKind) ←
  IO.mkRef #[``Parser.Term.do, ``Parser.Term.byTactic, ``Parser.Term.fun,
    ``Parser.Term.nofun, ``Parser.Term.nomatch, ``Parser.Term.anonymousCtor,
    ``Parser.Term.dotIdent, ``Parser.Term.structInst, ``coeNotation, ``coeFunNotation,
    ``coeSortNotation, ``Parser.Term.hole, ``Parser.Term.syntheticHole, ``Parser.Term.sorry,
    numLitKind, scientificLitKind]

/--
Notation kinds whose type is decided by some of their operands, each paired
with the child indices of those operands.  A receiver of such a kind is
skipped when all of the listed operands are skipped, so `2 ^ k` and `-2` are
skipped like `2`, while `k + 1` and `(2 : Int) ^ k` are not.  The default
lists the notations elaborated by `binop%` (both operands), `rightact%` (the
base of `^`), `leftact%` (the right operand of `•`) and `unop%` (the operand
of `-x`), which pass the expected type on to those operands.  Extend in your
project's init module:

```
meta initialize
  Hazel.Style.PreferDotNotation.receiverOperandsRef.modify
    (·.push (``termIfThenElse, #[3, 5]))
```
-/
public initialize receiverOperandsRef : IO.Ref (Array (SyntaxNodeKind × Array Nat)) ←
  IO.mkRef #[(``«term_+_», #[0, 2]), (``«term_-_», #[0, 2]), (``«term_*_», #[0, 2]),
    (``«term_/_», #[0, 2]), (``«term_%_», #[0, 2]), (``«term_++_», #[0, 2]),
    (``«term_|||_», #[0, 2]), (``«term_^^^_», #[0, 2]), (``«term_&&&_», #[0, 2]),
    (``«term_^_», #[0]), (``«term_•_», #[2]), (``«term-_», #[1])]

/-! ## Syntax -/

/-- A prefix call `Ns.f a₁ ... aₙ` as written in the source. -/
private structure Call where
  /-- The function identifier. -/
  fn : Syntax
  /-- The positional arguments, in order. -/
  positional : Array Syntax
  /-- The parameter names bound by named arguments. -/
  named : Array Name

/--
Split `stx` into a `Call` if it is a prefix application, as parsed, of an
identifier naming `fnName`.  A partially qualified identifier matches by
suffix, but a bare one (such as `length` under `open List`) only by equality.
Wrapper nodes (parentheses, type ascriptions), applications built by macros
(`|>`, `<|`, `$`, notations) and `@f` calls do not have this shape.  A call
with `..` is rejected, since its arguments cannot be counted.
-/
private def callParts? (stx : Syntax) (fnName : Name) : Option Call := do
  let .node .none kind #[fn, argsNode] := stx | failure
  guard (kind == ``Parser.Term.app && fn.isIdent)
  guard (fn.getHeadInfo matches .original ..)
  let id := fn.getId
  guard (id == fnName ||
    !id.getPrefix.isAnonymous && (id.isSuffixOf fnName || fnName.isSuffixOf id))
  let mut positional := #[]
  let mut named := #[]
  for arg in argsNode.getArgs do
    if arg.isOfKind ``Parser.Term.namedArgument then
      named := named.push arg[1].getId
    else if arg.isOfKind ``Parser.Term.ellipsis then
      failure
    else
      positional := positional.push arg
  return { fn, positional, named }

/-- Strip enclosing parentheses. -/
private partial def unparen (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Term.paren then unparen stx[1] else stx

/--
Whether `recv`, with parentheses stripped, has a kind in `kinds`, is an
application whose head has one, or has a kind in `operands` whose listed
operands are all skipped.  An index past the children reaches
`Syntax.missing`, which is not skipped.
-/
private partial def isSkippedReceiver (kinds : Array SyntaxNodeKind)
    (operands : Array (SyntaxNodeKind × Array Nat)) (recv : Syntax) : Bool :=
  let recv := unparen recv
  kinds.contains recv.getKind ||
    recv.isOfKind ``Parser.Term.app && kinds.contains recv[0].getKind ||
    (operands.find? (·.1 == recv.getKind)).any fun (_, idxs) =>
      idxs.all fun i => isSkippedReceiver kinds operands recv[i]

/--
The rewrite of `stx`, the call `call`, to `recv.short rest`, where `rest` is
the source text of the call after the function identifier, minus `recv`.
Slicing the source keeps the arguments exactly as written.  No
parenthesization is needed: an argument is already a maximum-precedence
term, which is what the receiver of dot notation must be.
-/
private def suggestion? (src : String) (stx : Syntax) (call : Call) (recv : Syntax)
    (short : String) : Option String := do
  let slice (b e : String.Pos.Raw) : String :=
    { str := src, startPos := b, stopPos := e : Substring.Raw }.toString
  let recvText ← sourceText? recv
  let before := (slice (← call.fn.getTailPos?) (← recv.getPos?)).trimAsciiEnd.toString
  let rest := (before ++ slice (← recv.getTailPos?) (← stx.getTailPos?)).trimAscii.toString
  return if rest.isEmpty then s!"{recvText}.{short}" else s!"{recvText}.{short} {rest}"

/-! ## Semantics -/

/--
Whether `type` is headed by a type whose name, without its private prefix,
is `ns`, possibly after unfolding reducible definitions.  This is the test
`typeMatchesBaseName` applies to each parameter in `addLValArg`.
-/
private partial def typeHeadedBy (type : Expr) (ns : Name) : MetaM Bool :=
  withReducibleAndInstances do
    let headIsNs (e : Expr) : Bool :=
      e.getAppFn.constName?.any (privateToUserName · == ns)
    if headIsNs type.cleanupAnnotations then return true
    let type ← whnfCore type
    if headIsNs type then return true
    match ← unfoldDefinition? type with
    | some type => typeHeadedBy type ns
    | none => return false

/--
The index, among the positional arguments of a call to `fn`, of the argument
that `x.f` would replace with `x`.  Following `addLValArg`, this is the first
parameter not bound by a named argument whose declared type is headed by
`ns`.  `none` if that parameter is implicit (`x.f` would pass `x` by name, so
no positional argument is the receiver) or has no positional argument.
-/
private def receiverIndex? (fn : Expr) (ns : Name) (named : Array Name)
    (numPositional : Nat) : MetaM (Option Nat) := do
  forallTelescopeReducing (← inferType fn) fun xs _ => do
    let mut named := named
    let mut idx := 0
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if named.contains decl.userName then
        named := named.erase decl.userName
        continue
      if ← typeHeadedBy decl.type ns then
        return if decl.binderInfo.isExplicit && idx < numPositional then some idx else none
      if decl.binderInfo.isExplicit then idx := idx + 1
    return none

/--
The declaration that `x.short` finds in the namespace `typeName`, following
`resolveLValAux`: a structure field of `typeName` or one of its parents, or
else a declaration `S.short` for the first `S` in the structure resolution
order of `typeName` that has one.  `none` if nothing is found or the name is
ambiguous.
-/
private def findMember? (typeName : Name) (short : String) : MetaM (Option Name) := do
  let env ← getEnv
  if isStructure env typeName then
    if let some base := findField? env typeName (.mkSimple short) then
      return some (base ++ .mkSimple short)
  let order ←
    if isStructure env typeName then getStructureResolutionOrder typeName
    else pure #[typeName]
  for s in order do
    -- As in `findMethod?`, resolve without the current namespace.
    let candidates ← withTheReader Core.Context ({ · with currNamespace := .anonymous }) do
      resolveGlobalName (privateToUserName s ++ .mkSimple short)
    match candidates.filter (·.2.isEmpty) with
    | [] => continue
    | [(n, _)] => return some n
    | _ => return none
  return none

/--
Whether `x.short`, for `x : type`, resolves to `fnName`.  Following
`resolveLVal`, look the name up in the namespace of the head of `type`,
unfolding one definition at a time until some namespace has it.  As in
`consumeImplicits`, leading implicit and instance implicit binders of `type`
are opened first: `x.f` fills them with fresh metavariables, so a head that is
one of them is unknown and nothing is found.  A strict implicit binder is not
consumed without arguments, and Lean then looks in `Function`, which is not
mirrored.
-/
private partial def resolvesTo (type : Expr) (short : String) (fnName : Name) :
    MetaM Bool := do
  let type ← whnfCore (← instantiateMVars type)
  if let .forallE _ _ _ bi := type then
    unless bi.isImplicit || bi.isInstImplicit do return false
    return ← forallBoundedTelescope type (some 1) fun _ body => resolvesTo body short fnName
  let .const head _ := type.getAppFn | return false
  if let some n ← findMember? head short then return n == fnName
  match ← unfoldDefinition? type with
  | some type => resolvesTo type short fnName
  | none => return false

/--
The type of `fn` applied to `args` as `elabAppArgs` would elaborate it
without an expected type, or `none` if the type of `fn` has fewer binders
than `args`.  Each implicit argument is a fresh metavariable, each explicit
one is the argument itself, unified with its binder type, and each instance
argument is synthesized after all arguments are placed.  The instances of the
call are not reused: their types were fixed by the expected type of the call,
so unifying them would solve exactly the implicits `x.f` leaves unknown.
-/
private def elabAppType? (fn : Expr) (args : Array Expr) : MetaM (Option Expr) := do
  let mut type ← inferType fn
  let mut insts := #[]
  for arg in args do
    unless type.isForall do type ← whnf type
    let .forallE _ d b bi := type | return none
    let val ←
      if bi.isExplicit then
        discard <| isDefEq d (← inferType arg)
        pure arg
      else if bi.isInstImplicit then
        let inst ← mkFreshExprMVar d .synthetic
        insts := insts.push inst
        pure inst
      else
        mkFreshExprMVar d
    type := b.instantiate1 val
  for inst in insts do
    try
      let instType ← instantiateMVars (← inferType inst)
      if let some val ← synthInstance? instType then
        if ← isDefEq instType (← inferType val) then
          discard <| isDefEq inst val
    catch _ => pure ()
  instantiateMVars type

/--
Whether `x.short` resolves to `fnName`, where `recv` is `x` as elaborated in
the call and `ascribed` tells whether `x` is a type ascription or `show`.  A
local bound without a type annotation (`{x}` in a signature, an auto-bound
implicit, `∀ x`, `fun x`) is recorded with a metavariable type that something
assigned later, possibly the call itself, which `x.f` cannot use.  Such a
receiver is rejected, even though a binder whose type comes from an expected
type (as in `fun x` passed as an argument) would have worked.

`x.f` elaborates `x` without an expected type, so the implicit arguments of
`x` that the call solved from its expected type are unknown there.  The type
`x.f` sees is that of `x` rebuilt by `elabAppType?` from its head and its
explicit arguments.  An ascription gives its own expected type, so its type
in the call is the one `x.f` sees.
-/
private def receiverResolvesTo (recv : Expr) (ascribed : Bool) (short : String)
    (fnName : Name) : MetaM Bool := do
  let recv := (← instantiateMVars recv).consumeMData
  let fn := recv.getAppFn
  if fn.isFVar && (← inferType fn).consumeMData.getAppFn.isMVar then return false
  if ascribed then return ← resolvesTo (← inferType recv) short fnName
  match ← elabAppType? fn recv.getAppArgs with
  | some type => resolvesTo type short fnName
  | none => resolvesTo (← inferType recv) short fnName

/-! ## Linter -/

/-- The dot notation linter. -/
def dotNotationLinter : Lean.Linter where run := withSetOptionIn fun _stx => do
  unless getLinterValue linter.hazel.style.preferDotNotation (← getLinterOptions) &&
         (← getInfoState).enabled do
    return
  if (← MonadState.get).messages.hasErrors then return
  let skippedKinds ← skippedReceiverKindsRef.get
  let receiverOperands ← receiverOperandsRef.get
  let trees ← getInfoTrees
  let src := (← getFileMap).source
  let mut termInfos : Array (ContextInfo × TermInfo) := #[]
  for tree in trees.toArray do
    termInfos := tree.foldInfo (init := termInfos) fun ctx info acc =>
      match info with
      | .ofTermInfo ti => if ti.isBinder then acc else acc.push (ctx, ti)
      | _ => acc
  -- The receiver's own `TermInfo`, keyed by source range and kind, holds its
  -- type before any coercion the call inserted.
  let rangeKey (stx : Syntax) : Option (Nat × Nat × SyntaxNodeKind) := do
    return ((← stx.getPos?).byteIdx, (← stx.getTailPos?).byteIdx, stx.getKind)
  let mut bySyntax : Std.HashMap (Nat × Nat × SyntaxNodeKind) (ContextInfo × TermInfo) := {}
  for (ctx, ti) in termInfos do
    if let some key := rangeKey ti.stx then
      bySyntax := bySyntax.insertIfNew key (ctx, ti)
  let mut reported : Std.HashSet (Nat × Nat × SyntaxNodeKind) := {}
  for (ctx, ti) in termInfos do
    let .const fnName _ := ti.expr.getAppFn | continue
    let some call := callParts? ti.stx fnName | continue
    let some key := rangeKey ti.stx | continue
    if reported.contains key then continue
    let userName := privateToUserName fnName
    let ns := userName.getPrefix
    if ns.isAnonymous then continue
    let short := userName.getString!
    let some idx ← liftCoreM do
      try ti.runMetaM ctx (receiverIndex? ti.expr.getAppFn ns call.named call.positional.size)
      catch _ => return none
      | continue
    let recv := call.positional[idx]!
    if isSkippedReceiver skippedKinds receiverOperands recv then continue
    let some (recvCtx, recvInfo) := rangeKey recv >>= bySyntax.get? | continue
    let ascribed := (unparen recv).isOfKind ``Parser.Term.typeAscription ||
      (unparen recv).isOfKind ``Parser.Term.show
    let resolves ← liftCoreM do
      try recvInfo.runMetaM recvCtx (receiverResolvesTo recvInfo.expr ascribed short fnName)
      catch _ => return false
    unless resolves do continue
    let some suggestion := suggestion? src ti.stx call recv short | continue
    reported := reported.insert key
    Linter.logLint linter.hazel.style.preferDotNotation ti.stx
      m!"Use dot notation: `{suggestion}`"
    liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion ti.stx
      { suggestion := .string suggestion
        toCodeActionTitle? := some fun s => s!"Use dot notation: {s}" }
      (origSpan? := ti.stx)
      (header := "Try this:")

initialize addLinter dotNotationLinter

end Hazel.Style.PreferDotNotation

end -- meta section
