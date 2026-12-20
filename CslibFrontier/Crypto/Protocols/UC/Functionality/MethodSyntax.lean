/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Methods
public import Mathlib.Data.Finset.Defs
public meta import Lean.Elab.Command

/-!
# Notation for ideal functionality methods

Use `open scoped Cslib.Crypto.Protocols.UC.MethodSyntax` to enable `functionality`. A declaration
generates a namespace of typed methods. Connect the methods to the inputs and backdoor queries of
an ordinary ideal functionality.

Declare named parties with `parties [Alice, Bob]` or specify the party count with `parties indexed
by n`. The form `from Alice` uses a named party; `from (owner)` takes a Lean term of type
`Fin n`, elaborated outside the method's argument binders.
Use `from party caller` to bind the router's caller index or `from adversary` for a
backdoor method. The state type, optional initializer and method bodies are ordinary Lean terms.
The initializer, when present, is emitted as `init` and takes the security parameter and set of
corrupted parties after its declared arguments.

```lean
import CslibFrontier.Crypto.Protocols.UC.Functionality.MethodSyntax

open scoped Cslib.Crypto.Protocols.UC.MethodSyntax

functionality Flag where
  parties [Sender, Receiver]
  state Bool
  initial := fun _ _ => pure false
  | submit (bit : Bool) from Sender : Unit := set bit
  | poll from Receiver : Bool := get
  | reset from adversary : Unit := set false
```

In the party-port handler, forward the caller supplied to `onInput`. For example, dispatch a
`submit` request with `(Flag.submit bit).invoke caller (fun _ => none)`.

## Main definitions

* `functionality`: declare the party indices, initializer and typed methods for a functionality.
-/

public meta section

namespace Cslib.Crypto.Protocols.UC.MethodSyntax

open Lean

/-- A list of named parties or a party count. -/
declare_syntax_cat ucFunctionalityParties (behavior := both)
/-- Assign consecutive party indices starting at zero, in the order the names appear. -/
syntax "[" ident,+ "]" : ucFunctionalityParties
/-- Use the indices in `Fin n` as the parties of a functionality with `n` participants. -/
syntax &"indexed" &"by" term:arg : ucFunctionalityParties

/-- A method's named owner, computed owner, routed caller binder or backdoor. -/
declare_syntax_cat ucFunctionalityCaller
/-- In `from party caller`, bind the index supplied by the party port as `caller`. -/
syntax ident ident : ucFunctionalityCaller
/-- Use a term from the surrounding context to specify the authorized party. -/
syntax "(" term ")" : ucFunctionalityCaller
/-- Select a named party or use `adversary` for the backdoor port. -/
syntax ident : ucFunctionalityCaller

/-- One named method, with ordinary Lean argument binders. -/
syntax ucFunctionalityArm :=
  atomic((docComment)? " | ") ident bracketedBinder* &"from" ucFunctionalityCaller
    " : " term " := " term

/-- Declare typed methods in a namespace, with an optional initializer. -/
scoped syntax (name := declareFunctionality) "functionality " ident " where"
  &"parties" ucFunctionalityParties withPosition(&"state" term)
  (&"initial" bracketedBinder* " := " term)? ucFunctionalityArm+ : command

private def bindPayloads (args : Array Syntax) (body : Term) : MacroM Term :=
  if args.isEmpty then pure body else
    let binders : Array (TSyntax `Lean.Parser.Term.funBinder) := args.map fun arg => ⟨arg⟩
    `(fun $binders:funBinder* => $body)

/-- Expand a functionality declaration into namespace, definition and abbreviation commands. -/
@[macro declareFunctionality] def expandFunctionality : Macro := fun stx => do
  let `(command| functionality $fn:ident where
          parties $parties:ucFunctionalityParties
          state $stateType
          $[initial $initArgs:bracketedBinder* := $init]?
          $arms:ucFunctionalityArm*) := stx | Macro.throwUnsupported
  let (names, n) ← match parties with
    | `(ucFunctionalityParties| [$roles:ident,*]) =>
      let names := roles.getElems
      let n : Term := ⟨Syntax.mkNumLit (toString names.size)⟩
      pure (names, n)
    | `(ucFunctionalityParties| indexed by $n:term) => pure (#[], n)
    | _ => Macro.throwUnsupported
  let mut commands := #[← `(command| namespace $fn:ident)]
  -- Control methods have no party index. Check even an adversary-only declaration without
  -- an initializer, without adding an unused section parameter to any control method.
  if names.isEmpty && init.isNone then
    commands := commands.push (← `(command| example : ℕ := $n))
  for role in names, i in [:names.size] do
    if role.getId == `adversary then
      Macro.throwErrorAt role "adversary is reserved for the control port"
    if (names.take i).any (·.getId == role.getId) then
      Macro.throwErrorAt role "duplicate party"
    let index : Term := ⟨Syntax.mkNumLit (toString i)⟩
    commands := commands.push (← `(command|
      /-- The index of a named party in this functionality. -/
      abbrev $role:ident : Fin $n := ⟨$index, by decide⟩))
  if let (some args, some start) := (initArgs, init) then
    let initName := mkIdentFrom fn `init
    let body ← bindPayloads (args.map (·.raw))
      (← `(($start : ℕ → Finset (Fin partyCount) → ProbComp actionState)))
    commands := commands.push (← `(command|
      /-- Initialize the functionality for the security parameter and corrupted parties. -/
      def $initName :=
        let partyCount : ℕ := $n
        let actionState : Type := $stateType
        $body))
  for arm in arms do
    let `(ucFunctionalityArm| $[$doc:docComment]? | $name:ident $args:bracketedBinder*
        from $who:ucFunctionalityCaller : $resultType := $body) := arm | Macro.throwUnsupported
    let args := args.map (·.raw)
    let (action, needsPartyCount) ← match who with
      | `(ucFunctionalityCaller| $kind:ident $caller:ident) => do
        unless kind.getId == `party do
          Macro.throwErrorAt kind "expected 'party' before the caller binder"
        let action ← bindPayloads args
          (← `(((fun $caller => $body) : RoutedAction partyCount actionState $resultType)))
        pure (action, true)
      | `(ucFunctionalityCaller| ($owner:term)) => do
        let action ← bindPayloads args
          (← `((⟨ownerIndex, $body⟩ : PartyAction partyCount actionState $resultType)))
        -- Resolve the owner before introducing any payload arguments.
        pure (← `(let ownerIndex : Fin partyCount := $owner; $action), true)
      | `(ucFunctionalityCaller| $role:ident) => do
        if role.getId == `adversary then
          let action ← bindPayloads args (← `(($body : ControlAction actionState $resultType)))
          pure (action, false)
        else
          let some i := names.findIdx? (·.getId == role.getId)
            | Macro.throwErrorAt role "caller is not a declared party"
          let index : Term := ⟨Syntax.mkNumLit (toString i)⟩
          let action ← bindPayloads args
            (← `((⟨⟨$index, by decide⟩, $body⟩ : PartyAction partyCount actionState $resultType)))
          pure (action, true)
      | _ => Macro.throwUnsupported
    -- Preserve the meanings of the shared header terms even if a payload reuses a name.
    let action ← `(let actionState : Type := $stateType; $action)
    let action ← if needsPartyCount then `(let partyCount : ℕ := $n; $action) else pure action
    commands := commands.push (← `(command| $[$doc:docComment]? def $name := $action))
  commands := commands.push (← `(command| end $fn:ident))
  return mkNullNode (commands.map (·.raw))

end Cslib.Crypto.Protocols.UC.MethodSyntax

end
