/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Methods
public meta import Lean.Elab.Command

/-!
# Notation for ideal functionality methods

Use `open scoped Cslib.Crypto.Protocols.UC.MethodSyntax` to enable `functionality`. Declare the
state and what each caller can do. With `generate ports`, the declaration also defines the four
message types and an ordinary `IdealFunctionality` called `ideal` in the same namespace.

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
  generate ports
  initial := fun _ _ => pure false
  | submit (bit : Bool) from Sender : Unit := set bit
  | poll from Receiver : Bool := get
  | reset from adversary : Unit := set false
```

For example, `Flag.ideal.onInput Flag.Receiver .poll` returns `some (.poll bit)`. A request
from the wrong party returns `none` without running the method. The backdoor receives `.reset`
and replies `.reset`. A declared `Unit` means no party output or a nullary backdoor reply.
A party result written `Option T` emits an output only for `some`. Other results are wrapped
in the reply constructor named after the method. These conventions use the indicated syntax.

To reuse existing message types, replace `generate ports` with two lines, for example
`party (OTInput M) → Option (OTOutput M)` and `backdoor OTBackdoor → OTBackdoorReply`.
Party methods then return `Unit` or the declared optional output, and backdoor methods return
the declared reply directly. By default, the request constructor has the name of the method.
Write `poll as .query from Receiver` to handle a constructor with a different name.
Lean checks the matches for exhaustiveness.

Use explicit parameters such as `functionality Box (M : Type) where` for shared configuration.
Dispatch requires one name per explicit binder and an initializer with no extra arguments.
Omit the ports entirely to declare just the methods and supply a custom handler separately.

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
  atomic((docComment)? " | ") ident bracketedBinder* (&"as" "." ident)?
    &"from" ucFunctionalityCaller " : " term " := " term

/-- Use existing request and response types or generate types from the methods. -/
declare_syntax_cat ucFunctionalityPorts (behavior := both)
/-- In each pair the request type precedes the response type. -/
syntax &"party" term:arg " → " &"Option" term:arg
  &"backdoor" term:arg " → " term:arg : ucFunctionalityPorts
/-- Generate a request constructor per method and a response constructor per result. -/
syntax &"generate" &"ports" : ucFunctionalityPorts

/-- Declare typed methods in a namespace, with an optional initializer. -/
scoped syntax (name := declareFunctionality) "functionality " ident bracketedBinder* " where"
  &"parties" ucFunctionalityParties withPosition(&"state" term)
  (ucFunctionalityPorts)?
  (&"initial" bracketedBinder* " := " term)? ucFunctionalityArm+ : command

private def bindPayloads (args : Array Syntax) (body : Term) : MacroM Term :=
  if args.isEmpty then pure body else
    let binders : Array (TSyntax `Lean.Parser.Term.funBinder) := args.map fun arg => ⟨arg⟩
    `(fun $binders:funBinder* => $body)

private inductive Access where
  | owned
  | routed
  | backdoor
  deriving BEq

private structure Dispatch where
  requests : Array (TSyntax `Lean.Parser.Command.ctor) := #[]
  replies : Array (TSyntax `Lean.Parser.Command.ctor) := #[]
  cases : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]

-- Select both the constructor and the map used to return a generated result.
private def generatedReply (name : Ident) (result : Term) (backdoor : Bool) :
    MacroM (TSyntax `Lean.Parser.Command.ctor × Term) := do
  if backdoor then
    if result.raw.isIdent && result.raw.getId == `Unit then
      return (← `(Parser.Command.ctor| | $name:ident), ← `(fun (_ : Unit) => .$name:ident))
    return (← `(Parser.Command.ctor| | $name:ident (value : $result)), ← `(fun x => .$name:ident x))
  if let `(Option $ty) := result then
    return (← `(Parser.Command.ctor| | $name:ident (value : $ty)),
      ← `(fun value => Option.map (fun x => .$name:ident x) value))
  return (← `(Parser.Command.ctor| | $name:ident (value : $result)),
    ← `(fun x => some (.$name:ident x)))

private def Dispatch.add (d : Dispatch) (fresh : Bool) (params : Array Ident)
    (access : Access) (name tag : Ident) (args : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (result : Term) : MacroM Dispatch := do
  let mut vars : Array Ident := #[]
  let mut fields := #[]
  for arg in args do
    let `(bracketedBinder| ($field:ident : $ty:term)) := arg
      | Macro.throwErrorAt arg "expected one named payload per binder, e.g. (x : Bool)"
    let field := mkIdent field.getId
    fields := fields.push (← `(bracketedBinder| ($field:ident : $ty)))
    vars := vars.push (mkIdent (← Elab.Term.mkFreshBinderName))
  let call ← `($name:ident $params* $vars*)
  let silent := access != .backdoor && result.raw.isIdent && result.raw.getId == `Unit
  let mut requests := d.requests
  let mut replies := d.replies
  let mut encode ← if silent then `(fun (_ : Unit) => none) else `(id)
  if fresh then
    requests := requests.push (← `(Parser.Command.ctor| | $tag:ident $fields:bracketedBinder*))
    unless silent do
      let (ctor, wrap) ← generatedReply name result (access == .backdoor)
      replies := replies.push ctor
      encode := wrap
  let rhs ← match access with
    | .backdoor => if fresh then `($encode <$> $call) else pure call
    | .routed =>
      if silent || fresh then `($encode <$> $call callerIndex) else `($call callerIndex)
    | .owned => `(PartyAction.invoke $call callerIndex $encode)
  let alt ← `(Parser.Term.matchAltExpr| | .$tag:ident $vars* => $rhs)
  return { requests, replies, cases := d.cases.push alt }

/-- Expand a functionality declaration into namespace, definition and abbreviation commands. -/
@[macro declareFunctionality] def expandFunctionality : Macro := fun stx => do
  let `(command| functionality $fn:ident $config:bracketedBinder* where
          parties $parties:ucFunctionalityParties
          state $stateType
          $[$ports:ucFunctionalityPorts]?
          $[initial $initArgs:bracketedBinder* := $init]?
          $arms:ucFunctionalityArm*) := stx | Macro.throwUnsupported
  let (names, n) ← match parties with
    | `(ucFunctionalityParties| [$roles:ident,*]) =>
      let names := roles.getElems
      let n : Term := ⟨Syntax.mkNumLit (toString names.size)⟩
      pure (names, n)
    | `(ucFunctionalityParties| indexed by $n:term) => pure (#[], n)
    | _ => Macro.throwUnsupported
  let mut params := #[]
  for arg in config do
    let `(bracketedBinder| ($param:ident : $_:term)) := arg
      | Macro.throwErrorAt arg "expected a single parameter, e.g. (owner : Fin 2)"
    params := params.push param
  let mut commands := #[← `(command| namespace $fn:ident)]
  -- Control methods have no party index. Check even an adversary-only declaration without
  -- an initializer, without adding an unused section parameter to any control method.
  if names.isEmpty && init.isNone then
    commands := commands.push (← `(command| example $config:bracketedBinder* : ℕ := $n))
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
      def $initName $config:bracketedBinder* :=
        let partyCount : ℕ := $n
        let actionState : Type := $stateType
        $body))
  let fresh := ports.any fun spec => match spec with
    | `(ucFunctionalityPorts| generate ports) => true
    | _ => false
  let mut party : Dispatch := {}
  let mut control : Dispatch := {}
  for arm in arms do
    let `(ucFunctionalityArm| $[$doc:docComment]? | $name:ident $args:bracketedBinder*
        $[as .$tag:ident]? from $who:ucFunctionalityCaller : $resultType := $body) := arm
      | Macro.throwUnsupported
    let payloads := args
    let args := args.map (·.raw)
    let (action, access) ← match who with
      | `(ucFunctionalityCaller| $kind:ident $caller:ident) => do
        unless kind.getId == `party do
          Macro.throwErrorAt kind "expected 'party' before the caller binder"
        let action ← bindPayloads args
          (← `(((fun $caller => $body) : RoutedAction partyCount actionState $resultType)))
        pure (action, Access.routed)
      | `(ucFunctionalityCaller| ($owner:term)) => do
        let action ← bindPayloads args
          (← `((⟨ownerIndex, $body⟩ : PartyAction partyCount actionState $resultType)))
        -- Resolve the owner before introducing any payload arguments.
        pure (← `(let ownerIndex : Fin partyCount := $owner; $action), Access.owned)
      | `(ucFunctionalityCaller| $role:ident) => do
        if role.getId == `adversary then
          let action ← bindPayloads args (← `(($body : ControlAction actionState $resultType)))
          pure (action, Access.backdoor)
        else
          let some i := names.findIdx? (·.getId == role.getId)
            | Macro.throwErrorAt role "caller is not a declared party"
          let index : Term := ⟨Syntax.mkNumLit (toString i)⟩
          let action ← bindPayloads args
            (← `((⟨⟨$index, by decide⟩, $body⟩ : PartyAction partyCount actionState $resultType)))
          pure (action, Access.owned)
      | _ => Macro.throwUnsupported
    if ports.isSome then
      let tag := tag.getD name
      if access == .backdoor then
        control ← control.add fresh params access name tag payloads resultType
      else
        party ← party.add fresh params access name tag payloads resultType
    else if let some tag := tag then
      Macro.throwErrorAt tag "request aliases require a port declaration"
    -- Preserve the meanings of the shared header terms even if a payload reuses a name.
    let action ← `(let actionState : Type := $stateType; $action)
    let action ← if access == .backdoor then pure action else `(let partyCount : ℕ := $n; $action)
    commands := commands.push (← `(command|
      $[$doc:docComment]? def $name $config:bracketedBinder* := $action))
  if let some ports := ports then
    unless initArgs.any (·.isEmpty) do
      Macro.throwErrorAt ports "dispatch requires an initializer without extra arguments"
    let (input, output, query, reply) ← match ports with
      | `(ucFunctionalityPorts| party $i:term → Option $o:term backdoor $q:term → $r:term) =>
        pure (i, o, q, r)
      | _ => do
        let types := [`Input, `Output, `Backdoor, `Reply].map (mkIdentFrom fn ·)
        let constructors := [party.requests, party.replies, control.requests, control.replies]
        for id in types, ctors in constructors do
          commands := commands.push (← `(command|
            /-- Messages at a port of the ideal functionality. -/
            inductive $id:ident $config:bracketedBinder* where $ctors:ctor*))
        let [i, o, q, r] ← types.mapM fun id => `($id:ident $params*) | Macro.throwUnsupported
        pure (i, o, q, r)
    let partyCases := party.cases
    let controlCases := control.cases
    let initName := mkIdentFrom fn `init
    let idealName := mkIdentFrom fn `ideal
    let handleInput ← if partyCases.isEmpty then `(fun _ req => nomatch req)
      else `(fun callerIndex req => match req with $partyCases:matchAlt*)
    let handleControl ← if controlCases.isEmpty then `(fun req => nomatch req)
      else `(fun req => match req with $controlCases:matchAlt*)
    commands := commands.push (← `(command|
      /-- The ideal functionality with caller checks and dispatch derived from the methods. -/
      def $idealName $config:bracketedBinder* := ({
        State := $stateType
        init := $initName $params*
        onInput := $handleInput
        onBackdoor := $handleControl
      } : IdealFunctionality $n $input $output $query $reply)))
  commands := commands.push (← `(command| end $fn:ident))
  return mkNullNode (commands.map (·.raw))

end Cslib.Crypto.Protocols.UC.MethodSyntax

end
