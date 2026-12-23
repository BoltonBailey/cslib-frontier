/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (importing test driver)

import CslibFrontierTests.RecursiveInductiveEncoding
import Lean.Data.Json
import Lean.Util.CollectAxioms
import Lean.Util.LakePath

/-! Importing clients use the generated semantic and native machine APIs without unfolding them. -/

namespace CslibFrontierTests.RecursiveInductiveEncodingClient

open Turing.MultiTapeTM RecursiveInductiveEncoding

example (n : ℕ) {x y : Term n} (h : encTerm n x = encTerm n y) : x = y :=
  (encTerm n).injective h

example (n : ℕ) (x y : Term n) :
    encTerm_add_field0? n (.add x y) = some x := rfl

example (n : ℕ) (value : Formula n) (term : Term n) :
    encFormula_eqZero_payload? n value = some term ↔ value = .eqZero term :=
  encFormula_eqZero_payload?_eq_some_iff n value term

example (n : ℕ) (value : Formula n) : encFormula_and_matches n value = true ↔
    ∃ payload : Formula n × Formula n, value = .and payload.1 payload.2 :=
  encFormula_and_matches_iff n value

example (n : ℕ) : ComputableInDegree (encFormula_eqZero_field0? n) (encFormula n)
    (encSilentOption (encTerm n)) 1 1 := by fun_prop

example (n : ℕ) : ComputableInDegree (encFormula_not_matches n) (encFormula n) encBool 1 0 := by
  fun_prop

example (n : ℕ) : ComputableInPolyTime (encFormula_and_field1? n) (encFormula n)
    (encSilentOption (encFormula n)) := by fun_prop

example (α : Type) (enc : α ↪ List Bool) :
    ComputableInPolyTime (encTree_fork_payload? α enc) (encTree α enc)
      (encSilentOption (encProd (encTree α enc)
        (encProd encBool (encProd (encTree α enc) (encProd enc (encTree α enc)))))) := by
  fun_prop

example {γ : Type} {input : γ ↪ List Bool} (n : ℕ) {left right : γ → Term n}
    (hl : ComputableInPolyTime left input (encTerm n))
    (hr : ComputableInPolyTime right input (encTerm n)) :
    ComputableInPolyTime (fun a => Term.add (left a) (right a)) input (encTerm n) :=
  encTerm_add_polyTime n hl hr

example {γ : Type} {input : γ ↪ List Bool} (n : ℕ) {left right : γ → Term n}
    {T₁ S₁ T₂ S₂ : γ → ℕ}
    (hl : ComputableInOWithOutput left input (encTerm n) T₁ S₁)
    (hr : ComputableInOWithOutput right input (encTerm n) T₂ S₂) :
    ComputableInOWithOutput (fun a => Term.add (left a) (right a)) input (encTerm n)
      (fun a => 2 * (input a).length + T₁ a + T₂ a)
      (fun a => 2 * (input a).length + S₁ a + S₂ a) := encTerm_add_inO n hl hr

example {γ : Type} {input : γ ↪ List Bool} (n : ℕ) {left right : γ → Term n}
    {S₁ S₂ : γ → ℕ}
    (hl : ComputableInSpaceWithOutput left input (encTerm n) S₁)
    (hr : ComputableInSpaceWithOutput right input (encTerm n) S₂) :
    ComputableInSpaceWithOutput (fun a => Term.add (left a) (right a)) input (encTerm n)
      (fun a => 2 * (input a).length + S₁ a + S₂ a) := encTerm_add_inSpace n hl hr

example (word : List Bool) : formulaCodecZero.decode word = none ↔
    ¬ ∃ f, encFormula 0 f = word := formulaCodecZero.decode_eq_none_iff word

example : ComputableInPolyTime treeCodec.decode encBits (encSilentOption (encTree Bool encBool)) :=
  treeCodec.computable

-- Malformed words and constructors without that field both return `none` in this real parser.
example : ComputableInPolyTime
    (fun word => (formulaCodecZero.decode word).elim none (encFormula_and_field1? 0))
    encBits (encSilentOption (encFormula 0)) :=
  formulaCodecZero.computable.optionElimWithInput (ComputableInPolyTime.const none)
    ((encFormula_and_field1?_polyTime 0).comp
      (ComputableInPolyTime.snd encBits (encFormula 0)))

example (x0 γ encIn : ℕ) (value : Term (x0 + γ + encIn)) :
    BinderHygiene.encCollision_decodeTokens x0 γ encIn
      (BinderHygiene.encCollision_tokens x0 γ encIn value) = some value :=
  BinderHygiene.encCollision_decodeTokens_tokens x0 γ encIn value

example {η : Type} {input : η ↪ List Bool} (x0 γ encIn : ℕ)
    {left right : η → Term (x0 + γ + encIn)}
    (hl : ComputableInPolyTime left input (BinderHygiene.encCollision x0 γ encIn))
    (hr : ComputableInPolyTime right input (BinderHygiene.encCollision x0 γ encIn)) :
    ComputableInPolyTime (fun a => Term.add (left a) (right a)) input
      (BinderHygiene.encCollision x0 γ encIn) :=
  BinderHygiene.encCollision_add_polyTime x0 γ encIn hl hr

-- Require the fixture's own generated declarations; the global audit covers library helpers.
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut consts : Array Name := #[]
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if moduleName == `CslibFrontierTests.RecursiveInductiveEncoding then
      consts := consts ++ data.constNames
  if consts.isEmpty then
    throwError "recursive encoding axiom audit found no declarations"
  let req : CollectAxioms.Request := {
    imports := env.header.imports
    searchPath := (← searchPathRef.get).toArray
    consts
  }
  let out ← IO.Process.output (input? := (toJson req).compress ++ "\n") {
    cmd := (← determineLakePath).toString
    args := #["collect-axioms", ← getFileName, "--no-build", "--no-cache"]
  }
  if out.exitCode != 0 then
    throwError "recursive encoding axiom audit: `lake collect-axioms` failed:\n{out.stderr}"
  let results : Array (Array Name) ← IO.ofExcept <| Json.parse out.stdout >>= fromJson?
  unless results.size == consts.size do
    throwError
      "recursive encoding axiom audit: unexpected result count ({results.size} vs {consts.size})"
  for name in consts, axioms in results do
    unless axioms.all allowed.contains do
      throwError "recursive encoding axiom audit: {name} depends on {axioms}"

end CslibFrontierTests.RecursiveInductiveEncodingClient
