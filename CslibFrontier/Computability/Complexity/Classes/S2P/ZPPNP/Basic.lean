/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP

import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Tactic.RealizePPT

/-!
# The complexity class `ZPP^NP`: collapse to `ZPP^SAT` and closure properties

Defines `Cslib.Complexity.ZPPNP` (`⋃ O ∈ NP encBits, ZPPWithOracle O enc`) and proves its basic
structural properties: complement closure, oracle monotonicity under polynomial-time many-one
reductions, collapse to `ZPP^(encCNF '' SAT)` via Cook–Levin, inclusions `P ⊆ ZPP ⊆ ZPP^NP`, and
closure of `ZPP^O` and `ZPP^NP` under polynomial-time many-one reductions.

## Main definitions

* `Cslib.Complexity.ZPPNP`: `⋃ O ∈ NP encBits, ZPPWithOracle O enc`.

## Main results

* `Cslib.Complexity.compl_mem_ZPPNP_iff`: complement closure of `ZPP^NP`.
* `Cslib.Complexity.PolyTimeReducible.ZPPWithOracle_subset`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPWithOracle`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPNP`,
  `Cslib.Complexity.ZPPNP_eq_ZPPWithOracle_image_SAT`: oracle monotonicity, many-one reduction
  closure, and `SAT` collapse `ZPP^NP = ZPP^(encCNF '' SAT)`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-- The complexity class `ZPP^NP` of problems decided by zero-error probabilistic polynomial-time
machines with access to an `NP` oracle on bit strings. -/
@[expose] def ZPPNP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, ZPPWithOracle O enc

/-- Membership characterization for `ZPP^NP`. -/
theorem mem_ZPPNP : A ∈ ZPPNP enc ↔ ∃ O ∈ NP encBits, A ∈ ZPPWithOracle O enc := by
  simp only [ZPPNP, Set.mem_iUnion, exists_prop]

/-- `ZPP^NP` is closed under complement. -/
private theorem compl_mem_ZPPNP (hA : A ∈ ZPPNP enc) : Aᶜ ∈ ZPPNP enc := by
  obtain ⟨O, hO, hAO⟩ := mem_ZPPNP.mp hA
  exact mem_ZPPNP.mpr ⟨O, hO, compl_mem_ZPPWithOracle hAO⟩

/-- `ZPP^NP` is closed under complement. -/
theorem compl_mem_ZPPNP_iff : Aᶜ ∈ ZPPNP enc ↔ A ∈ ZPPNP enc :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_ZPPNP h, compl_mem_ZPPNP⟩

/-- Polynomial-time many-one oracle reduction lifts `ZPP^O₁ ⊆ ZPP^O₂`. -/
theorem PolyTimeReducible.ZPPWithOracle_subset {O₁ O₂ : Set (List Bool)}
    (hO : PolyTimeReducible encBits encBits O₁ O₂) (enc : α ↪ List Bool) :
    ZPPWithOracle O₁ enc ⊆ ZPPWithOracle O₂ enc := fun _ ⟨p, V, hV, hdec⟩ =>
  ⟨p, V, hV.of_polyTimeReducible hO, hdec⟩

/-- By Cook–Levin, `ZPP^NP` collapses to `ZPP` with the single oracle `encCNF '' SAT`. -/
theorem ZPPNP_eq_ZPPWithOracle_image_SAT (enc : α ↪ List Bool) :
    ZPPNP enc = ZPPWithOracle (encCNF '' SAT) enc := by
  apply Set.Subset.antisymm
  · intro B hB
    obtain ⟨O, hO, hBO⟩ := mem_ZPPNP.mp hB
    obtain ⟨f, hf, hfO⟩ := CookLevin.SAT_npHard encBits O hO
    have hred : PolyTimeReducible encBits encBits O (encCNF '' SAT) :=
      ⟨fun w => encCNF (f w), hf.encoding_comp, fun w => by
        rw [hfO w, encCNF.injective.mem_set_image]⟩
    exact hred.ZPPWithOracle_subset enc hBO
  · exact Set.subset_biUnion_of_mem (u := fun O => ZPPWithOracle O enc) image_SAT_mem_NP

/-- `ZPP ⊆ ZPP^NP`. -/
theorem ZPP_subset_ZPPNP (enc : α ↪ List Bool) : ZPP enc ⊆ ZPPNP enc :=
  (ZPP_subset_ZPPWithOracle (encCNF '' SAT) enc).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- `P ⊆ ZPP^NP`. -/
theorem P_subset_ZPPNP (enc : α ↪ List Bool) : P enc ⊆ ZPPNP enc :=
  ((P_subset_PWithOracle (encCNF '' SAT) enc).trans
    (PWithOracle_subset_ZPPWithOracle (encCNF '' SAT) enc)).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- `ZPP^O` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_ZPPWithOracle {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hred : PolyTimeReducible encA encB A B) (hB : B ∈ ZPPWithOracle O encB) :
    A ∈ ZPPWithOracle O encA := by
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨p, V, hV, hdec⟩ := hB
  obtain ⟨P₁, hP₁⟩ := hf.exists_polynomial_eval_length_le p
  let coinLen (a : α) : ℕ := p.eval (encB (f a)).length
  let prepare (x : α × List Bool) : β × List Bool := (f x.1, x.2.take (coinLen x.1))
  have hprep : ComputableInPolyTime prepare (encProd encA encBits) (encProd encB encBits) := by
    realize_ppt [prepare, coinLen]
  refine ⟨P₁, fun x => V (prepare x), hV.preprocess hprep, fun a => ?_⟩
  have hlen : coinLen a ≤ P₁.eval (encA a).length := hP₁ a
  refine ⟨fun r b hb => ?_, ?_⟩
  · let u : BitString (coinLen a) :=
      BitString.ofList (coinLen a) ((List.ofFn r).take (coinLen a))
    have hu : List.ofFn u = (List.ofFn r).take (coinLen a) :=
      BitString.ofFn_ofList (by
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hlen])
    exact ((hdec (f a)).1 u b (by simpa only [prepare, hu] using hb)).trans (hiff a).symm
  · have htake : acceptCount (fun x => (V (prepare x)).isSome) a (P₁.eval (encA a).length) =
        2 ^ (P₁.eval (encA a).length - coinLen a) *
          acceptCount (fun x => (V x).isSome) (f a) (coinLen a) := by
      simpa only [acceptCount, prepare] using
        BitString.card_filter_take hlen (fun w => (V (f a, w)).isSome = true)
    have hpow : 2 ^ P₁.eval (encA a).length =
        2 ^ (P₁.eval (encA a).length - coinLen a) * 2 ^ coinLen a := by
      rw [← pow_add, Nat.sub_add_cancel hlen]
    rw [htake, hpow, mul_left_comm]
    exact Nat.mul_le_mul_left _ (hdec (f a)).2

/-- `ZPP^NP` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_ZPPNP {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hred : PolyTimeReducible encA encB A B) (hB : B ∈ ZPPNP encB) :
    A ∈ ZPPNP encA := by
  obtain ⟨O, hO, hBO⟩ := Cslib.Complexity.mem_ZPPNP.mp hB
  exact Cslib.Complexity.mem_ZPPNP.mpr ⟨O, hO, hred.mem_ZPPWithOracle hBO⟩

end Cslib.Complexity
