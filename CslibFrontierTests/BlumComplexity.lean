/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (unfolds non-exposed Nat.Partrec.Code.evaln)
-- upstream: local-only (tests)

import CslibFrontier.Computability.BlumComplexity.Compression
import CslibFrontier.Computability.BlumComplexity.Fuel
import CslibFrontier.Computability.BlumComplexity.Gap
import CslibFrontier.Computability.BlumComplexity.RecursiveRelatedness

/-!
# Blum complexity measure boundary and non-vacuity tests

Checks for `Cslib.BlumComplexity`:
* `fuelMeasure.complexityClass id = ∅` while `(· + 1)` and an almost-everywhere bound admit
  `fun _ => 0`;
* `fuelPlusInput : BlumMeasure` provides a second concrete `BlumMeasure` instance for recursive
  relatedness;
* the compression theorem at the running time `n + 1` of `fuelMeasure`, where both classes are
  nonempty, and a computable bound that is not a running time.
-/

namespace CslibFrontierTests.BlumComplexity

open Cslib.BlumComplexity Cslib.BlumComplexity.BlumMeasure Nat.Partrec Filter

/-- The constant-zero program needs fuel exactly `n + 1` on input `n`. -/
private theorem evalnFuel_zero (n : ℕ) : evalnFuel Code.zero n = Part.some (n + 1) := by
  rw [Part.eq_some_iff, mem_evalnFuel_iff]
  refine ⟨by simp [Code.evaln], fun j hj => ?_⟩
  cases j with
  | zero => simp [Code.evaln]
  | succ j =>
    have hnj : ¬ n ≤ j := by omega
    simp [Code.evaln, hnj]

private theorem mem_eval_zero (n : ℕ) : 0 ∈ Code.zero.eval n := by
  rw [Code.eval]
  exact Part.mem_some 0

-- The bound `id` is below the fuel at every input, so its class is empty.
example : fuelMeasure.complexityClass id = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun f hf => ?_
  obtain ⟨c, hc, hev⟩ := mem_complexityClass.1 hf
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨k, hk⟩ :=
    Part.dom_iff_mem.1 ((dom_evalnFuel_iff c n).2 (Part.dom_iff_mem.2 ⟨_, hc n⟩))
  exact absurd (hn k hk) (not_le.2 (lt_of_mem_evalnFuel hk))

-- Almost-everywhere convention: a bound that fails at the first ten inputs still admits `0`.
example : (fun _ => 0) ∈ fuelMeasure.complexityClass (fun n => if n < 10 then 0 else n + 1) := by
  refine mem_complexityClass.2 ⟨Code.zero, mem_eval_zero, ?_⟩
  filter_upwards [eventually_ge_atTop 10] with n hn m hm
  rw [fuelMeasure_cost, evalnFuel_zero, Part.mem_some_iff] at hm
  have hn' : ¬ n < 10 := by omega
  simp only [hn', ↓reduceIte]
  exact hm.le

/-- A second concrete Blum measure: the fuel plus the input. -/
private def fuelPlusInput : BlumMeasure where
  cost c n := (evalnFuel c n).map (· + n)
  dom_cost_iff c n := dom_evalnFuel_iff c n
  computablePred_mem_cost := by
    refine (Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.nat_le (Computable.snd.comp Computable.fst) Computable.snd)
      (fuelMeasure.computablePred_mem_cost_comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst)
        (Primrec.nat_sub.to_comp.comp Computable.snd
          (Computable.snd.comp Computable.fst)))).of_eq ?_
    rintro ⟨⟨c, n⟩, m⟩
    simp only [fuelMeasure_cost, Part.mem_map_iff]
    constructor
    · rintro ⟨hnm, h⟩
      exact ⟨m - n, h, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, by simpa using hk⟩

example : ∃ r : ℕ → ℕ → ℕ, Computable₂ r ∧ ∀ c : Code, ∀ n, Encodable.encode c ≤ n →
    ∀ m ∈ evalnFuel c n, m + n ≤ r n m ∧ m ≤ r n (m + n) := by
  obtain ⟨r, hr, hrel⟩ := recursively_related_of_encode_le fuelMeasure fuelPlusInput
  exact ⟨r, hr, fun c n hn m hm => hrel c n hn m hm (m + n) (Part.mem_map _ hm)⟩

-- One `h` compresses the running time of every total program. The constant-zero program has running
-- time `n + 1`, and the smaller of its two classes is nonempty.
example : ∃ h : ℕ → ℕ → ℕ, Computable₂ h ∧
    (∀ i : Code, (∀ n, (i.eval n).Dom) → ∃ t : ℕ → ℕ, (∀ n, t n ∈ evalnFuel i n) ∧
      fuelMeasure.complexityClass t ⊂ fuelMeasure.complexityClass fun n => h n (t n)) ∧
    (fuelMeasure.complexityClass (· + 1)).Nonempty ∧
    fuelMeasure.complexityClass (· + 1) ⊂ fuelMeasure.complexityClass fun n => h n (n + 1) := by
  obtain ⟨h, hh, H⟩ := fuelMeasure.compression_theorem
  refine ⟨h, hh, fun i hi => ?_, ⟨fun _ => 0, mem_complexityClass.2 ⟨Code.zero, mem_eval_zero,
    Eventually.of_forall fun n m hm => ?_⟩⟩, H Code.zero _ fun n => ?_⟩
  · choose t ht using fun n => Part.dom_iff_mem.1 ((dom_evalnFuel_iff i n).2 (hi n))
    exact ⟨t, ht, H i t ht⟩
  · rw [fuelMeasure_cost, evalnFuel_zero, Part.mem_some_iff] at hm
    exact hm.le
  · rw [fuelMeasure_cost, evalnFuel_zero]
    exact Part.mem_some _

-- The hypothesis on `t` in the compression theorem restricts it: a bound with a gap for the `h` of
-- that theorem is computable, but it is not the running time of any program.
example : ∃ t : ℕ → ℕ, Computable t ∧ ∀ i : Code, ¬∀ n, t n ∈ evalnFuel i n := by
  obtain ⟨h, hh, H⟩ := fuelMeasure.compression_theorem
  obtain ⟨t, ht, -, -, heq⟩ := fuelMeasure.gap_theorem₂ (g := fun n y => max y (h n y))
    (Primrec.nat_max.to_comp.comp Computable.snd hh).to₂ (fun n y => le_max_left _ _)
    (Computable.const 0)
  exact ⟨t, ht, fun i hi => (H i t hi).not_subset (heq ▸ complexityClass_mono
    (Eventually.of_forall fun n => le_max_right _ _))⟩

end CslibFrontierTests.BlumComplexity
