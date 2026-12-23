/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Dichotomy
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The tally obstruction on the double-exponential scales

[Fortnow2026, Theorem 17] has a second form: `NP = coNP` exactly when the set `F₂` of the scales
`2 ^ 2 ^ j` at which the search algorithm misses is in `coNP`, a set with only `O(log log N)`
members up to length `N`. This file proves it for a pair `(D, P)` as in
`Cslib.Complexity.TwoQueries.Dichotomy`. The certificate of an unsatisfiable formula `z` is a
scale `m = 2 ^ 2 ^ j` with `|z| ≤ m ≤ max 2 |z|²`, given as the length of a string, and either a
proof at scale `m` if the algorithm misses there, or the certificate that `m ∉ F₂` and the
refusal of the algorithm at scale `m` otherwise.

## Main results

* `Cslib.Complexity.TwoQueries.dblExp_mem_P`: the numbers `2 ^ 2 ^ j` are recognized in
  polynomial time in unary.
* `Cslib.Complexity.TwoQueries.exists_dblExp_between`: each `n` has such a number in
  `[n, max 2 n²]`.
* `Cslib.Complexity.TwoQueries.Dichotomy.NP_eq_coNP_iff_missScalesDblExp_mem_coNP`:
  [Fortnow2026, Theorem 17] for `F₂`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- **The double-exponential scales** `2 ^ 2 ^ j`. -/
def dblExp : Set ℕ := {m | ∃ j : ℕ, m = 2 ^ 2 ^ j}

private theorem min_mul_min_cap (a b : ℕ) :
    min (min a b * min a b) b = min (a * a) b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : b ≤ b * b := Nat.le_mul_self b
    have h2 : b ≤ a * a := h.trans (Nat.le_mul_self a)
    rw [min_eq_right h1, min_eq_right h2]

/-- Squaring from `2`, truncated at `m + 1`, computes `2 ^ 2 ^ j` up to the truncation. -/
private theorem iterate_sq_cap (m j : ℕ) :
    (fun x => min (x * x) (m + 1))^[j] (min 2 (m + 1)) = min (2 ^ 2 ^ j) (m + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, min_mul_min_cap]
    congr 1
    rw [pow_succ, pow_mul, sq]

private theorem mem_dblExp_iff (m : ℕ) :
    m ∈ dblExp ↔ ∃ j ∈ List.range (m + 1),
      (fun x => min (x * x) (m + 1))^[j] (min 2 (m + 1)) = m := by
  simp only [iterate_sq_cap, List.mem_range, dblExp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_, ?_⟩
    · have h1 : j < 2 ^ j := Nat.lt_two_pow_self
      have h2 : 2 ^ j < 2 ^ 2 ^ j := Nat.lt_two_pow_self
      omega
    · omega
  · rintro ⟨j, -, hj⟩
    exact ⟨j, by omega⟩

/-- **The scales `2 ^ 2 ^ j` are recognized in polynomial time** in unary. -/
theorem dblExp_mem_P : dblExp ∈ P encUnary := by
  have hiter : ComputableInPolyTime
      (fun p : ℕ × ℕ => (fun x => min (x * x) (p.1 + 1))^[p.2] (min 2 (p.1 + 1)))
      (encProd encUnary encUnary) encUnary := by
    refine iterateWithInput_of_bounded_growth (count := fun p : ℕ × ℕ => p.2)
      (init := fun p : ℕ × ℕ => min 2 (p.1 + 1))
      (step := fun (p : ℕ × ℕ) x => min (x * x) (p.1 + 1)) (by polytime) (by polytime)
      (by polytime) (growth := fun p : ℕ × ℕ => p.1 + 1) ⟨?_, fun p x => ?_⟩
    · refine PolyBounded.of_forall_le 1 1 fun p => ?_
      enc_len [one_mul, pow_one]
    · enc_len
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide ((fun x => min (x * x) (p.1 + 1))^[p.2] (min 2 (p.1 + 1)) = p.1))
      (encProd encUnary encUnary) encBool := by
    polytime
  have hlist : ComputableInPolyTime (fun m : ℕ => List.range (m + 1)) encUnary
      (encList encUnary) := range.comp (by polytime)
  have hany := anyWithInput
    (test := fun (m j : ℕ) =>
      decide ((fun x => min (x * x) (m + 1))^[j] (min 2 (m + 1)) = m)) hlist htest
  refine ⟨_, hany, fun m => ?_⟩
  rw [mem_dblExp_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]

/-- **Every length has a double-exponential scale between it and its square** (or `2`). -/
theorem exists_dblExp_between (n : ℕ) : ∃ m ∈ dblExp, n ≤ m ∧ m ≤ max 2 (n * n) := by
  classical
  have hex : ∃ j, n ≤ 2 ^ 2 ^ j := by
    refine ⟨n, ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n < 2 ^ 2 ^ n := Nat.lt_two_pow_self
    omega
  have hj : n ≤ 2 ^ 2 ^ Nat.find hex := Nat.find_spec hex
  refine ⟨2 ^ 2 ^ Nat.find hex, ⟨_, rfl⟩, hj, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · simp [h0]
  · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬n ≤ 2 ^ 2 ^ i := Nat.find_min hex (by omega)
    have hlt' : 2 ^ 2 ^ i < n := Nat.lt_of_not_le hlt
    have hsq : 2 ^ 2 ^ (i + 1) = 2 ^ 2 ^ i * 2 ^ 2 ^ i := by rw [pow_succ, pow_mul, sq]
    rw [hi, hsq]
    exact le_max_of_le_right (Nat.mul_le_mul hlt'.le hlt'.le)

namespace Dichotomy

variable (d : Dichotomy)

/-- **The scales `2 ^ 2 ^ j` where the algorithm misses** ([Fortnow2026, Theorem 17], the set
`F₂`). -/
def missScalesDblExp : Set ℕ := d.missScales ∩ dblExp

/-- `F₂` is in `NP`. -/
theorem missScalesDblExp_mem_NP : d.missScalesDblExp ∈ NP encUnary :=
  inter_mem_NP d.missScales_mem_NP (P_subset_NP dblExp_mem_P)

/-- **`NP = coNP` from the double-exponential scales where the algorithm misses**
([Fortnow2026, Theorem 17], second form, one direction): an unsatisfiable formula `z` has the
certificate of a double-exponential scale `m` in `[|z|, max 2 |z|²]`, with a proof at scale `m`
if the algorithm misses there, and the certificate that `m ∉ F₂` with the refusal of the
algorithm otherwise. -/
theorem compl_image_SAT_mem_NP_of_dblExp (hF : d.missScalesDblExp ∈ coNP encUnary) :
    (encCNF '' SAT : Set Str)ᶜ ∈ NP encBits := by
  have := d.isPolyTime_search
  obtain ⟨f, hf, hfU⟩ := dblExp_mem_P
  have hFc : d.missScalesDblExpᶜ ∈ NP encUnary := hF
  have hlen : ComputableInPolyTime (fun x : Str × Str => x.2.length) (encProd encBits encBits)
      encUnary := by polytime
  have hB1 : {x : Str × Str | x.1.length ≤ x.2.length ∧ x.2.length ∈ dblExp} ∈
      P (encProd encBits encBits) :=
    ⟨fun x => decide (x.1.length ≤ x.2.length) && f x.2.length, by polytime, fun x => by
      simp [hfU]⟩
  have hB2 : {x : Str × Str | x.2.length ∈ d.missScales} ∈ NP (encProd encBits encBits) :=
    PolyTimeReducible.mem_NP ⟨fun x => x.2.length, hlen, fun _ => Iff.rfl⟩ d.missScales_mem_NP
  have hB3 : {x : Str × Str | ∃ w, d.verify (x.2.length, x.1, w) = true} ∈
      NP (encProd encBits encBits) :=
    PolyTimeReducible.mem_NP (B := {t : ℕ × Str | ∃ w, d.verify (t.1, t.2, w) = true})
      ⟨fun x => (x.2.length, x.1), by polytime, fun _ => Iff.rfl⟩ d.proofs_mem_NP
  have hB4 : {x : Str × Str | x.2.length ∈ d.missScalesDblExpᶜ} ∈
      NP (encProd encBits encBits) :=
    PolyTimeReducible.mem_NP ⟨fun x => x.2.length, hlen, fun _ => Iff.rfl⟩ hFc
  have hB5 : {x : Str × Str | d.search (x.2.length, x.1) = false} ∈
      P (encProd encBits encBits) :=
    ⟨fun x => !d.search (x.2.length, x.1), by polytime, fun x => by simp⟩
  have hB := inter_mem_NP (P_subset_NP hB1)
    (union_mem_NP (inter_mem_NP hB2 hB3) (inter_mem_NP hB4 (P_subset_NP hB5)))
  have hex := mem_NP_setOf_exists_mem (enc := encBits) Decoder.bits hB (Polynomial.X ^ 2 + 2)
  convert hex using 1
  ext z
  simp only [Set.mem_compl_iff, encBits_apply, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  constructor
  · intro hz
    obtain ⟨m, hmU, hzm, hmle⟩ := exists_dblExp_between z.length
    refine ⟨List.replicate m false, ?_, ⟨by simpa using hzm, by simpa using hmU⟩, ?_⟩
    · have : max 2 (z.length * z.length) ≤ z.length ^ 2 + 2 := by
        rw [sq]
        exact max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      simpa using hmle.trans this
    · by_cases hm : d.Misses m
      · exact Or.inl ⟨by rw [List.length_replicate]; exact hm, by
          simpa using complete_of_misses hm z hz hzm⟩
      · refine Or.inr ⟨by simpa using fun h => hm h.1, ?_⟩
        by_contra hne
        exact hz (d.search_sound _ _ (by simpa using hne))
  · rintro ⟨u, -, ⟨hzu, huU⟩, hcase⟩ hz
    rcases hcase with ⟨-, w, hw⟩ | ⟨hnF, hs⟩
    · exact d.verify_sound _ _ _ hw hz
    · have hm : ¬d.Misses u.length := fun h => hnF ⟨h, huU⟩
      have := (D_iff_of_not_misses hm hzu).mpr hz
      simp [hs] at this

/-- **The tally obstruction on the double-exponential scales** ([Fortnow2026, Theorem 17], the
form with `F₂`): `NP = coNP` exactly when the double-exponential scales where the algorithm
misses, which form a problem in `NP`, form a problem in `coNP`. -/
theorem NP_eq_coNP_iff_missScalesDblExp_mem_coNP :
    NP encBits = coNP encBits ↔ d.missScalesDblExp ∈ coNP encUnary := by
  refine ⟨fun h => ?_, fun hF => NP_eq_coNP_of_compl_image_SAT_mem_NP
    (compl_image_SAT_mem_NP_of_dblExp d hF) encBits⟩
  have hc : (encCNF '' SAT : Set Str)ᶜ ∈ NP encBits := mem_coNP.mp (h.subset image_SAT_mem_NP)
  exact (NP_eq_coNP_of_compl_image_SAT_mem_NP hc encUnary).subset
    (missScalesDblExp_mem_NP d)

end Dichotomy

end Cslib.Complexity.TwoQueries
