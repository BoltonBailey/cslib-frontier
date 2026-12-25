/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.LinearAlgebra.SubmoduleFinrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod  -- shake: keep (Field instance for the binary example)

/-!
# The Gilbert–Varshamov bound by parity-check columns

Over a finite field `F` of `q` elements, a linear `[n, k]` code of minimum distance at least `d`
exists whenever `V_q(n - 1, d - 2) < q ^ (n - k)`, where `V_q(m, t) = ∑_{i ≤ t} C(m, i) (q - 1) ^ i`
is the volume of a Hamming ball [Roth2006], Theorem 4.4 (p. 97). The columns of a parity-check
matrix with `n - k` rows are chosen one at a time, each outside the set of combinations of at most
`d - 2` earlier columns, so that every `d - 1` columns are linearly independent. The kernel then
has dimension at least `k` and contains no nonzero word of weight below `d`.

The radius `d - 2` on `n - 1` positions is sharper than the greedy bound for unrestricted codes,
which uses `V_q(n, d - 1)` (`Cslib.Code.exists_le_minDist_and_pow_le_card_mul_sum_choose`).

## Main results

* `Cslib.Code.exists_linearCode_of_sum_choose_lt`: the Gilbert–Varshamov bound of [Roth2006],
  Theorem 4.4.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §4.3][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Module

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
private theorem hammingNorm_cons {m : ℕ} (a : F) (x : Fin m → F) :
    hammingNorm (Fin.cons a x : Fin (m + 1) → F) = (if a = 0 then 0 else 1) + hammingNorm x := by
  simp only [hammingNorm, Fin.card_filter_univ_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp_all [add_comm]

/-- Columns `h₀, …, h_{ℓ-1}` of length `r`, no nonzero combination of fewer than `d` of which
vanishes, exist while every ball of radius `d - 2` on fewer than `ℓ` positions is smaller than the
column space. -/
private theorem exists_columns {r d : ℕ} (hd : 2 ≤ d) :
    ∀ ℓ : ℕ, (∀ j < ℓ, ∑ i ∈ range (d - 1), j.choose i * (Fintype.card F - 1) ^ i <
      Fintype.card F ^ r) →
    ∃ h : Fin ℓ → Fin r → F, ∀ x : Fin ℓ → F, x ≠ 0 → hammingNorm x < d → ∑ i, x i • h i ≠ 0
  | 0, _ => ⟨Fin.elim0, fun x hx => absurd (Subsingleton.elim x 0) hx⟩
  | ℓ + 1, hV => by
    obtain ⟨h, hh⟩ := exists_columns hd ℓ fun j hj => hV j (hj.trans (Nat.lt_succ_self ℓ))
    -- The combinations of at most `d - 2` existing columns.
    let S : Finset (Fin r → F) :=
      image (fun x : Fin ℓ → F => ∑ i, x i • h i) {x | hammingDist 0 x ≤ d - 2}
    have hS : #S < Fintype.card (Fin r → F) := by
      refine card_image_le.trans_lt ?_
      rw [card_filter_hammingDist_le_eq_sum, sum_congr rfl fun j _ =>
        card_filter_hammingDist_eq_choose_mul_pow (β := fun _ : Fin ℓ => F) (fun _ => rfl) 0 j,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, show d - 2 + 1 = d - 1 by omega]
      exact hV ℓ (Nat.lt_succ_self ℓ)
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := univ) (by simpa using hS)
    refine ⟨Fin.cons v h, fun x hx hxd hsum => ?_⟩
    rw [← Fin.cons_self_tail x, hammingNorm_cons] at hxd
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    change x 0 • v + ∑ i, Fin.tail x i • h i = 0 at hsum
    by_cases hx0 : x 0 = 0
    · refine hh (Fin.tail x) (fun ht => hx ?_) (by simpa [hx0] using hxd)
        (by simpa [hx0] using hsum)
      rw [← Fin.cons_self_tail x, hx0, ht]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · -- Solving for the new column writes it through at most `d - 2` old ones.
      refine hv (mem_image.mpr ⟨fun i => -(x 0)⁻¹ * Fin.tail x i, ?_, ?_⟩)
      · have hnorm :
            hammingNorm (fun i => -(x 0)⁻¹ * Fin.tail x i) = hammingNorm (Fin.tail x) := by
          simp [hammingNorm, hx0]
        simp only [mem_filter, mem_univ, true_and, hammingDist_zero_left, hnorm]
        simp only [hx0, ite_false] at hxd
        omega
      · have : v = -(x 0)⁻¹ • ∑ i, Fin.tail x i • h i := by
          rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left hsum, smul_smul,
            inv_mul_cancel₀ hx0, one_smul]
        rw [this, smul_sum]
        simp [mul_smul]

/-- **The Gilbert–Varshamov bound** [Roth2006], Theorem 4.4 (p. 97). Over a field of `q`
elements, if `V_q(n - 1, d - 2) = ∑_{i < d - 1} C(n - 1, i) (q - 1) ^ i < q ^ (n - k)` then some
linear `[n, k]` code has minimum distance at least `d`. The hypothesis `k ≤ n` is implicit in the
source; for `d ≤ 1` the ball is empty and the theorem asks only for a subspace of dimension `k`. -/
theorem exists_linearCode_of_sum_choose_lt {n k d : ℕ} (hk : k ≤ n)
    (h : ∑ i ∈ range (d - 1), (n - 1).choose i * (Fintype.card F - 1) ^ i <
      Fintype.card F ^ (n - k)) :
    ∃ C : Submodule F (Fin n → F), finrank F C = k ∧ (d : ℕ∞) ≤ minDist (C : Set (Fin n → F)) := by
  rcases lt_or_ge d 2 with hd | hd
  · obtain ⟨C, -, hC⟩ := Cslib.ForMathlib.Submodule.exists_submodule_le_finrank_eq
      (U := (⊤ : Submodule F (Fin n → F))) (by simpa using hk)
    refine ⟨C, hC, (le_minDist_iff_hammingNorm C).2 fun x _ hx => ?_⟩
    have := hammingNorm_pos_iff.2 hx
    exact_mod_cast (show d ≤ hammingNorm x by omega)
  -- Every ball on fewer than `n` positions is at most the ball on `n - 1` positions.
  obtain ⟨h, hh⟩ := exists_columns (F := F) (r := n - k) hd n fun j hj => h.trans_le' <|
    sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose i (by omega))
  let H := Fintype.linearCombination F h
  have hker : k ≤ finrank F (LinearMap.ker H) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker H
    have hrange := Submodule.finrank_le (LinearMap.range H)
    simp only [finrank_fin_fun] at hrank hrange
    omega
  obtain ⟨C, hCker, hC⟩ := Cslib.ForMathlib.Submodule.exists_submodule_le_finrank_eq hker
  refine ⟨C, hC, (le_minDist_iff_hammingNorm C).2 fun x hx hx0 => ?_⟩
  have hHx : ∑ i, x i • h i = 0 := by
    simpa [H, Fintype.linearCombination_apply] using hCker hx
  exact_mod_cast (not_lt.1 fun hlt => hh x hx0 hlt hHx)

/-- The binary Hamming parameters meet the hypothesis with no slack: `V₂(6, 1) = 7 < 2 ^ 3`. -/
private example : ∃ C : Submodule (ZMod 2) (Fin 7 → ZMod 2),
    finrank (ZMod 2) C = 4 ∧ (3 : ℕ∞) ≤ minDist (C : Set (Fin 7 → ZMod 2)) :=
  exists_linearCode_of_sum_choose_lt (by norm_num) (by simp [ZMod.card, Finset.sum_range_succ])

end Cslib.Code
