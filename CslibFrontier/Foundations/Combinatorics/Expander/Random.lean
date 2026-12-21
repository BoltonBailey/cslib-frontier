/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random permutations move small sets

Thirty permutations of a finite set `V` can be chosen so that every set `S` of at most half of the
points has at least a tenth of its points moved out of `S` by one of them
(`exists_perms_card_le_mul_card_filter_notMem`). By `Cslib.RotationMap.le_edgeExpansion_ofPerms`
this makes the `60`-regular multigraph of the permutations an edge expander, which is the classical
probabilistic proof that constant-degree expanders exist
[Hoory, Linial and Wigderson, Theorem 4.16][HooryLinialWigderson2006]
[Arora and Barak, Chapter 21][AroraBarak09].

The proof is a counting argument; it is the probabilistic method with the probabilities
multiplied out. Let `n = |V|` and let `S` have `s` points, `1 ≤ s ≤ n / 2`. A permutation fails
`S` when it moves fewer than `s / 10` points of `S` out of `S`; it then keeps some `k`-element
subset `K ⊆ S` inside `S`, where `k = s - ⌊(s - 1) / 10⌋ ≥ 9 s / 10`. For a fixed `K` this
happens for at most `s (s - 1) ⋯ (s - k + 1) (n - k)!` of the `n!` permutations, a fraction at
most `(s / n)^k`. Taking the `C(s, k) ≤ 3^s / 2^k` choices of `K` into account, a uniformly
random permutation fails `S` with probability at most `3^s (s / 2n)^k`, and thirty independent
ones all fail it with probability at most `3^{30 s} (s / 2n)^{27 s}`. As there are at most
`(3 n / s)^s` sets of size `s`, thirty random permutations all fail some set of size `s` with
probability at most `(3^{31} / 2^{53})^s ≤ 8^{-s}`. Summed over `s ≥ 1`, this is less than one.

## Main results

* `Cslib.exists_perms_card_le_mul_card_filter_notMem`: thirty permutations that move a tenth of
  every set of at most half of the points out of it.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib

open Finset Equiv
open scoped Nat

section Count

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At most `C(s, k) s (s - 1) ⋯ (s - k + 1) (n - k)!` permutations of an `n`-element type keep at
least `k` points of an `s`-element set `S` inside `S`. -/
private theorem card_filter_le_card_filter_mem_le (S : Finset V) (k : ℕ) :
    #{σ : Perm V | k ≤ #{v ∈ S | σ v ∈ S}} ≤
      (#S).choose k * ((#S).descFactorial k * (Fintype.card V - k)!) := by
  rw [← card_powersetCard k S]
  refine card_le_card_mul_of_forall_exists (fun K ↦ {σ : Perm V | ∀ v ∈ K, σ v ∈ S}) (fun σ hσ ↦ ?_)
    fun K hK ↦ (mem_powersetCard.mp hK).right ▸ (Perm.card_filter_forall_mem_eq K S).le
  obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (mem_filter.mp hσ).right
  exact ⟨K, mem_powersetCard.mpr ⟨hK.trans (filter_subset _ _), hKc⟩,
    mem_filter.mpr ⟨mem_univ _, fun v hv ↦ (mem_filter.mp (hK hv)).right⟩⟩

/-- A uniformly random permutation of an `n`-element type keeps at least `k` points of an
`s`-element set `S` inside `S` with probability at most `3^s (s / 2n)^k`. -/
private theorem card_filter_mul_pow_le (S : Finset V) {k : ℕ} (hk : k ≤ #S)
    (hn : 0 < Fintype.card V) :
    (#{σ : Perm V | k ≤ #{v ∈ S | σ v ∈ S}} : ℝ) ≤
      (Fintype.card V)! * (3 ^ #S * (#S / (2 * Fintype.card V)) ^ k) := by
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc,
    le_div_iff₀ (pow_pos (mul_pos two_pos (Nat.cast_pos.mpr hn)) k),
    ← Nat.factorial_mul_descFactorial (hk.trans (card_le_univ S))]
  exact_mod_cast ((Nat.mul_le_mul_right ((2 * Fintype.card V) ^ k)
    (card_filter_le_card_filter_mem_le S k)).trans_eq (by ring)).trans <|
    (Nat.mul_le_mul_right (Fintype.card V - k)! (Nat.mul_le_mul
      (show (#S).choose k * 2 ^ k ≤ 3 ^ #S by
        simpa only [one_pow, mul_one, one_mul, mul_comm (2 ^ k)] using
          (single_le_sum (f := fun m ↦ 2 ^ m * 1 ^ (#S - m) * (#S).choose m)
            (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans_eq
            ((add_pow 2 1 #S).symm.trans (by norm_num)))
      (Nat.descFactorial_mul_pow_le (card_le_univ S) k))).trans_eq (by ring)

end Count

/-- The arithmetic of the union bound: for `1 ≤ s`, `2 s ≤ n` and `9 s ≤ 10 k`, thirty
permutations fail a set of size `s` with probability at most `2^{-s} / (4 C(n, s))`. -/
private theorem choose_mul_pow_le {n s k : ℕ} (hs : 0 < s) (hsn : 2 * s ≤ n)
    (hk : 9 * s ≤ 10 * k) :
    ((3 : ℝ) ^ s * (s / (2 * n)) ^ k) ^ 30 ≤ (1 / 2) ^ s * 4⁻¹ / n.choose s := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x : ℝ := s / (2 * n)
  have hx0 : 0 ≤ x := by positivity
  have hx4 : x ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [show (2 * s : ℝ) ≤ n by exact_mod_cast hsn])
  refine (le_div_iff₀' (Nat.cast_pos.mpr (Nat.choose_pos (show s ≤ n by omega)))).mpr ?_
  calc (n.choose s : ℝ) * (3 ^ s * x ^ k) ^ 30
      ≤ (n ^ s / s !) * (3 ^ 30 * x ^ 27) ^ s := mul_le_mul (Nat.choose_le_pow_div s n)
        (by simpa only [mul_pow, ← pow_mul, mul_comm s 30] using mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hx0 (by linarith) (by omega)) (by positivity))
        (by positivity) (by positivity)
    _ = (s ^ s / s !) * (3 ^ 30 * x ^ 26 / 2) ^ s := by
        simp only [div_mul_eq_mul_div, ← mul_pow, x]
        field_simp
    _ ≤ (1 / 2 * (1 / 4)) ^ s :=
        ((mul_le_mul_of_nonneg_right ((Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg s) s).trans
          (by simpa only [← Real.exp_natCast_mul, mul_one] using pow_le_pow_left₀
                (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) s))
          (by positivity)).trans_eq (mul_pow ..).symm).trans
          (pow_le_pow_left₀ (by positivity) (by nlinarith [pow_le_pow_left₀ hx0 hx4 26]) s)
    _ ≤ (1 / 2) ^ s * 4⁻¹ := by
        rw [mul_pow, ← pow_one (4⁻¹ : ℝ), ← one_div]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs)
          (by positivity)

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (V) in
/-- **Random permutations move small sets**: there are thirty permutations of a finite type `V` such
that every set `S` of at most half of the points has at least a tenth of its points moved out of `S`
by one of them. This is the counting form of the probabilistic proof that constant-degree expanders
exist [Hoory, Linial and Wigderson, Theorem 4.16][HooryLinialWigderson2006]
[Arora and Barak, Chapter 21][AroraBarak09]. -/
theorem exists_perms_card_le_mul_card_filter_notMem :
    ∃ σ : Fin 30 → Perm V, ∀ S : Finset V, 2 * #S ≤ Fintype.card V →
      ∃ i, #S ≤ 10 * #{v ∈ S | σ i v ∉ S} := by
  by_contra! h
  set n := Fintype.card V
  set 𝒮 : Finset (Finset V) := {S | 0 < #S ∧ 2 * #S ≤ n}
  refine not_lt_of_ge ?_ (half_lt_self (by positivity : (0 : ℝ) < (n ! : ℝ) ^ 30))
  calc (n ! : ℝ) ^ 30
      ≤ ∑ S ∈ 𝒮, (#{τ : Perm V | #S - (#S - 1) / 10 ≤ #{v ∈ S | τ v ∈ S}} : ℝ) ^ 30 := by
        suffices #(univ : Finset (Fin 30 → Perm V)) ≤ ∑ S ∈ 𝒮, #(Fintype.piFinset fun _ : Fin 30 ↦
            {τ : Perm V | #S - (#S - 1) / 10 ≤ #{v ∈ S | τ v ∈ S}}) by
          simp only [card_univ, Fintype.card_pi, Fintype.card_perm, prod_const, Fintype.card_fin,
            Fintype.card_piFinset] at this
          exact_mod_cast this
        refine (card_le_card fun σ _ ↦ ?_).trans card_biUnion_le
        obtain ⟨S, hS, hσ⟩ := h σ
        refine mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, (Nat.zero_le _).trans_lt (hσ 0), hS⟩,
          Fintype.mem_piFinset.mpr fun i ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have := hσ i
        have := card_filter_add_card_filter_not (s := S) fun v ↦ σ i v ∈ S
        omega
    _ ≤ ∑ S : Finset V, (n ! : ℝ) ^ 30 * ((1 / 2) ^ #S * 4⁻¹ / n.choose #S) :=
        (sum_le_sum fun S hS ↦ by
          obtain ⟨hS0, hSn⟩ := (mem_filter.mp hS).right
          exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) (card_filter_mul_pow_le S (by omega)
            (by omega)) 30).trans_eq (mul_pow ..)).trans (mul_le_mul_of_nonneg_left
            (choose_mul_pow_le hS0 hSn (by omega)) (by positivity))).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity)
    _ = (n ! : ℝ) ^ 30 * ((∑ m ∈ range (n + 1), (1 / 2) ^ m) * 4⁻¹) := by
        rw [← mul_sum, ← powerset_univ,
          sum_powerset_apply_card (fun m ↦ (1 / 2 : ℝ) ^ m * 4⁻¹ / n.choose m), card_univ, sum_mul]
        exact congrArg _ <| sum_congr rfl fun m hm ↦ by
          rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _
            (Nat.cast_ne_zero.mpr (Nat.choose_pos (mem_range_succ_iff.mp hm)).ne')]
    _ ≤ (n ! : ℝ) ^ 30 / 2 := by
        linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le (n + 1))
          (by positivity : (0 : ℝ) ≤ (n ! : ℝ) ^ 30)]

end Cslib
