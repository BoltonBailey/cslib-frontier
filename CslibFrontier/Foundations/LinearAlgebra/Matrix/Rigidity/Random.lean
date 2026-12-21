/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Matrix.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigidity of random matrices over finite fields

Valiant [Valiant1977] observed that while every `n × n` matrix over a field has rigidity at most
`(n - r) ^ 2` (`Matrix.rigidity_le_sq_sub`), almost all matrices over a finite field come within a
logarithmic factor of this upper bound ([Lokam2009], §2.1, pp. 11–12). This module formalizes the
counting proof for `m × n` and `n × n` matrices over any finite field `K` of size `q = |K|`.

## Proof

1. **Counting low-rank matrices** (`Cslib.ForMathlib.Matrix.card_rank_le_mul_lt`). Every matrix `B`
   of rank at most `r ≤ |n|` has its row space contained in an `r`-dimensional subspace of `K ^ n`.
   Double-counting ordered `r`-frames (`card_linearIndependent`) shows that the number of
   `r`-dimensional subspaces of `K ^ n` is
   `∏_{i < r} (q ^ |n| - q ^ i) / ∏_{i < r} (q ^ r - q ^ i)`, which is strictly less than
   `4 q ^ (r (|n| - r))` because `∏_{k = 1}^r (1 - q ^ -k) > 1 / 4` for `q ≥ 2`. Each such subspace
   contains `(q ^ r) ^ |m|` matrices, leaving fewer than
   `4 q ^ (|m| |n| - (|m| - r) (|n| - r))` matrices of rank at most `r`.
2. **Union bound over Hamming balls** (`Cslib.ForMathlib.Matrix.card_rigidity_lt_mul_le`). A matrix
   `A` with `A.rigidity r < s` lies in the Hamming ball of radius `s - 1` around some matrix `B` of
   rank at most `r`, and each ball has `∑_{j < s} C(|m| |n|, j) (q - 1) ^ j` matrices
   (`Cslib.Code.card_filter_hammingDist_le_eq_sum`).
3. **Closed-form probability and existence bounds.** Bounding the ball volume by
   `(|m| |n| (q - 1) + 1) ^ (s - 1) ≤ q ^ ((⌊log_q (|m| |n|)⌋ + 2) (s - 1))` shows that whenever
   `(⌊log_q (|m| |n|)⌋ + 2) s + t ≤ (|m| - r) (|n| - r)`, more than a `1 - q ^ -t` fraction of all
   `m × n` matrices have rigidity at least `s`
   (`Cslib.ForMathlib.Matrix.one_sub_inv_pow_lt_card_le_rigidity_div`). Setting `t = 0` gives
   existence (`Cslib.ForMathlib.Matrix.exists_div_log_le_rigidity`), and setting
   `t = ⌊(|n| - r) ^ 2 / 2⌋` on square matrices gives rigidity at least
   `(|n| - r) ^ 2 / (4 ⌊log_q |n|⌋ + 6)` for a `> 1 - q ^ -⌊(|n| - r) ^ 2 / 2⌋` fraction of
   matrices (`Cslib.ForMathlib.Matrix.one_sub_inv_pow_lt_card_sq_div_log_le_rigidity`); this
   fraction tends to `1` whenever `|n| - r → ∞`, the integer floor is positive once
   `4 ⌊log_q |n|⌋ + 6 ≤ (|n| - r) ^ 2`, and for a fixed finite field `K` and `r ≤ (1 - ε) |n|`
   (fixed `ε > 0`) it has order `Ω((|n| - r) ^ 2 / log |n|)`. For fixed dimensions and large fields
   (`|K| > 4 · 2 ^ (|m| |n|)`), almost all matrices attain the exact upper bound
   `(|m| - r) (|n| - r)` (`Cslib.ForMathlib.Matrix.one_sub_lt_card_rigidity_eq_mul_sub_div`,
   original to this library).

## Main results

* `Cslib.ForMathlib.Matrix.card_matrix_le_four_mul_card_GL`: at least a quarter of square matrices
  over any finite field are invertible.
* `Cslib.ForMathlib.Matrix.card_rank_le_mul_lt`: counting step showing fewer than
  `4 q ^ (|m| |n| - (|m| - r) (|n| - r))` of the `m × n` matrices over `K` have rank at most `r`.
* `Cslib.ForMathlib.Matrix.card_rigidity_lt_mul_le`: Hamming-ball union-bound step on the number of
  `m × n` matrices with `A.rigidity r < s`.
* `Cslib.ForMathlib.Matrix.one_sub_inv_pow_lt_card_le_rigidity_div`: rectangular tail-bound step on
  the rigidity of a uniformly random `m × n` matrix over `K`.
* `Cslib.ForMathlib.Matrix.one_sub_inv_pow_lt_card_sq_div_log_le_rigidity`: random `n × n` matrices
  over `K` have rigidity at least `(|n| - r) ^ 2 / (4 ⌊log_q |n|⌋ + 6)` with probability
  `> 1 - q ^ -⌊(|n| - r) ^ 2 / 2⌋`, giving order `Ω((|n| - r) ^ 2 / log |n|)` for fixed `K` and
  `r ≤ (1 - ε) |n|` (`ε > 0`) ([Valiant1977]; [Lokam2009], §2.1, pp. 11–12).
* `Cslib.ForMathlib.Matrix.exists_div_log_le_rigidity`: existence corollary showing some `m × n`
  matrix over `K` has rigidity at least `(|m| - r) (|n| - r) / (⌊log_q (|m| |n|)⌋ + 2)`.
* `Cslib.ForMathlib.Matrix.one_sub_lt_card_rigidity_eq_mul_sub_div`: over large finite fields
  (original to this library), more than a `1 - 4 · 2 ^ (|m| |n|) / |K|` fraction of `m × n` matrices
  attain the exact maximum rigidity `(|m| - r) (|n| - r)`.

## References

* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], §2.1, pp. 11–12
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

open Finset Module

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

section Helpers

/-- Strengthened induction for `(q ^ r) ^ r ≤ 4 * ∏_{i < r} (q ^ r - q ^ i)` when `q ≥ 2`. -/
private theorem add_one_mul_pow_le_four_mul_prod_sub {q : ℕ} (hq : 2 ≤ q) :
    ∀ r : ℕ, (q ^ r + 1) * (q ^ (r + 1)) ^ (r + 1) ≤
      4 * q ^ r * ∏ i : Fin (r + 1), (q ^ (r + 1) - q ^ i.val)
  | 0 => by simpa [Fin.prod_univ_one] using show 2 * q ≤ 4 * (q - 1) by omega
  | r + 1 => by
    have ih := add_one_mul_pow_le_four_mul_prod_sub hq r
    have hpow : (q ^ (r + 2)) ^ (r + 2) = q ^ (r + 1) * q ^ (r + 2) * (q ^ (r + 1)) ^ (r + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact congrArg (q ^ ·) (by ring)
    have hprod : (∏ i : Fin (r + 2), (q ^ (r + 2) - q ^ i.val)) =
        (q ^ (r + 2) - 1) * (q ^ (r + 1) * ∏ i : Fin (r + 1), (q ^ (r + 1) - q ^ i.val)) := by
      rw [Fin.prod_univ_succ, Fin.val_zero, pow_zero]
      exact congrArg _ <| (prod_congr rfl fun i _ => by
        rw [Fin.val_succ, pow_succ' q i.val, pow_succ' q (r + 1), ← Nat.mul_sub_left_distrib]).trans
        (by rw [prod_mul_distrib, Fin.prod_const])
    have hstep : (q ^ (r + 1) + 1) * q ^ (r + 2) ≤ q * (q ^ r + 1) * (q ^ (r + 2) - 1) := by
      zify [Nat.one_le_pow (r + 2) q (by omega)]
      rw [mul_add, mul_one, ← pow_succ' (q : ℤ) r]
      nlinarith [pow_succ' (q : ℤ) (r + 1), (by omega : (2 : ℤ) ≤ q),
        (by positivity : (0 : ℤ) ≤ q ^ (r + 1)), (by positivity : (0 : ℤ) ≤ q ^ (r + 2)),
        (pow_one (q : ℤ)).symm.trans_le
          (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) (Nat.le_add_left 1 r))]
    rw [hpow, hprod, pow_succ q r]
    calc _ = q ^ (r + 1) * (q ^ (r + 1)) ^ (r + 1) * ((q ^ (r + 1) + 1) * q ^ (r + 2)) := by ring
      _ ≤ q ^ (r + 1) * (q ^ (r + 1)) ^ (r + 1) * (q * (q ^ r + 1) * (q ^ (r + 2) - 1)) := by gcongr
      _ = q * q ^ (r + 1) * (q ^ (r + 2) - 1) * ((q ^ r + 1) * (q ^ (r + 1)) ^ (r + 1)) := by ring
      _ ≤ 4 * (q ^ r * q) * ((q ^ (r + 2) - 1) * (q ^ (r + 1) *
            ∏ i : Fin (r + 1), (q ^ (r + 1) - q ^ i.val))) :=
          (Nat.mul_le_mul_left _ ih).trans_eq (by ring)

/-- For `q ≥ 2`, `(q ^ r) ^ r ≤ 4 * ∏_{i < r} (q ^ r - q ^ i)`. -/
private theorem pow_mul_le_four_mul_prod_sub {q : ℕ} (hq : 2 ≤ q) :
    ∀ r : ℕ, (q ^ r) ^ r ≤ 4 * ∏ i : Fin r, (q ^ r - q ^ i.val)
  | 0 => by simp
  | r + 1 =>
    Nat.le_of_mul_le_mul_left (((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (add_one_mul_pow_le_four_mul_prod_sub hq r)).trans_eq (by ring))
      (Nat.pow_pos (by omega : 0 < q))

/-- Every subspace of dimension at most `r ≤ finrank K V` is contained in an `r`-dimensional
subspace. -/
private theorem exists_submodule_le_finrank_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (U : Submodule K V) {r : ℕ}
    (hU : finrank K U ≤ r) (hr : r ≤ finrank K V) :
    ∃ W : Submodule K V, U ≤ W ∧ finrank K W = r := by
  obtain ⟨U', hUU'⟩ := U.exists_isCompl
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := U') (n := r - finrank K U)
    (Nat.sub_le_iff_le_add'.mpr (hr.trans_eq (Submodule.finrank_add_eq_of_isCompl hUU').symm))
  refine ⟨U ⊔ (Submodule.span K (Set.range f)).map U'.subtype, le_sup_left, ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U
    ((Submodule.span K (Set.range f)).map U'.subtype)
  rw [(hUU'.disjoint.mono_right (Submodule.map_subtype_le U' _)).eq_bot, finrank_bot, add_zero,
    Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin] at hsup
  omega

/-- If `#{a | ¬ P a} * k < x * |α|` with `0 < k`, then `1 - x / k < #{a | P a} / |α|`. -/
private theorem one_sub_div_lt_card_filter_div {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] {k : ℕ} {x : ℝ} (hk : 0 < k)
    (hb : (#{a : α | ¬ P a} : ℝ) * k < x * Fintype.card α) :
    1 - x / k < (#{a : α | P a} : ℝ) / Fintype.card α := by
  have hab : (#{a : α | P a} : ℝ) + #{a : α | ¬ P a} = Fintype.card α := by
    exact_mod_cast (card_filter_add_card_filter_not P).trans card_univ
  rw [lt_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := α)), sub_mul, one_mul, sub_lt_comm,
    div_mul_eq_mul_div, lt_div_iff₀ (by exact_mod_cast hk), ← hab, add_sub_cancel_left, hab]
  exact hb

end Helpers

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [Fintype K]

/-- Over a finite field `K` of size `q`, the number of `r`-dimensional subspaces of `K ^ n` is
strictly less than `4 q ^ (r (|n| - r))` whenever `r ≤ |n|`. -/
private theorem card_submodule_finrank_eq_lt [Fintype (Submodule K (n → K))]
    {r : ℕ} (hr : r ≤ Fintype.card n) :
    #{W : Submodule K (n → K) | finrank K W = r} <
      4 * Fintype.card K ^ (r * (Fintype.card n - r)) := by
  classical
  set q := Fintype.card K
  set N := Fintype.card n
  have hq : 2 ≤ q := Fintype.one_lt_card
  set S : Finset (Submodule K (n → K)) := {W | finrank K W = r}
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact (card_le_one.mpr fun _ ha _ hb =>
      (Submodule.finrank_eq_zero.mp (mem_filter.mp ha).2).trans
      (Submodule.finrank_eq_zero.mp (mem_filter.mp hb).2).symm).trans_lt (by simp)
  let LI := {s : Fin r → n → K // LinearIndependent K s}
  let spanOf : LI → Submodule K (n → K) := fun s => Submodule.span K (Set.range s.val)
  have hfiber : ∀ W ∈ S, #{s : LI | spanOf s = W} = ∏ i : Fin r, (q ^ r - q ^ i.val) :=
    fun W hW => by
    have hWr : finrank K W = r := (mem_filter.mp hW).2
    rw [← Fintype.card_subtype,
      ← Fintype.card_congr (α := {s' : Fin r → W // LinearIndependent K s'})
      ⟨fun s' => ⟨⟨W.subtype ∘ s'.val, s'.property.map' W.subtype W.ker_subtype⟩,
          Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i => (s'.val i).property)
          (by rw [finrank_span_eq_card (s'.property.map' _ W.ker_subtype), Fintype.card_fin, hWr])⟩,
        fun s => ⟨fun i => ⟨s.val.val i, s.property.le (Submodule.subset_span ⟨i, rfl⟩)⟩,
          .of_comp W.subtype s.val.property⟩,
        fun _ => rfl, fun _ => rfl⟩,
      ← Nat.card_eq_fintype_card, card_linearIndependent (K := K) (V := W) (by omega), hWr]
  have hprod_eq := (card_eq_sum_card_fiberwise (f := spanOf) (s := univ) (t := S) fun s _ =>
    mem_filter.mpr ⟨mem_univ _, by rw [finrank_span_eq_card s.property, Fintype.card_fin]⟩).symm
  rw [card_univ, ← Nat.card_eq_fintype_card,
    card_linearIndependent (K := K) (V := n → K) (by rwa [Module.finrank_fintype_fun_eq_card]),
    Module.finrank_fintype_fun_eq_card, sum_congr rfl hfiber, sum_const, smul_eq_mul] at hprod_eq
  refine Nat.lt_of_mul_lt_mul_right (a := ∏ i : Fin r, (q ^ r - q ^ i.val)) (hprod_eq.symm ▸ ?_)
  refine ((prod_lt_prod_of_nonempty₀
      (fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (i.isLt.trans_le hr)))
      (fun i _ => Nat.sub_lt (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      ⟨⟨0, hr0⟩, mem_univ _⟩).trans_eq (Fin.prod_const r _)).trans_le ?_
  rw [show (q ^ N) ^ r = q ^ (r * (N - r)) * (q ^ r) ^ r by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hr, mul_comm]]
  exact (Nat.mul_le_mul_left _ (pow_mul_le_four_mul_prod_sub hq r)).trans_eq (by ring)

section DecidableIndex

variable [DecidableEq m] [DecidableEq n]

/-- At least a quarter of the square matrices over every finite field are invertible. -/
theorem card_matrix_le_four_mul_card_GL :
    Fintype.card (Matrix n n K) ≤ 4 * Nat.card (GL n K) := by
  have hGL : Nat.card (GL n K) = Nat.card (GL (Fin (Fintype.card n)) K) :=
    Nat.card_congr (Units.mapEquiv (reindexAlgEquiv K K (Fintype.equivFin n)).toMulEquiv).toEquiv
  rw [Cslib.Matrix.card_eq_pow, pow_mul, hGL, card_GL_field]
  exact pow_mul_le_four_mul_prod_sub Fintype.one_lt_card (Fintype.card n)

/-- Counting step for finite-field rigidity bounds: over a finite field `K` of size `q`, fewer than
`4 q ^ (|m| |n| - (|m| - r) (|n| - r))` of the `q ^ (|m| |n|)` matrices of size `m × n` have rank
at most `r`. -/
theorem card_rank_le_mul_lt (r : ℕ) :
    #{B : Matrix m n K | B.rank ≤ r} *
        Fintype.card K ^ ((Fintype.card m - r) * (Fintype.card n - r)) <
      4 * Fintype.card K ^ (Fintype.card m * Fintype.card n) := by
  classical
  set q := Fintype.card K
  set M := Fintype.card m
  set N := Fintype.card n
  by_cases hMN : r ≤ M ∧ r ≤ N
  · obtain ⟨hrM, hrN⟩ := hMN
    have := Fintype.ofFinite (Submodule K (n → K))
    set S : Finset (Submodule K (n → K)) := {W | finrank K W = r}
    have hcov : ({B : Matrix m n K | B.rank ≤ r} : Finset _) ⊆
        S.biUnion fun W => {B : Matrix m n K | ∀ i, B.row i ∈ W} := fun B hB => by
      obtain ⟨W, hUW, hW⟩ := exists_submodule_le_finrank_eq (Submodule.span K (Set.range B.row))
        (B.finrank_span_range_row.symm ▸ (mem_filter.mp hB).2)
        (by rwa [Module.finrank_fintype_fun_eq_card])
      exact mem_biUnion.mpr ⟨W, mem_filter.mpr ⟨mem_univ _, hW⟩,
        mem_filter.mpr ⟨mem_univ _, fun i => hUW (Submodule.subset_span ⟨i, rfl⟩)⟩⟩
    have hWcard : ∀ W ∈ S, #{B : Matrix m n K | ∀ i, B.row i ∈ W} ≤ q ^ (r * M) := fun W hW => by
      rw [← Fintype.card_subtype, ← Fintype.card_congr (α := m → W)
        ⟨fun f => ⟨of fun i j => (f i).val j, fun i => (f i).property⟩,
          fun B i => ⟨B.val.row i, B.property i⟩,
          fun _ => rfl, fun _ => rfl⟩,
        Fintype.card_fun, Module.card_eq_pow_finrank (K := K), (mem_filter.mp hW).2, ← pow_mul]
    calc #{B : Matrix m n K | B.rank ≤ r} * q ^ ((M - r) * (N - r))
        ≤ #S * q ^ (r * M) * q ^ ((M - r) * (N - r)) :=
          Nat.mul_le_mul_right _ ((card_le_card hcov).trans (card_biUnion_le_card_mul _ _ _ hWcard))
      _ < 4 * q ^ (r * (N - r)) * q ^ (r * M) * q ^ ((M - r) * (N - r)) := by
          gcongr
          exact card_submodule_finrank_eq_lt (K := K) hrN
      _ = 4 * q ^ (M * N) := by
          rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
          exact congrArg (4 * q ^ ·) (by nlinarith [Nat.sub_add_cancel hrM, Nat.sub_add_cancel hrN])
  · rw [Nat.mul_eq_zero.mpr (by omega : M - r = 0 ∨ N - r = 0), pow_zero, mul_one]
    exact ((card_le_univ _).trans_eq Cslib.Matrix.card_eq_pow).trans_lt
      (lt_mul_of_one_lt_left (Nat.pow_pos Fintype.card_pos) (by decide))

/-- Volume of a Hamming ball of radius `s - 1` on `m × n → α` for `1 ≤ s`. -/
private theorem card_hammingBall_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (y₀ : m × n → α) {s : ℕ} (hs : 1 ≤ s) :
    #{y : m × n → α | hammingDist y₀ y ≤ s - 1} =
      ∑ j ∈ range s, (Fintype.card m * Fintype.card n).choose j * (Fintype.card α - 1) ^ j := by
  rw [Cslib.Code.card_filter_hammingDist_le_eq_sum, show s - 1 + 1 = s by omega]
  exact sum_congr rfl fun j _ => by
    rw [Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow (q := Fintype.card α) (fun _ => rfl),
      Fintype.card_prod]

/-- Strict version of `card_rigidity_lt_mul_le` when `1 ≤ s`. -/
private theorem card_rigidity_lt_mul_lt_of_pos {r s : ℕ} (hs : 1 ≤ s) :
    #{A : Matrix m n K | A.rigidity r < s} *
        Fintype.card K ^ ((Fintype.card m - r) * (Fintype.card n - r)) <
      4 * (∑ j ∈ range s,
          (Fintype.card m * Fintype.card n).choose j * (Fintype.card K - 1) ^ j) *
        Fintype.card K ^ (Fintype.card m * Fintype.card n) := by
  classical
  set q := Fintype.card K
  set M := Fintype.card m
  set N := Fintype.card n
  set V := ∑ j ∈ range s, (M * N).choose j * (q - 1) ^ j
  have hVpos : 0 < V := sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hs, by simp⟩
  have hball (B : Matrix m n K) : #{A : Matrix m n K | diffCount B A < s} = V := by
    dsimp only [V]
    rw [← card_hammingBall_eq_sum ((Equiv.curry m n K).symm B) hs,
      ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr <| Equiv.subtypeEquiv (Equiv.curry m n K).symm fun A => by
      simp only [mem_filter, mem_univ, true_and,
        show diffCount B A = hammingDist _ _ from diffCount_eq_card_filter B A]
      exact Nat.lt_iff_le_pred hs
  have hcov : ({A : Matrix m n K | A.rigidity r < s} : Finset _) ⊆
      ({B : Matrix m n K | B.rank ≤ r} : Finset _).biUnion
        fun B => {A : Matrix m n K | diffCount B A < s} := fun A hA => by
    obtain ⟨B, hBr, hAB⟩ := exists_rigidity_eq A r
    exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hBr⟩,
      mem_filter.mpr ⟨mem_univ _, diffCount_comm B A ▸ hAB ▸ (mem_filter.mp hA).2⟩⟩
  exact (((Nat.mul_le_mul_right _ ((card_le_card hcov).trans
      (card_biUnion_le_card_mul _ _ _ fun B _ => (hball B).le))).trans_eq (by ring)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (card_rank_le_mul_lt r) hVpos)).trans_eq (by ring)

/-- Hamming-ball union-bound step for finite-field random-matrix rigidity (after [Lokam2009], §2.1,
pp. 11–12): a matrix of rigidity less than `s` at target rank `r` lies within Hamming distance
`s - 1` of some matrix of rank at most `r`, so combining
`Cslib.ForMathlib.Matrix.card_rank_le_mul_lt` with the volume of a Hamming ball bounds the number
of such matrices. -/
theorem card_rigidity_lt_mul_le (r s : ℕ) :
    #{A : Matrix m n K | A.rigidity r < s} *
        Fintype.card K ^ ((Fintype.card m - r) * (Fintype.card n - r)) ≤
      4 * (∑ j ∈ range s,
          (Fintype.card m * Fintype.card n).choose j * (Fintype.card K - 1) ^ j) *
        Fintype.card K ^ (Fintype.card m * Fintype.card n) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact (card_rigidity_lt_mul_lt_of_pos hs).le

/-- Scaling step turning a Hamming-ball bound into a tail bound on `#{A | A.rigidity r < s}`. -/
private theorem card_rigidity_lt_mul_pow_lt_of_ball_le {r s t c : ℕ} (hs : 1 ≤ s)
    (ht : t ≤ (Fintype.card m - r) * (Fintype.card n - r))
    (hball : 4 * (∑ j ∈ range s,
        (Fintype.card m * Fintype.card n).choose j * (Fintype.card K - 1) ^ j) ≤
      c * Fintype.card K ^ ((Fintype.card m - r) * (Fintype.card n - r) - t)) :
    #{A : Matrix m n K | A.rigidity r < s} * Fintype.card K ^ t <
      c * Fintype.card (Matrix m n K) := by
  rw [Cslib.Matrix.card_eq_pow]
  refine Nat.lt_of_mul_lt_mul_right
    (a := Fintype.card K ^ ((Fintype.card m - r) * (Fintype.card n - r) - t)) ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le ht]
  exact (card_rigidity_lt_mul_lt_of_pos hs).trans_le <|
    (Nat.mul_le_mul_right _ hball).trans_eq (by ring)

/-- Rectangular tail-bound step for
`Cslib.ForMathlib.Matrix.one_sub_inv_pow_lt_card_sq_div_log_le_rigidity` (after [Lokam2009], §2.1,
pp. 11–12): over a finite field `K` of size `q`, whenever
`(⌊log_q (|m| |n|)⌋ + 2) s + t ≤ (|m| - r) (|n| - r)`, strictly more than a `1 - q ^ -t` fraction
of all `m × n` matrices have rigidity at least `s` at target rank `r`. -/
theorem one_sub_inv_pow_lt_card_le_rigidity_div {r s t : ℕ}
    (h : (Nat.log (Fintype.card K) (Fintype.card m * Fintype.card n) + 2) * s + t ≤
      (Fintype.card m - r) * (Fintype.card n - r)) :
    1 - ((Fintype.card K : ℝ)⁻¹) ^ t <
      (#{A : Matrix m n K | s ≤ A.rigidity r} : ℝ) / Fintype.card (Matrix m n K) := by
  classical
  set q := Fintype.card K
  set M := Fintype.card m
  set N := Fintype.card n
  set L := Nat.log q (M * N) + 2
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [inv_pow, ← one_div, ← Nat.cast_pow]
  refine one_sub_div_lt_card_filter_div (fun A : Matrix m n K => s ≤ A.rigidity r)
    (Nat.pow_pos Fintype.card_pos) ?_
  suffices hbad : #{A : Matrix m n K | A.rigidity r < s} * q ^ t < Fintype.card (Matrix m n K) by
    simpa only [not_le, one_mul, Nat.cast_mul, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr hbad
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa using Fintype.card_pos (α := Matrix m n K)
  have hbase : M * N * (q - 1) + 1 ≤ q ^ L :=
    ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le q 1)) (by omega : 1 ≤ q)).trans_eq
      (by ring : _ = (M * N + 1) * q)).trans <|
      (Nat.mul_le_mul_right q (Nat.lt_pow_succ_log_self hq (M * N))).trans_eq (pow_succ _ _).symm
  have hV : (∑ j ∈ range s, (M * N).choose j * (q - 1) ^ j) ≤ q ^ (L * (s - 1)) := by
    rw [← card_hammingBall_eq_sum (0 : m × n → K) hs]
    exact (Cslib.Code.card_filter_hammingDist_le_le_pow (fun _ => rfl) 0 (s - 1)).trans <| by
      rw [Fintype.card_prod, pow_mul]
      exact Nat.pow_le_pow_left hbase _
  have hLs : L * (s - 1) + L = L * s := by rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  simpa only [one_mul] using card_rigidity_lt_mul_pow_lt_of_ball_le (r := r) (c := 1) hs
    (Nat.le_of_add_left_le h) ((Nat.mul_le_mul (Nat.pow_le_pow_left hq 2) hV).trans <| by
      rw [one_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (show 2 + L * (s - 1) ≤ (M - r) * (N - r) - t by omega))

/-- Over a large finite field `K` (original to this library), strictly more than a
`1 - 4 · 2 ^ (|m| |n|) / |K|` fraction of all `m × n` matrices attain the maximum possible
rigidity `(|m| - r) (|n| - r)`. In particular, when `4 · 2 ^ (|m| |n|) ≤ |K|`, some `m × n`
matrix has rigidity `(|m| - r) (|n| - r)`. -/
theorem one_sub_lt_card_rigidity_eq_mul_sub_div (r : ℕ) :
    1 - 4 * (2 : ℝ) ^ (Fintype.card m * Fintype.card n) / Fintype.card K <
      (#{A : Matrix m n K |
          A.rigidity r = (Fintype.card m - r) * (Fintype.card n - r)} : ℝ) /
        Fintype.card (Matrix m n K) := by
  set q := Fintype.card K
  set M := Fintype.card m
  set N := Fintype.card n
  set s := (M - r) * (N - r)
  refine one_sub_div_lt_card_filter_div (fun A : Matrix m n K => A.rigidity r = s)
    Fintype.card_pos ?_
  suffices hbad : #{A : Matrix m n K | A.rigidity r ≠ s} * q <
      4 * 2 ^ (M * N) * Fintype.card (Matrix m n K) by exact_mod_cast hbad
  rcases Nat.eq_zero_or_pos s with hs0 | hs
  · rw [filter_false_of_mem fun A _ hne =>
      hne ((Nat.eq_zero_of_le_zero ((A.rigidity_le_mul_sub r).trans_eq hs0)).trans hs0.symm),
      card_empty, zero_mul]
    exact Nat.mul_pos (by positivity) Fintype.card_pos
  have heq_set : #{A : Matrix m n K | A.rigidity r ≠ s} = #{A : Matrix m n K | A.rigidity r < s} :=
    congrArg Finset.card <| filter_congr fun A _ =>
      ⟨(lt_of_le_of_ne (A.rigidity_le_mul_sub r) ·), ne_of_lt⟩
  have hV : (∑ j ∈ range s, (M * N).choose j * (q - 1) ^ j) ≤ 2 ^ (M * N) * q ^ (s - 1) := by
    rw [← Nat.sum_range_choose (M * N), sum_mul]
    exact (sum_le_sum fun j hj => Nat.mul_le_mul_left _ <|
      (Nat.pow_le_pow_left (Nat.sub_le q 1) j).trans <|
        Nat.pow_le_pow_right Fintype.card_pos (Nat.le_sub_one_of_lt (mem_range.mp hj))) |>.trans
      (sum_le_sum_of_subset
        (range_mono (Nat.le_succ_of_le (Nat.mul_le_mul (Nat.sub_le M r) (Nat.sub_le N r)))))
  simpa only [heq_set, pow_one] using card_rigidity_lt_mul_pow_lt_of_ball_le (r := r) (t := 1)
    (c := 4 * 2 ^ (M * N)) hs hs ((Nat.mul_le_mul_left 4 hV).trans_eq (by ring))

end DecidableIndex

/-- **Random square matrices over a finite field are nearly maximally rigid** ([Valiant1977];
[Lokam2009], §2.1, pp. 11–12). Over a finite field `K` of size `q`, strictly more than a
`1 - q ^ -⌊(|n| - r) ^ 2 / 2⌋` fraction of all `n × n` matrices have rigidity at least
`(|n| - r) ^ 2 / (4 ⌊log_q |n|⌋ + 6)`. The fraction tends to `1` whenever `|n| - r → ∞`; the
integer floor is positive once `4 ⌊log_q |n|⌋ + 6 ≤ (|n| - r) ^ 2`, and for a fixed finite field
`K` and `r ≤ (1 - ε) |n|` (fixed `ε > 0`) has order `Ω((|n| - r) ^ 2 / log |n|)`. -/
theorem one_sub_inv_pow_lt_card_sq_div_log_le_rigidity [DecidableEq n] (r : ℕ) :
    1 - ((Fintype.card K : ℝ)⁻¹) ^ ((Fintype.card n - r) ^ 2 / 2) <
      (#{A : Matrix n n K |
          (Fintype.card n - r) ^ 2 / (4 * Nat.log (Fintype.card K) (Fintype.card n) + 6) ≤
            A.rigidity r} : ℝ) /
        Fintype.card (Matrix n n K) := by
  refine one_sub_inv_pow_lt_card_le_rigidity_div ?_
  set q := Fintype.card K
  set N := Fintype.card n
  have hlt : N < q ^ (Nat.log q N + 1) := Nat.lt_pow_succ_log_self Fintype.one_lt_card N
  have hlog : Nat.log q (N * N) < 2 * Nat.log q N + 2 :=
    Nat.log_lt_of_lt_pow' (by omega) <| (Nat.mul_lt_mul'' hlt hlt).trans_eq (by ring)
  rw [← sq (N - r)]
  have h1 := Nat.mul_le_mul_right ((N - r) ^ 2 / (4 * Nat.log q N + 6))
    (show Nat.log q (N * N) + 2 ≤ 2 * Nat.log q N + 3 by omega)
  have h2 : 2 * ((2 * Nat.log q N + 3) * ((N - r) ^ 2 / (4 * Nat.log q N + 6))) ≤ (N - r) ^ 2 :=
    (by ring : _ = (4 * Nat.log q N + 6) * ((N - r) ^ 2 / (4 * Nat.log q N + 6))).le.trans
      (Nat.mul_div_le _ _)
  omega

/-- Existence corollary of the finite-field counting step (after [Lokam2009], §2.1, pp. 11–12):
for every finite field `K`, dimensions `m, n`, and target rank `r`, some `m × n` matrix over `K`
has rigidity at least `(|m| - r) (|n| - r) / (⌊log_{|K|} (|m| |n|)⌋ + 2)`. -/
theorem exists_div_log_le_rigidity (r : ℕ) :
    ∃ A : Matrix m n K,
      (Fintype.card m - r) * (Fintype.card n - r) /
          (Nat.log (Fintype.card K) (Fintype.card m * Fintype.card n) + 2) ≤
        A.rigidity r := by
  classical
  have hpos := one_sub_inv_pow_lt_card_le_rigidity_div (m := m) (n := n) (K := K) (r := r)
    (s := (Fintype.card m - r) * (Fintype.card n - r) /
      (Nat.log (Fintype.card K) (Fintype.card m * Fintype.card n) + 2)) (t := 0)
    (by simpa only [add_zero] using Nat.mul_div_le _ _)
  rw [pow_zero, sub_self, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos, card_pos] at hpos
  obtain ⟨A, hA⟩ := hpos
  exact ⟨A, (mem_filter.mp hA).2⟩

end Cslib.ForMathlib.Matrix
