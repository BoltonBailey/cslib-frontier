/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.HankelVandermonde
public import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Vandermonde syndrome collision and total projection equivocation for 2-witness NP systems

Formalizes the quadratic cyclic-XOR 2-witness NP system `ℰ_{2NP, n₀}` over any field `F` (and
in particular every prime field `ZMod p`), together with an explicit Vandermonde power-sum
syndrome collision pair `(W_A, W_B)` whose bivariate Lagrange interpolation difference is
nonvanishing at **every** point of `F_257 × F_257` (`CT_106 L-007`).

For `n₀ ≥ 2` and `x, w : Fin n₀ → F`, the system consists of `2 * n₀` degree-2 equations:
* `twoNPBitEq w c = w c * (1 - w c)` (constraining `w c ∈ {0, 1}`),
* `twoNPXorEq x w c = w c + w (c + 1) - 2 * w c * w (c + 1) - x c` (cyclic XOR constraint).

## Main results

* `Cslib.ForMathlib.Polynomial.twoNP_no_solution_of_odd_parity`: when `x : Fin n₀ → Bool` has odd
  parity, there is no solution `w : Fin n₀ → F` to `IsTwoNPSolution`.
* `Cslib.ForMathlib.Polynomial.twoNP_exact_two_solutions_of_even_parity`: when `x` has even parity,
  there are exactly two distinct solutions `w₀ ≠ w₁ = 1 - w₀` in `Fin n₀ → F` (both
  `{0, 1}`-valued).
* `Cslib.ForMathlib.Polynomial.twoNP_unique_solution_with_pin`: adjoining `w 0 - x 0 * x 1 = 0`
  selects a unique solution over every field `F`.
* `Cslib.ForMathlib.Polynomial.not_isSquare_five_zmod_257`: `5` is a quadratic non-residue in
  `ZMod 257`, proved via Euler's criterion (`5 ^ 128 = -1 ≠ 1` in `ZMod 257`).
* `Cslib.ForMathlib.Polynomial.twoNP_syndrome_collision_equivocation_prime`: general prime-field
  theorem for any prime `p ≥ 5` with `¬ IsSquare (5 : ZMod p)`.
* `Cslib.ForMathlib.Polynomial.twoNP_syndrome_collision_equivocation_257`: exact `ZMod 257` theorem
  showing the two distinct witness tables `W_A, W_B` share `m = 0, 1` Vandermonde power-sum
  syndromes over `H₂ = {1, 2, 3, 4}` while their 0-th coordinate bivariate Lagrange extension
  equals `α₂ ^ 2 - 5 * α₂ + 5 ≠ 0` at every `(α₁, α₂) ∈ ZMod 257 × ZMod 257` (`257 ^ 2 = 66049`
  points).
-/

public section

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial Finset

/-- Embedding of `Bool` into `{0, 1} ⊆ R`. -/
@[expose] def embedBit {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Bit vector embedding `(Fin n₀ → Bool) → (Fin n₀ → R)`. -/
@[expose] def embedBoolVec {R : Type*} [Zero R] [One R] {n₀ : ℕ} (x : Fin n₀ → Bool) :
    Fin n₀ → R :=
  fun c => embedBit (x c)

/-- Bit constraint equation `w c * (1 - w c)` (`E_c`). -/
@[expose] def twoNPBitEq {R : Type*} [CommRing R] {n₀ : ℕ} (w : Fin n₀ → R) (c : Fin n₀) : R :=
  w c * (1 - w c)

/-- Cyclic XOR constraint equation `w c + w (c + 1) - 2 * w c * w (c + 1) - x c` (`E_{n₀ + c}`). -/
@[expose] def twoNPXorEq {R : Type*} [CommRing R] {n₀ : ℕ} [NeZero n₀]
    (x w : Fin n₀ → R) (c : Fin n₀) : R :=
  w c + w (c + 1) - 2 * w c * w (c + 1) - x c

/-- Predicate that `w : Fin n₀ → R` satisfies all `2 * n₀` degree-2 equations of `ℰ_{2NP, n₀}`. -/
@[expose] def IsTwoNPSolution {R : Type*} [CommRing R] {n₀ : ℕ} [NeZero n₀]
    (x w : Fin n₀ → R) : Prop :=
  (∀ c : Fin n₀, twoNPBitEq w c = 0) ∧ (∀ c : Fin n₀, twoNPXorEq x w c = 0)

/-- Recursive prefix XOR of the first `k` coordinates of `x : Fin n₀ → Bool`. -/
@[expose] def prefixXor {n₀ : ℕ} (x : Fin n₀ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if hk : k < n₀ then xor (prefixXor x k) (x ⟨k, hk⟩) else prefixXor x k

/-- Explicit witness `w^(b)(x)` indexed by the initial bit `b : Bool`. -/
@[expose] def twoNPWitness {R : Type*} [Zero R] [One R] {n₀ : ℕ}
    (x : Fin n₀ → Bool) (b : Bool) : Fin n₀ → R :=
  fun c => embedBit (xor b (prefixXor x c.val))

private theorem embedBit_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (embedBit (R := R)) := fun a b h => by
  cases a <;> cases b <;> simp only [embedBit, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact (NeZero.ne (1 : R) h.symm).elim
  · exact (NeZero.ne (1 : R) h).elim

private theorem embedBit_xor {R : Type*} [CommRing R] (a b : Bool) :
    (embedBit (xor a b) : R) =
      embedBit a + embedBit b - 2 * embedBit a * embedBit b := by
  cases a <;> cases b <;> simp [embedBit]
  ring

private theorem embedBit_not {R : Type*} [CommRing R] (b : Bool) :
    (embedBit (!b) : R) = 1 - embedBit b := by
  cases b <;> simp [embedBit]

private theorem bool_eq_zero_or_one_of_mul_sub {F : Type*} [CommRing F] [IsDomain F]
    {a : F} (h : a * (1 - a) = 0) : ∃ b : Bool, a = embedBit b :=
  (mul_eq_zero.mp h).elim (fun h0 => ⟨false, by simp [embedBit, h0]⟩)
    fun h1 => ⟨true, by simp [embedBit, (sub_eq_zero.mp h1).symm]⟩

private theorem prefixXor_toNat_eq_sum_mod_two {n₀ : ℕ} (x : Fin n₀ → Bool) :
    ∀ k ≤ n₀, (prefixXor x k).toNat =
      (∑ j ∈ Finset.range k, if hj : j < n₀ then (x ⟨j, hj⟩).toNat else 0) % 2
  | 0, _ => by simp [prefixXor]
  | k + 1, hk => by
    have hklt : k < n₀ := hk
    have ih := prefixXor_toNat_eq_sum_mod_two x k (Nat.le_of_succ_le hk)
    rw [Finset.sum_range_succ, prefixXor]
    simp only [hklt, ↓reduceDIte]
    cases hp : prefixXor x k <;> cases hx : x ⟨k, hklt⟩ <;>
      simp only [hp, Bool.toNat_false, Bool.toNat_true, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true] at ih ⊢ <;>
      omega

/-- Equivalence between `prefixXor x n₀` and the mod-2 parity of `∑ c : Fin n₀, (x c).toNat`. -/
theorem prefixXor_eq_false_iff_parity_zero {n₀ : ℕ} (x : Fin n₀ → Bool) :
    prefixXor x n₀ = false ↔ (∑ c : Fin n₀, (x c).toNat) % 2 = 0 := by
  have h := prefixXor_toNat_eq_sum_mod_two x n₀ le_rfl
  rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < n₀ then (x ⟨j, hj⟩).toNat else 0)] at h
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at h
  cases hp : prefixXor x n₀ <;> simp [hp] at h ⊢ <;> omega

private theorem fin_add_one_val_of_lt {n₀ : ℕ} [NeZero n₀] (c : Fin n₀) (hc : c.val + 1 < n₀) :
    (c + 1 : Fin n₀) = ⟨c.val + 1, hc⟩ :=
  Fin.ext (Fin.val_add_one_of_lt' hc)

private theorem fin_add_one_last {n₀ : ℕ} [NeZero n₀] (h : 1 ≤ n₀) :
    (⟨n₀ - 1, by omega⟩ : Fin n₀) + 1 = 0 := by
  ext
  rw [Fin.val_add, Fin.val_one']
  rcases eq_or_ne n₀ 1 with rfl | hn
  · simp
  · dsimp only
    rw [Nat.mod_eq_of_lt (by omega : 1 < n₀), Nat.sub_add_cancel h, Nat.mod_self, Fin.val_zero]

private theorem prefixXor_succ_of_lt {n₀ : ℕ} (x : Fin n₀ → Bool) {k : ℕ} (hk : k < n₀) :
    prefixXor x (k + 1) = xor (prefixXor x k) (x ⟨k, hk⟩) :=
  dite_eq_left hk

private theorem prefixXor_full_eq {n₀ : ℕ} (hn : 1 ≤ n₀) (x : Fin n₀ → Bool) :
    prefixXor x n₀ = xor (prefixXor x (n₀ - 1)) (x ⟨n₀ - 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₀ ≠ 0)
  exact prefixXor_succ_of_lt x (Nat.lt_succ_self m)

/-- Characterization of all solutions to `IsTwoNPSolution (embedBoolVec x) w` over any field. -/
theorem isTwoNPSolution_iff {F : Type*} [Field F] {n₀ : ℕ} (hn : 1 ≤ n₀) [NeZero n₀]
    (x : Fin n₀ → Bool) (w : Fin n₀ → F) :
    IsTwoNPSolution (embedBoolVec x) w ↔
      prefixXor x n₀ = false ∧ ∃ b : Bool, w = twoNPWitness x b := by
  constructor
  · rintro ⟨hbit, hxor⟩
    choose wb hweq using fun c => bool_eq_zero_or_one_of_mul_sub (hbit c)
    have hstep (c : Fin n₀) : wb (c + 1) = xor (wb c) (x c) := by
      have hxb : xor (wb c) (wb (c + 1)) = x c := embedBit_injective (R := F) <| by
        rw [embedBit_xor, ← hweq c, ← hweq (c + 1)]
        exact sub_eq_zero.mp (hxor c)
      revert hxb
      cases wb c <;> cases wb (c + 1) <;> cases x c <;> decide
    have hwalk : ∀ k (hk : k < n₀), wb ⟨k, hk⟩ = xor (wb 0) (prefixXor x k) := fun k => by
      induction k with
      | zero => exact fun _ => by simp [prefixXor]
      | succ k ih =>
        intro hk
        have hsucc := hstep ⟨k, by omega⟩
        rw [fin_add_one_val_of_lt ⟨k, by omega⟩ hk, ih (by omega)] at hsucc
        rw [hsucc, prefixXor_succ_of_lt x (by omega)]
        cases wb 0 <;> cases prefixXor x k <;> cases x ⟨k, by omega⟩ <;> rfl
    have hwrap := hstep ⟨n₀ - 1, by omega⟩
    rw [fin_add_one_last hn, hwalk (n₀ - 1) (by omega)] at hwrap
    have hpar : prefixXor x n₀ = false := by
      rw [prefixXor_full_eq hn x]
      revert hwrap
      cases wb 0 <;> cases prefixXor x (n₀ - 1) <;> cases x ⟨n₀ - 1, by omega⟩ <;> decide
    exact ⟨hpar, wb 0, _root_.funext fun c =>
      (hweq c).trans (congrArg embedBit (hwalk c.val c.isLt))⟩
  · rintro ⟨hpar, b, rfl⟩
    refine ⟨fun c => by
      simp only [twoNPBitEq, twoNPWitness]
      cases xor b (prefixXor x c.val) <;> simp [embedBit], fun c => ?_⟩
    simp only [twoNPXorEq, twoNPWitness, embedBoolVec, ← embedBit_xor, sub_eq_zero]
    congr 1
    by_cases hc : c.val + 1 < n₀
    · rw [fin_add_one_val_of_lt c hc, prefixXor_succ_of_lt x c.isLt]
      cases b <;> cases prefixXor x c.val <;> cases x c <;> rfl
    · have hceq : c = ⟨n₀ - 1, by omega⟩ := Fin.ext (by omega : c.val = n₀ - 1)
      rw [hceq, fin_add_one_last hn]
      change xor (xor b (prefixXor x (n₀ - 1))) (xor b (prefixXor x 0)) = x ⟨n₀ - 1, by omega⟩
      rw [prefixXor]
      have hpx := (prefixXor_full_eq hn x).symm.trans hpar
      revert hpx
      cases b <;> cases prefixXor x (n₀ - 1) <;> cases x ⟨n₀ - 1, by omega⟩ <;> decide

/-- **Odd-parity unsatisfiability (`CT_106 L-007(1)` odd branch)**: over every field `F`, if
`∑ c, (x c).toNat` is odd, then `ℰ_{2NP, n₀}` has no solution in `F ^ n₀`. -/
theorem twoNP_no_solution_of_odd_parity {F : Type*} [Field F] {n₀ : ℕ} (hn : 1 ≤ n₀) [NeZero n₀]
    (x : Fin n₀ → Bool) (hodd : (∑ c : Fin n₀, (x c).toNat) % 2 = 1) :
    ¬ ∃ w : Fin n₀ → F, IsTwoNPSolution (embedBoolVec x) w := fun ⟨w, hw⟩ => by
  have := (prefixXor_eq_false_iff_parity_zero x).mp ((isTwoNPSolution_iff hn x w).mp hw).1
  omega

/-- **Even-parity exact two-solution dichotomy (`CT_106 L-007(1)` even branch)**: over every field
`F`, if `∑ c, (x c).toNat` is even, there are exactly two distinct solutions
`w₀ = twoNPWitness x false` and `w₁ = twoNPWitness x true = 1 - w₀`. -/
theorem twoNP_exact_two_solutions_of_even_parity {F : Type*} [Field F] {n₀ : ℕ}
    (hn : 1 ≤ n₀) [NeZero n₀] (x : Fin n₀ → Bool)
    (heven : (∑ c : Fin n₀, (x c).toNat) % 2 = 0) :
    IsTwoNPSolution (embedBoolVec x) (twoNPWitness (R := F) x false) ∧
    IsTwoNPSolution (embedBoolVec x) (twoNPWitness (R := F) x true) ∧
    twoNPWitness (R := F) x false ≠ twoNPWitness (R := F) x true ∧
    twoNPWitness (R := F) x true = (fun _ => (1 : F)) - twoNPWitness (R := F) x false ∧
    ∀ w : Fin n₀ → F, IsTwoNPSolution (embedBoolVec x) w →
      w = twoNPWitness x false ∨ w = twoNPWitness x true := by
  have hpar := (prefixXor_eq_false_iff_parity_zero x).mpr heven
  refine ⟨(isTwoNPSolution_iff hn x _).mpr ⟨hpar, false, rfl⟩,
    (isTwoNPSolution_iff hn x _).mpr ⟨hpar, true, rfl⟩,
    fun heq => zero_ne_one (α := F)
      (by simpa [twoNPWitness, prefixXor, embedBit] using congrFun heq 0),
    _root_.funext fun c => by simp [twoNPWitness, embedBit_not], fun w hw => ?_⟩
  obtain ⟨b, rfl⟩ := ((isTwoNPSolution_iff hn x w).mp hw).2
  cases b <;> simp

/-- **Unique solution after pinning `w 0 = x 0 * x 1` (`CT_106 L-007(1)` pin clause)**. -/
theorem twoNP_unique_solution_with_pin {F : Type*} [Field F] {n₀ : ℕ} (hn : 2 ≤ n₀) [NeZero n₀]
    (x : Fin n₀ → Bool) (heven : (∑ c : Fin n₀, (x c).toNat) % 2 = 0) :
    ∃! w : Fin n₀ → F, IsTwoNPSolution (embedBoolVec x) w ∧
      w 0 - embedBoolVec x 0 * embedBoolVec x 1 = 0 := by
  have hpar := (prefixXor_eq_false_iff_parity_zero x).mpr heven
  have hprod : embedBoolVec (R := F) x 0 * embedBoolVec x 1 = embedBit (x 0 && x 1) := by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [embedBoolVec, embedBit, hx0, hx1]
  refine ⟨twoNPWitness x (x 0 && x 1), ⟨(isTwoNPSolution_iff (by omega) x _).mpr
      ⟨hpar, x 0 && x 1, rfl⟩, by simp [twoNPWitness, prefixXor, hprod]⟩, fun w ⟨hw, hpin⟩ => ?_⟩
  obtain ⟨b, rfl⟩ := ((isTwoNPSolution_iff (by omega) x w).mp hw).2
  exact congrArg (twoNPWitness x) <| embedBit_injective (R := F) <| by
    simpa [twoNPWitness, prefixXor, hprod] using sub_eq_zero.mp hpin

/-- Primality of `257`. -/
theorem prime_257 : Nat.Prime 257 := by norm_num

/-- In `ZMod 257`, `5` is not a square (Euler's criterion: `5 ^ 128 = -1 ≠ 1`). -/
theorem not_isSquare_five_zmod_257 : ¬ IsSquare (5 : ZMod 257) := by
  have h5 : (5 : ZMod 257) ≠ 0 := by decide
  have h128 : (5 : ZMod 257) ^ 128 ≠ 1 := by decide
  have : Fact (Nat.Prime 257) := ⟨prime_257⟩
  rintro ⟨y, hy⟩
  have hy_ne : y ≠ 0 := fun h0 => h5 (by rw [hy, h0, mul_zero])
  have hpow : (5 : ZMod 257) ^ 128 = 1 := by
    rw [hy, ← sq, ← pow_mul]
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one y hy_ne
  exact h128 hpow

/-- The batch input `x = (1, 1, 0, …, 0) : Fin n₀ → Bool`. -/
@[expose] def twoNPBatchInput (n₀ : ℕ) : Fin n₀ → Bool :=
  fun c => decide (c.val < 2)

private theorem parity_twoNPBatchInput {n₀ : ℕ} (hn : 4 ≤ n₀) :
    (∑ c : Fin n₀, (twoNPBatchInput n₀ c).toNat) % 2 = 0 := by
  have hzero : ∑ k ∈ Finset.Ico 2 n₀, (decide (k < 2)).toNat = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have := (Finset.mem_Ico.mp hk).1
      simp [show ¬ k < 2 by omega]
  unfold twoNPBatchInput
  rw [Fin.sum_univ_eq_sum_range fun k => (decide (k < 2)).toNat,
    ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ n₀), hzero]
  decide

private theorem twoNP_four_nodes_distinct {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (1 : ZMod p) ≠ 2 ∧ (1 : ZMod p) ≠ 3 ∧ (1 : ZMod p) ≠ 4 ∧
      (2 : ZMod p) ≠ 3 ∧ (2 : ZMod p) ≠ 4 ∧ (3 : ZMod p) ≠ 4 := by
  have hne (a b : ℕ) (ha : a < p) (hb : b < p) (hab : a ≠ b) : (a : ZMod p) ≠ (b : ZMod p) :=
    (CharP.natCast_injOn_Iio (ZMod p) p).ne ha hb hab
  exact ⟨by simpa using hne 1 2 (by omega) (by omega) (by decide),
    by simpa using hne 1 3 (by omega) (by omega) (by decide),
    by simpa using hne 1 4 (by omega) (by omega) (by decide),
    by simpa using hne 2 3 (by omega) (by omega) (by decide),
    by simpa using hne 2 4 (by omega) (by omega) (by decide),
    by simpa using hne 3 4 (by omega) (by omega) (by decide)⟩

/-- Partition of unity for `Lagrange.basis`: for any nonempty finite set `H ⊆ F`, the Lagrange
basis polynomials evaluated at `α` sum to `1`. -/
theorem sum_eval_lagrange_basis_eq_one {F : Type*} [Field F] [DecidableEq F]
    {H : Finset F} (hH : H.Nonempty) (α : F) :
    ∑ a ∈ H, (Lagrange.basis H id a).eval α = 1 := by
  have hdeg : (1 : F[X]).degree < #H := by
    rw [degree_one]
    exact_mod_cast hH.card_pos
  simpa only [eval_one, mul_one] using (Lagrange.eval_eq_sum_eval_basis_mul_eval (s := H) (v := id)
    Function.injective_id.injOn hdeg α).symm

/-- Quadratic nonvanishing on `ZMod p` whenever `5` is a non-square modulo `p`. -/
theorem quadratic_diff_ne_zero_of_not_isSquare_five {p : ℕ}
    (hnsq : ¬ IsSquare (5 : ZMod p)) (α : ZMod p) :
    α ^ 2 - 5 * α + 5 ≠ 0 := fun h0 =>
  hnsq ⟨2 * α - 5, by
    have : (2 * α - 5) * (2 * α - 5) - 5 = 4 * (α ^ 2 - 5 * α + 5) := by ring
    rw [h0, mul_zero, sub_eq_zero] at this
    exact this.symm⟩

/-- The Lagrange interpolation difference polynomial on `H₂ = {1, 2, 3, 4}` for signs
`(1, -1, -1, 1)` equals `α₂ ^ 2 - 5 * α₂ + 5` identically over `ZMod p` (`p ≥ 5`). -/
private theorem lagrange_diff_eval_eq_quad {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (α₂ : ZMod p) :
    let H₂ : Finset (ZMod p) := {1, 2, 3, 4}
    ∑ b ∈ H₂, (Lagrange.basis H₂ id b).eval α₂ *
      (if b = 1 ∨ b = 4 then (1 : ZMod p) else -1) = α₂ ^ 2 - 5 * α₂ + 5 := by
  intro H₂
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoNP_four_nodes_distinct (p := p) hp
  have hcard : #H₂ = 4 := by
    simp [H₂, h12, h13, h14, h23, h24, h34]
  let Q : (ZMod p)[X] := X ^ 2 - C 5 * X + C 5
  have hQdeg : Q.degree < #H₂ := by
    rw [hcard]
    refine degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr <| Nat.lt_of_le_of_lt ?_ (by omega : 2 < 4))
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
  have hinterp := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := H₂) (v := id)
    Function.injective_id.injOn hQdeg α₂
  rw [show Q.eval α₂ = α₂ ^ 2 - 5 * α₂ + 5 by simp [Q]] at hinterp
  rw [hinterp]
  refine Finset.sum_congr rfl fun b hb => congrArg _ ?_
  simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [id_eq, Q, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X,
      h12.symm, h24, h13.symm, h34, true_or, or_true, or_self, ↓reduceIte] <;>
    ring

/-- Equality of `m = 0, 1` Vandermonde power-sum syndromes on `H₂ = {1, 2, 3, 4}` for the
alternating witness assignment `(w₁, w₀, w₀, w₁)` vs `(w₀, w₁, w₁, w₀)`. -/
private theorem alternating_powerSum_eq {p n₀ : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (w₀ w₁ : Fin n₀ → ZMod p) {m : ℕ} (hm : m < 2) :
    let H₂ : Finset (ZMod p) := {1, 2, 3, 4}
    powerSum H₂ m (fun b => if b = 1 ∨ b = 4 then w₁ else w₀) =
      powerSum H₂ m (fun b => if b = 1 ∨ b = 4 then w₀ else w₁) := by
  intro H₂
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoNP_four_nodes_distinct (p := p) hp
  refine sub_eq_zero.mp (_root_.funext fun c => ?_)
  rw [powerSum, powerSum, ← Finset.sum_sub_distrib]
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, H₂,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, h12, h13, h14,
    h23, h24, h34, or_self, not_false_eq_true, h12.symm, h13.symm, true_or, or_true, ↓reduceIte]
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> ring

/-- **General prime-field Vandermonde syndrome collision & total projection equivocation
(`CT_106 L-007(2)` generalized to any prime `p ≥ 5` with `¬ IsSquare (5 : ZMod p)`)**. -/
theorem twoNP_syndrome_collision_equivocation_prime {p n₀ : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hnsq : ¬ IsSquare (5 : ZMod p)) (hn : 4 ≤ n₀) [NeZero n₀]
    (H₁ : Finset (ZMod p)) (hH₁ : H₁.Nonempty) :
    let H₂ : Finset (ZMod p) := {1, 2, 3, 4}
    let x := embedBoolVec (R := ZMod p) (twoNPBatchInput n₀)
    ∃ WA WB : ZMod p → ZMod p → (Fin n₀ → ZMod p),
      (∃ a ∈ H₁, ∃ b ∈ H₂, WA a b ≠ WB a b) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, ∀ c : Fin n₀,
        (WA a b c = 0 ∨ WA a b c = 1) ∧ (WB a b c = 0 ∨ WB a b c = 1)) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, IsTwoNPSolution x (WA a b) ∧ IsTwoNPSolution x (WB a b)) ∧
      (∀ a ∈ H₁, ∀ m < 2,
        powerSum H₂ m (fun b => WA a b) = powerSum H₂ m (fun b => WB a b)) ∧
      ∀ α₁ α₂ : ZMod p,
        (∑ a ∈ H₁, ∑ b ∈ H₂,
          (Lagrange.basis H₁ id a).eval α₁ * (Lagrange.basis H₂ id b).eval α₂ *
            (WA a b 0 - WB a b 0)) = α₂ ^ 2 - 5 * α₂ + 5 ∧
        α₂ ^ 2 - 5 * α₂ + 5 ≠ 0 := by
  classical
  intro H₂ x
  let w₀ : Fin n₀ → ZMod p := twoNPWitness (twoNPBatchInput n₀) false
  let w₁ : Fin n₀ → ZMod p := twoNPWitness (twoNPBatchInput n₀) true
  have hsol := twoNP_exact_two_solutions_of_even_parity (F := ZMod p) (by omega)
    (twoNPBatchInput n₀) (parity_twoNPBatchInput hn)
  let WA : ZMod p → ZMod p → (Fin n₀ → ZMod p) :=
    fun _ b => if b = 1 ∨ b = 4 then w₁ else w₀
  let WB : ZMod p → ZMod p → (Fin n₀ → ZMod p) :=
    fun _ b => if b = 1 ∨ b = 4 then w₀ else w₁
  obtain ⟨a₀, ha₀⟩ := hH₁
  refine ⟨WA, WB,
    ⟨a₀, ha₀, 1, by simp [H₂], fun heq => hsol.2.2.1 (by simpa [WA, WB] using heq.symm)⟩,
    fun _ _ b _ c => ?_, fun _ _ b _ => ?_,
    fun _ _ m hm => alternating_powerSum_eq hp w₀ w₁ hm,
    fun α₁ α₂ => ⟨?_, quadratic_diff_ne_zero_of_not_isSquare_five hnsq α₂⟩⟩
  · have hbit (t : Bool) : twoNPWitness (R := ZMod p) (twoNPBatchInput n₀) t c = 0 ∨
        twoNPWitness (R := ZMod p) (twoNPBatchInput n₀) t c = 1 := by
      by_cases h : xor t (prefixXor (twoNPBatchInput n₀) c.val) = true <;>
        simp [twoNPWitness, embedBit, h]
    dsimp only [WA, WB]
    split_ifs <;> exact ⟨hbit _, hbit _⟩
  · dsimp only [WA, WB]
    split_ifs
    exacts [⟨hsol.2.1, hsol.1⟩, ⟨hsol.1, hsol.2.1⟩]
  · have hdiff0 (a b : ZMod p) : WA a b 0 - WB a b 0 =
        if b = 1 ∨ b = 4 then (1 : ZMod p) else -1 := by
      dsimp only [WA, WB]
      split_ifs <;> simp [w₀, w₁, twoNPWitness, prefixXor, embedBit]
    rw [show ∑ a ∈ H₁, ∑ b ∈ H₂,
        (Lagrange.basis H₁ id a).eval α₁ * (Lagrange.basis H₂ id b).eval α₂ *
          (WA a b 0 - WB a b 0) =
        (∑ a ∈ H₁, (Lagrange.basis H₁ id a).eval α₁) *
          ∑ b ∈ H₂, (Lagrange.basis H₂ id b).eval α₂ *
            (if b = 1 ∨ b = 4 then (1 : ZMod p) else -1) by sum_ring [hdiff0],
      sum_eval_lagrange_basis_eq_one ⟨a₀, ha₀⟩ α₁, lagrange_diff_eval_eq_quad hp α₂, one_mul]

/-- `Fact` witness that `257` is prime, giving `Field (ZMod 257)`. -/
scoped instance fact_prime_257 : Fact (Nat.Prime 257) := ⟨prime_257⟩

/-- **Exact `ZMod 257` Vandermonde syndrome collision & total projection equivocation
(`CT_106 L-007(2)`)**: for `n₀ ≥ 4`, `H₁ = {1, …, h₁} ⊆ (ZMod 257)ˣ` (`1 ≤ h₁ ≤ 256`), and
`H₂ = {1, 2, 3, 4} ⊆ (ZMod 257)ˣ`, there exist two distinct `{0, 1}`-valued witness tables
`WA, WB` solving `ℰ_{2NP, n₀}` at every `(a, b) ∈ H₁ × H₂` with identical `m = 0, 1` Vandermonde
power-sum syndromes, whose 0-th coordinate bivariate Lagrange extension difference equals
`α₂ ^ 2 - 5 * α₂ + 5 ≠ 0` at **all** `257 ^ 2 = 66049` points `(α₁, α₂) ∈ ZMod 257 × ZMod 257`. -/
theorem twoNP_syndrome_collision_equivocation_257 {n₀ h₁ : ℕ}
    (hn : 4 ≤ n₀) [NeZero n₀] (hh₁ : 1 ≤ h₁) (hh₁' : h₁ ≤ 256) :
    let H₁ : Finset (ZMod 257) := (Finset.Icc 1 h₁).image Nat.cast
    let H₂ : Finset (ZMod 257) := {1, 2, 3, 4}
    let x := embedBoolVec (R := ZMod 257) (twoNPBatchInput n₀)
    #H₁ = h₁ ∧ (∀ a ∈ H₁, a ≠ 0) ∧ (∀ b ∈ H₂, b ≠ 0) ∧
    ∃ WA WB : ZMod 257 → ZMod 257 → (Fin n₀ → ZMod 257),
      (∃ a ∈ H₁, ∃ b ∈ H₂, WA a b ≠ WB a b) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, ∀ c : Fin n₀,
        (WA a b c = 0 ∨ WA a b c = 1) ∧ (WB a b c = 0 ∨ WB a b c = 1)) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, IsTwoNPSolution x (WA a b) ∧ IsTwoNPSolution x (WB a b)) ∧
      (∀ a ∈ H₁, ∀ m < 2,
        powerSum H₂ m (fun b => WA a b) = powerSum H₂ m (fun b => WB a b)) ∧
      ∀ α₁ α₂ : ZMod 257,
        (∑ a ∈ H₁, ∑ b ∈ H₂,
          (Lagrange.basis H₁ id a).eval α₁ * (Lagrange.basis H₂ id b).eval α₂ *
            (WA a b 0 - WB a b 0)) = α₂ ^ 2 - 5 * α₂ + 5 ∧
        α₂ ^ 2 - 5 * α₂ + 5 ≠ 0 := by
  intro H₁ H₂ x
  have hcard : #H₁ = h₁ := by
    rw [Finset.card_image_of_injOn ((CharP.natCast_injOn_Iio (ZMod 257) 257).mono fun _ ha => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha
      exact show _ < 257 by omega), Nat.card_Icc]
    omega
  refine ⟨hcard, fun a ha => ?_, fun b hb => ?_,
    twoNP_syndrome_collision_equivocation_prime (p := 257) (by omega) not_isSquare_five_zmod_257
      hn H₁ (Finset.card_pos.mp (by omega))⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_Icc] at hk
    simpa only [Nat.cast_zero] using
      (CharP.natCast_injOn_Iio (ZMod 257) 257).ne (x := k) (y := 0) (show k < 257 by omega)
        (show 0 < 257 by omega) (by omega)
  · simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide

end Cslib.ForMathlib.Polynomial
