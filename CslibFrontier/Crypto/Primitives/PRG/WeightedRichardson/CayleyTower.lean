/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed matrix-product INW expander mixing and Cayley expander towers

This module develops the signed matrix-product INW mixing inequality over Boolean-cube Cayley
expander towers (`CayleyTower n₀ m d`), which drives the expander-derandomized Richardson–INW
weighted pseudorandom generator construction in `WeightedRichardson.Construction`.

Given a `d`-level tower `T : CayleyTower n₀ m d` of Boolean-cube Cayley expanders (`cubeCayley`)
with spectral expansion at most `lam` at every level, `cayleyTowerEval T` recursively splits a seed
`v : BitString (n₀ + 2 * m * d)` into `2 ^ d` seeds in `BitString n₀` along the INW binary tree.
For any family of real matrices `F : Fin (2 ^ d) → BitString n₀ → Matrix S S ℝ` with uniform
pointwise row-`ℓ₁` bounds `α q`, the tower-averaged ordered product
`𝔼 v, finMatProd (fun q => F q (cayleyTowerEval T v q))` approximates the independent product
`finMatProd (fun q => expectMatrix (F q))` in row-`ℓ₁` norm within
`(2 ^ d - 1) * lam * √|S| * ∏ q, α q` (`sum_abs_cayleyTowerProd_sub_le`). Instantiating each
level via AGHP small-bias powering fields gives an unconditional `CayleyTower` with spectral
expansion at most `(n₀ + 2 * m * d) / 2 ^ m` (`exists_cayleyTower`).

## Main definitions

* `Cslib.Crypto.PRG.CayleyTower`: `d`-level tower of Boolean-cube Cayley expanders.
* `Cslib.Crypto.PRG.cayleyTowerEval`: recursive INW evaluation of a `CayleyTower` producing `2 ^ d`
  base seeds.
* `Cslib.Crypto.PRG.finMatProd`, `Cslib.Crypto.PRG.expectMatrix`: ordered left-to-right `Fin n`
  matrix product and entrywise uniform expectation of a matrix family.

## Main results

* `Cslib.Crypto.PRG.sum_abs_cayleyTowerProd_sub_le`: recursive `d`-level signed matrix-product INW
  row-`ℓ₁` mixing bound `(2 ^ d - 1) * lam * √|S| * ∏ q, α q`.
* `Cslib.Crypto.PRG.exists_cayleyTower`: unconditional existence of a small-bias `CayleyTower`
  with spectral expansion at most `(n₀ + 2 * m * d) / 2 ^ m`.

## Implementation notes

Single-step signed matrix expander mixing (`sum_abs_expanderMatrixProd_sub_le`) avoids any
nonnegativity assumption on matrix entries by testing against the sign vector `φ` of the
row discrepancy, applying the rotation-map variance mixing inequality coordinatewise
(`abs_walk_sub_expect_mul_le`), and aggregating across intermediate states via Cauchy–Schwarz
(`sum_sqrt_expect_sq_le`). Ordered `Fin (2 ^ (d + 1))` matrix products split into `leftHalf` and
`rightHalf` factors so the INW induction steps directly through `expect_cayleyTowerEval_prod`.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib Cslib.BitString Cslib.Probability Cslib.RotationMap Finset Matrix
open scoped BigOperators

/-! ### Bit-string equivalences and ordered matrix products -/

/-- Equivalence splitting `BitString (a + 2 * m)` into `BitString a × Fin (2 ^ (2 * m))`. -/
private def bitStepEquiv (a m : ℕ) : BitString (a + 2 * m) ≃ BitString a × Fin (2 ^ (2 * m)) :=
  (Fin.appendEquiv a (2 * m)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (BitString.equivFin (2 * m)))

section MatrixProducts

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Ordered matrix product `∏ q < n, F q` over `Fin n`, defined left-to-right by recursion. -/
def finMatProd : ∀ {n : ℕ}, (Fin n → Matrix S S ℝ) → Matrix S S ℝ
  | 0, _ => 1
  | _ + 1, F => finMatProd (fun i => F i.castSucc) * F (Fin.last _)

theorem finMatProd_zero (F : Fin 0 → Matrix S S ℝ) : finMatProd F = 1 := by
  rfl

theorem finMatProd_succ {n : ℕ} (F : Fin (n + 1) → Matrix S S ℝ) :
    finMatProd F = finMatProd (fun i : Fin n => F i.castSucc) * F (Fin.last n) := by
  rfl

theorem finMatProd_congr {a b : ℕ} (h : a = b) (F : Fin a → Matrix S S ℝ)
    (G : Fin b → Matrix S S ℝ) (hFG : ∀ i : Fin a, F i = G ⟨i.val, h ▸ i.isLt⟩) :
    finMatProd F = finMatProd G := by
  subst h
  exact congrArg finMatProd (funext hFG)

private theorem finMatProd_append {a b : ℕ} (F : Fin (a + b) → Matrix S S ℝ) :
    finMatProd F =
      finMatProd (fun i : Fin a => F ⟨i.val, by omega⟩) *
        finMatProd (fun j : Fin b => F ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    rw [finMatProd_zero, mul_one]
    exact finMatProd_congr rfl _ _ fun _ => rfl
  | succ b ih =>
    rw [finMatProd_succ, finMatProd_succ (fun j : Fin (b + 1) => F ⟨a + j.val, by omega⟩),
      ← Matrix.mul_assoc]
    exact congrArg (· * _) (ih fun i => F i.castSucc)

/-- Trailing identity factors in `finMatProd` can be dropped. -/
theorem finMatProd_eq_take_of_eq_one {m n : ℕ} (hmn : m ≤ n) (F : Fin n → Matrix S S ℝ)
    (h1 : ∀ i : Fin n, m ≤ i.val → F i = 1) :
    finMatProd F = finMatProd (fun i : Fin m => F ⟨i.val, i.isLt.trans_le hmn⟩) := by
  induction hmn with
  | refl => exact finMatProd_congr rfl _ _ fun _ => rfl
  | @step n hmn ih =>
    rw [finMatProd_succ, h1 (Fin.last n) hmn, mul_one]
    exact ih (fun i => F i.castSucc) fun i hi => h1 i.castSucc hi

private theorem sum_abs_finMatProd_le {n : ℕ} (F : Fin n → Matrix S S ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hF : ∀ i s, ∑ t, |F i s t| ≤ α i) (s : S) :
    ∑ t, |finMatProd F s t| ≤ ∏ i : Fin n, α i := by
  induction n generalizing s with
  | zero => rw [finMatProd_zero, Fintype.prod_empty, sum_abs_one_apply]
  | succ n ih =>
    rw [finMatProd_succ, Fin.prod_univ_castSucc]
    exact sum_abs_mul_le (hα _) (ih _ _ (fun _ => hα _) (fun _ => hF _)) (hF _) s

private lemma lt_two_pow_succ_of_lt {d n : ℕ} (h : n < 2 ^ d) : n < 2 ^ (d + 1) :=
  h.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self d))

private lemma add_lt_two_pow_succ {d n : ℕ} (h : n < 2 ^ d) : 2 ^ d + n < 2 ^ (d + 1) :=
  (Nat.add_lt_add_left h _).trans_eq ((two_mul _).symm.trans (pow_succ' 2 d).symm)

/-- Left half of a `Fin (2 ^ (d + 1))`-indexed family. -/
private def leftHalf {α : Type*} {d : ℕ} (F : Fin (2 ^ (d + 1)) → α) (q : Fin (2 ^ d)) : α :=
  F ⟨q.val, lt_two_pow_succ_of_lt q.isLt⟩

/-- Right half of a `Fin (2 ^ (d + 1))`-indexed family. -/
private def rightHalf {α : Type*} {d : ℕ} (F : Fin (2 ^ (d + 1)) → α) (q : Fin (2 ^ d)) : α :=
  F ⟨2 ^ d + q.val, add_lt_two_pow_succ q.isLt⟩

private theorem finMatProd_two_pow_succ {d : ℕ} (H : Fin (2 ^ (d + 1)) → Matrix S S ℝ) :
    finMatProd H = finMatProd (leftHalf H) * finMatProd (rightHalf H) := by
  have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := (pow_succ' 2 d).trans (two_mul _)
  exact (finMatProd_congr h2 H (fun i => H (finCongr h2.symm i)) fun _ => rfl).trans
    (finMatProd_append _)

end MatrixProducts

/-- Entrywise uniform expectation of a matrix family. -/
noncomputable def expectMatrix {Ω S : Type*} [Fintype Ω] (M : Ω → Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => 𝔼 z : Ω, M z x y

theorem expectMatrix_apply {Ω S : Type*} [Fintype Ω] (M : Ω → Matrix S S ℝ) (x y : S) :
    expectMatrix M x y = 𝔼 z : Ω, M z x y := by
  rfl

private theorem abs_expect_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    |𝔼 z : Ω, f z| ≤ 𝔼 z : Ω, |f z| := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem sum_abs_expectMatrix_le {Ω S : Type*} [Fintype Ω] [Nonempty Ω] [Fintype S]
    (M : Ω → Matrix S S ℝ) {α : ℝ} (hM : ∀ u x, ∑ y, |M u x y| ≤ α) (x : S) :
    ∑ y, |expectMatrix M x y| ≤ α :=
  calc ∑ y, |𝔼 u, M u x y|
      ≤ ∑ y, 𝔼 u, |M u x y| := Finset.sum_le_sum fun _ _ => abs_expect_le _
    _ = 𝔼 u, ∑ y, |M u x y| := (Finset.expect_sum_comm _ _ _).symm
    _ ≤ 𝔼 _u, α := Finset.expect_le_expect fun u _ => hM u x
    _ = α := Fintype.expect_const _

/-! ### Single-step signed matrix expander mixing -/

section SignedMixing

variable {V D S : Type*} [Fintype V] [Fintype D] [Fintype S]

/-- Single-coordinate rotation-map mixing bound: when `|g u| ≤ β` uniformly on `V`,
`|𝔼 v, f v * (G.walk ^ 1) g v - (𝔼 v, f v) * (𝔼 u, g u)|` is at most
`G.spectralExpansion * √(𝔼 v, f v ^ 2) * β`. -/
private theorem abs_walk_sub_expect_mul_le [Nonempty V] [Nonempty D] (G : RotationMap V D)
    (f g : V → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hg : ∀ u, |g u| ≤ β) :
    |(𝔼 v : V, f v * (G.walk ^ 1) g v) - (𝔼 v : V, f v) * (𝔼 u : V, g u)| ≤
      G.spectralExpansion * √(𝔼 v : V, f v ^ 2) * β := by
  have hlam := G.spectralExpansion_nonneg
  have hfsq : 0 ≤ 𝔼 v : V, f v ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hvf : 0 ≤ 𝔼 v : V, f v ^ 2 - (𝔼 v : V, f v) ^ 2 :=
    sub_nonneg.mpr (Finset.sq_expect_le_expect_sq Finset.univ f)
  have hvf_le := sub_le_self (𝔼 v : V, f v ^ 2) (sq_nonneg (𝔼 v : V, f v))
  have hvg : 0 ≤ 𝔼 u : V, g u ^ 2 - (𝔼 u : V, g u) ^ 2 :=
    sub_nonneg.mpr (Finset.sq_expect_le_expect_sq Finset.univ g)
  have hvg_le : 𝔼 u : V, g u ^ 2 - (𝔼 u : V, g u) ^ 2 ≤ β ^ 2 :=
    (sub_le_self _ (sq_nonneg _)).trans <|
      (Finset.expect_le_expect fun u _ =>
        sq_abs (g u) ▸ pow_le_pow_left₀ (abs_nonneg _) (hg u) 2).trans_eq (Fintype.expect_const _)
  refine abs_le_of_sq_le_sq ((G.sq_expect_mul_walk_pow_sub_le 1 f g).trans ?_) (by positivity)
  rw [mul_one, mul_pow, mul_pow, Real.sq_sqrt hfsq]
  gcongr

/-- Cauchy–Schwarz bound: `∑ m : S, √(𝔼 v, f m v ^ 2) ≤ √|S| * α` when `∑ m, |f m v| ≤ α`
for every `v : V`. -/
private theorem sum_sqrt_expect_sq_le [Nonempty V] (f : S → V → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hf : ∀ v, ∑ m, |f m v| ≤ α) :
    ∑ m : S, √(𝔼 v : V, f m v ^ 2) ≤ √(Fintype.card S) * α := by
  have hsum_sq : ∑ m : S, 𝔼 v : V, f m v ^ 2 ≤ α ^ 2 := by
    rw [← Finset.expect_sum_comm]
    refine (Finset.expect_le_expect fun v _ => ?_).trans_eq (Fintype.expect_const _)
    exact (Finset.sum_congr rfl fun _ _ => (sq_abs _).symm).trans_le <|
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hf v) 2)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : S => (1 : ℝ))
    fun m => √(𝔼 v : V, f m v ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)] at hcs
  exact hcs.trans <| mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hα, hsum_sq⟩) (by positivity)

/-- **Single-step signed matrix expander mixing**: for a `D`-regular rotation map `G` on `V`
and matrix families `A, B : V → Matrix S S ℝ` with uniform row-`ℓ₁` bounds `α, β ≥ 0`, the
expander-coupled product `𝔼 v, 𝔼 i, A v * B (G.neighbor v i)` differs from
`(𝔼 v, A v) * (𝔼 u, B u)` in row-`ℓ₁` norm by at most `G.spectralExpansion * √|S| * α * β`. -/
private theorem sum_abs_expanderMatrixProd_sub_le [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (A B : V → Matrix S S ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ v s, ∑ m, |A v s m| ≤ α) (hB : ∀ u m, ∑ t, |B u m t| ≤ β) (s : S) :
    ∑ t : S, |(𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) -
        ∑ m : S, (𝔼 v : V, A v s m) * (𝔼 u : V, B u m t)| ≤
      G.spectralExpansion * √(Fintype.card S) * α * β := by
  classical
  let diff : S → ℝ := fun t =>
    (𝔼 v : V, 𝔼 i : D, (A v * B (G.neighbor v i)) s t) -
      ∑ m : S, (𝔼 v : V, A v s m) * (𝔼 u : V, B u m t)
  let φ : S → ℝ := fun t => if 0 ≤ diff t then 1 else -1
  have hφ (t : S) : |φ t| ≤ 1 := by
    by_cases h : 0 ≤ diff t <;> simp [φ, h]
  have hmul : ∑ t : S, |diff t| =
      ∑ m : S, ((𝔼 v : V, A v s m * (G.walk ^ 1) (fun u => (B u *ᵥ φ) m) v) -
        (𝔼 v : V, A v s m) * (𝔼 u : V, (B u *ᵥ φ) m)) := by
    trans ∑ t : S, diff t * φ t
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : 0 ≤ diff t
      · simp [φ, h, abs_of_nonneg h]
      · simp [φ, h, abs_of_neg (lt_of_not_ge h)]
    · sum_ring [diff, Matrix.mul_apply, Matrix.mulVec, dotProduct, pow_one, G.walk_apply,
        Fintype.expect_eq_sum_div_card]
  have hlam := G.spectralExpansion_nonneg
  calc ∑ t : S, |diff t|
      ≤ ∑ m : S, G.spectralExpansion * √(𝔼 v : V, A v s m ^ 2) * β :=
        hmul.trans_le <| Finset.sum_le_sum fun m _ =>
          (le_abs_self _).trans <| abs_walk_sub_expect_mul_le G (fun v => A v s m)
            (fun u => (B u *ᵥ φ) m) hβ fun u => abs_mulVec_le_of_sum_abs_le (hB u) hφ m
    _ = G.spectralExpansion * (∑ m : S, √(𝔼 v : V, A v s m ^ 2)) * β := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ G.spectralExpansion * (√(Fintype.card S) * α) * β := by
        gcongr
        exact sum_sqrt_expect_sq_le (fun m v => A v s m) hα fun v => hA v s
    _ = G.spectralExpansion * √(Fintype.card S) * α * β := by ring

end SignedMixing

/-! ### Boolean-cube Cayley expander towers and recursive INW bound -/

/-- A `d`-level tower of Boolean-cube Cayley expanders starting at `n₀` bits, adding `2 * m`
edge-label bits per level. -/
abbrev CayleyTower (n₀ m d : ℕ) : Type :=
  (r : Fin d) → Fin (2 ^ (2 * m)) → BitString (n₀ + 2 * m * r.val)

/-- Drop the top level of a `(d + 1)`-level Cayley tower. -/
private def cayleyTowerInit {n₀ m d : ℕ} (T : CayleyTower n₀ m (d + 1)) :
    CayleyTower n₀ m d :=
  fun r => T r.castSucc

private lemma towerSeed_succ (n₀ m d : ℕ) :
    n₀ + 2 * m * d + 2 * m = n₀ + 2 * m * (d + 1) := by
  ring

/-- Evaluate a `d`-level Cayley expander tower on a seed `v : BitString (n₀ + 2 * m * d)` to
produce `2 ^ d` seeds in `BitString n₀`, using the INW recursive splitting. -/
def cayleyTowerEval {n₀ m : ℕ} :
    ∀ {d : ℕ}, CayleyTower n₀ m d → BitString (n₀ + 2 * m * d) → Fin (2 ^ d) → BitString n₀
  | 0, _, v, _ => v
  | d + 1, T, v, q =>
    let p := bitStepEquiv (n₀ + 2 * m * d) m (v ∘ finCongr (towerSeed_succ n₀ m d))
    let G := cubeCayley (T (Fin.last d))
    if hq : q.val < 2 ^ d then
      cayleyTowerEval (cayleyTowerInit T) p.fst ⟨q.val, hq⟩
    else
      cayleyTowerEval (cayleyTowerInit T) (G.neighbor p.fst p.snd)
        ⟨q.val - 2 ^ d, by
          have hqlt : q.val < 2 ^ (d + 1) := q.isLt
          have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
          omega⟩

/-- One recursive unfolding of the tower-averaged matrix product at level `d + 1`. -/
private theorem expect_cayleyTowerEval_prod {S : Type*} [Fintype S] [DecidableEq S]
    {n₀ m d : ℕ} (T : CayleyTower n₀ m (d + 1))
    (F : Fin (2 ^ (d + 1)) → BitString n₀ → Matrix S S ℝ) (s t : S) :
    (𝔼 v : BitString (n₀ + 2 * m * (d + 1)),
        finMatProd (fun q => F q (cayleyTowerEval T v q)) s t) =
      𝔼 u : BitString (n₀ + 2 * m * d), 𝔼 i : Fin (2 ^ (2 * m)),
        (finMatProd (fun q => leftHalf F q (cayleyTowerEval (cayleyTowerInit T) u q)) *
          finMatProd (fun q => rightHalf F q
            (cayleyTowerEval (cayleyTowerInit T)
              ((cubeCayley (T (Fin.last d))).neighbor u i) q))) s t := by
  let eShift : BitString (n₀ + 2 * m * (d + 1)) ≃
      BitString (n₀ + 2 * m * d) × Fin (2 ^ (2 * m)) :=
    (Equiv.arrowCongr (finCongr (towerSeed_succ n₀ m d)).symm (Equiv.refl Bool)).trans
      (bitStepEquiv (n₀ + 2 * m * d) m)
  rw [Fintype.expect_equiv eShift _
    (fun p => (finMatProd (fun q => leftHalf F q (cayleyTowerEval (cayleyTowerInit T) p.1 q)) *
      finMatProd (fun q => rightHalf F q
        (cayleyTowerEval (cayleyTowerInit T)
          ((cubeCayley (T (Fin.last d))).neighbor p.1 p.2) q))) s t)
    (fun v => by
      rw [finMatProd_two_pow_succ]
      refine congrArg (fun M : Matrix S S ℝ => M s t) (congrArg₂ (· * ·)
        (finMatProd_congr rfl _ _ fun q => by
          simp only [leftHalf, cayleyTowerEval, eShift, dite_eq_left q.isLt]
          rfl)
        (finMatProd_congr rfl _ _ fun q => by
          simp only [rightHalf, cayleyTowerEval, eShift,
            dite_eq_right (by omega : ¬ 2 ^ d + q.val < 2 ^ d), Nat.add_sub_cancel_left]
          rfl))),
    Fintype.expect_prod_type]

/-- **Recursive `d`-level signed matrix-product INW bound**: if every level of
`T : CayleyTower n₀ m d` has `cubeCayley` spectral expansion at most `lam` (`0 ≤ lam`), and
`F : Fin (2 ^ d) → BitString n₀ → Matrix S S ℝ` satisfies row-`ℓ₁` norm `≤ α q` pointwise, then
the average over `v` of `∏ q, F q (cayleyTowerEval T v q)` differs from `∏ q, 𝔼 u, F q u` in
row-`ℓ₁` norm by at most `(2 ^ d - 1) * lam * √|S| * ∏ q, α q`. -/
theorem sum_abs_cayleyTowerProd_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    {n₀ m d : ℕ} (T : CayleyTower n₀ m d) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (F : Fin (2 ^ d) → BitString n₀ → Matrix S S ℝ) (α : Fin (2 ^ d) → ℝ)
    (hα : ∀ q, 0 ≤ α q) (hF : ∀ q u s, ∑ t, |F q u s t| ≤ α q) (s : S) :
    ∑ t : S, |(𝔼 v : BitString (n₀ + 2 * m * d),
        finMatProd (fun q => F q (cayleyTowerEval T v q)) s t) -
        finMatProd (fun q => expectMatrix (F q)) s t| ≤
      ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * ∏ q : Fin (2 ^ d), α q := by
  induction d generalizing s with
  | zero =>
    simp only [finMatProd_succ, finMatProd_zero, Matrix.one_mul, expectMatrix_apply,
      cayleyTowerEval, pow_zero, sub_self, zero_mul]
    exact (Finset.sum_eq_zero fun _ _ => abs_eq_zero.mpr (sub_self _)).le
  | succ d ih =>
    let A u := finMatProd fun q => leftHalf F q (cayleyTowerEval (cayleyTowerInit T) u q)
    let B u := finMatProd fun q => rightHalf F q (cayleyTowerEval (cayleyTowerInit T) u q)
    let PL := finMatProd fun q => expectMatrix (leftHalf F q)
    let PR := finMatProd fun q => expectMatrix (rightHalf F q)
    set pL := ∏ q, leftHalf α q
    set pR := ∏ q, rightHalf α q
    have hpL : 0 ≤ pL := Finset.prod_nonneg fun _ _ => hα _
    have hpR : 0 ≤ pR := Finset.prod_nonneg fun _ _ => hα _
    have hPA (u x) :=
      sum_abs_finMatProd_le (fun q => leftHalf F q (cayleyTowerEval (cayleyTowerInit T) u q))
        (leftHalf α) (fun _ => hα _) (fun _ => hF _ _) x
    have hPB (u x) :=
      sum_abs_finMatProd_le (fun q => rightHalf F q (cayleyTowerEval (cayleyTowerInit T) u q))
        (rightHalf α) (fun _ => hα _) (fun _ => hF _ _) x
    have h1 : ∑ t, |(𝔼 u, 𝔼 i, (A u * B ((cubeCayley (T (Fin.last d))).neighbor u i)) s t) -
          (expectMatrix A * expectMatrix B) s t| ≤ lam * √(Fintype.card S) * pL * pR :=
      (sum_abs_expanderMatrixProd_sub_le _ A B hpL hpR hPA hPB s).trans <| by
        have := hT (Fin.last d)
        gcongr
    have h2 := sum_abs_mul_le hpR (ih _ (fun r => hT r.castSucc) (leftHalf F) (leftHalf α)
      (fun _ => hα _) (fun _ => hF _)) (sum_abs_expectMatrix_le B hPB) s
    have hpow : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
    have h3 := sum_abs_mul_le (by positivity)
      (sum_abs_finMatProd_le (fun q => expectMatrix (leftHalf F q)) (leftHalf α)
        (fun _ => hα _) fun _ => sum_abs_expectMatrix_le _ (hF _))
      (ih _ (fun r => hT r.castSucc) (rightHalf F) (rightHalf α) (fun _ => hα _) (fun _ => hF _)) s
    have htri : ∑ t, |(𝔼 v, finMatProd (fun q => F q (cayleyTowerEval T v q)) s t) -
          finMatProd (fun q => expectMatrix (F q)) s t| ≤
        (∑ t, |(𝔼 u, 𝔼 i, (A u * B ((cubeCayley (T (Fin.last d))).neighbor u i)) s t) -
          (expectMatrix A * expectMatrix B) s t|) +
        (∑ t, |((expectMatrix A - PL) * expectMatrix B) s t|) +
        (∑ t, |(PL * (expectMatrix B - PR)) s t|) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [expect_cayleyTowerEval_prod T F s t, finMatProd_two_pow_succ]
      change |𝔼 u, 𝔼 i, (A u * B ((cubeCayley (T (Fin.last d))).neighbor u i)) s t -
          (PL * PR) s t| ≤ _
      have hsub : (expectMatrix A * expectMatrix B - PL * PR) s t =
          ((expectMatrix A - PL) * expectMatrix B + PL * (expectMatrix B - PR)) s t := by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]
      exact (abs_sub_le _ ((expectMatrix A * expectMatrix B) s t) _).trans <| by
        rw [← Matrix.sub_apply, hsub, Matrix.add_apply, add_assoc]
        exact add_le_add le_rfl (abs_add_le _ _)
    have hprod : ∏ q : Fin (2 ^ (d + 1)), α q = pL * pR := by
      have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := (pow_succ' 2 d).trans (two_mul _)
      rw [Fintype.prod_equiv (finCongr h2d) α (fun q => α ((finCongr h2d).symm q))
        (fun q => congrArg α (Equiv.symm_apply_apply _ q).symm), Fin.prod_univ_add]
      rfl
    exact htri.trans <| (add_le_add (add_le_add h1 h2) h3).trans_eq (by
      simp only [hprod, pow_succ']; ring)

/-- **Unconditional existence of a small-bias `CayleyTower`**: for any `n₀, d` and `m ≥ 1`, there
exists a `d`-level Boolean-cube Cayley expander tower with `2 * m` edge bits per level whose
spectral expansion at every level is at most `(n₀ + 2 * m * d : ℝ) / 2 ^ m`. -/
theorem exists_cayleyTower (n₀ d : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ T : CayleyTower n₀ m d,
      ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ (n₀ + 2 * m * d : ℝ) / 2 ^ m := by
  suffices ∀ r : Fin d, ∃ s : Fin (2 ^ (2 * m)) → BitString (n₀ + 2 * m * r.val),
      (cubeCayley s).spectralExpansion ≤ (n₀ + 2 * m * d : ℝ) / 2 ^ m from
    Classical.axiomOfChoice this
  intro r
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map (n₀ + 2 * m * r.val) hm
  let s := g ∘ (BitString.equivFin (2 * m)).symm
  have hs : IsSmallBias (((n₀ + 2 * m * r.val - 1 : ℕ) : ℝ) / 2 ^ m)
      ((PMF.uniformOfFintype (Fin (2 ^ (2 * m)))).map s) := fun S hS => by
    have h := hg S hS
    rw [Cslib.BitString.bias_uniformOfFintype_map] at h ⊢
    rwa [Fintype.expect_equiv (BitString.equivFin (2 * m)).symm (fun i => chi ℝ S (s i))
      (fun x => chi ℝ S (g x)) fun _ => rfl]
  refine ⟨s, (spectralExpansion_cubeCayley_le s (by positivity) hs).trans ?_⟩
  have hle : n₀ + 2 * m * r.val - 1 ≤ n₀ + 2 * m * d :=
    (Nat.sub_le _ 1).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ r.isLt.le) n₀)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

end Cslib.Crypto.PRG
