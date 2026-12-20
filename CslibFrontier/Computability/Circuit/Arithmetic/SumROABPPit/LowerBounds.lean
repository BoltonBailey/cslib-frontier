/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.RankPreservationW2

/-!
# Sharp Lower Bounds (Separators) for Division-Free Shpilka–Volkovich Generators

This module proves original matching lower-bound separators against the division-free
Shpilka–Volkovich generator `svGen α K` [ShpilkaVolkovich2015] over **every** field:

## Main definitions

- `cauchyLoewnerH1`: 3-variable Cauchy–Loewner separator polynomial for width-2 ROABPs.
- `f2FourVarSeparator`, `GF4`, `gf4Nodes`: 4-variable base-`ZMod 2` width-2 ROABP separator and
  distinct interpolation nodes in `𝔽₄ = AdjoinRoot f2Quad`.
- `vandermondeDelta`, `twoSumSeparator`: Vandermonde discriminant and characteristic-free two-sum
  separator polynomial on `n ≥ 6` variables.

## Main results

- `cauchyLoewnerH1_vanishes_svGen_one`, `cauchyLoewnerH1_base_vanishes_svGen_one`: unconditional
  vanishing of `cauchyLoewnerH1` on `svGen α 1` over any commutative ring `R` and base-ring
  descent `R →ₐ S`.
- `tight_svGen_single_w2`: exact single-ROABP tightness `K*(1, 2) = 2` for `n ≥ 3` over any
  field `E` with injective `α : Fin n → E`.
- `f2FourVarSeparator_vanishes_svGen_one_and_hit_two`: base-`ZMod 2` 4-variable width-2 ROABP
  vanishing on `svGen gf4Nodes 1` over `GF4 = AdjoinRoot f2Quad` and hit by `svGen gf4Nodes 2`.
- `lagrange_h1_sv2_identity`: characteristic-free identity
  `N(y₁, y₂) = z₁ z₂ Δ(a, b, c) (y₁ - y₂) ^ 2` over any commutative ring `R`.
- `twoSumSeparator_isSumDistinctOrderROABP_w2`: expresses `twoSumSeparator hn α` as a sum of two
  multilinear width-2 ROABPs with strictly distinct orders (`P₁.order ≠ P₂.order`).
- `twoSumSeparator_base_vanishes_svGen_two_and_hit_three`: base-field `F[x]` two-sum separator
  (`n ≥ 6`) vanishing identically on `svGen α 2` and hit by `svGen α 3` (`K*(2, 2) ≥ 3`).

## References

- [A. Shpilka and I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
  (the division-free `svGen` generator; the matching width-2 ROABP separator lower bounds here are
  original)
-/

public section

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open MvPolynomial
open scoped Polynomial Matrix

/-! ### §1. Cauchy–Loewner Separator `h₁` (`K*(1, 2) = 2`) -/

/-- The 3-variable Cauchy–Loewner polynomial
`(a - b) x_i x_j + (b - c) x_j x_k + (c - a) x_k x_i`. -/
@[expose] noncomputable def cauchyLoewnerH1 {R : Type*} [CommRing R] {n : ℕ}
    (a b c : R) (i j k : Fin n) : MvPolynomial (Fin n) R :=
  C (a - b) * X i * X j + C (b - c) * X j * X k + C (c - a) * X k * X i

/-- `cauchyLoewnerH1 a b c i j k` is nonzero whenever `a ≠ b` and `k` differs from `i` and `j`. -/
theorem cauchyLoewnerH1_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    {a b c : R} (hab : a ≠ b) {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k) :
    cauchyLoewnerH1 a b c i j k ≠ 0 := by
  classical
  intro h
  have hev := congrArg (MvPolynomial.eval fun v : Fin n => if v = i ∨ v = j then (1 : R) else 0) h
  simp [cauchyLoewnerH1, hik.symm, hjk.symm, sub_eq_zero, hab] at hev

private theorem aeval_lagrangeBasis_triple {E R : Type*} [CommRing E] [CommRing R] [Algebra E R]
    {n : ℕ} (α : Fin n → E) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y : R) :
    let Q : R := ∏ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k),
      (y - algebraMap E R (α r))
    Polynomial.aeval y (lagrangeBasis α i) =
      (y - algebraMap E R (α j)) * (y - algebraMap E R (α k)) * Q ∧
    Polynomial.aeval y (lagrangeBasis α j) =
      (y - algebraMap E R (α i)) * (y - algebraMap E R (α k)) * Q ∧
    Polynomial.aeval y (lagrangeBasis α k) =
      (y - algebraMap E R (α i)) * (y - algebraMap E R (α j)) * Q := by
  classical
  intro Q
  let S : Finset (Fin n) := Finset.univ.filter fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k
  have hgen (u v w : Fin n) (hvw : v ≠ w) (hv : v ∉ S) (hw : w ∉ S)
      (hset : Finset.univ.erase u = insert v (insert w S)) :
      Polynomial.aeval y (lagrangeBasis α u) =
        (y - algebraMap E R (α v)) * (y - algebraMap E R (α w)) * Q := by
    rw [lagrangeBasis, hset, Finset.prod_insert (by simp [hvw, hv]), Finset.prod_insert hw]
    simp only [map_mul, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_assoc]
    rfl
  refine ⟨hgen i j k hjk (by simp [S]) (by simp [S]) ?_,
    hgen j i k hik (by simp [S]) (by simp [S]) ?_,
    hgen k i j hij (by simp [S]) (by simp [S]) ?_⟩
  all_goals
    ext r
    simp only [S, Finset.mem_erase, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter]
    grind

private theorem aeval_C_eq_C_eval {E : Type*} [CommRing E] (p : E[X]) (a : E) :
    Polynomial.aeval (Polynomial.C a) p = Polynomial.C (p.eval a) := by
  simpa only [Algebra.ofId_apply, Polynomial.algebraMap_eq, Polynomial.coe_aeval_eq_eval] using
    Polynomial.aeval_algHom_apply (Algebra.ofId E E[X]) a p

/-- Width-2 multilinear ROABP layer block evaluating `cauchyLoewnerH1 a b c` at positions `0, 1, 2`.
-/
private noncomputable def h1TripleLayer {F : Type*} [Field F] (a b c : F) :
    Fin 3 → Matrix (Fin 2) (Fin 2) F[X]
  | ⟨0, _⟩ => ![![Polynomial.X, 1], ![0, 0]]
  | ⟨1, _⟩ => ![![Polynomial.C (a - b) * Polynomial.X, Polynomial.C (c - a)],
                ![0, Polynomial.C (b - c) * Polynomial.X]]
  | ⟨2, _⟩ => ![![1, 0], ![Polynomial.X, 0]]

private theorem h1TripleLayer_natDegree_le {F : Type*} [Field F] (a b c : F)
    (k : Fin 3) (i j : Fin 2) : (h1TripleLayer a b c k i j).natDegree ≤ 1 := by
  have hcx (r : F) : (Polynomial.C r * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le r Polynomial.X).trans (by simp)
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [h1TripleLayer, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.natDegree_X, Polynomial.natDegree_one,
      Polynomial.natDegree_zero, Polynomial.natDegree_C, le_rfl, zero_le, hcx]

/-- Explicit width-2 multilinear `UnknownOrderROABP` placing `h1TripleLayer a b c` on indices
`< 3` and identity layers past index `2` (evaluates `cauchyLoewnerH1 a b c` when `3 ≤ n`). -/
private noncomputable def h1ROABP {F : Type*} [Field F] {n : ℕ} (a b c : F) :
    UnknownOrderROABP F n 1 2 where
  order := Equiv.refl (Fin n)
  leftVec := ![1, 0]
  rightVec := ![1, 0]
  layer t := if ht : t.val < 3 then h1TripleLayer a b c ⟨t.val, ht⟩ else 1
  layer_natDegree_le t i j := by
    split_ifs with ht
    · exact h1TripleLayer_natDegree_le a b c ⟨t.val, ht⟩ i j
    · simp only [Matrix.one_apply]
      split_ifs <;> simp

private theorem intervalProd_one_tail {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hone : ∀ t : Fin n, a ≤ t.val → t.val < b → P.layer t = 1) :
    P.intervalProd a b = 1 := by
  induction b with
  | zero => exact P.intervalProd_empty (Nat.zero_le a)
  | succ b ih =>
    by_cases h : a = b + 1
    · exact h ▸ P.intervalProd_empty le_rfl
    · rw [← P.intervalProd_mul (b := b) (by omega) (Nat.le_succ b),
        ih (by omega) (by omega) fun t h1 h2 => hone t h1 (by omega), Matrix.one_mul,
        P.intervalProd_singleton ⟨b, hb⟩, hone ⟨b, hb⟩ (by dsimp; omega) (by dsimp; omega)]
      exact Matrix.ext fun i j => by simp [Matrix.one_apply]

private theorem h1ROABP_evalPoly {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b c : F) :
    (h1ROABP (n := n) a b c).evalPoly =
      cauchyLoewnerH1 a b c ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  let P : UnknownOrderROABP F n 1 2 := h1ROABP a b c
  rw [UnknownOrderROABP.evalPoly, ← P.intervalProd_mul (b := 3) (Nat.zero_le _) hn,
    intervalProd_one_tail P hn le_rfl fun t ht _ => by simp [P, h1ROABP, show ¬t.val < 3 by omega],
    Matrix.mul_one, ← P.intervalProd_mul (b := 2) (Nat.zero_le _) (by decide),
    ← P.intervalProd_mul (b := 1) (Nat.zero_le _) (by decide),
    P.intervalProd_singleton ⟨0, by omega⟩, P.intervalProd_singleton ⟨1, by omega⟩,
    P.intervalProd_singleton ⟨2, by omega⟩]
  simp [P, h1ROABP, Fin.sum_univ_two, Matrix.mul_apply, Matrix.map, h1TripleLayer, cauchyLoewnerH1]
  ring

/-- `cauchyLoewnerH1 a b c` on the first three coordinates is a width-2 multilinear ROABP. -/
theorem cauchyLoewnerH1_isROABP_w2 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b c : F) :
    IsSumUnknownOrderROABP 1 1 2
      (cauchyLoewnerH1 (n := n) a b c ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) :=
  ⟨fun _ => h1ROABP a b c, by rw [Fin.sum_univ_one, h1ROABP_evalPoly hn]⟩

private theorem aeval_cauchyLoewnerH1_two_spikes {E R : Type*} [CommRing E] [CommRing R]
    [Algebra E R] {n : ℕ} (α : Fin n → E) (φ : Fin n → R) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y₁ y₂ z₁ z₂ : R)
    (hφ : ∀ r ∈ ({i, j, k} : Finset (Fin n)),
      φ r = z₁ * Polynomial.aeval y₁ (lagrangeBasis α r) +
        z₂ * Polynomial.aeval y₂ (lagrangeBasis α r)) :
    MvPolynomial.aeval φ (cauchyLoewnerH1 (α i) (α j) (α k) i j k) =
      z₁ * z₂ *
        (∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₁ - algebraMap E R (α r))) *
        (∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₂ - algebraMap E R (α r))) *
        ((algebraMap E R (α i) - algebraMap E R (α j)) *
          (algebraMap E R (α j) - algebraMap E R (α k)) *
          (algebraMap E R (α k) - algebraMap E R (α i))) * (y₁ - y₂) ^ 2 := by
  obtain ⟨hi1, hj1, hk1⟩ := aeval_lagrangeBasis_triple α hij hik hjk y₁
  obtain ⟨hi2, hj2, hk2⟩ := aeval_lagrangeBasis_triple α hij hik hjk y₂
  set Q₁ := ∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₁ - algebraMap E R (α r))
  set Q₂ := ∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₂ - algebraMap E R (α r))
  simp only [cauchyLoewnerH1, map_add, map_mul, map_sub, aeval_C, aeval_X,
    hφ i (by simp), hφ j (by simp), hφ k (by simp), hi1, hj1, hk1, hi2, hj2, hk2]
  ring

/-- `cauchyLoewnerH1 (α i) (α j) (α k) i j k` vanishes identically on `svGen α 1` over **every**
commutative ring `R` and for all `i j k : Fin n`. -/
theorem cauchyLoewnerH1_vanishes_svGen_one {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R)
    (i j k : Fin n) :
    MvPolynomial.aeval (svGen α 1) (cauchyLoewnerH1 (α i) (α j) (α k) i j k) = 0 := by
  by_cases h : i = j ∨ i = k ∨ j = k
  · rcases h with rfl | rfl | rfl <;>
      rw [show cauchyLoewnerH1 _ _ _ _ _ _ = 0 by simp only [cauchyLoewnerH1, map_sub]; ring,
        map_zero]
  push Not at h
  have h1 := aeval_cauchyLoewnerH1_two_spikes α (svGen α 1) h.1 h.2.1 h.2.2
    (X (Sum.inl 0)) 0 (X (Sum.inr 0)) 0 fun r _ => by simp [svGen]
  simpa using h1

/-- Base-ring variant: when `α : Fin n → S` takes values from `α₀ : Fin n → R`, the separator
lies in `R[x]` itself and vanishes on `svGen α 1`. -/
theorem cauchyLoewnerH1_base_vanishes_svGen_one {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} (α₀ : Fin n → R) (i j k : Fin n) :
    MvPolynomial.aeval (svGen (fun r => algebraMap R S (α₀ r)) 1)
      (MvPolynomial.map (algebraMap R S) (cauchyLoewnerH1 (α₀ i) (α₀ j) (α₀ k) i j k)) = 0 := by
  rw [show MvPolynomial.map (algebraMap R S) (cauchyLoewnerH1 (α₀ i) (α₀ j) (α₀ k) i j k) =
    cauchyLoewnerH1 (algebraMap R S (α₀ i)) (algebraMap R S (α₀ j))
      (algebraMap R S (α₀ k)) i j k by simp [cauchyLoewnerH1]]
  exact cauchyLoewnerH1_vanishes_svGen_one _ i j k

/-- **Exact tightness `K*(1, 2) = 2`:** For any `n ≥ 3` and injective `α : Fin n → E`, there is a
nonzero multilinear width-2 ROABP polynomial `f ∈ E[x]` vanishing on `svGen α 1`, while every
nonzero width-2 ROABP polynomial over `E` (in arbitrary order and arbitrary degree `d`) is hit by
`svGen α 2`. -/
theorem tight_svGen_single_w2 {E : Type*} [Field E] {n : ℕ} (hn : 3 ≤ n)
    {α : Fin n → E} (hα : Function.Injective α) :
    (∃ f : MvPolynomial (Fin n) E, IsSumUnknownOrderROABP 1 1 2 f ∧ f ≠ 0 ∧
      MvPolynomial.aeval (svGen α 1) f = 0 ∧ MvPolynomial.aeval (svGen α 2) f ≠ 0) ∧
    (∀ (d : ℕ) (P : UnknownOrderROABP E n d 2), P.evalPoly ≠ 0 →
      MvPolynomial.aeval (svGen α 2) P.evalPoly ≠ 0) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hall : ∀ (d : ℕ) (P : UnknownOrderROABP E n d 2), P.evalPoly ≠ 0 →
      MvPolynomial.aeval (svGen α 2) P.evalPoly ≠ 0 := fun _ P hne => by
    simpa only [Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.id_apply] using
      aeval_svGen_two_ne_zero_single_w2 (E := E) P hα hne
  have hne : cauchyLoewnerH1 (α i₀) (α i₁) (α i₂) i₀ i₁ i₂ ≠ 0 :=
    cauchyLoewnerH1_ne_zero (fun h => by simpa [i₀, i₁] using congrArg Fin.val (hα h))
      (Fin.ne_of_val_ne (by simp [i₀, i₂])) (Fin.ne_of_val_ne (by simp [i₁, i₂]))
  exact ⟨⟨_, cauchyLoewnerH1_isROABP_w2 hn (α i₀) (α i₁) (α i₂), hne,
    cauchyLoewnerH1_vanishes_svGen_one α i₀ i₁ i₂,
    h1ROABP_evalPoly hn (α i₀) (α i₁) (α i₂) ▸ hall 1 (h1ROABP (α i₀) (α i₁) (α i₂))
      ((h1ROABP_evalPoly hn (α i₀) (α i₁) (α i₂)).symm ▸ hne)⟩, hall⟩

/-! ### §2. Base-`𝔽₂` 4-Variable Separator over `𝔽₄ = AdjoinRoot f2Quad` -/

/-- The explicit 4-variable base-`𝔽₂` polynomial `x₀ x₁ (x₂ + x₃) + x₂ x₃ (x₀ + x₁) = e₃`. -/
@[expose] noncomputable def f2FourVarSeparator : MvPolynomial (Fin 4) (ZMod 2) :=
  X 0 * X 1 * (X 2 + X 3) + X 2 * X 3 * (X 0 + X 1)

/-- `f2FourVarSeparator` is nonzero. -/
theorem f2FourVarSeparator_ne_zero : f2FourVarSeparator ≠ 0 := fun h => by
  have hev := congrArg (MvPolynomial.eval ![1, 1, 1, 0]) h
  simp [f2FourVarSeparator] at hev

/-- Explicit width-2 multilinear ROABP over `ZMod 2` computing `f2FourVarSeparator`. -/
private noncomputable def f2FourVarROABP : UnknownOrderROABP (ZMod 2) 4 1 2 where
  order := Equiv.refl (Fin 4)
  leftVec := ![1, 0]
  rightVec := ![1, 0]
  layer
    | 0 => ![![Polynomial.X, 1], ![0, 0]]
    | 1 => ![![Polynomial.X, 1], ![0, Polynomial.X]]
    | 2 => ![![Polynomial.X, 1], ![0, Polynomial.X]]
    | 3 => ![![1, 0], ![Polynomial.X, 0]]
  layer_natDegree_le t i j := by fin_cases t <;> fin_cases i <;> fin_cases j <;> simp

private theorem f2FourVarROABP_evalPoly : f2FourVarROABP.evalPoly = f2FourVarSeparator := by
  rw [UnknownOrderROABP.evalPoly,
    ← f2FourVarROABP.intervalProd_mul (b := 3) (Nat.zero_le _) (by decide),
    ← f2FourVarROABP.intervalProd_mul (b := 2) (Nat.zero_le _) (by decide),
    ← f2FourVarROABP.intervalProd_mul (b := 1) (Nat.zero_le _) (by decide),
    f2FourVarROABP.intervalProd_singleton ⟨0, by decide⟩,
    f2FourVarROABP.intervalProd_singleton ⟨1, by decide⟩,
    f2FourVarROABP.intervalProd_singleton ⟨2, by decide⟩,
    f2FourVarROABP.intervalProd_singleton ⟨3, by decide⟩]
  simp [f2FourVarROABP, Fin.sum_univ_two, Matrix.mul_apply, Matrix.map, f2FourVarSeparator]
  ring

/-- `f2FourVarSeparator` is computable by a single width-2 multilinear ROABP over `ZMod 2`. -/
theorem f2FourVarSeparator_isROABP_w2 : IsSumUnknownOrderROABP 1 1 2 f2FourVarSeparator :=
  ⟨fun _ => f2FourVarROABP, by rw [Fin.sum_univ_one, f2FourVarROABP_evalPoly]⟩

/-- The explicit 4-element extension `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)` via `f2Quad`. -/
abbrev GF4 : Type := AdjoinRoot f2Quad

/-- The distinct node map `![0, 1, ω, ω + 1] : Fin 4 → GF4`. -/
@[expose] noncomputable def gf4Nodes : Fin 4 → GF4 :=
  ![0, 1, AdjoinRoot.root f2Quad, AdjoinRoot.root f2Quad + 1]

/-- The four nodes `![0, 1, ω, ω + 1]` in `GF4` are pairwise distinct. -/
theorem gf4Nodes_injective : Function.Injective gf4Nodes := by
  have : Fact (Irreducible f2Quad) := ⟨irreducible_f2Quad⟩
  let ω := AdjoinRoot.root f2Quad
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root f2Quad
    conv_lhs at h => arg 3; rw [f2Quad]
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using h
  have h2 : (2 : GF4) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) GF4) (by decide : (2 : ZMod 2) = 0)
  have hval : gf4Nodes 0 = 0 ∧ gf4Nodes 1 = 1 ∧ gf4Nodes ⟨2, by decide⟩ = ω ∧
      gf4Nodes ⟨3, by decide⟩ = ω + 1 := ⟨rfl, rfl, rfl, rfl⟩
  have h1 : (1 : GF4) ≠ 0 := one_ne_zero
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hval] at hij ⊢ <;> grind

/-- The genuine base-`𝔽₂` polynomial `f2FourVarSeparator` vanishes identically on `svGen gf4Nodes 1`
over `GF4` and is hit by `svGen gf4Nodes 2`. -/
theorem f2FourVarSeparator_vanishes_svGen_one_and_hit_two : MvPolynomial.aeval (svGen gf4Nodes 1)
      (MvPolynomial.map (algebraMap (ZMod 2) GF4) f2FourVarSeparator) = 0 ∧
    MvPolynomial.aeval (svGen gf4Nodes 2)
      (MvPolynomial.map (algebraMap (ZMod 2) GF4) f2FourVarSeparator) ≠ 0 := by
  have : Fact (Irreducible f2Quad) := ⟨irreducible_f2Quad⟩
  refine ⟨?_, f2FourVarROABP_evalPoly ▸
    aeval_svGen_two_ne_zero_single_w2 f2FourVarROABP gf4Nodes_injective
      (f2FourVarROABP_evalPoly ▸ f2FourVarSeparator_ne_zero)⟩
  let y : MvPolynomial (Fin 1 ⊕ Fin 1) GF4 := X (Sum.inl 0)
  let z : MvPolynomial (Fin 1 ⊕ Fin 1) GF4 := X (Sum.inr 0)
  let ω : MvPolynomial (Fin 1 ⊕ Fin 1) GF4 := C (AdjoinRoot.root f2Quad)
  have h2 : (2 : MvPolynomial (Fin 1 ⊕ Fin 1) GF4) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C.comp (algebraMap (ZMod 2) GF4)) (by decide : (2 : ZMod 2) = 0)
  have hsv (i : Fin 4) : svGen gf4Nodes 1 i =
      z * ∏ r : Fin 4, if r = i then 1 else y - C (gf4Nodes r) := by
    simp [svGen, lagrangeBasis, y, z, algebraMap_eq, Finset.prod_ite, Finset.filter_ne']
  have hval : gf4Nodes 0 = 0 ∧ gf4Nodes 1 = 1 ∧ gf4Nodes 2 = AdjoinRoot.root f2Quad ∧
      gf4Nodes 3 = AdjoinRoot.root f2Quad + 1 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [f2FourVarSeparator, map_add, map_mul, map_X, aeval_X, hsv, Fin.prod_univ_four,
    hval, Fin.reduceEq, ↓reduceIte, map_zero, map_one, sub_zero]
  linear_combination
    (z ^ 3 * y ^ 2 * (y - 1) ^ 2 * (y - ω) ^ 2 * (y - (ω + 1)) ^ 2 * (2 * y - ω - 1)) * h2

/-! ### §3. Characteristic-Free Two-Sum Separator `f_{2,2}` (`K*(2, 2) ≥ 3`) -/

/-- Vandermonde triple discriminant `(a - b) (b - c) (c - a)`. -/
@[expose] def vandermondeDelta {R : Type*} [CommRing R] (a b c : R) : R :=
  (a - b) * (b - c) * (c - a)

/-- `vandermondeDelta a b c` is nonzero for pairwise distinct elements `a, b, c` of an integral
domain. -/
theorem vandermondeDelta_ne_zero {R : Type*} [CommRing R] [IsDomain R] {a b c : R}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : vandermondeDelta a b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr hca)

/-- **Characteristic-free Lagrange identity** for `cauchyLoewnerH1` evaluated on two spikes:
`N(y₁, y₂) = z₁ z₂ Δ(a, b, c) (y₁ - y₂)²` over any commutative ring `R`. -/
theorem lagrange_h1_sv2_identity {R : Type*} [CommRing R] (a b c y₁ y₂ z₁ z₂ : R) :
    (a - b) * (z₁ * ((y₁ - b) * (y₁ - c)) + z₂ * ((y₂ - b) * (y₂ - c))) *
      (z₁ * ((y₁ - a) * (y₁ - c)) + z₂ * ((y₂ - a) * (y₂ - c))) +
    (b - c) * (z₁ * ((y₁ - a) * (y₁ - c)) + z₂ * ((y₂ - a) * (y₂ - c))) *
      (z₁ * ((y₁ - a) * (y₁ - b)) + z₂ * ((y₂ - a) * (y₂ - b))) +
    (c - a) * (z₁ * ((y₁ - a) * (y₁ - b)) + z₂ * ((y₂ - a) * (y₂ - b))) *
      (z₁ * ((y₁ - b) * (y₁ - c)) + z₂ * ((y₂ - b) * (y₂ - c))) =
    z₁ * z₂ * vandermondeDelta a b c * (y₁ - y₂) ^ 2 := by
  unfold vandermondeDelta
  ring

/-- The Vandermonde-scaled two-sum separator `f_{2,2}` on `n ≥ 6` variables:
`Δ(α₀,α₃,α₁) Δ(α₂,α₄,α₅) h₁(0,1,2) h₁(3,4,5) - Δ(α₀,α₁,α₂) Δ(α₃,α₄,α₅) h₁(0,3,1) h₁(2,4,5)`. -/
@[expose] noncomputable def twoSumSeparator {R : Type*} [CommRing R] {n : ℕ} (hn : 6 ≤ n)
    (α : Fin n → R) : MvPolynomial (Fin n) R :=
  C (vandermondeDelta (α ⟨0, by omega⟩) (α ⟨3, by omega⟩) (α ⟨1, by omega⟩) *
     vandermondeDelta (α ⟨2, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)) *
    cauchyLoewnerH1 (α ⟨0, by omega⟩) (α ⟨1, by omega⟩) (α ⟨2, by omega⟩)
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ *
    cauchyLoewnerH1 (α ⟨3, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)
      ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ -
  C (vandermondeDelta (α ⟨0, by omega⟩) (α ⟨1, by omega⟩) (α ⟨2, by omega⟩) *
     vandermondeDelta (α ⟨3, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)) *
    cauchyLoewnerH1 (α ⟨0, by omega⟩) (α ⟨3, by omega⟩) (α ⟨1, by omega⟩)
      ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ *
    cauchyLoewnerH1 (α ⟨2, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)
      ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩

/-- `twoSumSeparator hn α` is nonzero over any integral domain whenever `α` is injective. -/
theorem twoSumSeparator_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 6 ≤ n)
    {α : Fin n → R} (hα : Function.Injective α) : twoSumSeparator hn α ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval fun r : Fin n =>
    if r.val = 0 ∨ r.val = 1 ∨ r.val = 3 ∨ r.val = 4 then (1 : R) else 0) h
  rw [twoSumSeparator] at hev
  simp only [cauchyLoewnerH1, vandermondeDelta, map_sub, map_add, map_mul,
    map_zero, eval_C, eval_X, true_or, or_true,
    show ¬(2 = 0 ∨ 2 = 1 ∨ 2 = 3 ∨ 2 = 4) by decide,
    show ¬(5 = 0 ∨ 5 = 1 ∨ 5 = 3 ∨ 5 = 4) by decide,
    ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero] at hev
  have hd : ∀ {a b : Fin n}, a.val ≠ b.val → α a - α b ≠ 0 :=
    fun h => sub_ne_zero.2 fun he => h (congrArg Fin.val (hα he))
  exact absurd hev (by (repeat' apply mul_ne_zero) <;> exact hd (by simp))

private noncomputable def h1ProdROABP {F : Type*} [Field F] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (s a₁ b₁ c₁ a₂ b₂ c₂ : F) : UnknownOrderROABP F n 1 2 where
  order := π
  leftVec := ![s, 0]
  rightVec := ![1, 0]
  layer t := if h3 : t.val < 3 then h1TripleLayer a₁ b₁ c₁ ⟨t.val, h3⟩
    else if h6 : t.val < 6 then h1TripleLayer a₂ b₂ c₂ ⟨t.val - 3, by omega⟩
    else 1
  layer_natDegree_le t i j := by
    split_ifs with h3 h6
    · exact h1TripleLayer_natDegree_le a₁ b₁ c₁ ⟨t.val, h3⟩ i j
    · exact h1TripleLayer_natDegree_le a₂ b₂ c₂ ⟨t.val - 3, by omega⟩ i j
    · simp only [Matrix.one_apply]
      split_ifs <;> simp

private theorem h1ProdROABP_evalPoly {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n)
    (π : Equiv.Perm (Fin n)) (s a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (h1ProdROABP π s a₁ b₁ c₁ a₂ b₂ c₂).evalPoly =
      C s * cauchyLoewnerH1 a₁ b₁ c₁ (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) (π ⟨2, by omega⟩) *
        cauchyLoewnerH1 a₂ b₂ c₂ (π ⟨3, by omega⟩) (π ⟨4, by omega⟩) (π ⟨5, by omega⟩) := by
  let P := h1ProdROABP π s a₁ b₁ c₁ a₂ b₂ c₂
  rw [UnknownOrderROABP.evalPoly, ← P.intervalProd_mul (b := 6) (Nat.zero_le _) hn,
    intervalProd_one_tail P hn le_rfl fun t ht _ => by
      simp [P, h1ProdROABP, show ¬t.val < 3 by omega, show ¬t.val < 6 by omega], Matrix.mul_one,
    ← P.intervalProd_mul (b := 5) (Nat.zero_le _) (by decide),
    ← P.intervalProd_mul (b := 4) (Nat.zero_le _) (by decide),
    ← P.intervalProd_mul (b := 3) (Nat.zero_le _) (by decide),
    ← P.intervalProd_mul (b := 2) (Nat.zero_le _) (by decide),
    ← P.intervalProd_mul (b := 1) (Nat.zero_le _) (by decide),
    P.intervalProd_singleton ⟨0, by omega⟩, P.intervalProd_singleton ⟨1, by omega⟩,
    P.intervalProd_singleton ⟨2, by omega⟩, P.intervalProd_singleton ⟨3, by omega⟩,
    P.intervalProd_singleton ⟨4, by omega⟩, P.intervalProd_singleton ⟨5, by omega⟩]
  simp [P, h1ProdROABP, Fin.sum_univ_two, Matrix.mul_apply, Matrix.map, h1TripleLayer,
    cauchyLoewnerH1]
  ring

/-- `twoSumSeparator hn α` is a sum of two distinct-order multilinear width-2 ROABPs. -/
theorem twoSumSeparator_isSumDistinctOrderROABP_w2 {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n)
    (α : Fin n → F) :
    ∃ P₁ P₂ : UnknownOrderROABP F n 1 2,
      P₁.order ≠ P₂.order ∧ twoSumSeparator hn α = P₁.evalPoly + P₂.evalPoly := by
  let f : Fin 6 → Fin n := fun k => ⟨k.val, by omega⟩
  let π₂ : Equiv.Perm (Fin n) := (Equiv.swap (f 2) (f 3)).trans (Equiv.swap (f 1) (f 3))
  have hπ : π₂ (f 0) = f 0 ∧ π₂ (f 1) = f 3 ∧ π₂ (f 2) = f 1 ∧ π₂ (f 3) = f 2 ∧
      π₂ (f 4) = f 4 ∧ π₂ (f 5) = f 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [π₂, Equiv.swap_apply_of_ne_of_ne, f, Fin.ext_iff]
  refine ⟨h1ProdROABP (Equiv.refl _) (vandermondeDelta (α (f 0)) (α (f 3)) (α (f 1)) *
       vandermondeDelta (α (f 2)) (α (f 4)) (α (f 5)))
      (α (f 0)) (α (f 1)) (α (f 2)) (α (f 3)) (α (f 4)) (α (f 5)), h1ProdROABP π₂
      (-(vandermondeDelta (α (f 0)) (α (f 1)) (α (f 2)) *
         vandermondeDelta (α (f 3)) (α (f 4)) (α (f 5))))
      (α (f 0)) (α (f 3)) (α (f 1)) (α (f 2)) (α (f 4)) (α (f 5)), fun h => ?_, ?_⟩
  · have := congrArg (fun e : Equiv.Perm (Fin n) => (e (f 1)).val) h
    simp only [h1ProdROABP, Equiv.refl_apply, hπ.2.1] at this
    simp [f] at this
  · rw [twoSumSeparator]
    simp only [h1ProdROABP_evalPoly hn, Equiv.refl_apply, map_neg, neg_mul, ← sub_eq_add_neg]
    change _ = _ - C _ * cauchyLoewnerH1 _ _ _ (π₂ (f 0)) (π₂ (f 1)) (π₂ (f 2)) *
      cauchyLoewnerH1 _ _ _ (π₂ (f 3)) (π₂ (f 4)) (π₂ (f 5))
    simp only [hπ]
    rfl

/-- `twoSumSeparator hn α` belongs to `IsSumUnknownOrderROABP 2 1 2`. -/
theorem twoSumSeparator_isSumROABP_w2 {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n) (α : Fin n → F) :
    IsSumUnknownOrderROABP 2 1 2 (twoSumSeparator hn α) :=
  let ⟨P₁, P₂, _, heq⟩ := twoSumSeparator_isSumDistinctOrderROABP_w2 hn α
  ⟨![P₁, P₂], by rw [Fin.sum_univ_two]; exact heq⟩

/-- `twoSumSeparator hn α` vanishes identically on `svGen α 2` over **every** commutative ring
`R`. -/
theorem twoSumSeparator_vanishes_svGen_two {R : Type*} [CommRing R] {n : ℕ} (hn : 6 ≤ n)
    (α : Fin n → R) :
    MvPolynomial.aeval (svGen α 2) (twoSumSeparator hn α) = 0 := by
  let y₁ : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 0)
  let y₂ : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 1)
  let e : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inr 0) * X (Sum.inr 1) * (y₁ - y₂) ^ 2
  let Q (a b c : Fin n) (y : MvPolynomial (Fin 2 ⊕ Fin 2) R) :=
    ∏ r ∈ Finset.univ.filter (fun r => r ≠ a ∧ r ≠ b ∧ r ≠ c), (y - C (α r))
  have htriple {a b c : Fin n} (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (hbc : b.val ≠ c.val) :
      MvPolynomial.aeval (svGen α 2) (cauchyLoewnerH1 (α a) (α b) (α c) a b c) =
        e * Q a b c y₁ * Q a b c y₂ * C (vandermondeDelta (α a) (α b) (α c)) := by
    have h := aeval_cauchyLoewnerH1_two_spikes (E := R) α (svGen α 2) (Fin.ne_of_val_ne hab)
      (Fin.ne_of_val_ne hac) (Fin.ne_of_val_ne hbc) y₁ y₂ (X (Sum.inr 0)) (X (Sum.inr 1))
      fun r _ => by simp [svGen, Fin.sum_univ_two, y₁, y₂]
    rw [h]
    simp only [e, Q, algebraMap_eq, vandermondeDelta, map_mul, map_sub]
    ring
  have hQeq (y) : Q ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ y *
      Q ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ y =
      Q ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ y *
      Q ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ y := by
    simp only [Q, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [ne_eq, Fin.ext_iff]
    have hc : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨
        (r.val ≠ 0 ∧ r.val ≠ 1 ∧ r.val ≠ 2 ∧ r.val ≠ 3 ∧ r.val ≠ 4 ∧ r.val ≠ 5) := by omega
    rcases hc with h | h | h | h | h | h | ⟨h0, h1, h2, h3, h4, h5⟩ <;> simp [*]
  have hring (a b c d e q1 q2 q3 q4 p1 p2 p3 p4 : MvPolynomial (Fin 2 ⊕ Fin 2) R)
      (h1 : q1 * q2 = p1 * p2) (h2 : q3 * q4 = p3 * p4) :
      a * b * (e * q1 * q3 * c) * (e * q2 * q4 * d) -
      c * d * (e * p1 * p3 * a) * (e * p2 * p4 * b) = 0 := by
    linear_combination a * b * c * d * e ^ 2 * congrArg₂ (· * ·) h1 h2
  rw [twoSumSeparator]
  simp only [map_sub, map_mul, aeval_C, algebraMap_eq]
  rw [htriple (by simp) (by simp) (by simp), htriple (by simp) (by simp) (by simp),
    htriple (by simp) (by simp) (by simp), htriple (by simp) (by simp) (by simp)]
  exact hring _ _ _ _ _ _ _ _ _ _ _ _ _ (hQeq y₁) (hQeq y₂)

/-- Evaluating `cauchyLoewnerH1` on a shifted Lagrange specialization `{u, v, w}` yields a nonzero
univariate polynomial whenever `α` is injective. -/
private theorem aeval_cauchyLoewnerH1_shifted_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {α : Fin n → R} (hα : Function.Injective α) (φ : Fin n → R[X])
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hφ : ∀ r : Fin n, r ∈ ({u, v, w} : Finset (Fin n)) →
      φ r = Polynomial.C ((lagrangeBasis α r).eval (α u)) + lagrangeBasis α r) :
    MvPolynomial.aeval φ (cauchyLoewnerH1 (α u) (α v) (α w) u v w) ≠ 0 := by
  have heq := aeval_cauchyLoewnerH1_two_spikes α φ huv huw hvw (Polynomial.C (α u)) Polynomial.X
    1 1 fun r hr => by simp [hφ r hr, aeval_C_eq_C_eval]
  simp only [Polynomial.algebraMap_eq, one_mul] at heq
  rw [heq]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.2 fun r hr => by
      rw [← map_sub, ne_eq, Polynomial.C_eq_zero]
      exact sub_ne_zero.2 fun h => (Finset.mem_filter.1 hr).2.1 (hα h).symm
  · exact Finset.prod_ne_zero_iff.2 fun r _ => Polynomial.X_sub_C_ne_zero (α r)
  · exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 fun h => huv (hα (Polynomial.C_inj.1 h)))
      (sub_ne_zero.2 fun h => hvw (hα (Polynomial.C_inj.1 h))))
      (sub_ne_zero.2 fun h => huw.symm (hα (Polynomial.C_inj.1 h)))
  · exact pow_ne_zero 2 fun h => Polynomial.X_sub_C_ne_zero (α u) (by linear_combination -h)

/-- `twoSumSeparator hn α` is hit by the `3`-spike generator `svGen α 3` over any integral domain
whenever `α` is injective. -/
theorem twoSumSeparator_hit_svGen_three {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 6 ≤ n)
    {α : Fin n → R} (hα : Function.Injective α) :
    MvPolynomial.aeval (svGen α 3) (twoSumSeparator hn α) ≠ 0 := by
  let f : Fin 6 → Fin n := fun k => ⟨k.val, by omega⟩
  have hf (a b : Fin 6) (h : a ≠ b) : f a ≠ f b := Fin.ne_of_val_ne (by simpa [Fin.ext_iff] using h)
  let ψ : MvPolynomial (Fin 3 ⊕ Fin 3) R →ₐ[R] R[X] := MvPolynomial.aeval fun
    | Sum.inl 0 => Polynomial.C (α (f 0))
    | Sum.inl 1 => Polynomial.C (α (f 3))
    | Sum.inl 2 => Polynomial.X
    | Sum.inr _ => 1
  let φ : Fin n → R[X] := fun r => ψ (svGen α 3 r)
  have hφ (r : Fin n) : φ r = Polynomial.C ((lagrangeBasis α r).eval (α (f 0))) +
      Polynomial.C ((lagrangeBasis α r).eval (α (f 3))) + lagrangeBasis α r := by
    simp only [φ, svGen, Fin.sum_univ_three, map_add, map_mul, ← Polynomial.aeval_algHom_apply ψ]
    simp only [ψ, aeval_X, one_mul, Polynomial.aeval_X_left_apply, aeval_C_eq_C_eval]
  have hev (a b : Fin 6) (h : a ≠ b) : (lagrangeBasis α (f a)).eval (α (f b)) = 0 :=
    lagrangeBasis_eval_ne α (hf a b h).symm
  intro hzero
  have h0 : MvPolynomial.aeval φ (twoSumSeparator hn α) = 0 := by
    have hψ := congrArg ψ hzero
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at hψ
    exact hψ
  have hterm2 : MvPolynomial.aeval φ (cauchyLoewnerH1 (α (f 2)) (α (f 4))
      (α (f 5)) (f 2) (f 4) (f 5)) = 0 := by
    simpa using aeval_cauchyLoewnerH1_two_spikes α φ (hf 2 4 (by decide)) (hf 2 5 (by decide))
      (hf 4 5 (by decide)) Polynomial.X 0 1 0 (by simp (discharger := decide) [hφ, hev])
  have hf1 : MvPolynomial.aeval φ
      (cauchyLoewnerH1 (α (f 0)) (α (f 1)) (α (f 2)) (f 0) (f 1) (f 2)) ≠ 0 :=
    aeval_cauchyLoewnerH1_shifted_ne_zero hα φ (hf 0 1 (by decide)) (hf 0 2 (by decide))
      (hf 1 2 (by decide)) (by simp (discharger := decide) [hφ, hev])
  have hf2 : MvPolynomial.aeval φ
      (cauchyLoewnerH1 (α (f 3)) (α (f 4)) (α (f 5)) (f 3) (f 4) (f 5)) ≠ 0 :=
    aeval_cauchyLoewnerH1_shifted_ne_zero hα φ (hf 3 4 (by decide)) (hf 3 5 (by decide))
      (hf 4 5 (by decide)) (by simp (discharger := decide) [hφ, hev])
  rw [twoSumSeparator] at h0
  simp only [map_sub, map_mul, aeval_C, Polynomial.algebraMap_eq] at h0
  change _ * MvPolynomial.aeval φ
      (cauchyLoewnerH1 (α (f 0)) (α (f 1)) (α (f 2)) (f 0) (f 1) (f 2)) *
      MvPolynomial.aeval φ
      (cauchyLoewnerH1 (α (f 3)) (α (f 4)) (α (f 5)) (f 3) (f 4) (f 5)) -
    _ * _ * MvPolynomial.aeval φ
      (cauchyLoewnerH1 (α (f 2)) (α (f 4)) (α (f 5)) (f 2) (f 4) (f 5)) = 0 at h0
  rw [hterm2, mul_zero, sub_zero] at h0
  refine absurd h0 (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hf1) hf2) <;>
    exact Polynomial.C_ne_zero.2 (vandermondeDelta_ne_zero (hα.ne (Fin.ne_of_val_ne (by simp)))
      (hα.ne (Fin.ne_of_val_ne (by simp))) (hα.ne (Fin.ne_of_val_ne (by simp))))

/-- Base-field descent for `twoSumSeparator`: when `α = algebraMap F E ∘ α₀` takes values in `F`
(injectively on `Fin n`), `twoSumSeparator hn α₀ ∈ F[x]` vanishes on `svGen α 2` and is hit by
`svGen α 3`. -/
theorem twoSumSeparator_base_vanishes_svGen_two_and_hit_three {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (hn : 6 ≤ n) {α₀ : Fin n → F} (hα₀ : Function.Injective α₀) :
    MvPolynomial.aeval (svGen (fun r => algebraMap F E (α₀ r)) 2)
      (MvPolynomial.map (algebraMap F E) (twoSumSeparator hn α₀)) = 0 ∧
    MvPolynomial.aeval (svGen (fun r => algebraMap F E (α₀ r)) 3)
      (MvPolynomial.map (algebraMap F E) (twoSumSeparator hn α₀)) ≠ 0 := by
  rw [show MvPolynomial.map (algebraMap F E) (twoSumSeparator hn α₀) =
    twoSumSeparator hn fun r => algebraMap F E (α₀ r) by
      rw [twoSumSeparator, twoSumSeparator]
      simp [vandermondeDelta, cauchyLoewnerH1]]
  exact ⟨twoSumSeparator_vanishes_svGen_two hn _,
    twoSumSeparator_hit_svGen_three hn ((algebraMap F E).injective.comp hα₀)⟩

end Cslib.Circuits.Arithmetic.SumROABPPit
