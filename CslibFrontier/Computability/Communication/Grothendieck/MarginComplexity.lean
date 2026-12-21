/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Sam Schlesinger, Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Grothendieck.FactorNorm
import CslibFrontier.Foundations.Analysis.RealSInf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Margin Complexity and Communication Lower Bounds

Defines `Cslib.Communication.marginComplexity`, proves its symmetry and closure properties,
derives deterministic and public-coin communication upper bounds on `HasFactorNorm` and
`marginComplexity`, and establishes discrepancy, `L2Operator` spectral, Hadamard, `IP_n`, and
`GF(2)` quadratic-form lower bounds for `marginComplexity` and `PublicCoin.Solves`.

## Main definitions

- `Cslib.Communication.marginComplexity`: margin complexity `mc(f)` of a Boolean function.

## Main results

- `Cslib.Communication.Protocol.hasFactorNorm_sqrt_leafCount`
- `Cslib.Communication.PublicCoin.Solves.exists_hasFactorNorm`
- `Cslib.Communication.PublicCoin.Solves.two_mul_mul_marginComplexity_le`
- `Cslib.Communication.one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy`
- `Cslib.Communication.sqrt_card_le_marginComplexity_mul_l2_opNorm`
- `Cslib.Communication.sqrt_two_pow_le_marginComplexity_dotProduct`
- `Cslib.Communication.PublicCoin.Solves.two_mul_mul_sqrt_two_pow_le_of_dotProduct`
- `Cslib.Communication.sqrt_two_pow_cutRank_le_marginComplexity_quadForm`
-/

namespace Cslib.Communication

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Cslib
open Cslib.ForMathlib.Matrix (krivineConstant krivineConstant_pos)

public section

/-- The margin complexity `mc(f)` of a finite two-party Boolean function `f : X → Y → Bool`:
infimum of factorization bounds `B` over all matrices `F` achieving unit margin
`1 ≤ F x y * signMatrix ℝ f x y` on every input `(x, y)`. Finiteness of `X` and `Y` ensures that
the feasible set is always nonempty (`exists_unitMargin`), avoiding Lean's `Real.sInf ∅ = 0` junk
value on infinite domains. -/
-- Finiteness restricts the public domain; `sInf` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def marginComplexity {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) : ℝ :=
  sInf {B : ℝ | ∃ F : Matrix X Y ℝ,
    HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y}

theorem marginComplexity_nonneg {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    0 ≤ marginComplexity f :=
  Real.sInf_nonneg fun _ ⟨_, h, _⟩ => h.nonneg

theorem marginComplexity_le {X Y : Type*} [Finite X] [Finite Y]
    {B : ℝ} {F : Matrix X Y ℝ} {f : X → Y → Bool}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) :
    marginComplexity f ≤ B :=
  csInf_le ⟨0, fun _ ⟨_, h, _⟩ => h.nonneg⟩ ⟨F, hF, hmargin⟩

/-- Division-free margin bound: `α * marginComplexity f ≤ B` whenever `HasFactorNorm B F` and
`F` achieves margin `α` on `f` (valid uniformly for all `α : ℝ`). -/
theorem mul_marginComplexity_le_of_margin {X Y : Type*} [Finite X] [Finite Y]
    {B α : ℝ} {F : Matrix X Y ℝ} {f : X → Y → Bool} (hF : HasFactorNorm B F)
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * signMatrix ℝ f x y) :
    α * marginComplexity f ≤ B := by
  by_cases hα : 0 < α
  · have hscaled : HasFactorNorm (B / α) (α⁻¹ • F) := by
      have h := hF.smul α⁻¹
      rwa [abs_inv, abs_of_pos hα, inv_mul_eq_div] at h
    have hmc : marginComplexity f ≤ B / α := marginComplexity_le hscaled fun x y => by
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
      have hle := mul_le_mul_of_nonneg_left (hmargin x y) (inv_nonneg.mpr hα.le)
      rwa [inv_mul_cancel₀ hα.ne'] at hle
    exact mul_comm α _ ▸ (le_div_iff₀ hα).mp hmc
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hα) (marginComplexity_nonneg f)).trans
      hF.nonneg

theorem marginComplexity_le_gamma2Norm {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {F : Matrix X Y ℝ}
    (hmargin : ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) :
    marginComplexity f ≤ gamma2Norm F :=
  le_gamma2Norm fun _ hB => marginComplexity_le hB hmargin

theorem marginComplexity_le_gamma2Norm_signMatrix {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} :
    marginComplexity f ≤ gamma2Norm (signMatrix ℝ f) :=
  marginComplexity_le_gamma2Norm fun x y => by
    rw [signMatrix_apply]
    cases f x y <;> norm_num

theorem exists_unitMargin {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) :
    ∃ (B : ℝ) (F : Matrix X Y ℝ),
      HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y := by
  rcases exists_hasFactorNorm (signMatrix ℝ f) with ⟨B, hB⟩
  refine ⟨B, signMatrix ℝ f, hB, fun x y => ?_⟩
  rw [signMatrix_apply]
  cases f x y <;> norm_num

theorem marginComplexity_eq_sInf_gamma2Norm {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) :
    marginComplexity f =
      sInf {B : ℝ | ∃ F : Matrix X Y ℝ,
        B = gamma2Norm F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} := by
  have hne₂ : {B : ℝ | ∃ F : Matrix X Y ℝ,
      B = gamma2Norm F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y}.Nonempty := by
    rcases exists_unitMargin f with ⟨_, F, _, hm⟩
    exact ⟨gamma2Norm F, F, rfl, hm⟩
  have hbdd₂ : BddBelow {B : ℝ | ∃ F : Matrix X Y ℝ,
      B = gamma2Norm F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} :=
    ⟨0, fun _ ⟨F, hF, _⟩ => hF ▸ gamma2Norm_nonneg F⟩
  apply le_antisymm
  · refine le_csInf hne₂ fun B ⟨F, hF, hm⟩ => ?_
    rw [hF]
    exact marginComplexity_le_gamma2Norm hm
  · rcases exists_unitMargin f with ⟨B₀, F₀, hF₀, hm₀⟩
    refine le_csInf ⟨B₀, F₀, hF₀, hm₀⟩ fun B ⟨F, hF, hm⟩ => ?_
    exact (csInf_le hbdd₂ ⟨F, rfl, hm⟩).trans (gamma2Norm_le hF)

theorem le_marginComplexity {X Y : Type*} [Finite X] [Finite Y] {C : ℝ} {f : X → Y → Bool}
    (hC : ∀ (B : ℝ) (F : Matrix X Y ℝ), HasFactorNorm B F →
      (∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) → C ≤ B) :
    C ≤ marginComplexity f := by
  rcases exists_unitMargin f with ⟨B₀, F₀, hF₀, hm₀⟩
  exact le_csInf ⟨B₀, F₀, hF₀, hm₀⟩ fun B ⟨F, hF, hm⟩ => hC B F hF hm

/-- Scaling lower bound into `marginComplexity f`: if every factorization `F` achieving unit
margin on `f` with bound `B` obeys `a ≤ B * c`, then `a ≤ marginComplexity f * c`. -/
theorem le_marginComplexity_mul {X Y : Type*} [Finite X] [Finite Y] {a c : ℝ}
    (f : X → Y → Bool)
    (h : ∀ (B : ℝ) (F : Matrix X Y ℝ), HasFactorNorm B F →
      (∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y) → a ≤ B * c) :
    a ≤ marginComplexity f * c := by
  rcases exists_unitMargin f with ⟨B₀, F₀, hF₀, hm₀⟩
  rcases le_or_gt 0 c with hc | hc
  · rw [marginComplexity]
    refine le_sInf_mul ?_ hc fun B ⟨F, hF, hm⟩ => h B F hF hm
    exact ⟨B₀, F₀, hF₀, hm₀⟩
  · exact (h B₀ F₀ hF₀ hm₀).trans
      (mul_le_mul_of_nonpos_right (marginComplexity_le hF₀ hm₀) hc.le)

theorem one_le_marginComplexity {X Y : Type*} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} :
    1 ≤ marginComplexity f := by
  refine le_marginComplexity fun B F hF hm => ?_
  rcases ‹Nonempty X› with ⟨x⟩
  rcases ‹Nonempty Y› with ⟨y⟩
  have hs : |signMatrix ℝ f x y| = 1 := by
    rw [signMatrix_apply]
    cases f x y <;> norm_num
  have hle : F x y * signMatrix ℝ f x y ≤ |F x y| := by
    calc F x y * signMatrix ℝ f x y
        ≤ |F x y * signMatrix ℝ f x y| := le_abs_self _
      _ = |F x y| * |signMatrix ℝ f x y| := abs_mul _ _
      _ = |F x y| := by rw [hs, mul_one]
  exact (hm x y).trans (hle.trans (hF.abs_apply_le x y))

theorem marginComplexity_swap {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    marginComplexity (fun y x => f x y) = marginComplexity f := by
  have hset :
      {B : ℝ | ∃ F : Matrix Y X ℝ,
        HasFactorNorm B F ∧ ∀ (y : Y) (x : X), 1 ≤ F y x * signMatrix ℝ (fun y x => f x y) y x} =
      {B : ℝ | ∃ F : Matrix X Y ℝ,
        HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} := by
    ext B
    constructor
    · rintro ⟨F, hF, hm⟩
      exact ⟨Fᵀ, hF.transpose, fun x y => by
        rw [Matrix.transpose_apply]
        simpa only [signMatrix_apply] using hm y x⟩
    · rintro ⟨F, hF, hm⟩
      exact ⟨Fᵀ, hF.transpose, fun y x => by
        rw [Matrix.transpose_apply]
        simpa only [signMatrix_apply] using hm x y⟩
  simp only [marginComplexity, hset]

theorem marginComplexity_not {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    marginComplexity (fun x y => !(f x y)) = marginComplexity f := by
  have hsign : ∀ (x : X) (y : Y),
      signMatrix ℝ (fun x y => !(f x y)) x y = -signMatrix ℝ f x y := fun x y => by
    simp only [signMatrix_apply]
    cases f x y <;> norm_num
  have hset :
      {B : ℝ | ∃ F : Matrix X Y ℝ,
        HasFactorNorm B F ∧
          ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ (fun x y => !(f x y)) x y} =
      {B : ℝ | ∃ F : Matrix X Y ℝ,
        HasFactorNorm B F ∧ ∀ (x : X) (y : Y), 1 ≤ F x y * signMatrix ℝ f x y} := by
    ext B
    constructor
    · rintro ⟨F, hF, hm⟩
      refine ⟨-F, hF.neg, fun x y => ?_⟩
      have h := hm x y
      rw [hsign] at h
      simpa only [Matrix.neg_apply, neg_mul, mul_neg, neg_neg] using h
    · rintro ⟨F, hF, hm⟩
      refine ⟨-F, hF.neg, fun x y => ?_⟩
      rw [hsign, Matrix.neg_apply, neg_mul, mul_neg, neg_neg]
      exact hm x y
  simp only [marginComplexity, hset]

theorem marginComplexity_comp_le {X Y X' Y' : Type*} [Finite X] [Finite Y] [Finite X'] [Finite Y']
    {f : X → Y → Bool} (g : X' → X) (k : Y' → Y) :
    marginComplexity (fun x y => f (g x) (k y)) ≤ marginComplexity f :=
  le_marginComplexity fun _ _ hF hm =>
    marginComplexity_le (hF.submatrix g k) fun x y => by
      simpa only [Matrix.submatrix_apply, signMatrix_apply] using hm (g x) (k y)


/-! ### Deterministic and Public-Coin Communication Upper Bounds -/

/-- Every deterministic Boolean communication protocol `p` has factorization norm at most
`√(p.leafCount)`. -/
theorem Protocol.hasFactorNorm_sqrt_leafCount {X Y : Type*} (p : Protocol X Y Bool) :
    HasFactorNorm (Real.sqrt (p.leafCount : ℝ)) (signMatrix ℝ p.run) := by
  induction p with
  | output b =>
    have hM : Matrix.of (fun (_ : X) (_ : Y) => if b then (-1 : ℝ) else 1) =
        signMatrix ℝ (Protocol.output b).run := by
      ext x y
      cases b <;> simp [signMatrix_apply, Protocol.run_output]
    have hc : |(if b then (-1 : ℝ) else 1)| = 1 := by cases b <;> norm_num
    simpa only [Protocol.leafCount_output, Nat.cast_one, Real.sqrt_one, hc, hM] using
      HasFactorNorm.const (X := X) (Y := Y) (if b then (-1 : ℝ) else 1)
  | alice send p₀ p₁ ih₀ ih₁ =>
    have hM : signMatrix ℝ (Protocol.alice send p₀ p₁).run =
        Matrix.of fun x y =>
          if send x then signMatrix ℝ p₁.run x y else signMatrix ℝ p₀.run x y := by
      ext x y
      cases h : send x <;> simp [signMatrix_apply, Protocol.run_alice, h]
    rw [Protocol.leafCount_alice, hM, Nat.cast_add]
    simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using HasFactorNorm.rowBranch send ih₀ ih₁
  | bob send p₀ p₁ ih₀ ih₁ =>
    have hM : (signMatrix ℝ (Protocol.bob send p₀ p₁).run)ᵀ =
        Matrix.of fun y x =>
          if send y then (signMatrix ℝ p₁.run)ᵀ y x else (signMatrix ℝ p₀.run)ᵀ y x := by
      ext y x
      cases h : send y <;> simp [signMatrix_apply, Protocol.run_bob, h]
    rw [Protocol.leafCount_bob, ← Matrix.transpose_transpose (signMatrix ℝ _), hM, Nat.cast_add]
    simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using
      (HasFactorNorm.rowBranch send ih₀.transpose ih₁.transpose).transpose

/-- Depth-based factorization norm upper bound for a deterministic Boolean protocol. -/
theorem Protocol.hasFactorNorm_sqrt_two_pow_depth {X Y : Type*} (p : Protocol X Y Bool) :
    HasFactorNorm (Real.sqrt ((2 : ℝ) ^ p.depth)) (signMatrix ℝ p.run) := by
  refine (Protocol.hasFactorNorm_sqrt_leafCount p).mono (Real.sqrt_le_sqrt ?_)
  have hle : (p.leafCount : ℝ) ≤ ((2 ^ p.depth : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Protocol.leafCount_le_two_pow_depth p)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle

/-- Every deterministic Boolean protocol `p` satisfies
`γ₂(signMatrix ℝ p.run) ≤ √(p.leafCount)`. -/
theorem Protocol.gamma2Norm_signMatrix_le_sqrt_leafCount {X Y : Type*} [Finite X] [Finite Y]
    (p : Protocol X Y Bool) :
    gamma2Norm (signMatrix ℝ p.run) ≤ Real.sqrt (p.leafCount : ℝ) :=
  gamma2Norm_le (Protocol.hasFactorNorm_sqrt_leafCount p)


/-- Finite convex combination closure of `HasFactorNorm` at a uniform bound `B ≥ 0`. -/
private theorem hasFactorNorm_fintype_convexCombo {ι X Y : Type*} [Fintype ι]
    {w : ι → ℝ} {F : ι → Matrix X Y ℝ} {B : ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hF : ∀ i, w i ≠ 0 → HasFactorNorm B (F i)) :
    HasFactorNorm B (fun x y => ∑ i, w i * F i x y) := by
  have hterm : ∀ i ∈ Finset.univ, HasFactorNorm (w i * B) (w i • F i) := fun i _ => by
    by_cases hwi : w i = 0
    · simpa only [hwi, zero_mul, zero_smul] using HasFactorNorm.zero
    · simpa only [abs_of_nonneg (hw_nonneg i)] using (hF i hwi).smul (w i)
  have hsum := HasFactorNorm.finset_sum Finset.univ (fun i => w i * B) (fun i => w i • F i) hterm
  have hBsum : ∑ i : ι, w i * B = B := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hFsum : ∑ i : ι, w i • F i = fun x y => ∑ i, w i * F i x y := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rwa [hBsum, hFsum] at hsum

/-- Pushing a `PublicCoin` protocol forward along `Protocol.run` preserves error mass. -/
private theorem map_run_error_sum {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (μ : PublicCoin X Y Bool) (f : X → Y → Bool) (x : X) (y : Y) :
    (∑ g ∈ Finset.univ.filter (fun g : X → Y → Bool => f x y ≠ g x y),
        (PMF.map Protocol.run μ g).toReal) =
      μ.errorProb (fun x y b => f x y = b) x y := by
  let s : Finset (X → Y → Bool) := Finset.univ.filter (fun g : X → Y → Bool => f x y ≠ g x y)
  have hne_top : ∀ g ∈ s, PMF.map Protocol.run μ g ≠ ⊤ := fun g _ => PMF.apply_ne_top _ g
  rw [← ENNReal.toReal_sum hne_top]
  congr 1
  simp only [PMF.map_apply]
  have hswap : ∀ (t : Finset (X → Y → Bool)) (F : (X → Y → Bool) → Protocol X Y Bool → ENNReal),
      (∑ g ∈ t, ∑' p : Protocol X Y Bool, F g p) =
        ∑' p : Protocol X Y Bool, ∑ g ∈ t, F g p := by
    intro t F
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, tsum_zero]
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, ih, ← Summable.tsum_add
        CompleteLattice.summable CompleteLattice.summable]
      exact tsum_congr fun p => (Finset.sum_insert (f := fun g => F g p) hat).symm
  rw [hswap s, PMF.toOuterMeasure_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p.run ∈ s
  · have hmem : p ∈ {p : Protocol X Y Bool | ¬ f x y = p.run x y} := by
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using hp
    rw [Set.indicator_of_mem hmem]
    refine (Finset.sum_eq_single p.run (fun g _ hne => by simp only [hne, ↓reduceIte])
      (fun h => absurd hp h)).trans (by simp only [↓reduceIte])
  · have hnotmem : p ∉ {p : Protocol X Y Bool | ¬ f x y = p.run x y} := by
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using hp
    rw [Set.indicator_of_notMem hnotmem]
    exact Finset.sum_eq_zero fun g hg => by
      have hne : g ≠ p.run := fun heq => hp (heq ▸ hg)
      simp only [hne, ↓reduceIte]

/-- Correlation identity expressing the signed expectation of a randomized protocol's output as
`1 - 2 * errorProb`. -/
private theorem sum_map_run_signMatrix_mul_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (μ : PublicCoin X Y Bool) (f : X → Y → Bool) (x : X) (y : Y) :
    (∑ g : X → Y → Bool, (PMF.map Protocol.run μ g).toReal * signMatrix ℝ g x y) *
        signMatrix ℝ f x y =
      1 - 2 * μ.errorProb (fun x y b => f x y = b) x y := by
  let w : (X → Y → Bool) → ℝ := fun g => (PMF.map Protocol.run μ g).toReal
  have hw_sum : ∑ g : X → Y → Bool, w g = 1 := Cslib.Probability.PMF.sum_toReal _
  have hsign_prod : ∀ g : X → Y → Bool,
      signMatrix ℝ g x y * signMatrix ℝ f x y = if f x y = g x y then (1 : ℝ) else -1 :=
    fun g => by simp only [signMatrix_apply]; cases f x y <;> cases g x y <;> norm_num
  rw [Finset.sum_mul]
  have hterm :
      (∑ g : X → Y → Bool, w g * signMatrix ℝ g x y * signMatrix ℝ f x y) =
        ∑ g : X → Y → Bool, (w g - if f x y ≠ g x y then 2 * w g else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_assoc, hsign_prod g]
    by_cases hfg : f x y = g x y
    · simp only [hfg, ↓reduceIte, ne_eq, not_true_eq_false, mul_one, sub_zero]
    · simp only [hfg, ↓reduceIte, ne_eq, not_false_eq_true]
      ring
  rw [hterm, Finset.sum_sub_distrib, hw_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum, map_run_error_sum]

/-- Every depth-`≤ c` public-coin protocol solving `f : X → Y → Bool` with error `≤ 1 / 2 - γ`
on finite domains `X, Y` produces a matrix `F` with factorization norm `≤ √(2 ^ c)` and
pointwise sign margin `2 * γ` on `f`. -/
theorem PublicCoin.Solves.exists_hasFactorNorm {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    ∃ F : Matrix X Y ℝ,
      HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c)) F ∧
      ∀ (x : X) (y : Y), 2 * γ ≤ F x y * signMatrix ℝ f x y := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let ν : PMF (X → Y → Bool) := PMF.map Protocol.run μ
  refine ⟨fun x y => ∑ g : X → Y → Bool, (ν g).toReal * signMatrix ℝ g x y, ?_, ?_⟩
  · refine hasFactorNorm_fintype_convexCombo
      (fun _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal ν) ?_
    intro g hwg
    have hg_supp : g ∈ ν.support := (PMF.mem_support_iff ν g).mpr fun h0 =>
      hwg (by simp only [h0, ENNReal.toReal_zero])
    obtain ⟨p, hp_supp, hp_run⟩ := (PMF.mem_support_map_iff Protocol.run μ g).mp hg_supp
    have hp_depth : p.depth ≤ c := Nat.cast_le.mp <|
      (le_iSup₂ (f := fun (q : Protocol X Y Bool) (_ : q ∈ μ.support) => (q.depth : ℕ∞)) p
        hp_supp).trans hdepth
    rw [← hp_run]
    exact (Protocol.hasFactorNorm_sqrt_two_pow_depth p).mono
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp_depth))
  · intro x y
    rw [sum_map_run_signMatrix_mul_eq μ f x y]
    have herr_le : μ.errorProb (fun x y b => f x y = b) x y ≤ 1 / 2 - γ :=
      hsolves x (Set.mem_univ x) y (Set.mem_univ y)
    linarith

/-- Margin-complexity lower bound for public-coin protocols: any depth-`≤ c` public-coin protocol
solving `f : X → Y → Bool` with error `≤ 1 / 2 - γ` satisfies
`2 * γ * marginComplexity f ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.two_mul_mul_marginComplexity_le {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * marginComplexity f ≤ Real.sqrt ((2 : ℝ) ^ c) := by
  obtain ⟨F, hF, hmargin⟩ := PublicCoin.Solves.exists_hasFactorNorm hsolves hdepth
  exact mul_marginComplexity_le_of_margin hF hmargin


/-- **Discrepancy–Margin Complexity Lower Bound** (following [LinialShraibman2009], combining
[Krivine1979] and [AlonNaor2006]): for every Boolean function `f : X → Y → Bool` on finite
`X, Y` and every distribution `ν : PMF (X × Y)`,
`1 ≤ 4 * krivineConstant * marginComplexity f * discrepancy ν f`. -/
theorem one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    1 ≤ 4 * krivineConstant * marginComplexity f * discrepancy ν f := by
  calc 1 ≤ marginComplexity f * (4 * krivineConstant * discrepancy ν f) :=
        le_marginComplexity_mul f fun B F hF hm =>
          (margin_le_four_mul_krivineConstant_mul_discrepancy ν f F B 1 hF hm).trans_eq
            (by ring)
    _ = 4 * krivineConstant * marginComplexity f * discrepancy ν f := by ring

/-- Inverse form of Linial–Shraibman:
`1 / (4 * krivineConstant * discrepancy ν f) ≤ marginComplexity f`. -/
theorem inv_four_mul_krivineConstant_mul_discrepancy_le_marginComplexity
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    1 / (4 * krivineConstant * discrepancy ν f) ≤ marginComplexity f := by
  have hK : 0 < krivineConstant := krivineConstant_pos
  have h1 := one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy ν f
  have hdisc : 0 < discrepancy ν f := by
    rcases eq_or_lt_of_le (discrepancy_nonneg (ν := ν) (f := f)) with h0 | hpos
    · rw [← h0, mul_zero] at h1
      linarith
    · exact hpos
  have hc_pos : 0 < 4 * krivineConstant * discrepancy ν f := by positivity
  rw [div_le_iff₀ hc_pos]
  linarith


/-- `marginComplexity` spectral lower bound (`L2Operator` norm):
`√(|X| * |Y|) ≤ marginComplexity f * ‖signMatrix ℝ f‖`. -/
theorem sqrt_card_le_marginComplexity_mul_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      marginComplexity f * ‖signMatrix ℝ f‖ :=
  le_marginComplexity_mul f fun _ _ hF hm => by
    simpa only [one_mul] using hF.mul_sqrt_card_le_l2_opNorm hm


/-- One-sided `marginComplexity` lower bound for any Boolean function with a Hadamard sign matrix:
`√|X| ≤ marginComplexity f`. -/
theorem sqrt_card_le_marginComplexity_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {f : X → X → Bool} (hH : (signMatrix ℝ f).IsHadamard) :
    Real.sqrt (Fintype.card X : ℝ) ≤ marginComplexity f := by
  refine le_marginComplexity fun _ _ hF hm => ?_
  simpa only [one_mul] using hF.mul_sqrt_card_le_of_isHadamard hH hm


/-- One-sided `marginComplexity` lower bound for canonical mod-2 inner product `IP_n`:
`√(2 ^ |ι|) ≤ marginComplexity (fun x y => x ⬝ᵥ y)`. -/
theorem sqrt_two_pow_le_marginComplexity_dotProduct {ι : Type*} [Fintype ι] :
    Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤
      marginComplexity (fun x y : ι → Bool => x ⬝ᵥ y) := by
  refine le_marginComplexity fun _ _ hF hm => ?_
  simpa only [one_mul] using hF.mul_sqrt_two_pow_le_of_dotProduct hm


/-- Public-coin randomized communication lower bound for `IP_n` (`dotProduct`):
any depth-`≤ c` public-coin protocol solving `x ⬝ᵥ y` with error `≤ 1 / 2 - γ` satisfies
`2 * γ * √(2 ^ |ι|) ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.two_mul_mul_sqrt_two_pow_le_of_dotProduct {ι : Type*} [Fintype ι]
    {μ : PublicCoin (ι → Bool) (ι → Bool) Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun x y b => (x ⬝ᵥ y) = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ Real.sqrt ((2 : ℝ) ^ c) := by
  obtain ⟨F, hF, hmargin⟩ := PublicCoin.Solves.exists_hasFactorNorm hsolves hdepth
  exact hF.mul_sqrt_two_pow_le_of_dotProduct hmargin


open scoped Classical in
/-- One-sided `marginComplexity` lower bound for `BitString.quadForm Q` across cut `(X, Xᶜ)`:
`√(2 ^ (Q + Qᵀ).cutRank X) ≤ marginComplexity fQ`. -/
theorem sqrt_two_pow_cutRank_le_marginComplexity_quadForm {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) :
    Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤
      marginComplexity (fun (a : ↥X → Bool) (b : ↥Xᶜ → Bool) =>
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b))) := by
  refine le_marginComplexity fun _ _ hF hm => ?_
  simpa only [one_mul] using hF.mul_sqrt_two_pow_cutRank_le_of_quadForm Q X hm

open scoped Classical in
/-- Public-coin randomized communication lower bound for `BitString.quadForm Q` across cut
`(X, Xᶜ)`: `2 * γ * √(2 ^ (Q + Qᵀ).cutRank X) ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.two_mul_mul_sqrt_two_pow_cutRank_le_of_quadForm {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    {μ : PublicCoin (↥X → Bool) (↥Xᶜ → Bool) Bool} {γ : ℝ} {c : ℕ}
    (hsolves : μ.Solves (1 / 2 - γ) (fun a b out =>
      BitString.quadForm Q
        ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a, b)) = out)
      Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤ Real.sqrt ((2 : ℝ) ^ c) := by
  obtain ⟨F, hF, hmargin⟩ := PublicCoin.Solves.exists_hasFactorNorm hsolves hdepth
  exact hF.mul_sqrt_two_pow_cutRank_le_of_quadForm Q X hmargin


end

end Cslib.Communication
