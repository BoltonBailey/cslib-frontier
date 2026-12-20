/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
public import CslibFrontier.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Swap walks, local spectral expansion, and up-down sampling on weighted HDXs

Formalization of two-sided local spectral expansion, the sharp double-inductive swap-walk spectral
bound, the expander mixing lemma for swap walks, and the inclusion-sampling up-down operator
variance bound on finite weighted pure simplicial complexes.

## Main definitions

* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk`: the disjoint swap-walk operator
  `(S_{a,b} f)(s) = ∑_{t ∈ X_s(b)} μ_{s, b}(t) * f(t)` mapping `L²(X(b), μ_b)` to `L²(X(a), μ_a)`.
* `Cslib.HighDimExpander.WeightedPureComplex.IsTwoSidedHDX`: predicate requiring every link
  `1`-skeleton non-lazy walk `A_τ = S_{1,1}^{(X_τ)}` (`|τ| + 2 ≤ d`) to have squared operator
  norm at most `λ²` on functions orthogonal to the constants.
* `Cslib.HighDimExpander.WeightedPureComplex.upOp`: the inclusion averaging operator `U_{a→m}`.
* `Cslib.HighDimExpander.WeightedPureComplex.downOp`: the adjoint conditional-expectation
  operator `D_{m→a}`.

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_adjoint`: `S_{a,b}* = S_{b,a}`.
* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_normSq_le_sharp`: sharp double-inductive
  bound `‖S_{a,b} f‖² ≤ (1 - (1 - λ²)^(a * b)) * ‖f‖²` for `f ⊥ 1` and `λ ∈ [0, 1]`.
* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_normSq_le`: bound
  `‖S_{a,b} f‖² ≤ a * b * λ² * ‖f‖²` for all `λ ≥ 0` and `f ⊥ 1`.
* `Cslib.HighDimExpander.WeightedPureComplex.swapWalk_expander_mixing`: two-level expander mixing
  lemma `|⟨1_A, S_{a,b} 1_B⟩ - μ_a(A) μ_b(B)| ≤ √(ab) λ √(p(1-p) q(1-q))`.
* `Cslib.HighDimExpander.WeightedPureComplex.upOp_adjoint_downOp`: `U_{a→m}* = D_{m→a}`.
* `Cslib.HighDimExpander.WeightedPureComplex.upOp_normSq_le`:
  `‖U_{a→m} ψ‖² ≤ (a²/m + aλ) ‖ψ‖²` for `ψ ⊥ 1`.
* `Cslib.HighDimExpander.WeightedPureComplex.downOp_normSq_le`:
  `‖D_{m→a} f‖² ≤ (a²/m + aλ) ‖f‖²` for `f ⊥ 1`.
* `Cslib.HighDimExpander.WeightedPureComplex.downOp_variance_indicator_le`: inclusion-sampling
  variance bound `Var_{u ∼ μ_a}(D_{m→a} 1_A) ≤ (a²/m + aλ) * p * (1 - p) ≤ (a²/m + aλ) * p`.
-/

@[expose] public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ}

/-- The disjoint swap-walk operator `S_{a,b}` sending `f : Finset α → ℝ` on `X(b)` to
`(S_{a,b} f)(s) = ∑_{t ∈ X_s(b)} μ_{s, b}(t) * f(t)` on `X(a)`. -/
noncomputable def swapWalk (W : WeightedPureComplex α d) (a b : ℕ)
    (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ t ∈ W.complex.linkLevel s b, W.condWeight a s b t * f t

/-- Linearity of `swapWalk` under addition. -/
theorem swapWalk_add (W : WeightedPureComplex α d) (a b : ℕ) (f g : Finset α → ℝ)
    (s : Finset α) :
    W.swapWalk a b (fun t => f t + g t) s = W.swapWalk a b f s + W.swapWalk a b g s := by
  simp only [swapWalk, mul_add, sum_add_distrib]

/-- Linearity of `swapWalk` under subtraction. -/
theorem swapWalk_sub (W : WeightedPureComplex α d) (a b : ℕ) (f g : Finset α → ℝ)
    (s : Finset α) :
    W.swapWalk a b (fun t => f t - g t) s = W.swapWalk a b f s - W.swapWalk a b g s := by
  simp only [swapWalk, mul_sub, sum_sub_distrib]

/-- Action of `swapWalk` on constant functions (`s ∈ X(a)`). -/
theorem swapWalk_const (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    (c : ℝ) {s : Finset α} (hs : s ∈ W.complex.level a) :
    W.swapWalk a b (fun _ => c) s = c := by
  unfold swapWalk
  rw [← sum_mul, W.sum_condWeight_eq_one hab hs, one_mul]

private theorem wdot_swapWalk_expand (W : WeightedPureComplex α d) (a b : ℕ)
    (h f : Finset α → ℝ) :
    wdot (W.complex.level a) (W.weight a) h (W.swapWalk a b f) =
      ∑ s ∈ W.complex.level a, ∑ t ∈ W.complex.level b,
        if t ∈ W.complex.linkLevel s b then
          W.weight a s * W.condWeight a s b t * (h s * f t) else 0 := by
  unfold wdot swapWalk
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (W.complex.linkLevel_subset_level s b), mul_sum, mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- Adjointness of swap-walk operators: `⟨h, S_{a,b} f⟩_a = ⟨S_{b,a} h, f⟩_b`. -/
theorem swapWalk_adjoint (W : WeightedPureComplex α d) (a b : ℕ) (h f : Finset α → ℝ) :
    wdot (W.complex.level a) (W.weight a) h (W.swapWalk a b f) =
      wdot (W.complex.level b) (W.weight b) (W.swapWalk b a h) f := by
  rw [W.wdot_swapWalk_expand a b h f, wdot_comm, W.wdot_swapWalk_expand b a f h, sum_comm]
  refine sum_congr rfl fun t ht => sum_congr rfl fun s hs => ?_
  by_cases hmem : t ∈ W.complex.linkLevel s b
  · simp only [hmem, (PureComplex.mem_linkLevel_comm hs ht).mp hmem, ↓reduceIte,
      W.condWeight_symm hs hmem, mul_comm (f t) (h s)]
  · simp only [hmem, (PureComplex.mem_linkLevel_comm hs ht).not.mp hmem, ↓reduceIte]

/-- Swap walk preserves weighted mean. -/
theorem swapWalk_mean (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    (f : Finset α → ℝ) :
    wmean (W.complex.level a) (W.weight a) (W.swapWalk a b f) =
      wmean (W.complex.level b) (W.weight b) f := by
  rw [← wdot_one_left, W.swapWalk_adjoint]
  exact sum_congr rfl fun t ht => by rw [W.swapWalk_const (by omega) 1 ht, one_mul]

/-- `swapWalk` is an `L²` contraction: `‖S_{a,b} f‖² ≤ ‖f‖²`. -/
theorem swapWalk_normSq_le_self (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    (f : Finset α → ℝ) :
    wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
      wnormSq (W.complex.level b) (W.weight b) f := by
  calc wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f)
      ≤ ∑ s ∈ W.complex.level a, W.weight a s *
          ∑ t ∈ W.complex.linkLevel s b, W.condWeight a s b t * f t ^ 2 :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
          (sq_wmean_le_wnormSq (fun t _ => W.condWeight_nonneg a s b t)
            (W.sum_condWeight_eq_one hab hs) f) (W.weight_nonneg a s)
    _ = wnormSq (W.complex.level b) (W.weight b) f :=
        W.sum_marginal_link hab (fun t => f t ^ 2)

private theorem normSq_le_of_adjoint_bound (W : WeightedPureComplex α d) {a b : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {g h T : Finset α → ℝ}
    (hself : wnormSq (W.complex.level b) (W.weight b) g =
      wdot (W.complex.level a) (W.weight a) h T)
    (hT : wnormSq (W.complex.level a) (W.weight a) T ≤
      c * wnormSq (W.complex.level b) (W.weight b) g) :
    wnormSq (W.complex.level b) (W.weight b) g ≤
      c * wnormSq (W.complex.level a) (W.weight a) h := by
  have hgnn := wnormSq_nonneg (S := W.complex.level b) (fun t _ => W.weight_nonneg b t) g
  have hhnn := wnormSq_nonneg (S := W.complex.level a) (fun s _ => W.weight_nonneg a s) h
  rcases hgnn.eq_or_lt with h0 | hpos
  · exact h0 ▸ mul_nonneg hc hhnn
  · have hcs := hself ▸ sq_wdot_le (S := W.complex.level a) (fun s _ => W.weight_nonneg a s) h T
    nlinarith [mul_le_mul_of_nonneg_left hT hhnn]

/-- Elementary `L²` adjoint norm duality for `swapWalk`: bounding `‖S_{a,b}|_{1⊥}‖² ≤ c`
implies the identical bound `‖S_{b,a}|_{1⊥}‖² ≤ c`. -/
theorem swapWalk_normSq_dual (W : WeightedPureComplex α d) {a b : ℕ} (hab : a + b ≤ d)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ f : Finset α → ℝ, wmean (W.complex.level b) (W.weight b) f = 0 →
      wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
        c * wnormSq (W.complex.level b) (W.weight b) f)
    {h : Finset α → ℝ} (hh : wmean (W.complex.level a) (W.weight a) h = 0) :
    wnormSq (W.complex.level b) (W.weight b) (W.swapWalk b a h) ≤
      c * wnormSq (W.complex.level a) (W.weight a) h :=
  W.normSq_le_of_adjoint_bound hc
    (by rw [← wdot_self, wdot_comm, ← W.swapWalk_adjoint a b h])
    (hbound _ ((W.swapWalk_mean (by omega) h).trans hh))

/-- Compatibility of `swapWalk` on a link `W.link r τ hτ` with `W.swapWalk` at `τ ∪ η`. -/
theorem link_swapWalk_eq (W : WeightedPureComplex α d) {r t u : ℕ} (hrtu : r + t + u ≤ d)
    {τ η : Finset α} (hτ : τ ∈ W.complex.level r) (hη : η ∈ W.complex.linkLevel τ t)
    (f : Finset α → ℝ) :
    (W.link r τ hτ).swapWalk t u f η = W.swapWalk (r + t) u f (τ ∪ η) := by
  unfold swapWalk
  rw [show (W.link r τ hτ).complex.linkLevel η u = W.complex.linkLevel (τ ∪ η) u from
    W.complex.link_linkLevel_eq hτ (mem_filter.mp hη).1 u]
  exact sum_congr rfl fun _ _ => by rw [W.link_condWeight_eq hτ hη hrtu]

/-- The link `1`-skeleton swap walk at `∅` equals `W.swapWalk 1 1`. -/
theorem link_empty_swapWalk (W : WeightedPureComplex α d) (hd : 2 ≤ d)
    (f : Finset α → ℝ) (v : Finset α) :
    let h0 : (∅ : Finset α) ∈ W.complex.level 0 :=
      PureComplex.mem_level.mpr ⟨W.complex.empty_mem, card_empty⟩
    (W.link 0 ∅ h0).swapWalk 1 1 f v = W.swapWalk 1 1 f v := by
  intro h0
  by_cases hv : v ∈ W.complex.level 1
  · simpa only [zero_add, empty_union] using
      W.link_swapWalk_eq (r := 0) (t := 1) (u := 1) (by omega) h0
        (W.complex.linkLevel_empty 1 ▸ hv) f
  · have hv' : v ∉ (W.link 0 ∅ h0).complex.level 1 := by
      change v ∉ W.complex.linkLevel ∅ 1
      rwa [W.complex.linkLevel_empty]
    simp only [swapWalk, condWeight, hv, hv', false_and, ↓reduceIte, zero_mul, sum_const_zero]

/-- Two-sided `λ`-local spectral expansion: `0 ≤ λ` and for every face `τ ∈ X.level r` with
`r + 2 ≤ d`, the non-lazy `1`-skeleton walk operator `A_τ = S_{1,1}^{(X_τ)}` satisfies
`‖A_τ f‖² ≤ λ² ‖f‖²` for every mean-zero function `f : Finset α → ℝ` on `X_τ(1)`. -/
def IsTwoSidedHDX (W : WeightedPureComplex α d) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ (r : ℕ) (τ : Finset α) (hτ : τ ∈ W.complex.level r), r + 2 ≤ d →
    ∀ f : Finset α → ℝ,
      wmean (W.complex.linkLevel τ 1) (W.condWeight r τ 1) f = 0 →
      wnormSq (W.complex.linkLevel τ 1) (W.condWeight r τ 1)
          ((W.link r τ hτ).swapWalk 1 1 f) ≤
        lam ^ 2 * wnormSq (W.complex.linkLevel τ 1) (W.condWeight r τ 1) f

/-- Equivalence between the unbundled link predicate `IsTwoSidedHDX` and `W.link` weights. -/
theorem isTwoSidedHDX_iff (W : WeightedPureComplex α d) (lam : ℝ) :
    W.IsTwoSidedHDX lam ↔
      0 ≤ lam ∧ ∀ (r : ℕ) (τ : Finset α) (hτ : τ ∈ W.complex.level r), r + 2 ≤ d →
        ∀ f : Finset α → ℝ,
          wmean ((W.link r τ hτ).complex.level 1) ((W.link r τ hτ).weight 1) f = 0 →
          wnormSq ((W.link r τ hτ).complex.level 1) ((W.link r τ hτ).weight 1)
              ((W.link r τ hτ).swapWalk 1 1 f) ≤
            lam ^ 2 *
              wnormSq ((W.link r τ hτ).complex.level 1) ((W.link r τ hτ).weight 1) f := by
  refine and_congr_right fun _ => forall₄_congr fun r τ hτ hle => forall_congr' fun f => ?_
  simp only [wmean, wnormSq, W.link_weight_eq hτ (by omega : r + 1 ≤ d)]
  rfl

/-- On `r = 0` (`τ = ∅`), `IsTwoSidedHDX` gives `‖S_{1,1} f‖² ≤ λ² ‖f‖²` for `f ⊥ 1`. -/
theorem swapWalk_one_one_normSq_le {W : WeightedPureComplex α d} {lam : ℝ}
    (hW : W.IsTwoSidedHDX lam) (hd : 2 ≤ d)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level 1) (W.weight 1) f = 0) :
    wnormSq (W.complex.level 1) (W.weight 1) (W.swapWalk 1 1 f) ≤
      lam ^ 2 * wnormSq (W.complex.level 1) (W.weight 1) f := by
  have h0 : (∅ : Finset α) ∈ W.complex.level 0 :=
    PureComplex.mem_level.mpr ⟨W.complex.empty_mem, card_empty⟩
  have hb := hW.2 0 ∅ h0 hd f (by
    simpa only [W.complex.linkLevel_empty, wmean, W.condWeight_empty] using hf)
  simp only [W.complex.linkLevel_empty, wnormSq, W.condWeight_empty] at hb
  exact (sum_congr rfl fun v _ => by rw [W.link_empty_swapWalk hd f v]).trans_le hb

/-- Link heredity: every link `W.link r τ hτ` of a two-sided `λ`-HDX is a two-sided `λ`-HDX. -/
theorem IsTwoSidedHDX.link {W : WeightedPureComplex α d} {lam : ℝ}
    (hW : W.IsTwoSidedHDX lam) {r : ℕ} {τ : Finset α} (hτ : τ ∈ W.complex.level r) :
    (W.link r τ hτ).IsTwoSidedHDX lam := by
  refine ⟨hW.1, fun t η hη hle f hf => ?_⟩
  have hr : r ≤ d := (PureComplex.mem_level.mp hτ).2 ▸
    W.complex.card_le_dim (PureComplex.mem_level.mp hτ).1
  have hτυ := W.complex.union_mem_level_of_mem_linkLevel hτ hη
  have hL : (W.link r τ hτ).complex.linkLevel η 1 = W.complex.linkLevel (τ ∪ η) 1 :=
    W.complex.link_linkLevel_eq hτ (mem_filter.mp hη).1 1
  have hwt (σ : Finset α) := W.link_condWeight_eq hτ hη (u := 1) (σ := σ) (by omega)
  have hb := hW.2 (r + t) (τ ∪ η) hτυ (by omega) f (by simpa only [← hL, wmean, hwt] using hf)
  have hwalk : ∀ v ∈ W.complex.linkLevel (τ ∪ η) 1,
      ((W.link r τ hτ).link t η hη).swapWalk 1 1 f v =
        (W.link (r + t) (τ ∪ η) hτυ).swapWalk 1 1 f v := fun v hv => by
    have hv' : v ∈ (W.link r τ hτ).complex.linkLevel η 1 := hL ▸ hv
    have hηv := (W.link r τ hτ).complex.union_mem_level_of_mem_linkLevel hη hv'
    rw [(W.link r τ hτ).link_swapWalk_eq (by omega) hη hv' f,
      W.link_swapWalk_eq (by omega) hτυ hv f,
      W.link_swapWalk_eq (r := r) (t := t + 1) (u := 1) (by omega) hτ hηv f,
      union_assoc, add_assoc]
  rw [hL]
  simpa only [wnormSq, hwt] using (sum_congr rfl fun v hv => by rw [hwalk v hv]).trans_le hb

/-- Pointwise orthogonal step estimate inside a single link `X_{s'}`. -/
private theorem swapWalk_step_pointwise (W : WeightedPureComplex α d) {a b : ℕ}
    (hab : a + 1 + b ≤ d) {β : ℝ} {s' : Finset α} (hs' : s' ∈ W.complex.level a)
    (hlink : ∀ h : Finset α → ℝ,
      wmean (W.complex.linkLevel s' b) (W.condWeight a s' b) h = 0 →
      wnormSq (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
          ((W.link a s' hs').swapWalk 1 b h) ≤
        β * wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) h)
    (g : Finset α → ℝ) :
    ∑ x ∈ W.complex.linkLevel s' 1,
        W.condWeight a s' 1 x * W.swapWalk (a + 1) b g (s' ∪ x) ^ 2 ≤
      (1 - β) * W.swapWalk a b g s' ^ 2 +
        β * ∑ t ∈ W.complex.linkLevel s' b, W.condWeight a s' b t * g t ^ 2 := by
  set c := W.swapWalk a b g s'
  set gperp : Finset α → ℝ := fun t => g t - c
  have hm1 := W.sum_condWeight_eq_one (r := a) (t := 1) (by omega) hs'
  have hmb := W.sum_condWeight_eq_one (r := a) (t := b) (by omega) hs'
  have hgp_mean : wmean (W.complex.linkLevel s' b) (W.condWeight a s' b) gperp = 0 :=
    wmean_sub_wmean hmb g
  have hsgp_mean : wmean (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
      ((W.link a s' hs').swapWalk 1 b gperp) = 0 := by
    have hm := (W.link a s' hs').swapWalk_mean (a := 1) (b := b) (by omega) gperp
    simp only [wmean, W.link_weight_eq hs' (by omega : a + 1 ≤ d),
      W.link_weight_eq hs' (by omega : a + b ≤ d)] at hm
    exact hm.trans hgp_mean
  have hlhs : ∑ x ∈ W.complex.linkLevel s' 1,
        W.condWeight a s' 1 x * W.swapWalk (a + 1) b g (s' ∪ x) ^ 2 =
      c ^ 2 + wnormSq (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
        ((W.link a s' hs').swapWalk 1 b gperp) := by
    rw [← wnormSq_add_const hm1 hsgp_mean c]
    refine sum_congr rfl fun x hx => ?_
    rw [← W.link_swapWalk_eq (by omega) hs' hx g]
    have hlin := (W.link a s' hs').swapWalk_sub 1 b g (fun _ => c) x
    have hcst := (W.link a s' hs').swapWalk_const (a := 1) (b := b) (by omega) c hx
    have : (W.link a s' hs').swapWalk 1 b g x = c + (W.link a s' hs').swapWalk 1 b gperp x := by
      linarith
    rw [this]
  have hbd := hlink gperp hgp_mean
  rw [show wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) gperp =
    wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) g - c ^ 2 from
    wnormSq_sub_wmean hmb g] at hbd
  rw [hlhs]
  change _ ≤ (1 - β) * c ^ 2 + β * wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) g
  linarith

/-- Generic one-step orthogonal shrinkage recurrence along `s' ∈ X(a)` with link bound `β ∈ [0, 1]`:
if `‖S_{1,b}^{(X_{s'})}|_{1⊥}‖² ≤ β`, then `‖S_{a+1, b} g‖² ≤ (1 - β) ‖S_{a, b} g‖² + β ‖g‖²`. -/
private theorem swapWalk_step_recurrence (W : WeightedPureComplex α d) {a b : ℕ}
    (hab : a + 1 + b ≤ d) {β : ℝ}
    (hlink : ∀ s' (hs' : s' ∈ W.complex.level a),
      ∀ h : Finset α → ℝ,
        wmean (W.complex.linkLevel s' b) (W.condWeight a s' b) h = 0 →
        wnormSq (W.complex.linkLevel s' 1) (W.condWeight a s' 1)
            ((W.link a s' hs').swapWalk 1 b h) ≤
          β * wnormSq (W.complex.linkLevel s' b) (W.condWeight a s' b) h)
    (g : Finset α → ℝ) :
    wnormSq (W.complex.level (a + 1)) (W.weight (a + 1)) (W.swapWalk (a + 1) b g) ≤
      (1 - β) * wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b g) +
        β * wnormSq (W.complex.level b) (W.weight b) g := by
  have hsum := sum_le_sum fun s' (hs' : s' ∈ W.complex.level a) =>
    mul_le_mul_of_nonneg_left
      (W.swapWalk_step_pointwise hab hs' (hlink s' hs') g) (W.weight_nonneg a s')
  rw [W.sum_chain_rule_union (fun s => W.swapWalk (a + 1) b g s ^ 2)] at hsum
  have hR : ∑ s' ∈ W.complex.level a, W.weight a s' *
        ((1 - β) * W.swapWalk a b g s' ^ 2 +
          β * ∑ t ∈ W.complex.linkLevel s' b, W.condWeight a s' b t * g t ^ 2) =
      (1 - β) * wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b g) +
        β * wnormSq (W.complex.level b) (W.weight b) g := by
    have hm := W.sum_marginal_link (r := a) (t := b) (by omega) (fun t => g t ^ 2)
    sum_ring [wnormSq, ← hm]
  exact hsum.trans_eq hR

/-- Sharp bound `‖S_{a, 1} g‖² ≤ (1 - (1 - λ²)^a) * ‖g‖²` for `g ⊥ 1`. -/
theorem swapWalk_normSq_one_right_sharp :
    ∀ (a : ℕ), 1 ≤ a → ∀ {α : Type*} [DecidableEq α] {d : ℕ} (W : WeightedPureComplex α d)
      {lam : ℝ}, W.IsTwoSidedHDX lam → lam ≤ 1 → a + 1 ≤ d →
      ∀ g : Finset α → ℝ, wmean (W.complex.level 1) (W.weight 1) g = 0 →
        wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a 1 g) ≤
          (1 - (1 - lam ^ 2) ^ a) * wnormSq (W.complex.level 1) (W.weight 1) g := by
  intro a ha
  induction a with
  | zero => omega
  | succ k ih =>
    intro α _ d W lam hW hlam hkd g hg
    by_cases hk : k = 0
    · subst hk
      simpa only [Nat.zero_add, pow_one, sub_sub_cancel] using
        W.swapWalk_one_one_normSq_le hW hkd hg
    · have hrec := W.swapWalk_step_recurrence (a := k) (b := 1) hkd
        (fun s' hs' h hh => hW.2 k s' hs' (by omega) h hh) g
      have hih := ih (Nat.pos_of_ne_zero hk) W hW hlam (by omega) g hg
      have hmul := mul_le_mul_of_nonneg_left hih (show 0 ≤ 1 - lam ^ 2 by nlinarith [hW.1])
      rw [pow_succ']
      linarith

/-- Helper: sharp bound `‖S_{1, b} f‖² ≤ (1 - (1 - λ²)^b) * ‖f‖²` by adjoint duality. -/
private theorem swapWalk_normSq_one_left_sharp (W : WeightedPureComplex α d) {b : ℕ}
    (hb : 1 ≤ b) (hbd : 1 + b ≤ d) {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ 1)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level b) (W.weight b) f = 0) :
    wnormSq (W.complex.level 1) (W.weight 1) (W.swapWalk 1 b f) ≤
      (1 - (1 - lam ^ 2) ^ b) * wnormSq (W.complex.level b) (W.weight b) f := by
  have hc : 0 ≤ 1 - (1 - lam ^ 2) ^ b :=
    sub_nonneg.mpr (pow_le_one₀ (by nlinarith [hW.1]) (by nlinarith [hW.1]))
  exact W.swapWalk_normSq_dual (a := b) (b := 1) (by omega) hc
    (fun g hg => swapWalk_normSq_one_right_sharp b hb W hW hlam (by omega) g hg) hf

/-- **Sharp double-inductive swap-walk spectral bound:**
for any two-sided `λ`-HDX with `λ ∈ [0, 1]` and integers `a, b ≥ 1` with `a + b ≤ d`,
every mean-zero `f` on `X(b)` satisfies `‖S_{a,b} f‖² ≤ (1 - (1 - λ²)^(a * b)) * ‖f‖²`. -/
theorem swapWalk_normSq_le_sharp (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ 1)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level b) (W.weight b) f = 0) :
    wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
      (1 - (1 - lam ^ 2) ^ (a * b)) * wnormSq (W.complex.level b) (W.weight b) f := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa only [Nat.zero_add, one_mul] using
        W.swapWalk_normSq_one_left_sharp hb (by omega) hW hlam hf
    · set β := 1 - (1 - lam ^ 2) ^ b
      have hrec := W.swapWalk_step_recurrence (a := k) (b := b) hab
        (fun s' hs' h hh => by
          have hL1 : (W.link k s' hs').complex.level 1 = W.complex.linkLevel s' 1 := rfl
          have hLb : (W.link k s' hs').complex.level b = W.complex.linkLevel s' b := rfl
          have hres := swapWalk_normSq_one_left_sharp (W.link k s' hs') hb (by omega)
            (hW.link hs') hlam (by
              simpa only [wmean, hLb, W.link_weight_eq hs' (by omega : k + b ≤ d)] using hh)
          simpa only [wnormSq, hL1, hLb, W.link_weight_eq hs' (by omega : k + 1 ≤ d),
            W.link_weight_eq hs' (by omega : k + b ≤ d)] using hres) f
      have hih := ih (Nat.pos_of_ne_zero hk) (by omega)
      have h1β : 0 ≤ 1 - β := by
        simpa only [β, sub_sub_cancel] using pow_nonneg (show 0 ≤ 1 - lam ^ 2 by nlinarith [hW.1]) b
      have hmul := mul_le_mul_of_nonneg_left hih h1β
      have hpow : (1 - β) * (1 - lam ^ 2) ^ (k * b) = (1 - lam ^ 2) ^ ((k + 1) * b) := by
        rw [show 1 - β = (1 - lam ^ 2) ^ b by ring, ← pow_add, add_mul, one_mul, add_comm]
      have hrel : (1 - β) * ((1 - (1 - lam ^ 2) ^ (k * b)) *
            wnormSq (W.complex.level b) (W.weight b) f) +
          β * wnormSq (W.complex.level b) (W.weight b) f =
          (1 - (1 - lam ^ 2) ^ ((k + 1) * b)) * wnormSq (W.complex.level b) (W.weight b) f := by
        rw [← hpow]
        ring
      linarith [hrec, hmul, hrel]

/-- Bernoulli inequality helper: `1 - (1 - x)^n ≤ n * x` for `x ∈ [0, 1]`. -/
theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : (1 - x) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx1) (by linarith)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- **Linear-in-`λ` swap-walk spectral bound for all `λ ≥ 0`:**
`‖S_{a,b} f‖² ≤ a * b * λ² * ‖f‖²` for every mean-zero `f` on `X(b)`. -/
theorem swapWalk_normSq_le (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level b) (W.weight b) f = 0) :
    wnormSq (W.complex.level a) (W.weight a) (W.swapWalk a b f) ≤
      (a * b : ℝ) * lam ^ 2 * wnormSq (W.complex.level b) (W.weight b) f := by
  have hfn := wnormSq_nonneg (S := W.complex.level b) (fun t _ => W.weight_nonneg b t) f
  by_cases hlam : lam ≤ 1
  · have hbern := one_sub_pow_le_mul (sq_nonneg lam) (by nlinarith [hW.1]) (a * b)
    rw [Nat.cast_mul] at hbern
    exact (W.swapWalk_normSq_le_sharp ha hb hab hW hlam hf).trans
      (mul_le_mul_of_nonneg_right hbern hfn)
  · have ha' : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
    have hb' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
    have hab1 : (1 : ℝ) ≤ (a : ℝ) * b := by nlinarith
    exact (W.swapWalk_normSq_le_self hab f).trans
      (le_mul_of_one_le_left hfn (by nlinarith))

/-- Bilinear `swapWalk` bound: for `g ⊥ 1` on `X(a)` and any `f` on `X(b)`,
`|⟨g, S_{a,b} f⟩| ≤ √(a * b) * λ * √‖g‖² * √‖f‖²`. -/
theorem swapWalk_abs_wdot_le (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {g f : Finset α → ℝ} (hg : wmean (W.complex.level a) (W.weight a) g = 0) :
    |wdot (W.complex.level a) (W.weight a) g (W.swapWalk a b f)| ≤
      Real.sqrt (a * b) * lam *
        Real.sqrt (wnormSq (W.complex.level a) (W.weight a) g) *
        Real.sqrt (wnormSq (W.complex.level b) (W.weight b) f) := by
  rw [W.swapWalk_adjoint a b g f]
  have hcs := abs_wdot_le_sqrt (S := W.complex.level b) (fun t _ => W.weight_nonneg b t)
    (W.swapWalk b a g) f
  have hrt : Real.sqrt (wnormSq (W.complex.level b) (W.weight b) (W.swapWalk b a g)) ≤
      Real.sqrt (a * b) * lam * Real.sqrt (wnormSq (W.complex.level a) (W.weight a) g) := by
    have hbnd := W.swapWalk_normSq_le hb ha (by omega) hW hg
    rw [mul_comm (b : ℝ) (a : ℝ)] at hbnd
    calc Real.sqrt (wnormSq (W.complex.level b) (W.weight b) (W.swapWalk b a g))
        ≤ Real.sqrt ((a * b : ℝ) * lam ^ 2 * wnormSq (W.complex.level a) (W.weight a) g) :=
          Real.sqrt_le_sqrt hbnd
      _ = Real.sqrt (a * b) * lam * Real.sqrt (wnormSq (W.complex.level a) (W.weight a) g) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hW.1]
  exact hcs.trans (mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _))

/-- Two-level Expander Mixing Lemma for swap walks on two-sided HDXs. -/
theorem swapWalk_expander_mixing (W : WeightedPureComplex α d) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {A B : Finset (Finset α)} (hA : A ⊆ W.complex.level a) (hB : B ⊆ W.complex.level b) :
    |wdot (W.complex.level a) (W.weight a) (fun s => if s ∈ A then 1 else 0)
        (W.swapWalk a b (fun t => if t ∈ B then 1 else 0)) -
      (∑ s ∈ A, W.weight a s) * (∑ t ∈ B, W.weight b t)| ≤
      Real.sqrt (a * b) * lam *
        Real.sqrt ((∑ s ∈ A, W.weight a s) * (1 - ∑ s ∈ A, W.weight a s)) *
        Real.sqrt ((∑ t ∈ B, W.weight b t) * (1 - ∑ t ∈ B, W.weight b t)) := by
  exact expander_mixing_abstract (W.sum_weight_eq_one (by omega))
    (W.sum_weight_eq_one (by omega)) (W.swapWalk a b)
    (fun f g s _ => W.swapWalk_sub a b f g s)
    (fun c s hs => W.swapWalk_const hab c hs)
    (fun f => W.swapWalk_mean hab f)
    (fun g f hg _ => by
      simpa only [mul_assoc] using W.swapWalk_abs_wdot_le ha hb hab hW hg (f := f))
    hA hB

/-- Convenient one-sided edge-density corollary of the expander mixing lemma for `S_{1, 1}`:
for any `S ⊆ X.level 1` with measure `p = μ_1(S)`,
`Pr_{e ∼ μ_2}[all vertices of e lie in S] ≤ p² + λ * p * (1 - p) ≤ p² + λ * p`. -/
theorem weight_edges_within_le (W : WeightedPureComplex α d) (hd : 2 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) {S : Finset α}
    (hS : ∀ v ∈ S, ({v} : Finset α) ∈ W.complex.level 1) :
    ∑ e ∈ (W.complex.level 2).filter (fun e => e ⊆ S), W.weight 2 e ≤
      (∑ v ∈ S, W.weight 1 {v}) ^ 2 +
        lam * (∑ v ∈ S, W.weight 1 {v}) * (1 - ∑ v ∈ S, W.weight 1 {v}) := by
  set A : Finset (Finset α) := S.image (fun v => ({v} : Finset α))
  have hA : A ⊆ W.complex.level 1 := fun _ hs => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
    exact hS v hv
  have hp : ∑ s ∈ A, W.weight 1 s = ∑ v ∈ S, W.weight 1 {v} :=
    sum_image fun _ _ _ _ heq => singleton_injective heq
  have hmem {s : Finset α} (hs : s ∈ W.complex.level 1) : s ∈ A ↔ s ⊆ S := by
    obtain ⟨v, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hs).2
    simp only [A, mem_image, singleton_subset_iff, singleton_inj, exists_eq_right]
  have hdot : wdot (W.complex.level 1) (W.weight 1) (fun s => if s ∈ A then 1 else 0)
        (W.swapWalk 1 1 (fun t => if t ∈ A then 1 else 0)) =
      ∑ e ∈ (W.complex.level 2).filter (fun e => e ⊆ S), W.weight 2 e := by
    have hL : wdot (W.complex.level 1) (W.weight 1) (fun s => if s ∈ A then 1 else 0)
          (W.swapWalk 1 1 (fun t => if t ∈ A then 1 else 0)) =
        ∑ τ ∈ W.complex.level 1, W.weight 1 τ *
          ∑ σ ∈ W.complex.linkLevel τ 1,
            W.condWeight 1 τ 1 σ * (if σ ∪ τ ⊆ S then 1 else 0) := by
      refine sum_congr rfl fun τ hτ => ?_
      rw [swapWalk, mul_sum]
      congr 1
      refine sum_congr rfl fun σ hσ => ?_
      have hσL := W.complex.linkLevel_subset_level τ 1 hσ
      by_cases h1 : τ ⊆ S <;> by_cases h2 : σ ⊆ S <;>
        simp [hmem hτ, hmem hσL, union_subset_iff, h1, h2]
    rw [hL, W.sum_chain_rule (r := 1) (t := 1) (fun e => if e ⊆ S then 1 else 0), sum_filter]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hem := W.swapWalk_expander_mixing (a := 1) (b := 1) le_rfl le_rfl hd hW hA hA
  rw [hdot, hp] at hem
  set p := ∑ v ∈ S, W.weight 1 {v}
  have hp0 : 0 ≤ p := sum_nonneg fun v _ => W.weight_nonneg 1 {v}
  have hp1 : p ≤ 1 := by
    rw [← hp, ← W.sum_weight_eq_one (r := 1) (by omega)]
    exact sum_le_sum_of_subset_of_nonneg hA fun s _ _ => W.weight_nonneg 1 s
  have hsq := Real.mul_self_sqrt (mul_nonneg hp0 (sub_nonneg.mpr hp1))
  have hup := (abs_le.mp hem).2
  simp only [Nat.cast_one, mul_one, Real.sqrt_one, one_mul, mul_assoc] at hup
  rw [hsq] at hup
  linarith

section UpDownOperators

/-- The inclusion averaging (up) operator `U_{a → m}` sending `g` on `X(a)` to
`(U_{a→m} g)(s) = C(m, a)⁻¹ ∑_{u ∈ s.powersetCard a} g(u)` on `X(m)`. -/
noncomputable def upOp (W : WeightedPureComplex α d) (a m : ℕ)
    (g : Finset α → ℝ) (s : Finset α) : ℝ :=
  if _ : s ∈ W.complex.level m then
    (m.choose a : ℝ)⁻¹ * ∑ u ∈ s.powersetCard a, g u
  else 0

/-- The conditional expectation (down) operator `D_{m → a}` sending `f` on `X(m)` to
`(D_{m→a} f)(u) = (C(m, a) * μ_a(u))⁻¹ ∑_{s ∈ X(m), u ⊆ s} μ_m(s) * f(s)` on `X(a)`. -/
noncomputable def downOp (W : WeightedPureComplex α d) (m a : ℕ)
    (f : Finset α → ℝ) (u : Finset α) : ℝ :=
  if _ : u ∈ W.complex.level a then
    ((m.choose a : ℝ) * W.weight a u)⁻¹ *
      ∑ s ∈ (W.complex.level m).filter (fun s => u ⊆ s), W.weight m s * f s
  else 0

/-- Action of `upOp` on constant functions (`s ∈ X(m)`). -/
theorem upOp_const (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m)
    (c : ℝ) {s : Finset α} (hs : s ∈ W.complex.level m) :
    W.upOp a m (fun _ => c) s = c := by
  simp only [upOp, hs, ↓reduceDIte, sum_const, card_powersetCard,
    (PureComplex.mem_level.mp hs).2, nsmul_eq_mul]
  have hnz : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ham).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

/-- Action of `downOp` on constant functions (`u ∈ X(a)`). -/
theorem downOp_const (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m) (hmd : m ≤ d)
    (c : ℝ) {u : Finset α} (hu : u ∈ W.complex.level a) :
    W.downOp m a (fun _ => c) u = c := by
  simp only [downOp, hu, ↓reduceDIte]
  rw [← sum_mul, W.sum_weight_superset ham hmd hu]
  have hnz : (m.choose a : ℝ) * W.weight a u ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos ham).ne') (W.weight_pos hu).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

/-- Linearity of `downOp` under subtraction. -/
theorem downOp_sub (W : WeightedPureComplex α d) (m a : ℕ) (f g : Finset α → ℝ)
    (u : Finset α) :
    W.downOp m a (fun s => f s - g s) u = W.downOp m a f u - W.downOp m a g u := by
  by_cases hu : u ∈ W.complex.level a
  · simp only [downOp, hu, ↓reduceDIte, mul_sub, sum_sub_distrib]
  · simp only [downOp, hu, ↓reduceDIte, sub_self]

/-- Mutual adjointness of `upOp` and `downOp`: `⟨U_{a→m} g, f⟩_m = ⟨g, D_{m→a} f⟩_a`. -/
theorem upOp_adjoint_downOp (W : WeightedPureComplex α d) {a m : ℕ}
    (g f : Finset α → ℝ) :
    wdot (W.complex.level m) (W.weight m) (W.upOp a m g) f =
      wdot (W.complex.level a) (W.weight a) g (W.downOp m a f) := by
  have hL : wdot (W.complex.level m) (W.weight m) (W.upOp a m g) f =
      (m.choose a : ℝ)⁻¹ * ∑ s ∈ W.complex.level m, ∑ u ∈ W.complex.level a,
        if u ⊆ s then W.weight m s * (g u * f s) else 0 := by
    unfold wdot
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    simp only [upOp, hs, ↓reduceDIte, ← sum_filter,
      W.complex.level_filter_subset_eq_powersetCard hs, mul_sum, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  have hR : wdot (W.complex.level a) (W.weight a) g (W.downOp m a f) =
      (m.choose a : ℝ)⁻¹ * ∑ u ∈ W.complex.level a, ∑ s ∈ W.complex.level m,
        if u ⊆ s then W.weight m s * (g u * f s) else 0 := by
    unfold wdot
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hnz : W.weight a u ≠ 0 := (W.weight_pos hu).ne'
    simp only [downOp, hu, ↓reduceDIte, sum_filter, mul_sum, mul_inv]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> [field_simp; simp]
  rw [hL, hR, sum_comm]

/-- `upOp` preserves weighted mean (`a ≤ m ≤ d`). -/
theorem upOp_mean (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m) (hmd : m ≤ d)
    (g : Finset α → ℝ) :
    wmean (W.complex.level m) (W.weight m) (W.upOp a m g) =
      wmean (W.complex.level a) (W.weight a) g := by
  rw [← wdot_one_left, wdot_comm, W.upOp_adjoint_downOp]
  exact sum_congr rfl fun u hu => by rw [W.downOp_const ham hmd 1 hu, mul_one]

/-- `downOp` preserves weighted mean (`a ≤ m`). -/
theorem downOp_mean (W : WeightedPureComplex α d) {a m : ℕ} (ham : a ≤ m)
    (f : Finset α → ℝ) :
    wmean (W.complex.level a) (W.weight a) (W.downOp m a f) =
      wmean (W.complex.level m) (W.weight m) f := by
  rw [← wdot_one_left, ← W.upOp_adjoint_downOp]
  exact sum_congr rfl fun s hs => by rw [W.upOp_const ham 1 hs, one_mul]

/-- Number of `a`-subsets `v` of an `m`-set `s` meeting a fixed `a`-subset `u` is at most
`a * C(m - 1, a - 1)`. -/
private theorem card_overlapping_subsets_le {s u : Finset α} {a : ℕ}
    (ha : 1 ≤ a) (hus : u ⊆ s) (huc : u.card = a) :
    ((s.powersetCard a).filter (fun v => ¬ Disjoint u v)).card ≤
      a * (s.card - 1).choose (a - 1) := by
  calc ((s.powersetCard a).filter (fun v => ¬ Disjoint u v)).card
      = ∑ v ∈ s.powersetCard a, if ¬ Disjoint u v then 1 else 0 := Finset.card_filter _ _
    _ ≤ ∑ v ∈ s.powersetCard a, ∑ x ∈ u, if x ∈ v then 1 else 0 := sum_le_sum fun v _ => by
        by_cases hd : Disjoint u v
        · simp only [hd, not_true_eq_false, ↓reduceIte, Nat.zero_le]
        · obtain ⟨x, hxu, hxv⟩ := not_disjoint_iff.mp hd
          simpa only [hd, not_false_eq_true, ↓reduceIte, hxv] using
            Finset.single_le_sum (f := fun y => if y ∈ v then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) hxu
    _ = ∑ x ∈ u, ((s.powersetCard a).filter (fun v => ({x} : Finset α) ⊆ v)).card := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => by simp only [Finset.card_filter, singleton_subset_iff]
    _ = ∑ _x ∈ u, (s.card - 1).choose (a - 1) := sum_congr rfl fun x hx => by
        rw [card_powersetCard_filter_subset (singleton_subset_iff.mpr (hus hx))
          (card_singleton x ▸ ha), card_singleton]
    _ = a * (s.card - 1).choose (a - 1) := by rw [sum_const, huc, smul_eq_mul]

/-- Disjoint-pair binomial coefficient ratio: for `2 * a ≤ m`,
`C(m, 2a) * C(2a, a) = C(m, a) * C(m - a, a)`. -/
private theorem choose_disjoint_pair_real {a m : ℕ} (h2a : 2 * a ≤ m) :
    (m.choose (2 * a) : ℝ) * ((2 * a).choose a : ℝ) =
      (m.choose a : ℝ) * ((m - a).choose a : ℝ) := by
  simpa [two_mul] using (choose_split_real (d := m) (r := a) (t := a) (by omega)).symm

/-- Rewrite the disjoint-pair inner sum over a single `m`-face `s` into a link-level sum. -/
private theorem upOp_disjoint_face_eq (W : WeightedPureComplex α d) {a m : ℕ} (ψ : Finset α → ℝ)
    {s : Finset α} (hs : s ∈ W.complex.level m) :
    W.weight m s * ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if Disjoint u v then ψ u * ψ v else 0) =
      ∑ u ∈ W.complex.level a, ∑ v ∈ W.complex.linkLevel u a,
        if u ∪ v ⊆ s then W.weight m s * (ψ u * ψ v) else 0 := by
  have hsX := (PureComplex.mem_level.mp hs).1
  have hpow := W.complex.level_filter_subset_eq_powersetCard (r := a) hs
  rw [← hpow, sum_filter, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hus : u ⊆ s
  · simp only [hus, ↓reduceIte, mul_sum]
    have hsubL : (s.powersetCard a).filter (fun v => Disjoint u v) =
        (W.complex.linkLevel u a).filter (fun v => u ∪ v ⊆ s) := by
      ext v
      simp only [mem_filter, PureComplex.mem_linkLevel, mem_powersetCard, union_subset_iff]
      exact ⟨fun ⟨⟨hvs, hvc⟩, hd⟩ =>
          ⟨⟨W.complex.down_closed hsX hvs, hd.symm,
            W.complex.down_closed hsX (union_subset hvs hus), hvc⟩, hus, hvs⟩,
        fun ⟨⟨_, hd, _, hvc⟩, _, hvs⟩ => ⟨⟨hvs, hvc⟩, hd.symm⟩⟩
    rw [← sum_filter, hpow, ← mul_sum, ← sum_filter, hsubL, mul_sum]
  · simp only [hus, ↓reduceIte, mul_zero]
    exact (sum_eq_zero fun v _ => ite_eq_right fun h => hus (subset_union_left.trans h)).symm

/-- Disjoint-pair quadratic sum equals `p₀ * ⟨ψ, S_{a,a} ψ⟩` (`p₀ = C(m-a,a) / C(m,a)`). -/
private theorem upOp_disjoint_sum_eq (W : WeightedPureComplex α d) {a m : ℕ}
    (h2a : 2 * a ≤ m) (hmd : m ≤ d) (ψ : Finset α → ℝ) :
    (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          (if Disjoint u v then ψ u * ψ v else 0) =
      ((m - a).choose a : ℝ) / (m.choose a : ℝ) *
        wdot (W.complex.level a) (W.weight a) ψ (W.swapWalk a a ψ) := by
  rw [sum_congr rfl (fun s hs => W.upOp_disjoint_face_eq ψ hs), sum_comm]
  have hswap : ∀ u ∈ W.complex.level a,
      ∑ s ∈ W.complex.level m, ∑ v ∈ W.complex.linkLevel u a,
          (if u ∪ v ⊆ s then W.weight m s * (ψ u * ψ v) else 0) =
        ∑ v ∈ W.complex.linkLevel u a,
          ((m.choose (2 * a) : ℝ) * W.weight (2 * a) (u ∪ v)) * (ψ u * ψ v) := fun u hu => by
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    have huv := two_mul a ▸ W.complex.union_mem_level_of_mem_linkLevel hu hv
    rw [← sum_filter, ← sum_mul, W.sum_weight_superset h2a hmd huv]
  rw [sum_congr rfl hswap, mul_sum]
  unfold wdot swapWalk
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hwt := W.weight_mul_condWeight hu hv
  rw [← two_mul, union_comm v u] at hwt
  have hch_ma : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch_2a : ((2 * a).choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← mul_assoc (W.weight a u),
    mul_mul_mul_comm (W.weight a u) (ψ u) (W.condWeight a u a v) (ψ v), hwt]
  field_simp
  trans W.weight (2 * a) (u ∪ v) * ψ u * ψ v * ((m.choose (2 * a) : ℝ) * ((2 * a).choose a : ℝ))
  · ring
  · rw [choose_disjoint_pair_real h2a]
    ring

/-- Pointwise AM-GM bound on overlapping `a`-subsets inside a single `m`-face `s`. -/
private theorem upOp_overlap_face_le {a m : ℕ} (ha : 1 ≤ a) (ψ : Finset α → ℝ)
    {s : Finset α} (hs : s.card = m) :
    ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then ψ u * ψ v else 0) ≤
      ((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) * ∑ u ∈ s.powersetCard a, ψ u ^ 2 := by
  have hcomm : ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then ψ v ^ 2 / 2 else 0) =
      ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        (if ¬ Disjoint u v then ψ u ^ 2 / 2 else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [disjoint_comm]
  calc ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          (if ¬ Disjoint u v then ψ u * ψ v else 0)
      ≤ ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          ((if ¬ Disjoint u v then ψ u ^ 2 / 2 else 0) +
            (if ¬ Disjoint u v then ψ v ^ 2 / 2 else 0)) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => by
          split_ifs
          · norm_num
          · linarith [sq_nonneg (ψ u - ψ v)]
    _ = ∑ u ∈ s.powersetCard a,
          (((s.powersetCard a).filter (fun v => ¬ Disjoint u v)).card : ℝ) * ψ u ^ 2 := by
        simp_rw [sum_add_distrib]
        rw [hcomm, ← two_mul, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        ring
    _ ≤ ((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) * ∑ u ∈ s.powersetCard a, ψ u ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h := card_overlapping_subsets_le ha
          (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hu).2
        rw [hs] at h
        exact_mod_cast h

/-- Overlapping-pair AM-GM upper bound for `upOp`: contributes at most `(a² / m) * ‖ψ‖²`. -/
private theorem upOp_overlap_sum_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (ψ : Finset α → ℝ) :
    (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          (if ¬ Disjoint u v then ψ u * ψ v else 0) ≤
      ((a : ℝ) ^ 2 / m) * wnormSq (W.complex.level a) (W.weight a) ψ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (ha.trans ham)
  have hch : (m.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ham).ne'
  have hnat : a * m.choose a = m * (m - 1).choose (a - 1) := by
    simpa only [Nat.sub_add_cancel (ha.trans ham), Nat.sub_add_cancel ha, mul_comm] using
      (Nat.add_one_mul_choose_eq (m - 1) (a - 1)).symm
  have hreal : (a : ℝ) * (m.choose a : ℝ) = (m : ℝ) * ((m - 1).choose (a - 1) : ℝ) := by
    exact_mod_cast hnat
  have hsum_step : (m.choose a : ℝ)⁻¹ * ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ψ u ^ 2 = wnormSq (W.complex.level a) (W.weight a) ψ := by
    rw [mul_sum]
    exact (sum_congr rfl fun s hs => by simp only [upOp, hs, ↓reduceDIte]; ring).trans
      (W.upOp_mean ham hmd (fun u => ψ u ^ 2))
  have htot := sum_le_sum fun s (hs : s ∈ W.complex.level m) =>
    mul_le_mul_of_nonneg_left
      (upOp_overlap_face_le ha ψ (PureComplex.mem_level.mp hs).2) (W.weight_nonneg m s)
  have hfact : (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
        (((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) * ∑ u ∈ s.powersetCard a, ψ u ^ 2) =
      ((a : ℝ) ^ 2 / m) * wnormSq (W.complex.level a) (W.weight a) ψ := by
    rw [← hsum_step]
    have hpull : ∑ s ∈ W.complex.level m, W.weight m s *
          (((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) * ∑ u ∈ s.powersetCard a, ψ u ^ 2) =
        ((a : ℝ) * ((m - 1).choose (a - 1) : ℝ)) *
          ∑ s ∈ W.complex.level m, W.weight m s * ∑ u ∈ s.powersetCard a, ψ u ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hpull]
    field_simp
    rw [mul_right_comm, mul_comm _ (m : ℝ), ← hreal]
    ring
  exact (mul_le_mul_of_nonneg_left htot (sq_nonneg _)).trans_eq hfact

/-- Split `‖U_{a→m} ψ‖²` into disjoint-pair and overlapping-pair sums. -/
private theorem upOp_normSq_split (W : WeightedPureComplex α d) {a m : ℕ} (ψ : Finset α → ℝ) :
    wnormSq (W.complex.level m) (W.weight m) (W.upOp a m ψ) =
      (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
          ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
            (if Disjoint u v then ψ u * ψ v else 0) +
      (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
          ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
            (if ¬ Disjoint u v then ψ u * ψ v else 0) := by
  rw [← mul_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hcomb : (∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        if Disjoint u v then ψ u * ψ v else 0) +
      (∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
        if ¬ Disjoint u v then ψ u * ψ v else 0) =
      ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a, ψ u * ψ v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  simp only [upOp, hs, ↓reduceDIte, mul_pow]
  rw [← mul_add, hcomb]
  sum_ring

/-- **Up-operator spectral norm bound:**
for `1 ≤ a ≤ m ≤ d` with `2 * a ≤ d`, every mean-zero `ψ` on `X(a)` satisfies
`‖U_{a→m} ψ‖² ≤ (a² / m + a * λ) * ‖ψ‖²`. -/
theorem upOp_normSq_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (h2a : 2 * a ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {ψ : Finset α → ℝ} (hψ : wmean (W.complex.level a) (W.weight a) ψ = 0) :
    wnormSq (W.complex.level m) (W.weight m) (W.upOp a m ψ) ≤
      ((a : ℝ) ^ 2 / m + a * lam) * wnormSq (W.complex.level a) (W.weight a) ψ := by
  have hnn := wnormSq_nonneg (S := W.complex.level a) (fun u _ => W.weight_nonneg a u) ψ
  have hdisj : (m.choose a : ℝ)⁻¹ ^ 2 * ∑ s ∈ W.complex.level m, W.weight m s *
        ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
          (if Disjoint u v then ψ u * ψ v else 0) ≤
      (a : ℝ) * lam * wnormSq (W.complex.level a) (W.weight a) ψ := by
    by_cases hm2 : 2 * a ≤ m
    · rw [W.upOp_disjoint_sum_eq hm2 hmd ψ]
      have hdot_le : wdot (W.complex.level a) (W.weight a) ψ (W.swapWalk a a ψ) ≤
          (a : ℝ) * lam * wnormSq (W.complex.level a) (W.weight a) ψ := by
        have h1 := (abs_le.mp (W.swapWalk_abs_wdot_le ha ha (by omega) hW hψ (f := ψ))).2
        rw [Real.sqrt_mul_self (Nat.cast_nonneg a), mul_assoc ((a : ℝ) * lam),
          Real.mul_self_sqrt hnn] at h1
        exact h1
      have hp0_le : ((m - a).choose a : ℝ) / (m.choose a : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.choose_pos ham))]
        exact_mod_cast Nat.choose_le_choose a (Nat.sub_le m a)
      exact (mul_le_mul_of_nonneg_left hdot_le (by positivity)).trans
        (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hW.1) hnn) hp0_le)
    · have h0 : ∑ s ∈ W.complex.level m, W.weight m s *
          ∑ u ∈ s.powersetCard a, ∑ v ∈ s.powersetCard a,
            (if Disjoint u v then ψ u * ψ v else 0) = 0 :=
        sum_eq_zero fun s hs => mul_eq_zero_of_right _ (sum_eq_zero fun u hu =>
          sum_eq_zero fun v hv => ite_eq_right fun hd => by
            have hc := card_le_card (union_subset (mem_powersetCard.mp hu).1
              (mem_powersetCard.mp hv).1)
            rw [card_union_of_disjoint hd, (mem_powersetCard.mp hu).2,
              (mem_powersetCard.mp hv).2, (PureComplex.mem_level.mp hs).2] at hc
            omega)
      rw [h0, mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hW.1) hnn
  linarith [W.upOp_normSq_split (a := a) (m := m) ψ, hdisj, W.upOp_overlap_sum_le ha ham hmd ψ]

/-- **Down-operator spectral norm bound:** by adjoint duality
`D_{m→a} = U_{a→m}*`, every mean-zero `f` on `X(m)` satisfies
`‖D_{m→a} f‖² ≤ (a² / m + a * λ) * ‖f‖²`. -/
theorem downOp_normSq_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (h2a : 2 * a ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {f : Finset α → ℝ} (hf : wmean (W.complex.level m) (W.weight m) f = 0) :
    wnormSq (W.complex.level a) (W.weight a) (W.downOp m a f) ≤
      ((a : ℝ) ^ 2 / m + a * lam) * wnormSq (W.complex.level m) (W.weight m) f :=
  W.normSq_le_of_adjoint_bound (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg a) hW.1))
    (by rw [← wdot_self, wdot_comm (f := f), ← W.upOp_adjoint_downOp])
    (W.upOp_normSq_le ha ham hmd h2a hW ((W.downOp_mean ham f).trans hf))

/-- **Inclusion-sampling variance bound:**
for any subset `A ⊆ X(m)` with measure `p = μ_m(A)`,
`Var_{u ∼ μ_a}((D_{m→a} 1_A)(u)) ≤ (a² / m + a * λ) * p * (1 - p) ≤ (a² / m + a * λ) * p`. -/
theorem downOp_variance_indicator_le (W : WeightedPureComplex α d) {a m : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) (hmd : m ≤ d) (h2a : 2 * a ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam)
    {A : Finset (Finset α)} (hA : A ⊆ W.complex.level m) :
    let p := ∑ s ∈ A, W.weight m s
    let fA : Finset α → ℝ := fun s => if s ∈ A then 1 else 0
    wnormSq (W.complex.level a) (W.weight a) (fun u => W.downOp m a fA u - p) ≤
      ((a : ℝ) ^ 2 / m + a * lam) * (p * (1 - p)) := by
  intro p fA
  have hsum_m := W.sum_weight_eq_one hmd
  have hmA : wmean (W.complex.level m) (W.weight m) fA = p := by
    simp only [wmean, fA, p, mul_ite, mul_one, mul_zero, sum_ite_mem, inter_eq_right.mpr hA]
  set f0 : Finset α → ℝ := fun s => fA s - p
  have hf0_mean : wmean (W.complex.level m) (W.weight m) f0 = 0 := by
    simpa only [hmA] using wmean_sub_wmean hsum_m fA
  have hL : wnormSq (W.complex.level a) (W.weight a) (fun u => W.downOp m a fA u - p) =
      wnormSq (W.complex.level a) (W.weight a) (W.downOp m a f0) :=
    sum_congr rfl fun u hu => by
      dsimp only
      rw [W.downOp_sub m a fA (fun _ => p) u, W.downOp_const ham hmd p hu]
  rw [hL, ← wnormSq_indicator_sub_mean hA hsum_m]
  exact W.downOp_normSq_le ha ham hmd h2a hW hf0_mean

end UpDownOperators

end WeightedPureComplex

end Cslib.HighDimExpander
