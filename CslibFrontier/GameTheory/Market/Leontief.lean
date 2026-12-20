/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.Basic
public import CslibFrontier.GameTheory.Market.Basic
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Linarith

/-!
# Leontief exchange economies and correspondence with bimatrix Nash equilibria

In a **Leontief (fixed-proportions) utility function** ([CodenottiVaradarajan2007], Section 6.1.5,
p. 139 and Section 6.5.2, p. 152), a consumer desires goods in fixed nonnegative proportions
`f : G → ℝ`, obtaining utility `leontiefUtility f b = min_{g : f g > 0} (b g / f g)` (or `0` when
no good has positive proportion). At nonnegative prices `π` with positive unit-utility cost
`expenditure π f > 0` and budget `m ≥ 0`, every optimal bundle attains utility
`U* = m / expenditure π f`, allocates at least `U* * f g` to each desired good, and equals
`U* * f g` on every positively priced good (`mem_demandSet_leontiefUtility_iff`).

Following Codenotti, Saberi, Varadarajan, and Ye (2006) as presented in
[CodenottiVaradarajan2007], Section 6.5.2, p. 152, any bimatrix game `(A, B)` with strictly
positive `M × N` payoff matrices induces a bipartite Leontief exchange economy
`bimatrixLeontiefMarket` with traders and goods indexed by `M ⊕ N`:

* every trader `t : M ⊕ N` holds an initial endowment of one unit of good `t`;
* each trader `inl i` (`i : M`) desires goods `inr j` (`j : N`) in proportions given by row `i` of
  `B`;
* each trader `inr j` (`j : N`) desires goods `inl i` (`i : M`) in proportions given by column `j`
  of `A`.

Allowing nonnegative (not strictly positive) equilibrium prices—as required on p. 152—this module
establishes the exact **one-to-one correspondence**
(`bimatrixLeontiefNashEquivEquilibriumPrice`) between mixed Nash equilibria `(x, y)` of
`(A, B)` and normalized equilibrium price vectors `π : M ⊕ N → ℝ` (`∑ g, π g = 1`) of
`bimatrixLeontiefMarket`: equilibrium utilities `(U, V)` correspond via payoff scaling
`(U, V) = (v₂⁻¹ • x, v₁⁻¹ • y)` to Nash strategies, and each Nash support induces a strictly
positive column-stochastic bipartite price transfer whose unique stationary distribution (proved
via `Matrix.exists_vecMul_eq_self_of_mem_rowStochastic` and strict `ℓ₁` contraction) determines
`π` uniquely.

## Main definitions

* `Cslib.GameTheory.Market.leontiefUtility`: fixed-proportions Leontief utility
  `min_{g : 0 < f g} (b g / f g)`.
* `Cslib.GameTheory.Market.LeontiefExchangeMarket`: Arrow–Debreu exchange economy with Leontief
  utilities, bridged to `ExchangeMarket` via `toExchangeMarket`.
* `Cslib.GameTheory.Market.bimatrixLeontiefMarket`: the `(M ⊕ N)`-trader, `(M ⊕ N)`-good bipartite
  Leontief exchange economy encoding a strictly positive bimatrix game `G : BimatrixGame M N`
  ([CodenottiVaradarajan2007], Section 6.5.2, p. 152).

## Main results

* `Cslib.GameTheory.Market.leontiefUtility_smul`,
  `Cslib.GameTheory.Market.concaveOn_leontiefUtility`,
  `Cslib.GameTheory.Market.isLocallyNonsatiated_leontiefUtility`: degree-`1` homogeneity,
  concavity, and local nonsatiation of Leontief utilities.
* `Cslib.GameTheory.Market.mem_demandSet_leontiefUtility_iff`,
  `Cslib.GameTheory.Market.demandSet_leontiefUtility_eq_empty_of_cost_zero`: exact Marshallian
  demand characterization of Leontief consumers at nonnegative prices (including zero-priced goods).
* `Cslib.GameTheory.Market.bimatrixLeontiefMarket_isNash_of_equilibriumPrice`,
  `Cslib.GameTheory.Market.bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash`,
  `Cslib.GameTheory.Market.bimatrixLeontiefNashEquivEquilibriumPrice`: exact one-to-one
  correspondence between mixed Nash equilibria of a strictly positive bimatrix game `(A, B)` and
  normalized nonnegative-price competitive equilibria of `bimatrixLeontiefMarket`
  ([CodenottiVaradarajan2007], Section 6.5.2, p. 152).

## References

* [CodenottiVaradarajan2007], Sections 6.1.5, 6.5.2, and 6.7, pp. 139, 152, 156
-/

public section

namespace Cslib.GameTheory.Market

open Finset Matrix
open scoped BigOperators

/-! ### Leontief (fixed-proportions) utility and Marshallian demand -/

section LeontiefUtility

variable {G : Type*} [Fintype G]

/-- **Leontief (fixed-proportions) utility function** ([CodenottiVaradarajan2007], Section 6.1.5,
p. 139 and Section 6.5.2, p. 152): given nonnegative desired proportions `f : G → ℝ`, the utility
of bundle `b` is `min_{g : 0 < f g} (b g / f g)` (or `0` when no good has `0 < f g`). -/
noncomputable def leontiefUtility (f b : G → ℝ) : ℝ :=
  open Classical in
  if h : (univ.filter fun g : G => 0 < f g).Nonempty then
    (univ.filter fun g : G => 0 < f g).inf' h fun g => b g / f g
  else 0

theorem leontiefUtility_eq_inf' {f b : G → ℝ} [DecidablePred fun g : G => 0 < f g]
    (h : (univ.filter fun g : G => 0 < f g).Nonempty) :
    leontiefUtility f b = (univ.filter fun g : G => 0 < f g).inf' h fun g => b g / f g := by
  have hfilt : @Finset.filter G (fun g => 0 < f g) (Classical.decPred _) univ =
      univ.filter fun g : G => 0 < f g := filter_congr_decidable ..
  simp only [leontiefUtility, hfilt, h, ↓reduceDIte]

theorem le_leontiefUtility_iff {f b : G → ℝ} {u : ℝ} (hpos : ∃ g : G, 0 < f g) :
    u ≤ leontiefUtility f b ↔ ∀ g : G, 0 < f g → u * f g ≤ b g := by
  classical
  have hne : (univ.filter fun g : G => 0 < f g).Nonempty :=
    filter_nonempty_iff.2 (by simpa using hpos)
  rw [leontiefUtility_eq_inf' hne, le_inf'_iff]
  simp only [mem_filter, mem_univ, true_and]
  exact forall₂_congr fun g hg => le_div_iff₀ hg

theorem leontiefUtility_mul_le {f b : G → ℝ} (hf : ∀ g, 0 ≤ f g) (hb : ∀ g, 0 ≤ b g) (g : G) :
    leontiefUtility f b * f g ≤ b g := by
  rcases (hf g).eq_or_lt with hfg0 | hfg
  · simpa only [← hfg0, mul_zero] using hb g
  · exact (le_leontiefUtility_iff ⟨g, hfg⟩).1 le_rfl g hfg

theorem leontiefUtility_nonneg {f b : G → ℝ} (hb : ∀ g, 0 ≤ b g) : 0 ≤ leontiefUtility f b := by
  by_cases h : ∃ g : G, 0 < f g
  · exact (le_leontiefUtility_iff h).2 fun g _ => by simpa only [zero_mul] using hb g
  · simp only [leontiefUtility, filter_nonempty_iff, mem_univ, true_and, h, ↓reduceDIte, le_rfl]

/-- Scaling bundle `b` by `c ≥ 0` scales `leontiefUtility f b` by `c`
([CodenottiVaradarajan2007], Section 6.1.5, p. 139). -/
theorem leontiefUtility_smul {f b : G → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    leontiefUtility f (c • b) = c * leontiefUtility f b := by
  classical
  by_cases h : ∃ g : G, 0 < f g
  · have hne : (univ.filter fun g : G => 0 < f g).Nonempty :=
      filter_nonempty_iff.2 (by simpa only [mem_univ, true_and] using h)
    refine le_antisymm ?_ ((le_leontiefUtility_iff h).2 fun g hfg => ?_)
    · obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := exists_mem_eq_inf' hne fun g => b g / f g
      rw [leontiefUtility_eq_inf' hne, leontiefUtility_eq_inf' hne, hg₀_eq, ← mul_div_assoc]
      exact inf'_le (fun g => (c • b) g / f g) hg₀_mem
    · rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_leontiefUtility_iff h).1 le_rfl g hfg) hc
  · simp only [leontiefUtility, filter_nonempty_iff, mem_univ, true_and, h, ↓reduceDIte, mul_zero]

/-- `leontiefUtility f` is concave on `{b : G → ℝ | ∀ g, 0 ≤ b g}` (as a finite pointwise minimum
of linear functions). -/
theorem concaveOn_leontiefUtility (f : G → ℝ) :
    ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (leontiefUtility f) := by
  refine ⟨fun x hx y hy a b ha hb _ g => add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hb (hy g)),
    fun x _ y _ a b ha hb _ => ?_⟩
  by_cases h : ∃ g : G, 0 < f g
  · refine (le_leontiefUtility_iff h).2 fun g hfg => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((le_leontiefUtility_iff h).1 le_rfl g hfg) ha)
      (mul_le_mul_of_nonneg_left ((le_leontiefUtility_iff h).1 le_rfl g hfg) hb)
  · simp only [leontiefUtility, filter_nonempty_iff, mem_univ, true_and, h, ↓reduceDIte, smul_zero,
      add_zero, le_rfl]

/-- A Leontief consumer with `f ≥ 0` and at least one desired good (`∃ g, 0 < f g`) is locally
nonsatiated on nonnegative bundles. -/
theorem isLocallyNonsatiated_leontiefUtility {f : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) :
    IsLocallyNonsatiated (leontiefUtility f) := by
  intro b hb ε hε
  set M : ℝ := 1 + ∑ g : G, f g
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun g _ => hf g)
  have hδ : 0 < ε / (2 * M) := div_pos hε (mul_pos two_pos hM)
  refine ⟨fun g => b g + ε / (2 * M) * f g, fun g => add_nonneg (hb g) (mul_nonneg hδ.le (hf g)),
    fun g => ?_, lt_of_lt_of_le (lt_add_of_pos_right _ hδ) <|
      (le_leontiefUtility_iff hpos).2 fun g hfg => by
        linarith [add_mul (leontiefUtility f b) (ε / (2 * M)) (f g),
          (le_leontiefUtility_iff (b := b) hpos).1 le_rfl g hfg]⟩
  rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hδ.le (hf g)), div_mul_eq_mul_div,
    div_lt_iff₀ (mul_pos two_pos hM)]
  exact mul_lt_mul_of_pos_left (by linarith [single_le_sum (fun k _ => hf k) (mem_univ g)]) hε

/-- Utility of a scalar multiple `c • f` (`c ≥ 0`) of the desired proportion vector equals `c`. -/
theorem leontiefUtility_smul_self {f : G → ℝ} {c : ℝ}
    (hpos : ∃ g : G, 0 < f g) (hc : 0 ≤ c) :
    leontiefUtility f (c • f) = c := by
  obtain ⟨g₀, hg₀⟩ := hpos
  have h1 : leontiefUtility f f = 1 :=
    le_antisymm
      (le_of_mul_le_mul_right (by simpa only [one_mul] using
        (le_leontiefUtility_iff ⟨g₀, hg₀⟩).1 le_rfl g₀ hg₀) hg₀)
      ((le_leontiefUtility_iff ⟨g₀, hg₀⟩).2 fun g _ => by rw [one_mul])
  rw [leontiefUtility_smul hc, h1, mul_one]

/-- If a Leontief consumer's desired bundle costs `0` at nonnegative prices `p` (`expenditure p f =
0`) while `∃ g, 0 < f g` and `0 ≤ m`, then utility is unbounded on the budget set, so `demandSet` is
empty. -/
theorem demandSet_leontiefUtility_eq_empty_of_cost_zero {f p : G → ℝ} {m : ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hm : 0 ≤ m) (hcost : expenditure p f = 0) :
    demandSet (leontiefUtility f) p m = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun b hb => ?_
  set K : ℝ := max 0 (leontiefUtility f b) + 1
  have hK : 0 ≤ K := add_nonneg (le_max_left _ _) zero_le_one
  have hle := (mem_demandSet.1 hb).2 (K • f) ⟨fun g => mul_nonneg hK (hf g), by
    simpa only [expenditure_smul_right, hcost, mul_zero] using hm⟩
  rw [leontiefUtility_smul_self hpos hK] at hle
  linarith [le_max_right (0 : ℝ) (leontiefUtility f b)]

/-- **Exact Marshallian demand characterization of a Leontief consumer** at nonnegative prices `p`
with positive unit-utility cost `0 < expenditure p f` and budget `m ≥ 0`: `b` is optimal if and only
if `b` is budget-feasible and `∀ g, 0 < f g → (m / expenditure p f) * f g ≤ b g`. -/
theorem mem_demandSet_leontiefUtility_iff {f p : G → ℝ} {m : ℝ} {b : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hp : ∀ g, 0 ≤ p g)
    (hm : 0 ≤ m) (hcost : 0 < expenditure p f) :
    b ∈ demandSet (leontiefUtility f) p m ↔
      IsBudgetFeasible p m b ∧ ∀ g : G, 0 < f g → (m / expenditure p f) * f g ≤ b g := by
  set U : ℝ := m / expenditure p f
  have hU_nn : 0 ≤ U := div_nonneg hm hcost.le
  rw [mem_demandSet, ← le_leontiefUtility_iff hpos]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun hUb b' hb' => ?_⟩
  · have hge := h (U • f) ⟨fun g => mul_nonneg hU_nn (hf g),
      by rw [expenditure_smul_right, div_mul_cancel₀ m hcost.ne']⟩
    rwa [leontiefUtility_smul_self hpos hU_nn] at hge
  · refine ((le_div_iff₀ hcost).2 <| le_trans ?_ hb'.2).trans hUb
    rw [expenditure_eq_sum, expenditure_eq_sum, mul_sum]
    exact sum_le_sum fun g _ => by
      linarith [mul_le_mul_of_nonneg_left (leontiefUtility_mul_le hf hb'.1 g) (hp g)]

/-- At an optimal Leontief bundle `b ∈ demandSet (leontiefUtility f) p m`, every good `g` is held at
least in proportion `(m / expenditure p f) * f g`. -/
private theorem mul_le_of_mem_demandSet_leontiefUtility {f p : G → ℝ} {m : ℝ} {b : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hp : ∀ g, 0 ≤ p g)
    (hm : 0 ≤ m) (hcost : 0 < expenditure p f)
    (hb : b ∈ demandSet (leontiefUtility f) p m) (g : G) :
    (m / expenditure p f) * f g ≤ b g := by
  obtain ⟨hb_feas, hge⟩ := (mem_demandSet_leontiefUtility_iff hf hpos hp hm hcost).1 hb
  rcases (hf g).eq_or_lt with hfg | hfg
  · simpa only [← hfg, mul_zero] using hb_feas.1 g
  · exact hge g hfg

/-- At any optimal Leontief bundle `b ∈ demandSet (leontiefUtility f) p m`, every positively priced
good `0 < p g` is purchased in exact proportion `b g = (m / expenditure p f) * f g` (in particular,
undesired positively priced goods with `f g = 0` have `b g = 0`). -/
theorem eq_proportion_of_mem_demandSet_leontiefUtility {f p : G → ℝ} {m : ℝ} {b : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hp : ∀ g, 0 ≤ p g)
    (hm : 0 ≤ m) (hcost : 0 < expenditure p f)
    (hb : b ∈ demandSet (leontiefUtility f) p m) {g : G} (hpg : 0 < p g) :
    b g = (m / expenditure p f) * f g := by
  set U : ℝ := m / expenditure p f
  have hdiff_nn : ∀ k ∈ (univ : Finset G), 0 ≤ p k * (b k - U * f k) := fun k _ => mul_nonneg
    (hp k) (sub_nonneg.2 (mul_le_of_mem_demandSet_leontiefUtility hf hpos hp hm hcost hb k))
  have hsum0 : ∑ k : G, p k * (b k - U * f k) = 0 := le_antisymm (by
    have hexp : ∑ k : G, p k * (b k - U * f k) = expenditure p (b - U • f) := by
      simp only [expenditure_eq_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hexp, expenditure_sub, expenditure_smul_right, div_mul_cancel₀ m hcost.ne', sub_nonpos]
    exact (mem_demandSet.1 hb).1.2) (sum_nonneg hdiff_nn)
  exact sub_eq_zero.1 ((mul_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg hdiff_nn).1 hsum0 g (mem_univ g))).resolve_left hpg.ne')

end LeontiefUtility

/-! ### Leontief exchange economies and strictly positive column-stochastic stationary vectors -/

/-- A **Leontief Arrow–Debreu exchange economy** ([CodenottiVaradarajan2007], Section 6.5.2,
p. 152): each trader `i : I` has nonnegative endowment `endowment i` and nonnegative Leontief
desired-proportion vector `proportion i`. -/
structure LeontiefExchangeMarket (I G : Type*) where
  /-- Initial endowment `endowment i g` of good `g` held by trader `i`. -/
  endowment : I → G → ℝ
  /-- Desired fixed proportions `proportion i g` of trader `i`. -/
  proportion : I → G → ℝ
  /-- Initial endowments are nonnegative. -/
  endowment_nonneg : ∀ (i : I) (g : G), 0 ≤ endowment i g
  /-- Desired proportions are nonnegative. -/
  proportion_nonneg : ∀ (i : I) (g : G), 0 ≤ proportion i g

namespace LeontiefExchangeMarket

variable {I G : Type*} [Fintype G] (E : LeontiefExchangeMarket I G)

/-- View `E` as a general `ExchangeMarket I G` with `leontiefUtility (E.proportion i)`. -/
noncomputable def toExchangeMarket : ExchangeMarket I G where
  endowment := E.endowment
  utility i := leontiefUtility (E.proportion i)
  endowment_nonneg := E.endowment_nonneg

@[simp] theorem toExchangeMarket_endowment : E.toExchangeMarket.endowment = E.endowment := by rfl

@[simp] theorem toExchangeMarket_utility (i : I) :
    E.toExchangeMarket.utility i = leontiefUtility (E.proportion i) := by rfl

end LeontiefExchangeMarket

/-- Existence and uniqueness of the stationary probability vector of a nonnegative matrix `K` that
is strictly positive on `s × s`, vanishes on the rows outside `s`, and has unit column sums on `s`
(a column-stochastic matrix with a single closed, aperiodic class `s`): existence via
`Matrix.exists_vecMul_eq_self_of_mem_rowStochastic`, uniqueness via strict `ℓ₁` contraction. -/
private theorem existsUnique_stationary_of_pos_on {T : Type*} [Fintype T] {K : Matrix T T ℝ}
    {s : T → Prop} (hs : ∃ i, s i) (hnn : ∀ i j, 0 ≤ K i j) (hpos : ∀ i j, s i → s j → 0 < K i j)
    (hzero : ∀ i j, ¬ s i → K i j = 0) (hcol : ∀ j, s j → ∑ i : T, K i j = 1) :
    ∃ v₀ : T → ℝ, IsMixedStrategy v₀ ∧ K *ᵥ v₀ = v₀ ∧
      ∀ v : T → ℝ, K *ᵥ v = v → v = (∑ i : T, v i) • v₀ := by
  classical
  obtain ⟨j₀, hj₀⟩ := hs
  have : Nonempty T := ⟨j₀⟩
  let K' : Matrix T T ℝ := of fun i j => K i (if s j then j else j₀)
  have hK' : K'ᵀ ∈ rowStochastic ℝ T := mem_rowStochastic_iff_sum.2 ⟨fun i j => hnn _ _, fun j => by
    by_cases hj : s j <;> simp [K', hj, hcol, hj₀]⟩
  obtain ⟨v₀, hv₀_nn, hv₀_sum, hv₀⟩ := exists_vecMul_eq_self_of_mem_rowStochastic hK'
  rw [vecMul_transpose] at hv₀
  have hv₀_off : ∀ i, ¬ s i → v₀ i = 0 := fun i hi => by
    simp only [← congrFun hv₀ i, K', mulVec, dotProduct, of_apply, hzero i _ hi, zero_mul,
      sum_const_zero]
  have hv₀_fix : K *ᵥ v₀ = v₀ := by
    conv_rhs => rw [← hv₀]
    exact funext fun i => sum_congr rfl fun j _ => by by_cases hj : s j <;> simp [K', hj, hv₀_off]
  refine ⟨v₀, isMixedStrategy_iff.2 ⟨hv₀_nn, hv₀_sum⟩, hv₀_fix,
    fun v hv_fix => by_contra fun hne => ?_⟩
  set w : T → ℝ := v - (∑ i : T, v i) • v₀
  have hw_fix : K *ᵥ w = w := by rw [mulVec_sub, mulVec_smul, hv_fix, hv₀_fix]
  have hw_off : ∀ i, ¬ s i → w i = 0 := fun i hi => by
    simp only [← congrFun hw_fix i, mulVec, dotProduct, hzero i _ hi, zero_mul, sum_const_zero]
  have hw_sum : ∑ i : T, w i = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, hv₀_sum,
      mul_one, sub_self]
  have hw_ne : ∃ i ∈ univ, w i ≠ 0 :=
    (Function.ne_iff.1 hne).imp fun i hi => ⟨mem_univ i, sub_ne_zero.2 hi⟩
  obtain ⟨j₁, -, hj₁⟩ := exists_pos_of_sum_zero_of_exists_nonzero w hw_sum hw_ne
  obtain ⟨j₂, -, hj₂⟩ := exists_pos_of_sum_zero_of_exists_nonzero (s := univ) (-w)
    (by simp only [Pi.neg_apply, sum_neg_distrib, hw_sum, neg_zero]) (by simpa using hw_ne)
  simp only [Pi.neg_apply, neg_pos] at hj₂
  have hs_of : ∀ j, w j ≠ 0 → s j := fun j hj => by_contra fun h => hj (hw_off j h)
  have hle (i : T) : |w i| ≤ ∑ j : T, K i j * |w j| := congrFun hw_fix i ▸
    (abs_sum_le_sum_abs _ _).trans_eq
      (sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hnn i j)])
  have hlt : |w j₁| < ∑ j : T, K j₁ j * |w j| := by
    rw [abs_of_pos hj₁, ← congrFun hw_fix j₁]
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hnn j₁ j))
      ⟨j₂, mem_univ _, mul_lt_mul_of_pos_left (by linarith [abs_of_neg hj₂])
        (hpos j₁ j₂ (hs_of j₁ hj₁.ne') (hs_of j₂ hj₂.ne))⟩
  have hcolw : ∑ i : T, ∑ j : T, K i j * |w j| = ∑ j : T, |w j| :=
    sum_comm.trans <| sum_congr rfl fun j _ =>
      (em (s j)).elim (fun hj => by rw [← sum_mul, hcol j hj, one_mul])
        fun hj => by simp [hw_off j hj]
  linarith [sum_lt_sum (fun i _ => hle i) ⟨j₁, mem_univ _, hlt⟩]

/-! ### §6.5.2 Bimatrix-to-Leontief exchange economy correspondence -/

section BimatrixCorrespondence

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Bimatrix-to-Leontief exchange economy** ([CodenottiVaradarajan2007], Section 6.5.2, p. 152;
Codenotti–Saberi–Varadarajan–Ye 2006): given a bimatrix game `G : BimatrixGame M N` with strictly
positive payoff matrices `A, B > 0`, construct the bipartite Leontief exchange economy on `M ⊕ N`
where each trader `t` is endowed with one unit of good `t`, trader `inl i` desires goods `inr j` in
proportions given by row `i` of `B`, and trader `inr j` desires goods `inl i` in proportions given
by column `j` of `A`. -/
noncomputable def bimatrixLeontiefMarket (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) :
    LeontiefExchangeMarket (M ⊕ N) (M ⊕ N) where
  endowment t g := open Classical in if g = t then 1 else 0
  proportion t g :=
    match t, g with
    | Sum.inl i, Sum.inr j => G.B i j
    | Sum.inr j, Sum.inl i => G.A i j
    | _, _ => 0
  endowment_nonneg t g := by
    classical
    split_ifs <;> norm_num
  proportion_nonneg t g := by
    cases t <;> cases g
    · exact le_rfl
    · exact (hB _ _).le
    · exact (hA _ _).le
    · exact le_rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inl_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (i i' : M) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inl i) (Sum.inl i') = 0 := by rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inl_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (i : M) (j : N) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inl i) (Sum.inr j) = G.B i j := by rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inr_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (j : N) (i : M) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inr j) (Sum.inl i) = G.A i j := by rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inr_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (j j' : N) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inr j) (Sum.inr j') = 0 := by rfl

@[simp] theorem bimatrixLeontiefMarket_totalSupply (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (g : M ⊕ N) :
    (bimatrixLeontiefMarket G hA hB).toExchangeMarket.totalSupply g = 1 := by
  classical
  simp [ExchangeMarket.totalSupply_eq_sum, bimatrixLeontiefMarket]

@[simp] theorem bimatrixLeontiefMarket_income (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) (t : M ⊕ N) :
    (bimatrixLeontiefMarket G hA hB).toExchangeMarket.income π t = π t := by
  classical
  simp only [ExchangeMarket.income_eq, expenditure_eq_sum,
    LeontiefExchangeMarket.toExchangeMarket_endowment, bimatrixLeontiefMarket, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

@[simp] theorem bimatrixLeontiefMarket_cost_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) (i : M) :
    expenditure π ((bimatrixLeontiefMarket G hA hB).proportion (Sum.inl i)) =
      (G.B *ᵥ (π ∘ Sum.inr)) i := by
  simp only [expenditure_eq_sum, Fintype.sum_sum_type, bimatrixLeontiefMarket_proportion_inl_inl,
    bimatrixLeontiefMarket_proportion_inl_inr, mul_comm (π _), zero_mul, sum_const_zero, zero_add,
    mulVec, dotProduct, Function.comp_apply]

@[simp] theorem bimatrixLeontiefMarket_cost_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) (j : N) :
    expenditure π ((bimatrixLeontiefMarket G hA hB).proportion (Sum.inr j)) =
      ((π ∘ Sum.inl) ᵥ* G.A) j := by
  simp only [expenditure_eq_sum, Fintype.sum_sum_type, bimatrixLeontiefMarket_proportion_inr_inl,
    bimatrixLeontiefMarket_proportion_inr_inr, mul_zero, sum_const_zero, add_zero, vecMul,
    dotProduct, Function.comp_apply]

/-- Normalized competitive equilibrium price predicate for `bimatrixLeontiefMarket`: `π` sums to
`1` and supports some competitive equilibrium allocation `X`. -/
@[expose] def IsBimatrixLeontiefEquilibriumPrice (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) : Prop :=
  (∑ g : M ⊕ N, π g = 1) ∧
    ∃ X : (M ⊕ N) → (M ⊕ N) → ℝ,
      (bimatrixLeontiefMarket G hA hB).toExchangeMarket.IsCompetitiveEquilibrium X π

omit [Fintype M] [Fintype N] in
/-- Every trader of `bimatrixLeontiefMarket` desires some good. -/
private theorem bimatrixLeontiefMarket_exists_proportion_pos [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) :
    ∀ t, ∃ g, 0 < (bimatrixLeontiefMarket G hA hB).proportion t g
  | Sum.inl i => ⟨Sum.inr (Classical.arbitrary N), hB i _⟩
  | Sum.inr j => ⟨Sum.inl (Classical.arbitrary M), hA _ j⟩

/-- Demand for good `inl i` when every trader `t` buys `W t` units of utility. -/
private theorem bimatrixLeontiefMarket_sum_proportion_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (W : M ⊕ N → ℝ) (i : M) :
    ∑ t, W t * (bimatrixLeontiefMarket G hA hB).proportion t (Sum.inl i) =
      (G.A *ᵥ (W ∘ Sum.inr)) i := by
  simp [Fintype.sum_sum_type, mulVec, dotProduct, mul_comm]

/-- Demand for good `inr j` when every trader `t` buys `W t` units of utility. -/
private theorem bimatrixLeontiefMarket_sum_proportion_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (W : M ⊕ N → ℝ) (j : N) :
    ∑ t, W t * (bimatrixLeontiefMarket G hA hB).proportion t (Sum.inr j) =
      ((W ∘ Sum.inl) ᵥ* G.B) j := by
  simp [Fintype.sum_sum_type, vecMul, dotProduct]

/-- **Characterization of equilibrium price vectors** `π` of `bimatrixLeontiefMarket`: writing
`p = π ∘ inl`, `q = π ∘ inr`, `U i = p i / (B *ᵥ q) i` and `V j = q j / (p ᵥ* A) j` for the traders'
utility levels, `π` supports a competitive equilibrium iff `π ≥ 0`, all unit-utility costs are
positive, `(A *ᵥ V) i ≤ 1` with equality when `p i > 0`, and `(U ᵥ* B) j ≤ 1` with equality when
`q j > 0`. The equilibrium allocation is `X t = W t • proportion t` at utility levels `W`. -/
private theorem bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff
    [Nonempty M] [Nonempty N] {G : BimatrixGame M N} {hA : ∀ i j, 0 < G.A i j}
    {hB : ∀ i j, 0 < G.B i j} {π : M ⊕ N → ℝ} :
    (∃ X, (bimatrixLeontiefMarket G hA hB).toExchangeMarket.IsCompetitiveEquilibrium X π) ↔
      let p : M → ℝ := π ∘ Sum.inl
      let q : N → ℝ := π ∘ Sum.inr
      let U : M → ℝ := fun i => p i / (G.B *ᵥ q) i
      let V : N → ℝ := fun j => q j / (p ᵥ* G.A) j
      (∀ g, 0 ≤ π g) ∧ (∀ i, 0 < (G.B *ᵥ q) i) ∧ (∀ j, 0 < (p ᵥ* G.A) j) ∧
        (∀ i, (G.A *ᵥ V) i ≤ 1 ∧ (0 < p i → (G.A *ᵥ V) i = 1)) ∧
        (∀ j, (U ᵥ* G.B) j ≤ 1 ∧ (0 < q j → (U ᵥ* G.B) j = 1)) := by
  set E := bimatrixLeontiefMarket G hA hB
  set c : M ⊕ N → ℝ := fun t => expenditure π (E.proportion t) with hc_def
  set W : M ⊕ N → ℝ := fun t => π t / c t with hW_def
  have hpos := bimatrixLeontiefMarket_exists_proportion_pos G hA hB
  have hdem (b t) : b ∈ E.toExchangeMarket.demandSet π t ↔
      b ∈ demandSet (leontiefUtility (E.proportion t)) π (π t) := by
    rw [ExchangeMarket.mem_demandSet, E.toExchangeMarket_utility, bimatrixLeontiefMarket_income]
  have hexcess (X g) : E.toExchangeMarket.excessDemand X g = ∑ t, X t g - 1 := by
    rw [ExchangeMarket.excessDemand_eq, bimatrixLeontiefMarket_totalSupply]
  have key : (∃ X, E.toExchangeMarket.IsCompetitiveEquilibrium X π) ↔
      (∀ g, 0 ≤ π g) ∧ (∀ t, 0 < c t) ∧
        ∀ g, ∑ t, W t * E.proportion t g ≤ 1 ∧ (0 < π g → ∑ t, W t * E.proportion t g = 1) := by
    refine ⟨fun ⟨X, hπ, hX, hle, hcomp⟩ => ?_, fun ⟨hπ, hc, hW⟩ => ?_⟩
    · have hXdem (t) := (hdem _ _).1 (hX t)
      have hc (t) : 0 < c t :=
        (expenditure_nonneg hπ (E.proportion_nonneg t)).lt_of_ne' fun h0 => by
          simpa [demandSet_leontiefUtility_eq_empty_of_cost_zero (E.proportion_nonneg t) (hpos t)
            (hπ t) h0] using hXdem t
      refine ⟨hπ, hc, fun g => ⟨?_, fun hg =>
        (sub_eq_zero.1 (hexcess X g ▸ (mul_eq_zero.1 (hcomp g)).resolve_left hg.ne')) ▸
          sum_congr rfl fun t _ => (eq_proportion_of_mem_demandSet_leontiefUtility
            (E.proportion_nonneg t) (hpos t) hπ (hπ t) (hc t) (hXdem t) hg).symm⟩⟩
      linarith [hexcess X g, hle g, sum_le_sum fun t (_ : t ∈ univ) =>
        mul_le_of_mem_demandSet_leontiefUtility (E.proportion_nonneg t) (hpos t) hπ (hπ t)
          (hc t) (hXdem t) g]
    · refine ⟨fun t => W t • E.proportion t, hπ, fun t => (hdem _ _).2 <|
        (mem_demandSet_leontiefUtility_iff (E.proportion_nonneg t) (hpos t) hπ (hπ t) (hc t)).2
          ⟨⟨fun g => mul_nonneg (div_nonneg (hπ t) (hc t).le) (E.proportion_nonneg t g), by
            rw [expenditure_smul_right, div_mul_cancel₀ _ (hc t).ne']⟩, fun _ _ => le_rfl⟩,
        fun g => by simpa only [hexcess, Pi.smul_apply, smul_eq_mul, sub_nonpos] using (hW g).1,
        fun g => ?_⟩
      simp only [hexcess, Pi.smul_apply, smul_eq_mul, mul_eq_zero, sub_eq_zero]
      exact (hπ g).eq_or_lt.imp Eq.symm (hW g).2
  rw [key]
  simp only [E, Sum.forall, hW_def, hc_def, bimatrixLeontiefMarket_sum_proportion_inl,
    bimatrixLeontiefMarket_sum_proportion_inr, bimatrixLeontiefMarket_cost_inl,
    bimatrixLeontiefMarket_cost_inr, Function.comp_def, forall_and]
  tauto

/-- Explicit mixed-strategy profile extracted from an equilibrium price vector `π` of
`bimatrixLeontiefMarket`: normalize the Leontief equilibrium utility profiles
`U i = π (inl i) / (B *ᵥ q) i` and `V j = π (inr j) / (p ᵥ* A) j`. -/
@[expose] noncomputable def bimatrixLeontiefToStrategy (G : BimatrixGame M N) (π : M ⊕ N → ℝ) :
    (M → ℝ) × (N → ℝ) :=
  let U : M → ℝ := fun i => π (Sum.inl i) / (G.B *ᵥ (π ∘ Sum.inr)) i
  let V : N → ℝ := fun j => π (Sum.inr j) / ((π ∘ Sum.inl) ᵥ* G.A) j
  ((∑ i : M, U i)⁻¹ • U, (∑ j : N, V j)⁻¹ • V)

/-- Shared single-player best-response step for `bimatrixLeontiefMarket_isNash_of_equilibriumPrice`:
if `r ≥ 0` is nonzero, `c > 0`, `v ≥ 0`, and `(C *ᵥ v) k ≤ 1` with equality whenever `r k > 0`,
then normalizing `u k = r k / c k` gives a mixed strategy supported on pure best responses to
normalized `v`. -/
private theorem isMixedStrategy_and_bestResponse_of_le_one {K L : Type*} [Fintype K] [Fintype L]
    {C : Matrix K L ℝ} {r c : K → ℝ} {v : L → ℝ} (hr : ∀ k, 0 ≤ r k) (hc : ∀ k, 0 < c k)
    (hv : ∀ l, 0 ≤ v l) (hr_ne : r ≠ 0)
    (hCv : ∀ k, (C *ᵥ v) k ≤ 1 ∧ (0 < r k → (C *ᵥ v) k = 1)) :
    let u : K → ℝ := fun k => r k / c k
    IsMixedStrategy ((∑ k, u k)⁻¹ • u) ∧
      ∀ k, 0 < ((∑ k', u k')⁻¹ • u) k →
        ∀ k', (C *ᵥ ((∑ l, v l)⁻¹ • v)) k' ≤ (C *ᵥ ((∑ l, v l)⁻¹ • v)) k := by
  intro u
  have hu_nn (k : K) : 0 ≤ u k := div_nonneg (hr k) (hc k).le
  have hu_ne : u ≠ 0 := fun h => hr_ne (funext fun k =>
    (div_eq_zero_iff.1 (congrFun h k)).resolve_right (hc k).ne')
  have hu_inv : 0 ≤ (∑ k, u k)⁻¹ := inv_nonneg.2 (sum_nonneg fun k _ => hu_nn k)
  have hv_inv : 0 ≤ (∑ l, v l)⁻¹ := inv_nonneg.2 (sum_nonneg fun l _ => hv l)
  refine ⟨isMixedStrategy_inv_sum_smul hu_nn hu_ne, fun k hk k' => ?_⟩
  have hrk : 0 < r k := (div_pos_iff_of_pos_right (hc k)).1 (pos_of_mul_pos_right hk hu_inv)
  simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, (hCv k).2 hrk]
  exact mul_le_mul_of_nonneg_left (hCv k').1 hv_inv

/-- **Market equilibrium → Bimatrix Nash equilibrium** ([CodenottiVaradarajan2007], Section 6.5.2,
p. 152): any competitive equilibrium `(X, π)` of `bimatrixLeontiefMarket G hA hB` projects via
`bimatrixLeontiefToStrategy G π` to a mixed Nash equilibrium `(x, y)` of `G`. -/
theorem bimatrixLeontiefMarket_isNash_of_equilibriumPrice [Nonempty M] [Nonempty N]
    {G : BimatrixGame M N} {hA : ∀ i j, 0 < G.A i j} {hB : ∀ i j, 0 < G.B i j}
    {X : (M ⊕ N) → (M ⊕ N) → ℝ} {π : M ⊕ N → ℝ}
    (heq : (bimatrixLeontiefMarket G hA hB).toExchangeMarket.IsCompetitiveEquilibrium X π) :
    G.IsNash (bimatrixLeontiefToStrategy G π).1 (bimatrixLeontiefToStrategy G π).2 := by
  obtain ⟨hπ, hcost_inl, hcost_inr, hAV, hUB⟩ :=
    bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff.1 ⟨X, heq⟩
  have hp_ne : (π ∘ Sum.inl) ≠ 0 := fun h =>
    (hcost_inr (Classical.arbitrary N)).ne' (by simp [h])
  have hq_ne : (π ∘ Sum.inr) ≠ 0 := fun h =>
    (hcost_inl (Classical.arbitrary M)).ne' (by simp [h])
  rw [BimatrixGame.isNash_iff, BimatrixGame.isBestResponse₁_iff, BimatrixGame.isBestResponse₂_iff]
  refine ⟨by
      simpa only [bimatrixLeontiefToStrategy, BimatrixGame.isPureBestResponse₁_iff] using
        isMixedStrategy_and_bestResponse_of_le_one (C := G.A) (fun i => hπ _) hcost_inl
          (fun j => div_nonneg (hπ _) (hcost_inr j).le) hp_ne
          (by simpa only [Function.comp_apply] using hAV),
    by
      simpa only [bimatrixLeontiefToStrategy, BimatrixGame.isPureBestResponse₂_iff,
          ← mulVec_transpose G.B] using
        isMixedStrategy_and_bestResponse_of_le_one (C := G.Bᵀ) (fun j => hπ _) hcost_inr
          (fun i => div_nonneg (hπ _) (hcost_inl i).le) hq_ne
          (by simpa only [mulVec_transpose, Function.comp_apply] using hUB)⟩

/-- If `x` is the normalization of `p / c₁`, `y` is the normalization of `r / c₂`, and
`((p / c₁) ᵥ* C) j = 1` whenever `0 < r j`, then `p i = ((y ⬝ᵥ (x ᵥ* C))⁻¹ • x) i * c₁ i`. -/
private theorem eq_inv_dotProduct_smul_of_inv_sum_smul_eq {M N : Type*} [Fintype M] [Fintype N]
    {C : Matrix M N ℝ} {p c₁ x : M → ℝ} {r c₂ y : N → ℝ}
    (hc₁ : ∀ i, 0 < c₁ i) (hx : (∑ i, p i / c₁ i)⁻¹ • (fun i => p i / c₁ i) = x)
    (hx_ms : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (hr : ∀ j, 0 ≤ r j) (hc₂ : ∀ j, 0 < c₂ j)
    (hy_eq : (∑ j, r j / c₂ j)⁻¹ • (fun j => r j / c₂ j) = y)
    (h1 : ∀ j, 0 < r j → ((fun i => p i / c₁ i) ᵥ* C) j = 1) :
    ∀ i, p i = ((y ⬝ᵥ (x ᵥ* C))⁻¹ • x) i * c₁ i := by
  let u : M → ℝ := fun i => p i / c₁ i
  have ha : ∑ i, u i ≠ 0 := fun h => hx_ms.ne_zero (by rw [← hx, h, _root_.inv_zero, zero_smul])
  have h1' : ∀ j, 0 < y j → (u ᵥ* C) j = 1 := fun j hj =>
    h1 j <| (div_pos_iff_of_pos_right (hc₂ j)).1 <| pos_of_mul_pos_right (hy_eq ▸ hj) <|
      inv_nonneg.2 (sum_nonneg fun k _ => div_nonneg (hr k) (hc₂ k).le)
  have hu : u = (y ⬝ᵥ (x ᵥ* C))⁻¹ • x := by
    rw [← hx, smul_vecMul, dotProduct_smul, hy.dotProduct_eq_of_forall_pos h1', smul_eq_mul,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ ha, one_smul]
  exact fun i =>
    (div_mul_cancel₀ (p i) (hc₁ i).ne').symm.trans (congrArg (· * c₁ i) (congrFun hu i))

/-- **Bimatrix Nash equilibrium → Unique normalized market equilibrium price**
([CodenottiVaradarajan2007], Section 6.5.2, p. 152): every mixed Nash equilibrium `(x, y)` of a
strictly positive bimatrix game `G` induces a **unique** normalized competitive equilibrium price
vector `π` (`∑ g, π g = 1`) of `bimatrixLeontiefMarket G hA hB` satisfying
`bimatrixLeontiefToStrategy G π = (x, y)`. -/
theorem bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash [Nonempty M] [Nonempty N]
    {G : BimatrixGame M N} {hA : ∀ i j, 0 < G.A i j} {hB : ∀ i j, 0 < G.B i j}
    {x : M → ℝ} {y : N → ℝ} (hnash : G.IsNash x y) :
    ∃! π : M ⊕ N → ℝ,
      IsBimatrixLeontiefEquilibriumPrice G hA hB π ∧
        bimatrixLeontiefToStrategy G π = (x, y) := by
  obtain ⟨hbr1, hbr2⟩ := BimatrixGame.isNash_iff.1 hnash
  have hx_ms := hbr1.isMixedStrategy
  have hy_ms := hbr2.isMixedStrategy
  have hv₁ := G.payoff₁_pos hA hx_ms hy_ms
  have hv₂ := G.payoff₂_pos hB hx_ms hy_ms
  set U : M → ℝ := (G.payoff₂ x y)⁻¹ • x
  set V : N → ℝ := (G.payoff₁ x y)⁻¹ • y
  have hU_pos (i : M) : 0 < U i ↔ 0 < x i := smul_pos_iff_of_pos_left (inv_pos.2 hv₂)
  have hV_pos (j : N) : 0 < V j ↔ 0 < y j := smul_pos_iff_of_pos_left (inv_pos.2 hv₁)
  have hU_nn (i : M) : 0 ≤ U i := smul_nonneg (inv_pos.2 hv₂).le (hx_ms.nonneg i)
  have hAV (i : M) : (G.A *ᵥ V) i ≤ 1 ∧ (0 < U i → (G.A *ᵥ V) i = 1) := by
    simp only [V, hU_pos, mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hv₁, mul_one]
    exact ⟨hbr1.le_payoff₁ i, fun h => by rw [← hbr1.payoff₁_eq_of_pos h, inv_mul_cancel₀ hv₁.ne']⟩
  have hUB (j : N) : (U ᵥ* G.B) j ≤ 1 ∧ (0 < V j → (U ᵥ* G.B) j = 1) := by
    simp only [U, hV_pos, smul_vecMul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hv₂, mul_one]
    exact ⟨hbr2.le_payoff₂ j, fun h => by rw [← hbr2.payoff₂_eq_of_pos h, inv_mul_cancel₀ hv₂.ne']⟩
  let P : Matrix M N ℝ := of fun i j => U i * G.B i j
  let Q : Matrix N M ℝ := of fun j i => V j * G.A i j
  have hP (q : N → ℝ) (i : M) : (P *ᵥ q) i = U i * (G.B *ᵥ q) i := by
    simp only [P, mulVec, dotProduct, of_apply, mul_sum, mul_assoc]
  have hQ (p : M → ℝ) (j : N) : (Q *ᵥ p) j = V j * (p ᵥ* G.A) j := by
    simp only [Q, mulVec, vecMul, dotProduct, of_apply, mul_sum, mul_assoc, mul_comm (G.A _ j)]
  have hQP_nn (j k : N) (i : M) : 0 ≤ Q j i * P i k := mul_nonneg
    (mul_nonneg (smul_nonneg (inv_pos.2 hv₁).le (hy_ms.nonneg j)) (hA i j).le)
    (mul_nonneg (hU_nn i) (hB i k).le)
  obtain ⟨i₀, hi₀⟩ := hx_ms.exists_pos
  obtain ⟨q₀, hq₀_ms, hq₀_fix, hq₀_uniq⟩ :=
    existsUnique_stationary_of_pos_on (K := Q * P) (s := fun j => 0 < y j) hy_ms.exists_pos
      (fun j k => sum_nonneg fun i _ => hQP_nn j k i)
      (fun j k hj _ => sum_pos' (fun i _ => hQP_nn j k i) ⟨i₀, mem_univ _,
        mul_pos (mul_pos ((hV_pos j).2 hj) (hA i₀ j)) (mul_pos ((hU_pos i₀).2 hi₀) (hB i₀ k))⟩)
      (fun j k hj => sum_eq_zero fun i _ => by simp [Q, V, (not_lt.1 hj).antisymm (hy_ms.nonneg j)])
      (fun k hk => by
        rw [← (hUB k).2 ((hV_pos k).2 hk), vecMul, dotProduct]
        simp only [Matrix.mul_apply, P, Q, of_apply]
        refine sum_comm.trans <| sum_congr rfl fun i _ => (hx_ms.nonneg i).eq_or_lt.elim
          (fun h => by simp [U, ← h]) fun h => by
            rw [← sum_mul, show ∑ j, V j * G.A i j = 1 by
              simpa only [mulVec, dotProduct, mul_comm] using (hAV i).2 ((hU_pos i).2 h), one_mul])
  have hBq₀ (i : M) : 0 < (G.B *ᵥ q₀) i := by
    simpa only [mulVec, dotProduct_comm] using hq₀_ms.dotProduct_pos (hB i)
  let π₀ : M ⊕ N → ℝ := Sum.elim (P *ᵥ q₀) q₀
  have hπ₀_nn : ∀ g, 0 ≤ π₀ g
    | Sum.inl i => by simpa only [π₀, Sum.elim_inl, hP] using mul_nonneg (hU_nn i) (hBq₀ i).le
    | Sum.inr j => hq₀_ms.nonneg j
  set a : ℝ := (∑ g, π₀ g)⁻¹
  have ha : 0 < a := inv_pos.2 <| hq₀_ms.exists_pos.elim fun j₀ hj₀ =>
    sum_pos' (fun g _ => hπ₀_nn g) ⟨Sum.inr j₀, mem_univ _, hj₀⟩
  let π : M ⊕ N → ℝ := a • π₀
  have hπ_ms : IsMixedStrategy π := isMixedStrategy_inv_sum_smul hπ₀_nn
    fun h => hq₀_ms.ne_zero (funext fun j => congrFun h (Sum.inr j))
  have hp : π ∘ Sum.inl = P *ᵥ (π ∘ Sum.inr) := (mulVec_smul P a q₀).symm
  have hq : π ∘ Sum.inr = Q *ᵥ (π ∘ Sum.inl) :=
    (mulVec_smul Q a (P *ᵥ q₀)).symm ▸ congrArg (a • ·) (mulVec_mulVec q₀ Q P ▸ hq₀_fix).symm
  have hcost_inl (i : M) : 0 < (G.B *ᵥ (π ∘ Sum.inr)) i := by
    simpa only [show π ∘ Sum.inr = a • q₀ from rfl, mulVec_smul, Pi.smul_apply, smul_eq_mul] using
      mul_pos ha (hBq₀ i)
  have hcost_inr (j : N) : 0 < ((π ∘ Sum.inl) ᵥ* G.A) j := sum_pos'
    (fun i _ => mul_nonneg (hπ_ms.nonneg _) (hA i j).le) ⟨i₀, mem_univ _,
      mul_pos ((congrFun hp i₀ ▸ hP _ i₀).symm ▸
        mul_pos ((hU_pos i₀).2 hi₀) (hcost_inl i₀)) (hA i₀ j)⟩
  have hUπ : (fun i => π (Sum.inl i) / (G.B *ᵥ (π ∘ Sum.inr)) i) = U :=
    funext fun i => (div_eq_iff (hcost_inl i).ne').2 ((congrFun hp i).trans (hP _ i))
  have hVπ : (fun j => π (Sum.inr j) / ((π ∘ Sum.inl) ᵥ* G.A) j) = V :=
    funext fun j => (div_eq_iff (hcost_inr j).ne').2 ((congrFun hq j).trans (hQ _ j))
  refine ⟨π, ⟨⟨hπ_ms.sum_eq_one,
      (bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff (hA := hA) (hB := hB)).2
        ⟨hπ_ms.nonneg, hcost_inl, hcost_inr,
          fun i => hVπ.symm ▸ ⟨(hAV i).1, fun h => (hAV i).2 (hUπ ▸ div_pos h (hcost_inl i))⟩,
          fun j => hUπ.symm ▸ ⟨(hUB j).1, fun h => (hUB j).2 (hVπ ▸ div_pos h (hcost_inr j))⟩⟩⟩,
      by
        simp only [bimatrixLeontiefToStrategy, hUπ, hVπ, U, V, Pi.smul_apply, smul_eq_mul,
          ← mul_sum, hx_ms.sum_eq_one, hy_ms.sum_eq_one, mul_one, inv_inv, smul_smul,
          mul_inv_cancel₀ hv₁.ne', mul_inv_cancel₀ hv₂.ne', one_smul]⟩, ?_⟩
  rintro π' ⟨⟨hπ'_sum, hEq'⟩, hproj'⟩
  obtain ⟨hπ', hc'_inl, hc'_inr, hAV', hUB'⟩ :=
    bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff.1 hEq'
  obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hproj'
  have hp' : π' ∘ Sum.inl = P *ᵥ (π' ∘ Sum.inr) := funext fun i => by
    simpa only [Function.comp_apply, hP, U, ← BimatrixGame.payoff₂_eq_dotProduct] using
      eq_inv_dotProduct_smul_of_inv_sum_smul_eq (C := G.B) hc'_inl hx_eq hx_ms hy_ms
        (fun j => hπ' _) hc'_inr hy_eq (fun j hj => (hUB' j).2 hj) i
  have hq' : π' ∘ Sum.inr = Q *ᵥ (π' ∘ Sum.inl) := funext fun j => by
    simpa only [Function.comp_apply, hQ, V, vecMul_transpose,
        ← BimatrixGame.payoff₁_eq_dotProduct] using
      eq_inv_dotProduct_smul_of_inv_sum_smul_eq (C := G.Aᵀ) hc'_inr hy_eq hy_ms hx_ms
        (fun i => hπ' _) hc'_inl hx_eq
        (fun i hi => congrFun (vecMul_transpose G.A _) i ▸ (hAV' i).2 hi) j
  set b : ℝ := ∑ j, π' (Sum.inr j)
  have hq'_eq : π' ∘ Sum.inr = b • q₀ := hq₀_uniq _ (by rw [← mulVec_mulVec, ← hp', ← hq'])
  have hp'_eq : π' ∘ Sum.inl = b • (P *ᵥ q₀) := by rw [hp', hq'_eq, mulVec_smul]
  have hπ'_eq : π' = b • π₀ := funext fun
    | Sum.inl i => congrFun hp'_eq i
    | Sum.inr j => congrFun hq'_eq j
  exact IsMixedStrategy.eq_of_smul_eq_smul (c := a) (c' := b)
    (isMixedStrategy_iff.2 ⟨hπ', hπ'_sum⟩) hπ_ms ha.ne' (by rw [hπ'_eq, smul_comm])

/-- **One-to-one correspondence between bimatrix Nash equilibria and normalized Leontief market
equilibrium prices** ([CodenottiVaradarajan2007], Section 6.5.2, p. 152;
Codenotti–Saberi–Varadarajan–Ye 2006). -/
noncomputable def bimatrixLeontiefNashEquivEquilibriumPrice [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) :
    {xy : (M → ℝ) × (N → ℝ) // G.IsNash xy.1 xy.2} ≃
      {π : M ⊕ N → ℝ // IsBimatrixLeontiefEquilibriumPrice G hA hB π} where
  toFun xy :=
    let hEx := bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash
      (hA := hA) (hB := hB) xy.property
    ⟨hEx.choose, hEx.choose_spec.left.left⟩
  invFun π :=
    ⟨bimatrixLeontiefToStrategy G π.val,
      bimatrixLeontiefMarket_isNash_of_equilibriumPrice π.property.right.choose_spec⟩
  left_inv xy := by
    let hEx := bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash
      (hA := hA) (hB := hB) xy.property
    exact Subtype.ext hEx.choose_spec.left.right
  right_inv π := by
    apply Subtype.ext
    have hnash : G.IsNash (bimatrixLeontiefToStrategy G π.val).1
        (bimatrixLeontiefToStrategy G π.val).2 :=
      bimatrixLeontiefMarket_isNash_of_equilibriumPrice π.property.right.choose_spec
    exact ((bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash
      (hA := hA) (hB := hB) hnash).choose_spec.right π.val ⟨π.property, rfl⟩).symm

@[simp] theorem bimatrixLeontiefNashEquivEquilibriumPrice_symm_apply
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j)
    (π : {π : M ⊕ N → ℝ // IsBimatrixLeontiefEquilibriumPrice G hA hB π}) :
    ((bimatrixLeontiefNashEquivEquilibriumPrice G hA hB).symm π).val =
      bimatrixLeontiefToStrategy G π.val := by rfl

end BimatrixCorrespondence

end Cslib.GameTheory.Market
