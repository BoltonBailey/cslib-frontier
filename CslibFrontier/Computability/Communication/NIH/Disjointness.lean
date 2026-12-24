/-
Copyright (c) 2026 Karn Seth, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.Hellinger
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Basic.Real.ENatENNReal
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimal `Ω(n / t)` multiparty number-in-hand unique set disjointness lower bounds

This module proves the `Ω(n / t)` randomized communication-complexity lower bound for `t`-party
number-in-hand (NIH) set disjointness (`DISJ_{n, t}`) under the strict unique-intersection
promise (`UniqueDisjointDomain t n`), over the canonical `ViewProtocol` / `NIH.view` layer in
`CslibFrontier.Computability.Communication.NIH.Protocol`. In the blackboard NIH model this
`Ω(n / t)` bound is optimal for the unique-intersection promise problem `UniqueDisjointDomain t n`
(for `2 ≤ t ≤ n`), whereas on the total domain `Set.univ` the problem `disjointness t n` requires
`Ω(n + t)` communication. The proof combines the information-statistics direct-sum framework of
Bar-Yossef, Jayram, Kumar and Sivakumar
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 6,
Lemmas 6.2–6.5; Section 7, Theorem 7.1] with Jayram's *Hellinger Strikes Back* multiparty
Hellinger inequality [Jayram2009], sharpening the `Ω(n / t²)` bound of
[BarYossefJayramKumarSivakumar2004, Section 7, Theorem 7.1] to the optimal `Ω(n / t)` bound on
`UniqueDisjointDomain t n`:

1. **External information cost (`externalInfoCost_le_depth`, `condExternalInfoCost_le_depth`):**
   - For every deterministic NIH protocol `p : ViewProtocol X Z`,
     `I(X; p.leaf view X) ≤ p.depth`, and for any finite mixture of input slice distributions, the
     conditional external information cost of a public-coin NIH protocol `π` is at most `π.depth`.
2. **Multiparty Cut-and-Paste & Jayram's Hellinger theorem:**
   - Under any product input distribution `ν`, the leaf-transcript law `leafDist p ν` factors
     across players (`∏ i, ν i (p.leafSide l i)`), giving exact multiparty Hellinger Cut-and-Paste
     for disjoint player subsets `A, B` (`bhattacharyya_leafDist_cutAndPaste`,
     `hellingerSq_leafDist_cutAndPaste`).
   - Iterating the Hilbert-space variance bound over the `2 ^ m - 1` XOR-induced perfect matchings
     of `BitString m` and padding arbitrary `t` with empty subsets proves Jayram's optimal
     star-vs-diagonal Hellinger inequality (`hellingerSq_leafDist_le_four_mul_sum`):
     `h²(leafDist p μ₀, leafDist p μ₁) ≤ 4 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j _))`
     for every `t : ℕ` [Jayram2009], and at `t = 2` the sharp constant `2`
     (`hellingerSq_leafDist_le_two_mul_sum`, [BarYossefJayramKumarSivakumar2004, Section 6,
     Lemma 6.4]).
3. **Collapsing direct sum & optimal `Ω(n / t)` unique-disjointness lower bounds:**
   - Using the `t`-party collapsing distribution (`collapsingBitDist`, `collapsingSlice`) and
     super-additivity of mutual information over independent coordinates
     [BarYossefJayramKumarSivakumar2004, Section 5, Theorem 5.6, Corollary 5.7], every public-coin
     NIH protocol solving `t`-party disjointness on `UniqueDisjointDomain t n` (`2 ≤ t`) with error
     `0 ≤ ε ≤ 1 / 2` satisfies:
     * conditional information bound
       `n * (√(1 - ε) - √ε)² / (4 * t) ≤ condExternalInfoCost π ...`
       (`uniqueDisjoint_condExternalInfoCost_ge`);
     * worst-case communication bound
       `n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexity view ...`
       (`uniqueDisjoint_ecomplexity_ge`, `le_depth_of_solves_uniqueDisjoint`);
     * explicit `1 / 3`-error natural-number bound `n ≤ 72 * t * c`
       (`le_depth_of_solves_uniqueDisjoint_one_third`);
     * and the weakened `Ω(n / t)` total-domain corollaries for `disjointness t n`
       (`disjointness_ecomplexityFun_ge`, `le_depth_of_solves_disjointness_one_third`), derived by
       monotonicity from `UniqueDisjointDomain t n ⊆ Set.univ` (not tight on `Set.univ`, where
       total `disjointness t n` requires `Ω(n + t)`).

## Main definitions

* `Cslib.Communication.NIH.condExternalInfoCost`: conditional external information cost of a
  public-coin NIH protocol over a mixture of input slice distributions.
* `Cslib.Communication.NIH.leafDist`: leaf-transcript distribution of an NIH protocol under
  independent player input distributions.
* `Cslib.Communication.NIH.mixDist`: subset-indexed product distribution interpolating `μ₀` and
  `μ₁`.
* `Cslib.Communication.NIH.disjointness`, `Cslib.Communication.NIH.UniqueDisjointDomain`: `t`-party
  set disjointness on `BitString n` and its unique-intersection promise domain
  [BarYossefJayramKumarSivakumar2004, Section 7].
* `Cslib.Communication.NIH.collapsingBitDist`, `Cslib.Communication.NIH.collapsingSlice`,
  `Cslib.Communication.NIH.collapsingIndexDist`: the `t`-party collapsing coordinate,
  `n`-coordinate slice, and uniform index distributions.

## Main results

* `Cslib.Communication.NIH.externalInfoCost_le_depth`,
  `Cslib.Communication.NIH.condExternalInfoCost_le_depth`: external information cost is bounded by
  protocol depth.
* `Cslib.Communication.NIH.bhattacharyya_leafDist_cutAndPaste`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_cutAndPaste`: multiparty Hellinger Cut-and-Paste
  for disjoint player subsets.
* `Cslib.Communication.NIH.hellingerSq_leafDist_le_four_mul_sum`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_le_two_mul_sum`: Jayram's multiparty
  star-vs-diagonal squared Hellinger inequality
  (`h²(μ₀, μ₁) ≤ 4 * ∑ j, h²(μ₀, update μ₀ j (μ₁ j))`) [Jayram2009] and the sharp `t = 2` constant
  `2` [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4].
* `Cslib.Communication.NIH.uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le`: parameterized
  direct-sum step yielding `n * (√(1 - ε) - √ε)² / (C * t)` from any constant-`C` star-vs-diagonal
  squared Hellinger bound.
* `Cslib.Communication.NIH.uniqueDisjoint_condExternalInfoCost_ge`,
  `Cslib.Communication.NIH.uniqueDisjoint_ecomplexity_ge`,
  `Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint`,
  `Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint_one_third`: `Ω(n / t)` information
  and communication lower bounds for `t`-party unique set disjointness (optimal in the blackboard
  NIH model for `2 ≤ t ≤ n`)
  [BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
  Theorem 7.1], [Jayram2009].
* `Cslib.Communication.NIH.disjointness_ecomplexityFun_ge`,
  `Cslib.Communication.NIH.le_depth_of_solves_disjointness_one_third`: weakened `Ω(n / t)`
  total-domain corollaries for `t`-party set disjointness (derived from the unique-intersection
  bounds; total `disjointness t n` requires `Ω(n + t)`).

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*, Section 5 (Theorem 5.6, Corollary 5.7); Section 6,
  Lemmas 6.2–6.5; Section 7, Theorem 7.1][BarYossefJayramKumarSivakumar2004].
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*][Jayram2009].
-/

public section

namespace Cslib.Communication.NIH

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-- **Jayram's multiparty Hellinger inequality (*Hellinger Strikes Back*):** for every `t : ℕ`,
every deterministic `t`-party NIH protocol `p`, and all product input distributions `μ₀, μ₁`,
`h²(leafDist p μ₀, leafDist p μ₁) ≤ 4 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j (μ₁ j)))`
[Jayram2009]. -/
theorem hellingerSq_leafDist_le_four_mul_sum {Z : Type*}
    {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      4 * ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
  have hprod : (1 : ℝ) / 4 ≤ ∏ k ∈ Finset.range (Nat.clog 2 t), (1 - ((2 : ℝ)⁻¹) ^ (k + 1)) := by
    cases Nat.clog 2 t with
    | zero => norm_num
    | succ m =>
      have htail (r : ℕ) : (1 : ℝ) / 2 + ((2 : ℝ)⁻¹) ^ (r + 1) ≤
          ∏ k ∈ Finset.range r, (1 - ((2 : ℝ)⁻¹) ^ (k + 2)) := by
        induction r with
        | zero => norm_num
        | succ r ih =>
          rw [Finset.prod_range_succ, pow_succ, pow_succ]
          rw [pow_succ] at ih
          set x : ℝ := ((2 : ℝ)⁻¹) ^ r
          have h0 : 0 ≤ x := by positivity
          have h1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - x * 2⁻¹ * 2⁻¹ by nlinarith)]
      rw [Finset.prod_range_succ']
      nlinarith [htail m, show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (m + 1) by positivity,
        show 1 - ((2 : ℝ)⁻¹) ^ (0 + 1) = 1 / 2 by norm_num]
  linarith [prod_mul_hellingerSq_leafDist_le p μ₀ μ₁,
    mul_le_mul_of_nonneg_right hprod (hellingerSq_nonneg (leafDist p μ₀) (leafDist p μ₁))]

universe u v w

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-! ### Section 1: External information cost bound by protocol depth -/

/-- The external information cost `I(X; p.leaf view X)` of a deterministic NIH protocol is at most
its depth `p.depth`. -/
theorem externalInfoCost_le_depth [Finite (∀ i, X i)]
    (p : ViewProtocol X Z) (μ : PMF (∀ i, X i)) :
    mutualInfo (μ.map fun x => (x, p.leaf view x)) ≤ p.depth :=
  calc _ ≤ entropy ((μ.map fun x => (x, p.leaf view x)).map Prod.snd) :=
        mutualInfo_le_entropy_map_snd _
    _ ≤ Real.logb 2 (Fintype.card (Fin p.leafCount)) := entropy_le_log_card _
    _ ≤ Real.logb 2 ((2 : ℝ) ^ p.depth) :=
        Real.logb_le_logb_of_le (by norm_num) (by simp [p.leafCount_pos])
          (by rw [Fintype.card_fin]; exact_mod_cast p.leafCount_le_two_pow_depth)
    _ = p.depth := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Conditional external information cost of a public-coin NIH protocol `π` over a finite mixture of
input slice distributions `slice : κ → PMF (∀ i, X i)` weighted by `ζ : PMF κ`:
`∑ d, ζ d * ∑' p, π p * I(X; p.leaf view X | D = d)`. -/
noncomputable def condExternalInfoCost {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) : ℝ≥0∞ :=
  ∑ d, ζ d * ∑' p, π p * ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x)))

theorem condExternalInfoCost_eq {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) :
    condExternalInfoCost π ζ slice =
      ∑ d, ζ d * ∑' p, π p *
        ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x))) := by
  rw [condExternalInfoCost]

/-- The conditional external information cost of a public-coin NIH protocol is at most its depth. -/
theorem condExternalInfoCost_le_depth {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) :
    condExternalInfoCost π ζ slice ≤ (π.depth : ℝ≥0∞) := by
  rw [condExternalInfoCost]
  calc _ ≤ ∑ d, ζ d * ∑' p, π p * (π.depth : ℝ≥0∞) := by
        refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (tsum_le_tsum fun p => ?_) zero_le
        by_cases hp : p ∈ π.support
        · have hd : (p.depth : ℝ≥0∞) ≤ (π.depth : ℝ≥0∞) := by
            exact_mod_cast ViewProtocol.PublicCoin.depth_le_depth hp
          exact mul_le_mul_of_nonneg_left
            (((ENNReal.ofReal_le_ofReal (externalInfoCost_le_depth p (slice d))).trans_eq
              (ENNReal.ofReal_natCast _)).trans hd) zero_le
        · simp [(PMF.apply_eq_zero_iff π p).mpr hp]
    _ = (π.depth : ℝ≥0∞) := by
        simp only [ENNReal.tsum_mul_right, π.tsum_coe, one_mul, ← sum_mul,
          show ∑ d, ζ d = 1 by simpa only [tsum_fintype] using ζ.tsum_coe]

/-! ### Section 2: Multiparty set disjointness and `Ω(n / t)` lower bounds -/

/-- `t`-party set disjointness on `n`-bit strings: returns `true` iff no coordinate `i : Fin n`
is `true` for all `t` players simultaneously. -/
@[expose] def disjointness (t n : ℕ) (x : Fin t → BitString n) : Bool :=
  decide (∀ i : Fin n, ∃ j : Fin t, x j i = false)

/-- The **unique-intersection promise domain** for `t`-party set disjointness on `n`-bit strings:
every coordinate has either at most one `true` bit across the `t` players or all `t` bits `true`,
and at most one coordinate has all `t` bits `true`
[BarYossefJayramKumarSivakumar2004, Section 7]. -/
@[expose] def UniqueDisjointDomain (t n : ℕ) : Set (Fin t → BitString n) :=
  {x | (∀ i : Fin n,
          (∀ j₁ j₂ : Fin t, x j₁ i = true → x j₂ i = true → j₁ = j₂) ∨
            (∀ j : Fin t, x j i = true)) ∧
       (∀ i₁ i₂ : Fin n,
          (∀ j : Fin t, x j i₁ = true) → (∀ j : Fin t, x j i₂ = true) → i₁ = i₂)}

/-- Single-coordinate `t`-party collapsing distribution: player `d` receives a uniform random bit
while every other player `j ≠ d` deterministically receives `false`. -/
noncomputable def collapsingBitDist (t : ℕ) (d : Fin t) : PMF (Fin t → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b j => if j = d then b else false

/-- `n`-coordinate `t`-party collapsing slice distribution for player-assignment vector
`d : Fin n → Fin t`. -/
noncomputable def collapsingSlice (t n : ℕ) (d : Fin n → Fin t) : PMF (Fin t → BitString n) :=
  (PMF.pi fun i => collapsingBitDist t (d i)).map fun w j i => w i j

/-- Uniform distribution over collapsing player-assignment vectors `Fin n → Fin t` for `0 < t`. -/
noncomputable def collapsingIndexDist {t : ℕ} (ht : 0 < t) (n : ℕ) : PMF (Fin n → Fin t) :=
  @PMF.uniformOfFintype (Fin n → Fin t) _ ⟨fun _ => ⟨0, ht⟩⟩

theorem collapsingIndexDist_apply {t : ℕ} (ht : 0 < t) (n : ℕ) (d : Fin n → Fin t) :
    collapsingIndexDist ht n d = (Fintype.card (Fin n → Fin t) : ℝ≥0∞)⁻¹ := by
  rw [collapsingIndexDist, PMF.uniformOfFintype_apply]

private lemma collapsingBitDist_eq_pi (t : ℕ) (d : Fin t) :
    collapsingBitDist t d =
      PMF.pi fun j => if j = d then PMF.uniformOfFintype Bool else PMF.pure false := by
  ext v
  rw [pi_apply, collapsingBitDist]
  have hinj : Function.Injective (fun b : Bool => fun j : Fin t => if j = d then b else false) :=
    fun b₁ b₂ h => by simpa using congrFun h d
  by_cases hall : ∀ j ≠ d, v j = false
  · have hv : v = fun j => if j = d then v d else false :=
      funext fun j => by by_cases h : j = d <;> simp [h, hall]
    conv_lhs => rw [hv]
    rw [map_apply_of_injective _ hinj, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
    simp only [↓reduceIte]
    rw [prod_eq_one fun j hj => by simp [ne_of_mem_erase hj, hall j (ne_of_mem_erase hj)],
      mul_one]
  · push Not at hall
    obtain ⟨j₀, hj₀ne, hj₀⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀ne, hj₀]), PMF.map_apply,
      tsum_eq_zero_iff]
    exact fun b => ite_eq_right fun h => hj₀ (by simpa [hj₀ne] using congrFun h j₀)

/-- For a fixed assignment vector `d`, the collapsing slice factors across players and coordinates:
player `j` gets a uniform bit at coordinates `i` with `j = d i` and `false` elsewhere. -/
theorem collapsingSlice_eq_pi (t n : ℕ) (d : Fin n → Fin t) :
    collapsingSlice t n d =
      PMF.pi fun j : Fin t =>
        PMF.pi fun i : Fin n =>
          if j = d i then PMF.uniformOfFintype Bool else PMF.pure false := by
  ext x
  change (PMF.pi fun i => collapsingBitDist t (d i)).map (Equiv.piComm _) x = _
  rw [map_equiv_apply, pi_apply, pi_apply]
  simp_rw [collapsingBitDist_eq_pi, pi_apply]
  exact Finset.prod_comm

private lemma mutualInfo_bitVec_le {t : ℕ} {β : Type*} [Finite β]
    (ν : PMF ((Fin t → Bool) × β)) : mutualInfo ν ≤ t := by
  refine (mutualInfo_le_entropy_map_fst ν).trans ((entropy_le_log_card _).trans_eq ?_)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private noncomputable def coordBitDist {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (b : Bool) :
    ∀ _ : Fin t, PMF (BitString n) :=
  fun k => PMF.pi fun i =>
    if i = j then PMF.pure b
    else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false

private lemma coord_err_le {t n : ℕ}
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (ν : ∀ _ : Fin t, PMF (BitString n)) (target : Bool)
    (htarg : ∀ x ∈ (PMF.pi ν).support,
      x ∈ UniqueDisjointDomain t n ∧ disjointness t n x = target) :
    ((π.bind fun p => (leafDist p ν).map p.leafOutput) (!target)).toReal ≤ ε := by
  have hswap : (π.bind fun p => (leafDist p ν).map p.leafOutput) (!target) =
      ∑ x : Fin t → BitString n, PMF.pi ν x * π.toOuterMeasure {p | ¬target = p.run view x} := by
    simp_rw [leafDist_eq, PMF.map_comp,
      show ∀ p : ViewProtocol (fun _ : Fin t => BitString n) Bool,
          p.leafOutput ∘ p.leaf view = p.run view from
        fun p => funext fun x => (p.run_eq_leafOutput_leaf view x).symm,
      PMF.bind_apply, PMF.map_apply, tsum_fintype, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by
      cases hrun : p.run view x <;> cases target <;> simp [Set.indicator, hrun, mul_comm]
  rw [hswap, ENNReal.toReal_sum fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul]
  refine sum_toReal_mul_le_of_support (PMF.pi ν) fun x hx => ?_
  obtain ⟨hdom, hval⟩ := htarg x hx
  simpa only [ViewProtocol.PublicCoin.errorProb_eq, PMF.errorProb, hval] using
    ViewProtocol.PublicCoin.solves_iff.mp hsolves x hdom

private lemma coord_jensenShannon_eq {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (a : Fin t)
    (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
    jensenShannon (leafDist p (coordBitDist j dRest false))
        (leafDist p
          (Function.update (coordBitDist j dRest false) a (coordBitDist j dRest true a))) =
      mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
        fun x => ((fun k => x k j), p.leaf view x)) := by
  let μ0 := coordBitDist j dRest false
  let μ1 := coordBitDist j dRest true
  let law := (PMF.uniformOfFintype Bool).bind fun b =>
    (leafDist p (cond b (Function.update μ0 a (μ1 a)) μ0)).map (b, ·)
  have hceq (b : Bool) (k : Fin t) : cond b (Function.update μ0 a (μ1 a)) μ0 k =
      coordBitDist j dRest (if k = a then b else false) k := by
    cases b <;> by_cases hka : k = a <;> simp [hka, μ0, μ1, Function.update_of_ne]
  have hslice : collapsingSlice t n (Function.update dRest j a) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        PMF.pi (cond b (Function.update μ0 a (μ1 a)) μ0) := by
    ext x
    let G (q : PMF Bool) (ki : Fin t × Fin n) : ℝ≥0∞ :=
      (if ki.2 = j then if ki.1 = a then q else PMF.pure false
       else if ki.1 = dRest ki.2 then PMF.uniformOfFintype Bool else PMF.pure false) (x ki.1 ki.2)
    have hG (q : PMF Bool) : ∏ ki : Fin t × Fin n, G q ki =
        q (x a j) * ∏ ki ∈ Finset.univ.erase (a, j), G (PMF.pure false) ki := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (a, j))]
      simp only [G, ↓reduceIte]
      refine congrArg _ (Finset.prod_congr rfl fun ⟨k, i⟩ h => ?_)
      by_cases hi : i = j
      · have hk : k ≠ a := fun hka => Finset.ne_of_mem_erase h (Prod.ext hka hi)
        simp [hi, hk]
      · simp [hi]
    rw [collapsingSlice_eq_pi, pi_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp_rw [pi_apply, hceq, coordBitDist, pi_apply, ← Fintype.prod_prod_type']
    have hrhs (b : Bool) : (∏ ki : Fin t × Fin n,
          (if ki.2 = j then PMF.pure (if ki.1 = a then b else false)
           else if ki.1 = dRest ki.2 then PMF.uniformOfFintype Bool else PMF.pure false)
            (x ki.1 ki.2)) = ∏ ki, G (PMF.pure b) ki :=
      Finset.prod_congr rfl fun ⟨k, i⟩ _ => by by_cases hka : k = a <;> simp [G, hka]
    rw [Finset.prod_congr rfl (g := G (PMF.uniformOfFintype Bool)) fun ⟨k, i⟩ _ => by
        by_cases hij : i = j <;> simp [G, hij],
      hrhs true, hrhs false, hG, hG, hG]
    cases x a j <;> simp [PMF.pure_apply, PMF.uniformOfFintype_apply]
  have hlaw_eq : ((collapsingSlice t n (Function.update dRest j a)).map
        fun x => ((fun k => x k j), p.leaf view x)) =
      law.map (Prod.map (fun b k => if k = a then b else false) id) := by
    rw [hslice]
    simp only [law, leafDist_eq, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun b _ =>
      PMF.map_congr_on_support _ _ _ fun x hx => congrArg (·, p.leaf view x) (funext fun k => ?_)
    have hk := (mem_support_pi_iff _ _).mp hx k
    rw [hceq, coordBitDist, mem_support_pi_iff] at hk
    simpa using hk j
  rw [jensenShannon_eq_mutualInfo, hlaw_eq,
    mutualInfo_map_prodMap law (fun _ _ h => by simpa using congrFun h a) Function.injective_id]
  exact congrArg mutualInfo (PMF.bind_congr_on_support _ _ _ fun b _ => by cases b <;> rfl)

private lemma summable_coord_info_avg {t n : ℕ} (ht : 0 < t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (j : Fin n) (d : Fin n → Fin t) :
    Summable fun p => (π p).toReal *
      ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update d j a)).map
        fun x => ((fun k => x k j), p.leaf view x))) / t) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => mutualInfo_nonneg _) (Nat.cast_nonneg t)))
    (fun p => mul_le_mul_of_nonneg_left ((div_le_iff₀ (Nat.cast_pos.mpr ht)).mpr <| by
      simpa using Finset.sum_le_sum fun (a : Fin t) (_ : a ∈ Finset.univ) =>
        mutualInfo_bitVec_le (t := t) _) ENNReal.toReal_nonneg)
    ((summable_toReal π).mul_right (t : ℝ))

/-- Single-coordinate embedding lower bound: fixing coordinate `j` and the other players'
collapsing assignments `dRest`, any constant-`C` star-vs-diagonal squared Hellinger inequality
forces the average coordinate-`j` mutual information over the `t` choices of active player to be
at least `(√(1 - ε) - √ε)² / (C * t)`. -/
private lemma coord_info_avg_ge {t n : ℕ} (ht : 2 ≤ t) {C : ℝ} (hC : 0 < C)
    (hhell : ∀ (p : ViewProtocol (fun _ : Fin t => BitString n) Bool)
      (μ₀ μ₁ : Fin t → PMF (BitString n)),
      hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
        C * ∑ a : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ a (μ₁ a))))
    (j : Fin n)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (dRest : Fin n → Fin t) :
    (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (C * t) ≤
      ∑' p, (π p).toReal *
        ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x))) / t) := by
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let μ0 := coordBitDist j dRest false
  let μ1 := coordBitDist j dRest true
  have hdom (b : Bool) (x : Fin t → BitString n)
      (hx : x ∈ (PMF.pi (coordBitDist j dRest b)).support) :
      x ∈ UniqueDisjointDomain t n ∧ disjointness t n x = !b := by
    simp only [coordBitDist, mem_support_pi_iff] at hx
    have hjb (k : Fin t) : x k j = b := by simpa using hx k j
    have hrest {i : Fin n} (hij : i ≠ j) {k : Fin t} (hkd : k ≠ dRest i) : x k i = false := by
      simpa [hij, hkd] using hx k i
    have hnot_all {i : Fin n} (hij : i ≠ j) : ∃ k : Fin t, x k i = false :=
      let ⟨k, hk⟩ := exists_ne (dRest i); ⟨k, hrest hij hk⟩
    have hk {i : Fin n} (hij : i ≠ j) {k : Fin t} (h : x k i = true) : k = dRest i :=
      by_contra fun hn => by simp [hrest hij hn] at h
    have hall_eq {i : Fin n} (hall : ∀ k, x k i = true) : i = j :=
      by_contra fun hij => let ⟨k, hk⟩ := hnot_all hij; Bool.false_ne_true (hk.symm.trans (hall k))
    refine ⟨⟨fun i => if hij : i = j then by
        subst hij
        cases b
        · exact Or.inl fun _ _ h => by simp [hjb] at h
        · exact Or.inr hjb
      else Or.inl fun _ _ h1 h2 => (hk hij h1).trans (hk hij h2).symm,
      fun _ _ h1 h2 => (hall_eq h1).trans (hall_eq h2).symm⟩, ?_⟩
    cases b <;> simp only [disjointness, Bool.not_false, Bool.not_true, decide_eq_true_eq,
      decide_eq_false_iff_not, not_forall]
    · exact fun i => if hij : i = j then ⟨⟨0, by omega⟩, hij ▸ hjb _⟩ else hnot_all hij
    · exact ⟨j, fun ⟨k, hk⟩ => by simp [hjb] at hk⟩
  let outOf (ν : ∀ _ : Fin t, PMF (BitString n))
      (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : PMF Bool :=
    (leafDist p ν).map p.leafOutput
  rw [div_le_iff₀' (mul_pos hC htpos)]
  refine ((sq_sqrt_sub_le_hellingerSq_bool hε0 hε (coord_err_le π hsolves μ0 true (hdom false))
      (coord_err_le π hsolves μ1 false (hdom true))).trans
      (hellingerSq_bind_le_sum π (outOf μ0) (outOf μ1))).trans <|
    (tsum_mul_left (a := C * t)).symm ▸
    (Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (hellingerSq_nonneg _ _))
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hellingerSq_le_one _ _))
      (summable_toReal π)).tsum_le_tsum (fun p => ?_)
      ((summable_coord_info_avg (by omega) π j dRest).mul_left (C * t))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [mul_assoc, mul_div_cancel₀ _ htpos.ne']
  exact (hellingerSq_map_le _ _ p.leafOutput).trans <| (hhell p μ0 μ1).trans <|
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      coord_jensenShannon_eq j dRest a p ▸ hellingerSq_le_jensenShannon _ _) hC.le

private lemma sum_update_fin_avg {t n : ℕ} (ht : 0 < t) (j : Fin n)
    (f : (Fin n → Fin t) → ℝ) :
    ∑ d : Fin n → Fin t, (collapsingIndexDist ht n d).toReal *
        ((∑ a : Fin t, f (Function.update d j a)) / t) =
      ∑ d : Fin n → Fin t, (collapsingIndexDist ht n d).toReal * f d := by
  let swapAt := (show Function.Involutive fun da : (Fin n → Fin t) × Fin t =>
      (Function.update da.1 j da.2, da.1 j) from fun ⟨d, a⟩ => by simp).toPerm
  have hsum_eq : ∑ d : Fin n → Fin t, ∑ a : Fin t, f (Function.update d j a) =
      (t : ℝ) * ∑ d : Fin n → Fin t, f d := by
    simpa [Fintype.sum_prod_type, Finset.mul_sum] using
      Fintype.sum_equiv swapAt (fun p => f (Function.update p.1 j p.2)) (f ∘ Prod.fst) fun _ => rfl
  simp_rw [collapsingIndexDist_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, ← Finset.sum_div, hsum_eq,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht.ne'), Finset.mul_sum]

/-- Conditional direct-sum step for `t`-party unique set disjointness (parameterized by a
star-vs-diagonal Hellinger constant `C > 0`; see `uniqueDisjoint_condExternalInfoCost_ge` for the
unconditional `C = 4` theorem and `hellingerSq_leafDist_le_two_mul_sum` for `t = 2, C = 2`):
assuming every deterministic `t`-party NIH protocol on `BitString n` satisfies
`h²(leafDist p μ₀, leafDist p μ₁) ≤ C * ∑ a, h²(leafDist p μ₀, leafDist p (update μ₀ a (μ₁ a)))`,
every public-coin protocol solving `disjointness t n` on `UniqueDisjointDomain t n` with error
`0 ≤ ε ≤ 1 / 2` has conditional external information cost at least
`n * (√(1 - ε) - √ε)² / (C * t)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7)]. -/
theorem uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le
    {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {C : ℝ} (hC : 0 < C)
    (hhell : ∀ (p : ViewProtocol (fun _ : Fin t => BitString n) Bool)
      (μ₀ μ₁ : Fin t → PMF (BitString n)),
      hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
        C * ∑ a : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ a (μ₁ a))))
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (C * t))) ≤
      condExternalInfoCost π (collapsingIndexDist (by omega : 0 < t) n) (collapsingSlice t n) := by
  let ζ := collapsingIndexDist (by omega : 0 < t) n
  let coordMI (j : Fin n) (d : Fin n → Fin t)
      (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : ℝ :=
    mutualInfo ((collapsingSlice t n d).map fun x => ((fun k => x k j), p.leaf view x))
  refine (MutualInformation.ofReal_natCast_mul_le_tsum_sum_of_coord_avg π ζ coordMI
    (fun j d p => (∑ a : Fin t, coordMI j (Function.update d j a) p) / t)
    (fun p d => mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x)))
    (M := (t : ℝ)) (fun _ _ _ => mutualInfo_nonneg _) (fun _ _ _ => mutualInfo_bitVec_le _)
    (summable_coord_info_avg (by omega) π)
    (fun j p => sum_update_fin_avg (by omega : 0 < t) j (fun d => coordMI j d p))
    (fun j d => coord_info_avg_ge ht hC hhell j π hε₀ hε hsolves d) fun p d => by
      let e : (Fin n → Fin t → Bool) ≃ (Fin t → BitString n) := Equiv.piComm _
      let ν := (PMF.pi fun i => collapsingBitDist t (d i)).map fun w => (w, p.leaf view (e w))
      have hle := MutualInformation.mutualInfo_pi_ge_sum ν Prod.fst Prod.snd
        (fun i => collapsingBitDist t (d i))
        (by simp only [ν, PMF.map_comp, Function.comp_def]; exact PMF.map_id _)
      have hid : ν.map (fun ω => (ω.1, ω.2)) = ν := PMF.map_id ν
      rw [hid, ← mutualInfo_map_prodMap ν e.injective Function.injective_id] at hle
      dsimp only [coordMI, collapsingSlice, ν] at hle ⊢
      simp_rw [PMF.map_comp] at hle ⊢
      exact hle).trans_eq ?_
  rw [condExternalInfoCost]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun p => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_left_comm ..

/-- **Optimal `Ω(n / t)` conditional external information lower bound for `t`-party unique set
disjointness** (optimal in the blackboard NIH model for `2 ≤ t ≤ n` under the promise
`UniqueDisjointDomain t n`): for every `2 ≤ t`, `n : ℕ`, `0 ≤ ε ≤ 1 / 2`, and every public-coin
NIH protocol `π` solving `disjointness t n` on `UniqueDisjointDomain t n` with error at most `ε`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ condExternalInfoCost π (collapsingIndexDist _ n)
 (collapsingSlice t n)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
Theorem 7.1], [Jayram2009]. -/
theorem uniqueDisjoint_condExternalInfoCost_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      condExternalInfoCost π (collapsingIndexDist (by omega : 0 < t) n) (collapsingSlice t n) :=
  uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le ht n (by norm_num)
    hellingerSq_leafDist_le_four_mul_sum π hε₀ hε hsolves

/-- **Optimal `Ω(n / t)` public-coin NIH communication complexity lower bound for unique set
disjointness** (optimal in the blackboard NIH model for `2 ≤ t ≤ n` under the promise
`UniqueDisjointDomain t n`, not on total `Set.univ`): for every `2 ≤ t`, `n : ℕ`, and
`0 ≤ ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexity view ε
 (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
Theorem 7.1], [Jayram2009]. -/
theorem uniqueDisjoint_ecomplexity_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      (ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
        (UniqueDisjointDomain t n) : ℝ≥0∞) := by
  cases hc : ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
      (UniqueDisjointDomain t n) with
  | top => exact le_top
  | coe c =>
    obtain ⟨π, hπ, hdepth⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp (le_of_eq hc)
    exact ((uniqueDisjoint_condExternalInfoCost_ge ht n π hε₀ hε hπ).trans
      (condExternalInfoCost_le_depth π _ _)).trans (by exact_mod_cast hdepth)

/-- Real-valued depth lower bound for any public-coin NIH protocol solving `t`-party unique set
disjointness with error `0 ≤ ε ≤ 1 / 2` and worst-case depth at most `c`. -/
theorem le_depth_of_solves_uniqueDisjoint {t n c : ℕ} (ht : 2 ≤ t) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (hdepth : π.depth ≤ c) :
    (n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t)) ≤ c :=
  (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg c)).mp <| by
    rw [ENNReal.ofReal_natCast]
    exact (uniqueDisjoint_ecomplexity_ge ht n hε₀ hε).trans
      (by exact_mod_cast (ViewProtocol.PublicCoin.ecomplexity_le_depth hsolves).trans hdepth)

/-- **Explicit `1 / 3`-error `Ω(n / t)` lower bound for `t`-party unique set disjointness:**
every public-coin NIH protocol solving `disjointness t n` on `UniqueDisjointDomain t n` (`2 ≤ t`)
with error at most `1 / 3` and depth at most `c` satisfies `n ≤ 72 * t * c`
[Jayram2009]. -/
theorem le_depth_of_solves_uniqueDisjoint_one_third {t n c : ℕ} (ht : 2 ≤ t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view (1 / 3) (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (hdepth : π.depth ≤ c) :
    n ≤ 72 * t * c := by
  have hreal := le_depth_of_solves_uniqueDisjoint ht
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2) π hsolves hdepth
  have h18 : (1 : ℝ) / 18 ≤ (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 := by
    have h2 : Real.sqrt ((1 - 1 / 3 : ℝ) * (1 / 3)) ^ 2 = 2 / 9 :=
      (Real.sq_sqrt (by norm_num)).trans (by norm_num)
    rw [sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc 2,
      ← Real.sqrt_mul (by norm_num)]
    nlinarith [Real.sqrt_nonneg ((1 - 1 / 3 : ℝ) * (1 / 3))]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hreal
  exact_mod_cast (by push_cast; nlinarith : (n : ℝ) ≤ (72 * t * c : ℕ))

/-- **`Ω(n / t)` public-coin NIH communication complexity lower bound for total `t`-party set
disjointness** (weakened corollary of `uniqueDisjoint_ecomplexity_ge` via `Set.subset_univ`): for
every `2 ≤ t`, `n : ℕ`, and `0 ≤ ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n)`.
This `Ω(n / t)` bound is optimal for the unique-intersection promise `UniqueDisjointDomain t n` in
the blackboard NIH model (`2 ≤ t ≤ n`), not for total `Set.univ`, where `disjointness t n`
requires `Ω(n + t)` communication
[BarYossefJayramKumarSivakumar2004, Section 7, Theorem 7.1], [Jayram2009]. -/
theorem disjointness_ecomplexityFun_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      (ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n) : ℝ≥0∞) :=
  (uniqueDisjoint_ecomplexity_ge ht n hε₀ hε).trans
    (by exact_mod_cast ViewProtocol.PublicCoin.ecomplexity_mono (Set.subset_univ _))

/-- Explicit `1 / 3`-error `Ω(n / t)` lower bound for total `t`-party set disjointness:
`n ≤ 72 * t * c` whenever `π` computes `disjointness t n` on `Set.univ` with error at most `1 / 3`
and depth at most `c`. This is a weakened corollary of
`le_depth_of_solves_uniqueDisjoint_one_third` (total `disjointness t n` requires `Ω(n + t)`). -/
theorem le_depth_of_solves_disjointness_one_third {t n c : ℕ} (ht : 2 ≤ t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view (1 / 3) (fun x b => disjointness t n x = b) Set.univ)
    (hdepth : π.depth ≤ c) :
    n ≤ 72 * t * c :=
  le_depth_of_solves_uniqueDisjoint_one_third ht π (hsolves.mono le_rfl (Set.subset_univ _)) hdepth

end Cslib.Communication.NIH
