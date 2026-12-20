/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Extension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Random pull-backs of prices

Proposition A.8 (prop:random) of *VP ≠ VNP over every field* [AnthropicVPVNP2026]. Let `w` be a
price on `Y`, let `Q` be a further set of parties, and let `σ` be a random map from `Q` to `Y` with
finitely many values. Then some price on `Y ⊕ Q` extends `w` and is at most the expectation of `w`
pulled back along `σ` (`Cslib.PartyTensor.IsPrice.exists_extend_random`). The case of finitely many
values `σ l` with probabilities `θ l` is `Cslib.PartyTensor.IsPrice.exists_extend_of_weights`. The
proof extends the spectral points with `Cslib.PartyTensor.SpectralPoint.exists_extend` and takes a
limit in the compact set of prices below a bound.

## Main results

* `Cslib.PartyTensor.SpectralPoint.exists_extend_keep`: a simultaneous extension to new
  parties, with a bound on every wire exponent.
* `Cslib.PartyTensor.IsPrice.exists_extend_random`,
  `Cslib.PartyTensor.IsPrice.exists_extend_of_weights`.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition A.8 of the paper; module `Paper.Prices` (from `prop_random` on)
-/

public section

namespace Cslib.PartyTensor

open Finset Filter MeasureTheory

variable {K : Type*}

section Spectral

variable [CommSemiring K] {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Extend a spectral point to additional parties moved to the old ones by `σ l` with
probabilities `θ l`. Each wire exponent is at most the expected exponent after moving
the parties, and the full spectral point is preserved on the old parties. -/
theorem SpectralPoint.exists_extend_keep (F : SpectralPoint K P) {L : Type} [Fintype L]
    (θ : L → ℝ)
    (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (σ : L → Q → P) :
    ∃ F' : SpectralPoint K (P ⊕ Q),
      (∀ t, F' t ≤ ∏ l, F (push (Sum.elim id (σ l)) t) ^ θ l) ∧
      (∀ a b, F'.wireExponent a b ≤ ∑ l,
          θ l * F.wireExponent (Sum.elim id (σ l) a) (Sum.elim id (σ l) b)) ∧
      F'.pull Sum.inl = F := by
  obtain ⟨F', hle, he⟩ := F.exists_extend (Sum.inl : P → P ⊕ Q)
    (fun l => Sum.elim id (σ l)) (fun _ _ => rfl) θ hθ hθ1
  refine ⟨F', hle, fun a b => (Real.rpow_le_rpow_left_iff one_lt_two).1 ?_, he⟩
  have h1 := hle (wire K 2 a b)
  rw [F'.apply_wire_two] at h1
  refine h1.trans_eq ?_
  simp only [← F.pull_apply, (F.pull _).apply_wire_two, F.pull_wireExponent,
    ← Real.rpow_mul zero_le_two, mul_comm _ (θ _), ← Real.rpow_sum_of_pos two_pos]

end Spectral

variable [Field K]

section Random

/-- Proof of Proposition A.8, the reduction to finite sets: it is enough to find, for all finite
`Y₀ ⊆ Y` and `Q₀ ⊆ Q` such that `σ` maps `Q₀` into `Y₀`, a price on `Y₀ ∪ Q₀` with the two
properties. These prices form compact sets, so one of them works for all at once. Here `Z` is
`Y ∪ Q`, the two properties are bounds `A ≤ |oo'| ≤ B`, and the compact sets are those of
`isCompact_setOf_isPrice_le K`. -/
private theorem prop_random_compact {Z : Type*} (A B : Z → Z → ℝ)
    (h : ∀ S : Finset Z, ∃ d : S → S → ℝ, IsPrice K d ∧ ∀ a b : S, A a b ≤ d a b ∧ d a b ≤ B a b) :
    ∃ w' : Z → Z → ℝ, IsPrice K w' ∧ ∀ a b, A a b ≤ w' a b ∧ w' a b ≤ B a b := by
  classical
  choose d hd hAB using h
  let D : Finset Z → Z → Z → ℝ := fun T a b =>
    if h : a ∈ T ∧ b ∈ T then d T ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
  let U : Ultrafilter (Finset Z) := Ultrafilter.of atTop
  have hmem (S : Finset Z) : ∀ᶠ T in (U : Filter (Finset Z)), S ⊆ T :=
    Ultrafilter.of_le _ (eventually_ge_atTop S)
  obtain ⟨w', -, hlim⟩ := (isCompact_pi_infinite fun a => isCompact_pi_infinite fun b =>
      isCompact_Icc (a := (0 : ℝ)) (b := max 0 (B a b))).ultrafilter_le_nhds (U.map D) <| by
    rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    refine univ_mem' fun T a b => ?_
    dsimp only [D]
    split_ifs with hT
    · exact ⟨(hd T).nonneg _ _, (hAB T _ _).2.trans (le_max_right _ _)⟩
    · exact ⟨le_rfl, le_max_left _ _⟩
  have hlim' (a b : Z) : Tendsto (fun T => D T a b) U (nhds (w' a b)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim a) b
  refine ⟨w', isPrice_of_finset fun S => isPrice_of_tendsto (fun a b => hlim' a b)
      ((hmem S).mono fun T hT => by
        rw [show (fun a b : S => D T a b) = _ from
          funext₂ fun a b => dite_eq_left ⟨hT a.property, hT b.property⟩]
        exact (hd T).comp fun a : S => ⟨a, hT a.property⟩),
    fun a b => isClosed_Icc.mem_of_tendsto (hlim' a b)
      ((hmem {a, b}).mono fun T hT => by
        have ha : a ∈ T := hT (by simp)
        have hb : b ∈ T := hT (by simp)
        simpa only [D, dite_eq_left (And.intro ha hb), Set.mem_Icc] using hAB T ⟨a, ha⟩ ⟨b, hb⟩)⟩

/-- Proof of Proposition A.8, the finite case: `Y` and `Q` are finite and `σ` takes the values `π_l`
with probabilities `θ_l`. By a limit, `w = s · d_φ`, and then `s = 1` by homogeneity: the prices
that `SpectralPoint.exists_extend_keep` gives for approximations `s · d_φ` of `w` have a limit,
since they lie in a compact set (`isCompact_setOf_isPrice_le K`). -/
private theorem prop_random_limit {P Q : Type} [Finite P] [Finite Q]
    {w : P → P → ℝ} (hw : IsPrice K w) {m : ℕ} (θ : Fin m → ℝ)
    (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (σ : Fin m → Q → P) :
    ∃ w' : P ⊕ Q → P ⊕ Q → ℝ, IsPrice K w' ∧ (∀ p p', w' (Sum.inl p) (Sum.inl p') = w p p') ∧
      ∀ a b, w' a b ≤ ∑ l, θ l * w (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  classical
  choose φ s hs hφ using fun n : ℕ =>
    hw.exists_spectralPoint (fun p : P => p) (by positivity : (0 : ℝ) < 1 / (n + 1))
  choose φ' _ h2 h1 using fun n => (φ n).exists_extend_keep θ hθ hθ1 σ
  let B : P ⊕ Q → P ⊕ Q → ℝ := fun a b => ∑ l, θ l * w (Sum.elim id (σ l) a) (Sum.elim id (σ l) b)
  let d : ℕ → P ⊕ Q → P ⊕ Q → ℝ := fun n a b => s n * (φ' n).wireExponent a b
  have hdB (n : ℕ) (a b : P ⊕ Q) : d n a b ≤ B a b + 1 / (n + 1) :=
    calc d n a b
        ≤ ∑ l, θ l * (s n * (φ n).wireExponent (Sum.elim id (σ l) a) (Sum.elim id (σ l) b)) := by
          simpa only [mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (h2 n a b) (hs n)
      _ ≤ ∑ l, θ l * (w (Sum.elim id (σ l) a) (Sum.elim id (σ l) b) + 1 / (n + 1)) :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
            (by linarith [(abs_lt.1 (hφ n (Sum.elim id (σ l) a) (Sum.elim id (σ l) b))).1]) (hθ l)
      _ = B a b + 1 / (n + 1) := by
          simp only [B, mul_add, sum_add_distrib, ← sum_mul, hθ1, one_mul]
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨w', ⟨hw', -⟩, hlim⟩ :=
      (isCompact_setOf_isPrice_le K fun a b => B a b + 1).ultrafilter_le_nhds (U.map d) <| by
    rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact univ_mem' fun n => ⟨(isPrice_wireExponent _).smul (hs n), fun a b =>
      (hdB n a b).trans (add_le_add le_rfl (div_le_one_of_le₀
        (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity : (0 : ℝ) ≤ n + 1)))⟩
  have hlim' (a b : P ⊕ Q) : Tendsto (fun n => d n a b) U (nhds (w' a b)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim a) b
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) U (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  refine ⟨w', hw', fun p p' => sub_eq_zero.1 <| tendsto_nhds_unique ((hlim' _ _).sub_const _) <|
      squeeze_zero_norm (fun n => ?_) hzero,
    fun a b => le_of_tendsto_of_tendsto (hlim' a b)
      (by simpa only [add_zero] using hzero.const_add (B a b))
      (Eventually.of_forall fun n => hdB n a b)⟩
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa only [d, ← (φ' n).pull_wireExponent, h1] using (hφ n p p').le

/-- Proof of Proposition A.8, the values of `σ`: on a finite set `T` of new points, a random map
with finitely many values at each `o` takes finitely many values `π_l`. With their probabilities
`θ_l`, the expectation of any function of the map is a finite mean. -/
private theorem prop_random_values {Y Q Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : Q → Ω → Y)
    (hfin : ∀ κ, (Set.range (σ κ)).Finite) (hmeas : ∀ κ y, MeasurableSet (σ κ ⁻¹' {y}))
        (T : Finset Q) :
    ∃ (m : ℕ) (θ : Fin m → ℝ) (π : Fin m → T → Y), (∀ l, 0 ≤ θ l) ∧ ∑ l, θ l = 1 ∧
      ∀ f : (T → Y) → ℝ, ∫ ω, f (fun κ : T => σ κ ω) ∂μ = ∑ l, θ l * f (π l) := by
  classical
  let X : Ω → T → Y := fun ω κ => σ κ ω
  let V : Finset (T → Y) := ((Set.Finite.pi' fun κ : T => hfin κ).subset (t := Set.range X)
    fun _ ⟨ω, hω⟩ κ => ⟨ω, congrFun hω κ⟩).toFinset
  have hmeas' (f : T → Y) : MeasurableSet (X ⁻¹' {f}) :=
    (show X ⁻¹' {f} = ⋂ κ : T, σ κ ⁻¹' {f κ} from Set.ext fun _ => by simp [X, funext_iff]) ▸
      MeasurableSet.iInter fun κ => hmeas _ _
  let e : Fin V.card ≃ V := V.equivFin.symm
  have hmean (f : (T → Y) → ℝ) :
      ∫ ω, f (X ω) ∂μ = ∑ l, μ.real (X ⁻¹' {(e l : T → Y)}) * f (e l) := by
    have h1 (ω : Ω) : f (X ω) = ∑ g ∈ V, (X ⁻¹' {g}).indicator (fun _ => f g) ω := by
      rw [Finset.sum_eq_single_of_mem (X ω) (by simp [V, X])
        fun g _ hg => Set.indicator_of_notMem (Ne.symm hg) _, Set.indicator_of_mem rfl]
    simp only [h1]
    rw [integral_finsetSum _ fun g _ => (integrable_const _).indicator (hmeas' g),
      ← Finset.sum_coe_sort V]
    exact (Fintype.sum_equiv e _ _ fun l => by
      rw [integral_indicator (hmeas' _), setIntegral_const, smul_eq_mul]).symm
  exact ⟨V.card, fun l => μ.real (X ⁻¹' {(e l : T → Y)}), fun l => e l,
    fun _ => measureReal_nonneg, by
      simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using
        (hmean fun _ => 1).symm,
    hmean⟩

end Random

/-- **Paper: Proposition A.8 (prop:random).** Let `w` be a price on `Y`, let `Q` be a set disjoint
from `Y`, and let `σ` be a random map `Y ∪ Q → Y` that is the identity on `Y`, with finitely many
values at each `o`. Then some price on `Y ∪ Q` extends `w` and satisfies `|oo'| ≤ E |σ(o)σ(o')|` for
all `o, o'`. -/
theorem IsPrice.exists_extend_random {Y Q : Type*} {w : Y → Y → ℝ} (hw : IsPrice K w)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : Q → Ω → Y) (hfin : ∀ κ, (Set.range (σ κ)).Finite)
    (hmeas : ∀ κ y, MeasurableSet (σ κ ⁻¹' {y})) :
    ∃ w' : Y ⊕ Q → Y ⊕ Q → ℝ, IsPrice K w' ∧ (∀ y y', w' (Sum.inl y) (Sum.inl y') = w y y') ∧
      ∀ o o', w' o o' ≤
        ∫ ω, w (Sum.elim id (fun κ => σ κ ω) o) (Sum.elim id (fun κ => σ κ ω) o') ∂μ := by
  classical
  let A : Y ⊕ Q → Y ⊕ Q → ℝ := fun | .inl y, .inl y' => w y y' | _, _ => 0
  let E : Y ⊕ Q → Y ⊕ Q → ℝ := fun o o' =>
    ∫ ω, w (Sum.elim id (fun κ => σ κ ω) o) (Sum.elim id (fun κ => σ κ ω) o') ∂μ
  refine (prop_random_compact A E fun S => ?_).imp fun w' ⟨hw', h⟩ =>
    ⟨hw', fun y y' => le_antisymm (by simpa [E] using (h (.inl y) (.inl y')).2)
      (h (.inl y) (.inl y')).1, fun o o' => (h o o').2⟩
  let T : Finset Q := S.preimage Sum.inr Sum.inr_injective.injOn
  obtain ⟨m, θ, π, hθ, hθ1, hmean⟩ := prop_random_values μ σ hfin hmeas T
  let R : Finset Y := S.preimage Sum.inl Sum.inl_injective.injOn ∪
    (univ ×ˢ univ).image fun p : Fin m × T => π p.1 p.2
  have hR (l : Fin m) (κ : T) : π l κ ∈ R :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ (l, κ)))
  let eR : R ≃ Fin R.card := R.equivFin
  let eT : T ≃ Fin T.card := T.equivFin
  obtain ⟨v, hv, hv1, hv2⟩ := prop_random_limit
    (hw.comp fun i : Fin R.card => (eR.symm i : Y)) θ hθ hθ1
    fun l j => eR ⟨π l (eT.symm j), hR l (eT.symm j)⟩
  let g : S → Fin R.card ⊕ Fin T.card := fun
    | ⟨.inl y, hy⟩ => .inl (eR ⟨y, mem_union_left _ (mem_preimage.2 hy)⟩)
    | ⟨.inr κ, hκ⟩ => .inr (eT ⟨κ, mem_preimage.2 hκ⟩)
  let place (f : T → Y) : S → Y := fun
    | ⟨.inl y, _⟩ => y
    | ⟨.inr κ, hκ⟩ => f ⟨κ, mem_preimage.2 hκ⟩
  have hg (l : Fin m) (a : S) :
      ((eR.symm (Sum.elim id (fun j => eR ⟨π l (eT.symm j), hR l (eT.symm j)⟩) (g a)) : R) : Y) =
        place (π l) a := by rcases a with ⟨y | κ, ha⟩ <;> simp [g, place]
  have hσ (ω : Ω) (a : S) : Sum.elim id (fun κ => σ κ ω) a.val = place (fun κ : T => σ κ ω) a := by
    rcases a with ⟨y | κ, ha⟩ <;> rfl
  refine ⟨fun a b => v (g a) (g b), hv.comp g, fun a b => ⟨?_, (hv2 (g a) (g b)).trans_eq <| by
    simpa only [E, hg, hσ] using (hmean fun f => w (place f a) (place f b)).symm⟩⟩
  obtain ⟨y | κ, ha⟩ := a <;> obtain ⟨y' | κ', hb⟩ := b
  · simpa [A, g] using (hv1 (eR ⟨y, _⟩) (eR ⟨y', _⟩)).ge
  all_goals exact hv.nonneg _ _

/-- Proposition A.8 for a random map with finitely many values `σ_l`, taken with probabilities
`θ_l`. -/
theorem IsPrice.exists_extend_of_weights {Y Q : Type*} {w : Y → Y → ℝ} (hw : IsPrice K w)
    {Λ : Type*} [Fintype Λ] (θ : Λ → ℝ)
    (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (σ : Λ → Q → Y) :
    ∃ w' : Y ⊕ Q → Y ⊕ Q → ℝ, IsPrice K w' ∧ (∀ y y', w' (Sum.inl y) (Sum.inl y') = w y y') ∧
      ∀ o o', w' o o' ≤ ∑ l, θ l * w (Sum.elim id (σ l) o) (Sum.elim id (σ l) o') := by
  let _ : MeasurableSpace Λ := ⊤
  have : MeasurableSingletonClass Λ := ⟨fun _ => trivial⟩
  let p : PMF Λ := PMF.ofFintype (fun l => ENNReal.ofReal (θ l))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => hθ l, hθ1, ENNReal.ofReal_one])
  obtain ⟨w', h1, h2, h3⟩ := hw.exists_extend_random p.toMeasure (fun κ l => σ l κ)
    (fun _ => Set.toFinite _) fun _ _ => trivial
  refine ⟨w', h1, h2, fun o o' => (h3 o o').trans_eq ?_⟩
  simp [p, PMF.integral_eq_sum, ENNReal.toReal_ofReal (hθ _)]

end Cslib.PartyTensor
