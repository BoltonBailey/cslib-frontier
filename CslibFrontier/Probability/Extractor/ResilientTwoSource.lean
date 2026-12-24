/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Extractor.TwoSource
public import CslibFrontier.Probability.Resilience
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Resilience.NOBF
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# The Chattopadhyay–Zuckerman reduction from resilient functions to two-source extractors

Combining a strong seeded condenser `cond : Y → Fin D → Seed₂` (condensing every `(k₂ - s)`-source
jointly with a uniform seed to deficiency at most `Δ` and error `γ`), an advice `t`-non-malleable
extractor `nmExt : X → Seed₂ → Fin D → Bool`, and a `(t + 1)`-independent `(q_bad, ε_res)`-resilient
Boolean function `f : BitString D → Bool` with `(t + 1)`-independent bias at most `ε_bias` yields a
two-source extractor `fun x y => f fun i => nmExt x (cond y i) i`, strong in the second source, with
error `ε_bias + ε_res + D ^ (t + 1) * η + 2 ^ (-s) / 2` whenever
`⌊(2 ^ Δ * (2 * min (t + 1) D * ε_nm / η) + γ) * D⌋ ≤ q_bad ≤ D`
[Chattopadhyay–Zuckerman][ChattopadhyayZuckerman2019].

The reduction follows the Chattopadhyay–Zuckerman sampler-conditioning order: first fix a
`k₁`-source `p` on `X` to isolate per-advice bad seed sets `B i ⊆ Seed₂` of density at most
`2 * min (t + 1) D * ε_nm / η` outside which any fixed row table `(nmExt x (s i) i)_i` is
`(t + 1)`-wise `η`-biased (`exists_badSeeds_isKWiseSmallBias_of_adviceNM`); then use `cond` as a
sampler to bound the `q`-probability of bad inputs `y` hitting too many `B i` by `2 ^ (-s)`
(`toOuterMeasure_badRows_le_of_strongCondenser`), keeping `2 ^ (-s)` and the sampler error `γ` /
`ε_ext` outside the `D ^ (t + 1)` Fourier-smoothing factor; finally apply NOBF extraction per good
`y` and average over `q`.

This is the conditional reduction endpoint of the Chattopadhyay–Zuckerman framework: instantiating
it unconditionally for polylogarithmic min-entropy requires explicit non-malleable extractors and
optimal depth-`4` resilient functions, which are not constructed here. Both condenser-based and
strong-extractor specializations are included below.

## Main definitions

* `Cslib.Probability.IsAdviceNonMalleableExtractor`: `t`-non-malleable extractors with advice.

## Main results

* `Cslib.Probability.isAdviceNonMalleableExtractor_zero_iff`: at `t = 0`, advice non-malleable
  extractors coincide with families of strong seeded extractors.
* `Cslib.Probability.exists_badSeeds_isKWiseSmallBias_of_adviceNM`: fixed-`X` bad seed sets outside
  which every fixed row table is `(t + 1)`-wise `η`-biased.
* `Cslib.Probability.toOuterMeasure_badRows_le_of_strongCondenser`: strong condensers as samplers
  bounding the probability of hitting too many bad seeds by `2 ^ (-s)`.
* `Cslib.Probability.isStrongTwoSourceExtractor_of_resilient_condenser`,
  `Cslib.Probability.isTwoSourceExtractor_of_resilient_condenser`,
  `Cslib.Probability.isStrongTwoSourceExtractor_of_resilient_strongExtractor`,
  `Cslib.Probability.isTwoSourceExtractor_of_resilient_strongExtractor`: the Chattopadhyay–Zuckerman
  two-source extractor reductions (strong in the second source and standard forms).

## References

* [E. Chattopadhyay, D. Zuckerman, *Explicit two-source extractors and resilient
  functions*][ChattopadhyayZuckerman2019]
-/

public section

namespace Cslib.Probability

open Finset Cslib.Probability.PMF Cslib.BitString
open scoped BigOperators NNReal

/-! ### Advice `t`-non-malleable extractors -/

/-- A **`(t, k, ε)`-non-malleable extractor with advice**: for every source of min-entropy at
least `k`, every target advice `a₀`, and at most `t` deterministic tampering functions
`f j : Seed → Seed × Adv` never equal to `(r, a₀)`, the output `nmExt x r a₀` stays `ε`-close to
uniform even given `r` and all tampered outputs `nmExt x (f j r).1 (f j r).2`. -/
def IsAdviceNonMalleableExtractor {X Seed Adv : Type*} [Fintype Seed] [Nonempty Seed]
    (nmExt : X → Seed → Adv → Bool) (t : ℕ) (k ε : ℝ) : Prop :=
  ∀ source : PMF X, k ≤ minEntropy source →
    ∀ (a₀ : Adv) (m : ℕ), m ≤ t →
      ∀ f : Fin m → Seed → Seed × Adv, (∀ j r, f j r ≠ (r, a₀)) →
        dist
          (source.bind fun x => (PMF.uniformOfFintype Seed).map fun r =>
            (r, nmExt x r a₀, fun j => nmExt x (f j r).1 (f j r).2))
          (source.bind fun x => (PMF.uniformOfFintype Seed).bind fun r =>
            (PMF.uniformOfFintype Bool).map fun b =>
              (r, b, fun j => nmExt x (f j r).1 (f j r).2)) ≤ ε

/-- Advice non-malleable extractors remain valid for smaller `t`, larger min-entropy `k`, and
larger error `ε`. -/
theorem IsAdviceNonMalleableExtractor.mono {X Seed Adv : Type*} [Fintype Seed] [Nonempty Seed]
    {nmExt : X → Seed → Adv → Bool} {t t' : ℕ} {k k' ε ε' : ℝ}
    (h : IsAdviceNonMalleableExtractor nmExt t k ε) (ht : t' ≤ t) (hk : k ≤ k') (hε : ε ≤ ε') :
    IsAdviceNonMalleableExtractor nmExt t' k' ε' :=
  fun source hsource a₀ m hm f hf =>
    (h source (hk.trans hsource) a₀ m (hm.trans ht) f hf).trans hε

/-- At `t = 0`, an advice non-malleable extractor is equivalently a strong seeded extractor for
every fixed advice `a₀`. -/
theorem isAdviceNonMalleableExtractor_zero_iff {X Seed Adv : Type*} [Fintype Seed] [Nonempty Seed]
    (nmExt : X → Seed → Adv → Bool) (k ε : ℝ) :
    IsAdviceNonMalleableExtractor nmExt 0 k ε ↔
      ∀ a₀ : Adv, IsStrongExtractor (fun x r => nmExt x r a₀) k ε := by
  let e : (Seed × Bool) ≃ (Seed × Bool × (Fin 0 → Bool)) :=
    { toFun := fun rb => (rb.1, rb.2, Fin.elim0)
      invFun := fun rbv => (rbv.1, rbv.2.1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)) }
  have he (source : PMF X) (a₀ : Adv) (f : Fin 0 → Seed → Seed × Adv) :
      dist
        (source.bind fun x => (PMF.uniformOfFintype Seed).map fun r =>
          (r, nmExt x r a₀, fun j => nmExt x (f j r).1 (f j r).2))
        (source.bind fun x => (PMF.uniformOfFintype Seed).bind fun r =>
          (PMF.uniformOfFintype Bool).map fun b =>
            (r, b, fun j => nmExt x (f j r).1 (f j r).2)) =
      dist
        (source.bind fun x => (PMF.uniformOfFintype Seed).map fun r => (r, nmExt x r a₀))
        (PMF.uniformOfFintype (Seed × Bool)) := by
    have hpt (r : Seed) (b : Bool) (v : Fin 0 → Bool) : (r, b, v) = e (r, b) :=
      Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
    rw [← dist_map_of_injective _ _ e.injective]
    congr 1 <;>
      simp only [hpt, ← uniformOfFintype_prod, PMF.map_bind, PMF.map_comp, Function.comp_def,
        PMF.bind_const]
  exact ⟨fun hnm a₀ source hsource => by
      rw [← he source a₀ Fin.elim0]
      exact hnm source hsource a₀ 0 le_rfl Fin.elim0 fun j => j.elim0,
    fun hs source hsource a₀ m hm f _ => by
      obtain rfl := Nat.le_zero.mp hm
      rw [he source a₀ f]
      exact hs a₀ source hsource⟩

/-! ### Sampler-conditioning reduction (Chattopadhyay–Zuckerman 2019) -/

private theorem sum_abs_signVal_mul_prod_le {X Seed Adv : Type*} [Fintype X] [Fintype Seed]
    [Nonempty Seed] {nmExt : X → Seed → Adv → Bool} {t : ℕ} {k ε : ℝ}
    (hnm : IsAdviceNonMalleableExtractor nmExt t k ε) {p : PMF X} (hp : k ≤ minEntropy p)
    (a₀ : Adv) {m : ℕ} (hm : m ≤ t) (f : Fin m → Seed → Seed × Adv)
    (hf : ∀ j r, f j r ≠ (r, a₀)) :
    ∑ r : Seed,
      |∑ x : X, (p x).toReal *
        (BitString.signVal (nmExt x r a₀) *
          ∏ j : Fin m, BitString.signVal (nmExt x (f j r).1 (f j r).2))| ≤
      2 * (Fintype.card Seed : ℝ) * ε := by
  classical
  let inner (r : Seed) : ℝ := ∑ x : X, (p x).toReal *
    (BitString.signVal (nmExt x r a₀) *
      ∏ j : Fin m, BitString.signVal (nmExt x (f j r).1 (f j r).2))
  let s (r : Seed) : ℝ := BitString.signVal (decide (inner r < 0))
  -- Test the two distributions against `s r * signVal b * χ v`, which averages to `0` under the
  -- uniform bit and to `(∑ r, |inner r|) / |Seed|` under the extractor output.
  let φ (z : Seed × Bool × (Fin m → Bool)) : ℝ :=
    s z.1 * (BitString.signVal z.2.1 * ∏ j, BitString.signVal (z.2.2 j))
  have h := (abs_sum_mul_sub_le _ _ φ (bound := 1) fun z => by
    simp only [φ, s, abs_mul, abs_prod, abs_signVal, prod_const_one, mul_one, le_refl]).trans
    (mul_le_mul_of_nonneg_left (hnm p hp a₀ m hm f hf) (by norm_num))
  simp only [sum_bind_mul, sum_map_mul, Fintype.sum_bool, φ, BitString.signVal_true,
    BitString.signVal_false, PMF.uniformOfFintype_apply_toReal] at h
  simp only [neg_one_mul, one_mul, mul_neg, neg_add_cancel, mul_zero, sum_const_zero, sub_zero,
    mul_left_comm (p _).toReal (Fintype.card Seed : ℝ)⁻¹, ← mul_sum, abs_mul, abs_inv,
    Nat.abs_cast] at h
  rw [inv_mul_le_iff₀ (by positivity)] at h
  convert (le_abs_self _).trans h using 1
  · simp_rw [mul_sum, mul_left_comm (p _).toReal (s _)]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_sum]
    change |inner r| = s r * inner r
    rcases lt_or_ge (inner r) 0 with h0 | h0
    · simp [s, h0, abs_of_neg h0]
    · simp [s, not_lt.mpr h0, abs_of_nonneg h0]
  · ring

/-- **CZ19 bad-seed lemma for a fixed first source**: given a `t`-non-malleable extractor `nmExt`
with advice on `Fin D` and a `k₁`-source `p` on `X`, for every bias threshold `η > 0` there exist
per-advice bad seed sets `B : Fin D → Finset Seed₂`, each of density at most
`2 * min (t + 1) D * ε_nm / η`, such that for every fixed seed table `s : Fin D → Seed₂`, the
induced distribution `p.map (fun x i => nmExt x (s i) i)` restricted outside
`{i | s i ∈ B i}` is `(t + 1)`-wise `η`-biased. -/
theorem exists_badSeeds_isKWiseSmallBias_of_adviceNM
    {X Seed₂ : Type*} [Finite X] [Fintype Seed₂] [DecidableEq Seed₂] [Nonempty Seed₂] {D : ℕ}
    {nmExt : X → Seed₂ → Fin D → Bool} {t : ℕ} {k₁ ε_nm η : ℝ}
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm)
    {p : PMF X} (hp : k₁ ≤ minEntropy p) (hη : 0 < η) :
    ∃ B : Fin D → Finset Seed₂,
      (∀ i : Fin D, (#(B i) : ℝ) / Fintype.card Seed₂ ≤
        2 * (min (t + 1) D : ℕ) * ε_nm / η) ∧
      ∀ s : Fin D → Seed₂,
        IsKWiseSmallBias (t + 1) η
          ((p.map fun x i => nmExt x (s i) i).map
            (univ.filter fun i => s i ∈ B i)ᶜ.restrict) := by
  cases nonempty_fintype X
  let inner (i : Fin D) {m : ℕ} (g : Fin m → Seed₂ × Fin D) (r : Seed₂) : ℝ :=
    ∑ x : X, (p x).toReal *
      (BitString.signVal (nmExt x r i) *
        ∏ j : Fin m, BitString.signVal (nmExt x (g j).1 (g j).2))
  let badAt (i : Fin D) (m : ℕ) : Finset Seed₂ := open scoped Classical in
    univ.filter fun r =>
      ∃ g : Fin m → Seed₂ × Fin D, (∀ j, g j ≠ (r, i)) ∧ η < |inner i g r|
  have hbadAt (i : Fin D) {m : ℕ} (hm : m < min (t + 1) D) :
      (#(badAt i m) : ℝ) / Fintype.card Seed₂ ≤ 2 * ε_nm / η := by
    have hpick (r : Seed₂) : ∃ g : Fin m → Seed₂ × Fin D,
        (∀ j, g j ≠ (r, i)) ∧ (r ∈ badAt i m → η < |inner i g r|) := by
      by_cases hr : r ∈ badAt i m
      · obtain ⟨g, hg1, hg2⟩ := by classical exact (mem_filter.mp hr).2
        exact ⟨g, hg1, fun _ => hg2⟩
      · rcases Nat.eq_zero_or_pos m with rfl | _
        · exact ⟨Fin.elim0, fun j => j.elim0, fun h => absurd h hr⟩
        · exact ⟨fun _ => (r, if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩), fun _ h => by
            have hv := congrArg (fun p : Seed₂ × Fin D => p.2.val) h
            by_cases h0 : i.val = 0 <;> simp only [h0, ↓reduceIte] at hv <;> omega,
            fun h => absurd h hr⟩
    choose pick hpick_ne hpick_gt using hpick
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) hη, ← nsmul_eq_mul]
    exact ((badAt i m).card_nsmul_le_sum _ η fun r hr => (hpick_gt r hr).le).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans
        ((sum_abs_signVal_mul_prod_le hnm hp i (by omega) (fun j r => pick r j)
          fun j r => hpick_ne r j).trans_eq (by ring)))
  let B (i : Fin D) : Finset Seed₂ := (range (min (t + 1) D)).biUnion (badAt i)
  refine ⟨B, fun i => ?_, fun s S hS hSt => ?_⟩
  · calc (#(B i) : ℝ) / Fintype.card Seed₂
        ≤ (∑ m ∈ range (min (t + 1) D), (#(badAt i m) : ℝ)) / Fintype.card Seed₂ :=
          div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (Nat.cast_nonneg _)
      _ = ∑ m ∈ range (min (t + 1) D), (#(badAt i m) : ℝ) / Fintype.card Seed₂ := sum_div ..
      _ ≤ ∑ _m ∈ range (min (t + 1) D), (2 * ε_nm / η) :=
          sum_le_sum fun m hm => hbadAt i (mem_range.mp hm)
      _ = 2 * (min (t + 1) D : ℕ) * ε_nm / η := by
          rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, ← mul_assoc, mul_comm _ 2]
  · rw [bias_map_restrict]
    set S' : Finset (Fin D) :=
      S.map (Function.Embedding.subtype (· ∈ (univ.filter fun i => s i ∈ B i)ᶜ))
    obtain ⟨⟨a₀, ha₀Q⟩, ha₀S⟩ := hS
    have ha₀S' : a₀ ∈ S' := mem_map.mpr ⟨⟨a₀, ha₀Q⟩, ha₀S, rfl⟩
    let T : Finset (Fin D) := S'.erase a₀
    let e : Fin #T ≃ T := T.equivFin.symm
    let g : Fin #T → Seed₂ × Fin D := fun j => (s (e j), (e j : Fin D))
    have hbias_eq : bias (p.map fun x i => nmExt x (s i) i) S' = inner a₀ g (s a₀) := by
      rw [bias, sum_map_mul]
      refine sum_congr rfl fun x _ => congrArg (_ * ·) ?_
      rw [chi_eq_prod_signVal, ← insert_erase ha₀S', prod_insert (notMem_erase a₀ S'),
        ← prod_coe_sort T, ← Fintype.prod_equiv e _ _ fun _ => rfl]
    rw [hbias_eq]
    by_contra hgt
    have hT_lt : #T < min (t + 1) D := lt_min
      (Nat.lt_of_succ_le ((card_erase_add_one ha₀S').trans_le (by simpa [S'] using hSt)))
      (Nat.lt_of_succ_le <| (card_erase_add_one ha₀S').trans_le <|
        (card_le_univ S').trans_eq (Fintype.card_fin D))
    exact mem_compl.mp ha₀Q (mem_filter.mpr ⟨mem_univ a₀, mem_biUnion.mpr ⟨#T, mem_range.mpr hT_lt,
      by classical exact mem_filter.mpr ⟨mem_univ _, g,
        fun j h => (ne_of_mem_erase (e j).property) (congrArg Prod.snd h), not_le.mp hgt⟩⟩⟩)

/-- **Strong condenser as a sampler**: if `cond : Y → Fin D → Seed₂` condenses every
`(k₂ - s)`-source on `Y` into a `(log₂ (D * |Seed₂|) - Δ, γ)`-source jointly with the uniform seed
`i : Fin D`, and `B : Fin D → Finset Seed₂` has average density at most `μ`, then for every
`k₂`-source `q` on `Y`, the event that `y` hits `B i` on strictly more than
`(2 ^ Δ * μ + γ) * D` seeds has probability at most `2 ^ (-s)`. -/
theorem toOuterMeasure_badRows_le_of_strongCondenser
    {Y Seed₂ : Type*} [Finite Y] [Fintype Seed₂] [DecidableEq Seed₂] [Nonempty Seed₂]
    {D : ℕ} [NeZero D] {cond : Y → Fin D → Seed₂} {k₂ s Δ μ : ℝ} {γ : ℝ≥0}
    (hcond : ∀ q' : PMF Y, k₂ - s ≤ minEntropy q' →
      IsSource (q'.bind fun y => (PMF.uniformOfFintype (Fin D)).map fun i => (i, cond y i))
        (Real.logb 2 (Fintype.card (Fin D × Seed₂)) - Δ) γ)
    {B : Fin D → Finset Seed₂}
    (hB : (∑ i : Fin D, (#(B i) : ℝ)) / (D * Fintype.card Seed₂) ≤ μ)
    {q : PMF Y} (hq : k₂ ≤ minEntropy q) :
    (q.toOuterMeasure
      {y : Y | (2 ^ Δ * μ + (γ : ℝ)) * D <
        (#(univ.filter fun i : Fin D => cond y i ∈ B i) : ℝ)}).toReal ≤ 2 ^ (-s) := by
  cases nonempty_fintype Y
  let Y_bad : Set Y := {y : Y | (2 ^ Δ * μ + (γ : ℝ)) * D <
    (#(univ.filter fun i : Fin D => cond y i ∈ B i) : ℝ)}
  by_contra hgt
  push Not at hgt
  have hne : ∃ y ∈ Y_bad, y ∈ q.support :=
    (toOuterMeasure_toReal_pos_iff q Y_bad).mp ((by positivity : (0 : ℝ) < 2 ^ (-s)).trans hgt)
  let q' : PMF Y := q.filter Y_bad hne
  have hq' : k₂ - s ≤ minEntropy q' := (le_minEntropy_iff q').mpr fun y => by
    rw [filter_apply_toReal]
    split_ifs with hy
    · exact (div_le_div₀ (by positivity) ((le_minEntropy_iff q).mp hq y) (by positivity)
        hgt.le).trans_eq (by rw [← Real.rpow_sub two_pos, neg_sub_neg, neg_sub])
    · positivity
  obtain ⟨R', hR'_ent, hR'_close⟩ := hcond q' hq'
  let T : Set (Fin D × Seed₂) := {p | p.2 ∈ B p.1}
  have hR'_T : (R'.toOuterMeasure T).toReal ≤ 2 ^ Δ * μ := by
    have hR'_mass (p : Fin D × Seed₂) : (R' p).toReal ≤ (2 : ℝ) ^ Δ / (D * Fintype.card Seed₂) :=
      ((le_minEntropy_iff R').mp hR'_ent p).trans_eq (by
        rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
          Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos),
          Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, div_eq_mul_inv])
    rw [toOuterMeasure_apply_toReal]
    calc _ ≤ ∑ p : Fin D × Seed₂,
            if p.2 ∈ B p.1 then (2 : ℝ) ^ Δ / (D * Fintype.card Seed₂) else 0 :=
          sum_le_sum fun p _ => by by_cases hp : p.2 ∈ B p.1 <;> simp [T, hp, hR'_mass p]
      _ = 2 ^ Δ * ((∑ i : Fin D, (#(B i) : ℝ)) / (D * Fintype.card Seed₂)) := by
          simp only [Fintype.sum_prod_type, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
            ← sum_mul]
          ring
      _ ≤ 2 ^ Δ * μ := mul_le_mul_of_nonneg_left hB (by positivity)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hsupp_bad {y : Y} (hy : y ∈ q'.support) : y ∈ Y_bad :=
    by_contra fun hnot => (ENNReal.toReal_pos hy (q'.apply_ne_top y)).ne' (by simp [q', hnot])
  have hq'_T :
      2 ^ Δ * μ + (γ : ℝ) <
        ((q'.bind fun y => (PMF.uniformOfFintype (Fin D)).map fun i =>
          (i, cond y i)).toOuterMeasure T).toReal := by
    classical
    rw [toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul]
    simp_rw [sum_map_mul, PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, T,
      Set.mem_ofPred_eq, sum_boole]
    rw [← sum_toReal_mul_const q' (2 ^ Δ * μ + (γ : ℝ))]
    obtain ⟨y₀, hy₀⟩ := q'.support_nonempty
    refine sum_lt_sum (fun y _ => ?_) ⟨y₀, mem_univ y₀, mul_lt_mul_of_pos_left
      ((lt_div_iff₀ hD_pos).mpr (hsupp_bad hy₀)) (ENNReal.toReal_pos hy₀ (q'.apply_ne_top y₀))⟩
    by_cases hy : y ∈ q'.support
    · exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ hD_pos).mpr (hsupp_bad hy)).le
        ENNReal.toReal_nonneg
    · simp [(q'.apply_eq_zero_iff y).mpr hy]
  have hdist := (abs_toOuterMeasure_toReal_sub_le_dist
    (q'.bind fun y => (PMF.uniformOfFintype (Fin D)).map fun i => (i, cond y i)) R' T).trans
    hR'_close
  linarith [(abs_le.mp hdist).2]

private theorem dist_uniformOfFintype_bool_le_half (r : PMF Bool) :
    dist r (PMF.uniformOfFintype Bool) ≤ 1 / 2 := by
  rw [dist_uniformOfFintype_bool]
  have h0 : 0 ≤ (r true).toReal := ENNReal.toReal_nonneg
  have h1 : (r true).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one r true)).trans_eq ENNReal.toReal_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem nonneg_of_isKWiseResilient {D t q_bad : ℕ} {ε_res : ℝ} {f : BitString D → Bool}
    (hq_bad : q_bad ≤ D) (hf_res : BitString.IsKWiseResilient (t + 1) q_bad ε_res f) :
    0 ≤ ε_res := by
  obtain ⟨Q, -, hQcard⟩ :=
    exists_subset_card_eq (s := (univ : Finset (Fin D))) (by simpa using hq_bad)
  exact (coalitionInfluence_nonneg _ Q f).trans
    (hf_res Q hQcard _ (isKWiseIndependent_uniformOfFintype (t + 1)))

/-- **Chattopadhyay–Zuckerman strong two-source extractor reduction (condenser form)**:
combining a strong seeded condenser `cond : Y → Fin D → Seed₂` (condensing every
`(k₂ - s)`-source jointly with the uniform seed to deficiency at most `Δ` and error `γ`),
an advice `t`-non-malleable extractor `nmExt : X → Seed₂ → Fin D → Bool`, and a
`(t + 1)`-independent `(q_bad, ε_res)`-resilient function `f : BitString D → Bool` with
`(t + 1)`-independent bias at most `ε_bias` yields a two-source extractor strong in `Y` with
error `ε_bias + ε_res + D ^ (t + 1) * η + 2 ^ (-s) / 2`, keeping `γ` and `2 ^ (-s)` outside
`D ^ (t + 1)` [Chattopadhyay–Zuckerman][ChattopadhyayZuckerman2019]. -/
theorem isStrongTwoSourceExtractor_of_resilient_condenser
    {X Y Seed₂ : Type*} [Finite X] [Fintype Y] {D : ℕ} [NeZero D]
    [Fintype Seed₂] [Nonempty Seed₂]
    (cond : Y → Fin D → Seed₂) (nmExt : X → Seed₂ → Fin D → Bool) (f : BitString D → Bool)
    {k₁ k₂ s Δ ε_nm η ε_bias ε_res : ℝ} {t q_bad : ℕ} {γ : ℝ≥0}
    (hη : 0 < η)
    (hcond : ∀ q' : PMF Y, k₂ - s ≤ minEntropy q' →
      IsSource (q'.bind fun y => (PMF.uniformOfFintype (Fin D)).map fun i => (i, cond y i))
        (Real.logb 2 (Fintype.card (Fin D × Seed₂)) - Δ) γ)
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm)
    (hq_floor : Nat.floor
      ((2 ^ Δ * (2 * (min (t + 1) D : ℕ) * ε_nm / η) + (γ : ℝ)) * D) ≤ q_bad)
    (hq_bad : q_bad ≤ D)
    (hf_bias : ∀ D' : PMF (BitString D), IsKWiseIndependent (t + 1) D' →
      |(∑ z, (D' z).toReal * BitString.bitVal ℝ (f z)) - 1 / 2| ≤ ε_bias)
    (hf_res : BitString.IsKWiseResilient (t + 1) q_bad ε_res f) :
    IsStrongTwoSourceExtractor (fun x y => f fun i => nmExt x (cond y i) i) k₁ k₂
      (ε_bias + ε_res + (D : ℝ) ^ (t + 1) * η + 2 ^ (-s) / 2) := by
  classical
  cases nonempty_fintype X
  intro p q hp hq
  let μ : ℝ := 2 * (min (t + 1) D : ℕ) * ε_nm / η
  obtain ⟨B, hB_dens, hB_sb⟩ := exists_badSeeds_isKWiseSmallBias_of_adviceNM hnm hp hη
  have hB_avg : (∑ i : Fin D, (#(B i) : ℝ)) / (D * Fintype.card Seed₂) ≤ μ := by
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
    rw [div_le_iff₀ (mul_pos hD_pos (Nat.cast_pos.mpr Fintype.card_pos))]
    calc ∑ i : Fin D, (#(B i) : ℝ)
        ≤ ∑ _i : Fin D, μ * Fintype.card Seed₂ := sum_le_sum fun i _ =>
          (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp (hB_dens i)
      _ = μ * (D * Fintype.card Seed₂) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm _ μ,
            mul_assoc]
  let Y_bad : Set Y := {y : Y | (2 ^ Δ * μ + (γ : ℝ)) * D <
    (#(univ.filter fun i : Fin D => cond y i ∈ B i) : ℝ)}
  have hbad_le : (q.toOuterMeasure Y_bad).toReal ≤ 2 ^ (-s) :=
    toOuterMeasure_badRows_le_of_strongCondenser hcond hB_avg hq
  have hε_bias : 0 ≤ ε_bias :=
    (abs_nonneg _).trans (hf_bias _ (isKWiseIndependent_uniformOfFintype (t + 1)))
  have hε_res : 0 ≤ ε_res := nonneg_of_isKWiseResilient hq_bad hf_res
  let E : ℝ := ε_bias + ε_res + (D : ℝ) ^ (t + 1) * η
  have hE : 0 ≤ E := by positivity
  let out (y : Y) : PMF Bool := (p.map fun x i => nmExt x (cond y i) i).map f
  have hpair (y : Y) :
      (p.map fun x => (y, f fun i => nmExt x (cond y i) i)) = (out y).map (y, ·) := by
    simp only [out, PMF.map_comp, Function.comp_def]
  simp_rw [hpair, dist_bind_pair]
  have hpt (y : Y) :
      dist (out y) (PMF.uniformOfFintype Bool) ≤ E + if y ∈ Y_bad then (1 / 2 : ℝ) else 0 := by
    by_cases hy : y ∈ Y_bad
    · rw [ite_eq_left hy]
      linarith [dist_uniformOfFintype_bool_le_half (out y)]
    · rw [ite_eq_right hy, add_zero]
      have hQ : #(univ.filter fun i : Fin D => cond y i ∈ B i) ≤ q_bad :=
        (Nat.le_floor (not_lt.mp hy)).trans hq_floor
      simpa only [Fintype.card_fin] using
        dist_map_uniformOfFintype_bool_le_of_isKWiseSmallBias_restrict
          (p.map fun x i => nmExt x (cond y i) i) (univ.filter fun i : Fin D => cond y i ∈ B i) f
          hQ (by simpa using hq_bad) hη.le (hB_sb (cond y)) hf_bias hf_res
  calc ∑ y : Y, (q y).toReal * dist (out y) (PMF.uniformOfFintype Bool)
      ≤ ∑ y : Y, (q y).toReal * (E + if y ∈ Y_bad then (1 / 2 : ℝ) else 0) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) ENNReal.toReal_nonneg
    _ = E + (q.toOuterMeasure Y_bad).toReal / 2 := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_toReal, one_mul,
          toOuterMeasure_apply_toReal, sum_div, mul_ite, mul_zero]
        congr 1
        refine sum_congr rfl fun y _ => by split_ifs <;> ring
    _ ≤ E + 2 ^ (-s) / 2 := by linarith

/-- **Chattopadhyay–Zuckerman two-source extractor reduction (condenser form)**:
forgetting the revealed second source in `isStrongTwoSourceExtractor_of_resilient_condenser`
[Chattopadhyay–Zuckerman][ChattopadhyayZuckerman2019]. -/
theorem isTwoSourceExtractor_of_resilient_condenser
    {X Y Seed₂ : Type*} [Finite X] [Finite Y] {D : ℕ} [NeZero D]
    [Fintype Seed₂] [Nonempty Seed₂]
    (cond : Y → Fin D → Seed₂) (nmExt : X → Seed₂ → Fin D → Bool) (f : BitString D → Bool)
    {k₁ k₂ s Δ ε_nm η ε_bias ε_res : ℝ} {t q_bad : ℕ} {γ : ℝ≥0}
    (hη : 0 < η)
    (hcond : ∀ q' : PMF Y, k₂ - s ≤ minEntropy q' →
      IsSource (q'.bind fun y => (PMF.uniformOfFintype (Fin D)).map fun i => (i, cond y i))
        (Real.logb 2 (Fintype.card (Fin D × Seed₂)) - Δ) γ)
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm)
    (hq_floor : Nat.floor
      ((2 ^ Δ * (2 * (min (t + 1) D : ℕ) * ε_nm / η) + (γ : ℝ)) * D) ≤ q_bad)
    (hq_bad : q_bad ≤ D)
    (hf_bias : ∀ D' : PMF (BitString D), IsKWiseIndependent (t + 1) D' →
      |(∑ z, (D' z).toReal * BitString.bitVal ℝ (f z)) - 1 / 2| ≤ ε_bias)
    (hf_res : BitString.IsKWiseResilient (t + 1) q_bad ε_res f) :
    IsTwoSourceExtractor (fun x y => f fun i => nmExt x (cond y i) i) k₁ k₂
      (ε_bias + ε_res + (D : ℝ) ^ (t + 1) * η + 2 ^ (-s) / 2) := by
  cases nonempty_fintype Y
  exact (isStrongTwoSourceExtractor_of_resilient_condenser cond nmExt f hη hcond hnm hq_floor
    hq_bad hf_bias hf_res).isTwoSourceExtractor

/-- **Strong two-source extractor reduction using a strong seeded extractor**: instantiating
`isStrongTwoSourceExtractor_of_resilient_condenser` at `Δ = 0` via `IsStrongExtractor cond (k₂ - s)
ε_ext`. Keeps both `ε_ext` and `2 ^ (-s) / 2` outside the `D ^ (t + 1)` factor. -/
theorem isStrongTwoSourceExtractor_of_resilient_strongExtractor
    {X Y Seed₂ : Type*} [Finite X] [Fintype Y] {D : ℕ} [NeZero D]
    [Fintype Seed₂] [Nonempty Seed₂]
    (cond : Y → Fin D → Seed₂) (nmExt : X → Seed₂ → Fin D → Bool) (f : BitString D → Bool)
    {k₁ k₂ s ε_ext ε_nm η ε_bias ε_res : ℝ} {t q_bad : ℕ}
    (hη : 0 < η) (hcond : IsStrongExtractor cond (k₂ - s) ε_ext)
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm)
    (hq_floor : Nat.floor ((2 * (min (t + 1) D : ℕ) * ε_nm / η + ε_ext) * D) ≤ q_bad)
    (hq_bad : q_bad ≤ D)
    (hf_bias : ∀ D' : PMF (BitString D), IsKWiseIndependent (t + 1) D' →
      |(∑ z, (D' z).toReal * BitString.bitVal ℝ (f z)) - 1 / 2| ≤ ε_bias)
    (hf_res : BitString.IsKWiseResilient (t + 1) q_bad ε_res f) :
    IsStrongTwoSourceExtractor (fun x y => f fun i => nmExt x (cond y i) i) k₁ k₂
      (ε_bias + ε_res + (D : ℝ) ^ (t + 1) * η + 2 ^ (-s) / 2) := by
  intro p q hp hq
  by_cases hs : 0 ≤ s
  · have hε_ext : 0 ≤ ε_ext := dist_nonneg.trans (hcond q (by linarith))
    exact isStrongTwoSourceExtractor_of_resilient_condenser (Δ := 0) (γ := ⟨ε_ext, hε_ext⟩)
      cond nmExt f hη
      (fun q' hq' => ⟨PMF.uniformOfFintype (Fin D × Seed₂), by simp, hcond q' hq'⟩)
      hnm (by
        rw [Real.rpow_zero, one_mul]
        exact hq_floor)
      hq_bad hf_bias hf_res p q hp hq
  · have hε_bias : 0 ≤ ε_bias :=
      (abs_nonneg _).trans (hf_bias _ (isKWiseIndependent_uniformOfFintype (t + 1)))
    have hε_res : 0 ≤ ε_res := nonneg_of_isKWiseResilient hq_bad hf_res
    have hpow : (1 : ℝ) ≤ 2 ^ (-s) := Real.one_le_rpow one_le_two (by linarith)
    have hterm : 0 ≤ (D : ℝ) ^ (t + 1) * η := by positivity
    calc _ = ∑ y : Y, (q y).toReal *
              dist (p.map fun x => f fun i => nmExt x (cond y i) i)
                (PMF.uniformOfFintype Bool) := by
            simp_rw [← dist_bind_pair, PMF.map_comp, Function.comp_def]
      _ ≤ ∑ y : Y, (q y).toReal * (1 / 2 : ℝ) :=
            sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (dist_uniformOfFintype_bool_le_half _) ENNReal.toReal_nonneg
      _ = 1 / 2 := by rw [← sum_mul, sum_toReal, one_mul]
      _ ≤ _ := by linarith

/-- **Two-source extractor reduction using a strong seeded extractor**: forgetting the revealed
second source in `isStrongTwoSourceExtractor_of_resilient_strongExtractor`. -/
theorem isTwoSourceExtractor_of_resilient_strongExtractor
    {X Y Seed₂ : Type*} [Finite X] [Finite Y] {D : ℕ} [NeZero D]
    [Fintype Seed₂] [Nonempty Seed₂]
    (cond : Y → Fin D → Seed₂) (nmExt : X → Seed₂ → Fin D → Bool) (f : BitString D → Bool)
    {k₁ k₂ s ε_ext ε_nm η ε_bias ε_res : ℝ} {t q_bad : ℕ}
    (hη : 0 < η) (hcond : IsStrongExtractor cond (k₂ - s) ε_ext)
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm)
    (hq_floor : Nat.floor ((2 * (min (t + 1) D : ℕ) * ε_nm / η + ε_ext) * D) ≤ q_bad)
    (hq_bad : q_bad ≤ D)
    (hf_bias : ∀ D' : PMF (BitString D), IsKWiseIndependent (t + 1) D' →
      |(∑ z, (D' z).toReal * BitString.bitVal ℝ (f z)) - 1 / 2| ≤ ε_bias)
    (hf_res : BitString.IsKWiseResilient (t + 1) q_bad ε_res f) :
    IsTwoSourceExtractor (fun x y => f fun i => nmExt x (cond y i) i) k₁ k₂
      (ε_bias + ε_res + (D : ℝ) ^ (t + 1) * η + 2 ^ (-s) / 2) := by
  cases nonempty_fintype Y
  exact (isStrongTwoSourceExtractor_of_resilient_strongExtractor cond nmExt f hη hcond hnm
    hq_floor hq_bad hf_bias hf_res).isTwoSourceExtractor

end Cslib.Probability
