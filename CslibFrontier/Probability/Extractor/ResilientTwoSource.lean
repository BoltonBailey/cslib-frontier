/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Extractor.TwoSource
public import CslibFrontier.Probability.Resilience.NOBF
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# The Chattopadhyay–Zuckerman reduction from resilient functions to two-source extractors

Combining a strong seeded condenser `cond : Y → Fin D → Seed₂` (having at most `q_bad` bad seeds
outside which the condensed distribution has min-entropy deficiency at most `Δ`), an advice
`t`-non-malleable extractor `nmExt : X → Seed₂ → Fin D → Bool`, and a `(t + 1)`-independent
`(q_bad, ε_res)`-resilient Boolean function `f : BitString D → Bool` with `(t + 1)`-independent
bias at most `ε_bias` yields a two-source extractor `fun x y => f fun i => nmExt x (cond y i) i`
[Chattopadhyay–Zuckerman][ChattopadhyayZuckerman2019].

This is the conditional reduction endpoint of the Chattopadhyay–Zuckerman framework: instantiating
it unconditionally for polylogarithmic min-entropy requires explicit non-malleable extractors and
optimal depth-`4` resilient functions, which are not constructed here. Both condenser-based and
strong-extractor specializations are included below.

## Main definitions

* `Cslib.Probability.IsAdviceNonMalleableExtractor`: `t`-non-malleable extractors with advice.

## Main results

* `Cslib.Probability.isAdviceNonMalleableExtractor_zero_iff`: at `t = 0`, advice non-malleable
  extractors coincide with families of strong seeded extractors.
* `Cslib.Probability.exists_badSet_isSource_of_isStrongExtractor`: Markov bound extracting a
  small bad seed set outside which a strong extractor produces near-uniform outputs on a source.
* `Cslib.Probability.isKWiseSmallBias_map_restrict_of_condenser`: conditioned on the good seeds,
  the induced bit string `(nmExt x (cond y i) i)_i` is `(t + 1)`-wise
  `(2 * γ + 2 ^ (Δ + 1) * ε_nm)`-biased.
* `Cslib.Probability.isTwoSourceExtractor_of_resilient_condenser`,
  `Cslib.Probability.isTwoSourceExtractor_of_resilient_strongExtractor`: the Chattopadhyay–Zuckerman
  two-source extractor reductions.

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

/-! ### Seeded correlation and strong-extractor Markov bounds -/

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

/-- **Markov lemma for strong extractors**: if `cond : Y → Fin D → Seed₂` is a strong
`(k₂, ε_ext)`-extractor, then for every `k₂`-source `q` on `Y` and every `δ > 0`, there is a
bad set `B` of at most `⌊ε_ext * D / δ⌋` seeds outside which `q.map (fun y => cond y i)` is a
`(log₂ |Seed₂|, δ)`-source. -/
theorem exists_badSet_isSource_of_isStrongExtractor {Y Seed₂ : Type*} {D : ℕ} [NeZero D]
    [Fintype Seed₂] [Nonempty Seed₂] {cond : Y → Fin D → Seed₂} {k₂ ε_ext : ℝ}
    (hcond : IsStrongExtractor cond k₂ ε_ext) {q : PMF Y} (hq : k₂ ≤ minEntropy q)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ B : Finset (Fin D), #B ≤ Nat.floor (ε_ext * D / δ) ∧
      ∀ i ∉ B, IsSource (q.map fun y => cond y i) (Real.logb 2 (Fintype.card Seed₂)) δ := by
  classical
  have hstrong := hcond q hq
  have hpairL : (q.bind fun y => (PMF.uniformOfFintype (Fin D)).map fun i => (i, cond y i)) =
      (PMF.uniformOfFintype (Fin D)).bind fun i => (q.map fun y => cond y i).map (i, ·) := by
    simp only [PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm q (PMF.uniformOfFintype (Fin D)) fun y i => PMF.pure (i, cond y i)
  rw [hpairL, ← uniformOfFintype_prod, dist_bind_pair,
    PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos D))] at hstrong
  let B : Finset (Fin D) := univ.filter fun i =>
    (δ : ℝ) < dist (q.map fun y => cond y i) (PMF.uniformOfFintype Seed₂)
  refine ⟨B, Nat.le_floor ?_, fun i hiB => ⟨_, minEntropy_uniformOfFintype.ge, ?_⟩⟩
  · rw [le_div_iff₀ (NNReal.coe_pos.mpr hδ), ← nsmul_eq_mul]
    exact (B.card_nsmul_le_sum _ (δ : ℝ) fun i hi => (mem_filter.mp hi).2.le).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => dist_nonneg).trans hstrong)
  · simpa [B, StatisticallyClose] using hiB

/-! ### Conditional small-bias and the two-source extractor reduction -/

/-- **Conditional `(t + 1)`-wise small bias on good seeds**: if `p` has min-entropy at least `k₁`,
every seed `i ∉ B` condenses `q` to a `(log₂ |Seed₂| - Δ, γ)`-source, and `nmExt` is
`t`-non-malleable with advice for min-entropy `k₁`, then the good-coordinate marginal
`Bᶜ.restrict` of `(nmExt x (cond y i) i)_i` is `(t + 1)`-wise
`(2 * γ + 2 ^ (Δ + 1) * ε_nm)`-biased. -/
theorem isKWiseSmallBias_map_restrict_of_condenser
    {X Y Seed₂ : Type*} [Finite X] [Finite Y] {D : ℕ} [Fintype Seed₂] [Nonempty Seed₂]
    {cond : Y → Fin D → Seed₂} {nmExt : X → Seed₂ → Fin D → Bool}
    {p : PMF X} {q : PMF Y} {B : Finset (Fin D)} {k₁ Δ ε_nm : ℝ} {γ : ℝ≥0} {t : ℕ}
    (hp : k₁ ≤ minEntropy p)
    (hB : ∀ i ∉ B, IsSource (q.map fun y => cond y i) (Real.logb 2 (Fintype.card Seed₂) - Δ) γ)
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm) :
    IsKWiseSmallBias (t + 1) (2 * (γ : ℝ) + 2 ^ (Δ + 1) * ε_nm)
      ((p.bind fun x => q.map fun y => fun i => nmExt x (cond y i) i).map Bᶜ.restrict) := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  intro S hS hSt
  rw [bias_map_restrict]
  set Z : PMF (BitString D) := p.bind fun x => q.map fun y => fun i => nmExt x (cond y i) i
  set S' : Finset (Fin D) := S.map (Function.Embedding.subtype (· ∈ Bᶜ))
  obtain ⟨⟨a₀, ha₀B⟩, ha₀S⟩ := hS
  have ha₀S' : a₀ ∈ S' := mem_map.mpr ⟨⟨a₀, ha₀B⟩, ha₀S, rfl⟩
  let T : Finset (Fin D) := S'.erase a₀
  have hm : #T ≤ t :=
    Nat.le_of_add_le_add_right ((card_erase_add_one ha₀S').trans_le (by simpa [S'] using hSt))
  let e : Fin #T ≃ T := T.equivFin.symm
  obtain ⟨R', hR'_ent, hR'_close⟩ := hB a₀ (mem_compl.mp ha₀B)
  let R : PMF Seed₂ := q.map fun y => cond y a₀
  let τ : Seed₂ → PMF Y := conditionalSnd (q.map fun y => (cond y a₀, y))
  have hbind_τ : R.bind τ = q := by
    simpa only [PMF.bind_pure, PMF.map_id, id_eq] using
      (bind_pure_eq_bind_conditionalSnd_map q (fun y => cond y a₀) fun _ => id).symm
  let condChi (r : Seed₂) (y : Y) : ℝ :=
    if r ∈ R.support then ∑ x : X, (p x).toReal * chi ℝ S' (fun i => nmExt x (cond y i) i) else 0
  let evalCond (r : Seed₂) : ℝ := ∑ y : Y, (τ r y).toReal * condChi r y
  have hbias_Z : bias Z S' = ∑ r : Seed₂, (R r).toReal * evalCond r := by
    have hZ : Z = R.bind fun r => (τ r).bind fun y => p.map fun x =>
        fun i => nmExt x (cond y i) i := by
      rw [← PMF.bind_bind, hbind_τ]
      exact PMF.bind_comm p q fun x y => PMF.pure fun i => nmExt x (cond y i) i
    rw [hZ, bias, sum_bind_mul]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ R.support
    · simp only [evalCond, condChi, hr, ↓reduceIte, sum_bind_mul, sum_map_mul]
    · simp only [(R.apply_eq_zero_iff r).mpr hr, ENNReal.toReal_zero, zero_mul]
  have heval_abs (r : Seed₂) : |evalCond r| ≤ 1 :=
    abs_sum_toReal_mul_le_of_support (τ r) fun y _ => by
      by_cases hr : r ∈ R.support
      · simpa only [condChi, hr, ↓reduceIte] using
          abs_sum_toReal_mul_le_of_support p fun x _ => (abs_chi ..).le
      · simp only [condChi, hr, ↓reduceIte, abs_zero, zero_le_one]
  have hR'_mass (r : Seed₂) : (R' r).toReal ≤ 2 ^ Δ / (Fintype.card Seed₂ : ℝ) := by
    refine ((le_minEntropy_iff R').mp hR'_ent r).trans_eq ?_
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos), div_eq_mul_inv]
  have hR'_le : |∑ r : Seed₂, (R' r).toReal * evalCond r| ≤ 2 ^ (Δ + 1) * ε_nm := by
    simp_rw [evalCond, mul_sum, mul_left_comm (R' _).toReal]
    rw [← sum_pi_mul_sum τ (fun r y => (R' r).toReal * condChi r y)]
    refine abs_sum_toReal_mul_le_of_support (Probability.PMF.pi τ) fun g hg => ?_
    let f : Fin #T → Seed₂ → Seed₂ × Fin D := fun j r => (cond (g r) (e j : Fin D), (e j : Fin D))
    have hf : ∀ j r, f j r ≠ (r, a₀) := fun j r h =>
      (ne_of_mem_erase (e j).property) (congrArg Prod.snd h)
    have hcoef : 0 ≤ (2 : ℝ) ^ Δ / Fintype.card Seed₂ := by positivity
    calc _ ≤ ∑ r : Seed₂, (2 ^ Δ / (Fintype.card Seed₂ : ℝ)) *
            |∑ x : X, (p x).toReal * (BitString.signVal (nmExt x r a₀) *
              ∏ j : Fin #T, BitString.signVal (nmExt x (f j r).1 (f j r).2))| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          by_cases hr : r ∈ R.support
          · simp only [condChi, hr, ↓reduceIte]
            refine (mul_le_mul_of_nonneg_right (hR'_mass r) (abs_nonneg _)).trans_eq ?_
            congr 2
            refine sum_congr rfl fun x _ => congrArg (_ * ·) ?_
            rw [chi_eq_prod_signVal, ← insert_erase ha₀S', prod_insert (notMem_erase a₀ S'),
              eq_of_mem_support_conditionalSnd_map q _ hr ((mem_support_pi_iff τ g).mp hg r),
              ← prod_coe_sort T, ← Fintype.prod_equiv e _ _ fun _ => rfl]
          · simp only [condChi, hr, ↓reduceIte, abs_zero, mul_zero]
            exact mul_nonneg hcoef (abs_nonneg _)
      _ ≤ (2 ^ Δ / (Fintype.card Seed₂ : ℝ)) * (2 * (Fintype.card Seed₂ : ℝ) * ε_nm) :=
          (mul_sum ..).symm.trans_le
            (mul_le_mul_of_nonneg_left (sum_abs_signVal_mul_prod_le hnm hp a₀ hm f hf) hcoef)
      _ = 2 ^ (Δ + 1) * ε_nm := by
          rw [Real.rpow_add two_pos, Real.rpow_one]
          field_simp
  linarith [abs_sub_abs_le_abs_sub (bias Z S') (∑ r : Seed₂, (R' r).toReal * evalCond r),
    hbias_Z ▸ abs_sum_mul_sub_le R R' evalCond heval_abs, show dist R R' ≤ γ from hR'_close]

/-- **Chattopadhyay–Zuckerman two-source extractor reduction**: combining a strong seeded
condenser `cond` (missing at most `q_bad` bad seeds, with min-entropy deficiency `Δ` and error
`γ` on good seeds), an advice `t`-non-malleable extractor `nmExt`, and a `(t + 1)`-independent
`(q_bad, ε_res)`-resilient function `f` of `(t + 1)`-independent bias at most `ε_bias` yields a
two-source extractor `fun x y => f fun i => nmExt x (cond y i) i`
[Chattopadhyay–Zuckerman][ChattopadhyayZuckerman2019]. -/
theorem isTwoSourceExtractor_of_resilient_condenser
    {X Y Seed₂ : Type*} [Finite X] [Finite Y] {D : ℕ} [NeZero D]
    [Fintype Seed₂] [Nonempty Seed₂]
    (cond : Y → Fin D → Seed₂) (nmExt : X → Seed₂ → Fin D → Bool) (f : BitString D → Bool)
    {k₁ k₂ Δ ε_nm ε_bias ε_res : ℝ} {t q_bad : ℕ} {γ : ℝ≥0}
    (hcond : ∀ q : PMF Y, k₂ ≤ minEntropy q →
      ∃ B : Finset (Fin D), #B ≤ q_bad ∧
        ∀ i ∉ B, IsSource (q.map fun y => cond y i) (Real.logb 2 (Fintype.card Seed₂) - Δ) γ)
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm)
    (hq_bad : q_bad ≤ D)
    (hf_bias : ∀ D' : PMF (BitString D), IsKWiseIndependent (t + 1) D' →
      |(∑ z, (D' z).toReal * BitString.bitVal ℝ (f z)) - 1 / 2| ≤ ε_bias)
    (hf_res : BitString.IsKWiseResilient (t + 1) q_bad ε_res f) :
    IsTwoSourceExtractor (fun x y => f fun i => nmExt x (cond y i) i) k₁ k₂
      (ε_bias + ε_res + (D : ℝ) ^ (t + 1) * (2 * (γ : ℝ) + 2 ^ (Δ + 1) * ε_nm)) := by
  intro p q hp hq
  obtain ⟨B, hBcard, hBgood⟩ := hcond q hq
  let Z : PMF (BitString D) := p.bind fun x => q.map fun y => fun i => nmExt x (cond y i) i
  have hmap : (p.bind fun x => q.map fun y => f fun i => nmExt x (cond y i) i) = Z.map f := by
    simp only [Z, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hε_nm : 0 ≤ ε_nm :=
    dist_nonneg.trans (hnm p hp (0 : Fin D) 0 (Nat.zero_le t) (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j))
  have hsmall := isKWiseSmallBias_map_restrict_of_condenser hp hBgood hnm
  have hres := dist_map_uniformOfFintype_bool_le_of_isKWiseSmallBias_restrict Z B f
    hBcard (by simpa using hq_bad) (by positivity) hsmall hf_bias hf_res
  rw [hmap]
  simpa using hres

/-- **Two-source extractor reduction using a strong seeded extractor**: instantiating
`isTwoSourceExtractor_of_resilient_condenser` with `Δ = 0` via Markov's inequality on
`IsStrongExtractor cond k₂ ε_ext`. -/
theorem isTwoSourceExtractor_of_resilient_strongExtractor
    {X Y Seed₂ : Type*} [Finite X] [Finite Y] {D : ℕ} [NeZero D]
    [Fintype Seed₂] [Nonempty Seed₂]
    (cond : Y → Fin D → Seed₂) (nmExt : X → Seed₂ → Fin D → Bool) (f : BitString D → Bool)
    {k₁ k₂ ε_ext ε_nm ε_bias ε_res : ℝ} {δ : ℝ≥0} {t q_bad : ℕ}
    (hδ : 0 < δ) (hcond : IsStrongExtractor cond k₂ ε_ext)
    (hnm : IsAdviceNonMalleableExtractor nmExt t k₁ ε_nm)
    (hq_floor : Nat.floor (ε_ext * D / δ) ≤ q_bad) (hq_bad : q_bad ≤ D)
    (hf_bias : ∀ D' : PMF (BitString D), IsKWiseIndependent (t + 1) D' →
      |(∑ z, (D' z).toReal * BitString.bitVal ℝ (f z)) - 1 / 2| ≤ ε_bias)
    (hf_res : BitString.IsKWiseResilient (t + 1) q_bad ε_res f) :
    IsTwoSourceExtractor (fun x y => f fun i => nmExt x (cond y i) i) k₁ k₂
      (ε_bias + ε_res + (D : ℝ) ^ (t + 1) * (2 * (δ : ℝ) + 2 * ε_nm)) := by
  have h := isTwoSourceExtractor_of_resilient_condenser (Δ := 0) cond nmExt f
    (fun q hq => by
      obtain ⟨B, hBcard, hBgood⟩ := exists_badSet_isSource_of_isStrongExtractor hcond hq hδ
      exact ⟨B, hBcard.trans hq_floor, fun i hi => by
        simpa only [sub_zero] using hBgood i hi⟩)
    hnm hq_bad hf_bias hf_res
  simpa using h

end Cslib.Probability
