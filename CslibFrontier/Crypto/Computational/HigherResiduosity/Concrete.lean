/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Factoring.Concrete
public import CslibFrontier.Crypto.Computational.HigherResiduosity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Finite-Control Concrete Bounds, Degeneracy, and Refutations for Higher Residuosity

Finite-control `ControlTime.ControlProfile` (`(tapes, states, profile)`) concrete security bounds,
factoring reductions, exact cofactor-test probabilities, `d.sigma = 1` degeneracy witnesses, and
weak-modulus / key-mass refutations for decisional higher residuosity
(`CslibFrontier/Crypto/Computational/HigherResiduosity.lean`).

## Model and scope

* `HigherResiduosityHard` is a novel assumption specific to this library
  (`manual/programs-crypto-and-probability/assumptions.md`); the concrete bounds and refutations
  here are original library results secondary to asymptotic
  `HigherResiduosityHard.modulusFactoringHard` (`#4088`), not cited textbook endpoints.
* `WithinHigherResiduosityControl` specializes `ControlTime.WithinControlProfile` to uniform
  finite-control `(tapes, states, profile)` schedules independent of `n` and the adversary, avoiding
  `#5285` unbounded-trie hardwiring.
* `modulusFactoring_succWithin_of_hrControlWithin` propagates concrete finite-control bounds from
  `(higherResiduosityRealGame setup, higherResiduosityRandomGame setup)` to
  `modulusFactoringGame` (`WithinModulusFactoringControl`,
  `CslibFrontier/Crypto/Computational/Factoring/Concrete.lean`) using existentially quantified
  fixed `ControlProfile` overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `setup`,
  `ε`, and the factorer in `wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B)`.
* The `1 < d.sigma` side condition in `HigherResiduosityHard.modulusFactoringHard` and
  `modulusFactoring_succWithin_of_hrControlWithin` is shown to be necessary: whenever `d.sigma = 1`
  across `(setup n).support` (for example `NaccacheStern.KeyDesc.trivialOneSigma`), the real and
  random games coincide unconditionally (`Game.advantage = 0`) even when factoring is trivial
  (`exists_higherResiduosityHard_not_modulusFactoringHard_sigma_eq_one`).

## Main definitions

* `Cslib.Crypto.WithinHigherResiduosityControl`: finite-control `ControlProfile` admissibility
  predicate for higher-residuosity distinguishers.
* `Cslib.Crypto.hrCofactorTest`: fixed-descriptor cofactor distinguisher `y ^ (φ / σ) = 1`.
* `Cslib.Crypto.NaccacheStern.KeyDesc.trivialOneSigma`: degenerate valid key descriptor with empty
  message-prime list (`sigma = 1`).

## Main results

* `Cslib.Crypto.higherResiduosityHard_of_controlWithin`: asymptotic recovery from concrete
  finite-control security bounds negligible along polynomially bounded step profiles.
* `Cslib.Crypto.exists_withinControlProfile_factorToHigherResiduosity`,
  `Cslib.Crypto.modulusFactoring_succWithin_of_hrControlWithin`: finite-control concrete factoring
  transfer from higher-residuosity security via `ControlTime.prepareControlProfile` and
  `ControlTime.wrapControlProfile`.
* `Cslib.Crypto.eval_hrRealExperiment_hrCofactorTest`,
  `Cslib.Crypto.eval_hrRandomExperiment_hrCofactorTest_true`,
  `Cslib.Crypto.hrAdvantage_hrCofactorTest`: exact acceptance probabilities (`1` and `d.sigma⁻¹`)
  and exact `1 - d.sigma⁻¹` advantage of `hrCofactorTest`.
* `Cslib.Crypto.higherResiduosityRealGame_factorToHigherResiduosity_eq_pure_true`,
  `Cslib.Crypto.higherResiduosityRandomGame_factorToHigherResiduosity_apply_true`,
  `Cslib.Crypto.succProbability_hrRandomGame_factorToHigherResiduosity_le`,
  `Cslib.Crypto.advantage_hrGame_factorToHigherResiduosity_ge`: exact game probabilities and
  `1 - σmin⁻¹` lower bounds for `factorToHigherResiduosity`.
* `Cslib.Crypto.higherResiduosity_indistinguishableWithin_zero_of_sigma_eq_one`,
  `Cslib.Crypto.higherResiduosityHard_of_sigma_eq_one`,
  `Cslib.Crypto.exists_higherResiduosityHard_not_modulusFactoringHard_sigma_eq_one`: exact
  degeneracy for `d.sigma = 1` proving necessity of `1 < d.sigma`.
* `Cslib.Crypto.not_hrControlWithin_of_factoringOracle`,
  `Cslib.Crypto.not_higherResiduosityHard_of_factoringOracle`,
  `Cslib.Crypto.not_hrControlWithin_of_closeFactors`,
  `Cslib.Crypto.not_hrControlWithin_of_sharedFactor`,
  `Cslib.Crypto.not_hrControlWithin_of_key_mass`: concrete `WithinHigherResiduosityControl` and
  asymptotic refutations via factoring oracles, weak moduli (`HasCloseFactors`,
  `SharesFactorWith`), and positive single-key mass.

## References

* D. Naccache and J. Stern, *A New Public Key Cryptosystem Based on Higher Residues*, CCS 1998
  (general scheme context without page or theorem locators).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (Attack Game 3.3 and Definition 3.4, p. 82) for the underlying uniform
  computational indistinguishability notion (`WithinHigherResiduosityControl` and its finite-control
  `(tapes, states, profile)` infrastructure are original library formalization; cf.
  `CslibFrontier/Crypto/Computational/Control.lean`).
-/

public section

namespace Cslib.Crypto

open Cslib.ForMathlib.ZMod NaccacheStern Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control predicates and asymptotic recovery -/

/-- A decisional higher-residuosity distinguisher runs within finite-control profile `B` on
`encHigherResiduosityInput (n, ((N, σ, gVal), y))`. -/
abbrev WithinHigherResiduosityControl (n : ℕ) (B : ControlProfile)
    (distinguisher : ℕ → (ℕ × ℕ × ℕ) × ℕ → ProbComp Bool) : Prop :=
  WithinControlProfile encHigherResiduosityInput encBool n B fun x => distinguisher x.1 x.2

/-- Recover uniform strict-PPT `HigherResiduosityHard` from finite-control concrete
`WithinHigherResiduosityControl` bounds that are negligible for every polynomially bounded step
profile. -/
theorem higherResiduosityHard_of_controlWithin {setup : ℕ → PMF KeyDesc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hHR : Game.IndistinguishableWithin
      (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
      WithinHigherResiduosityControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    HigherResiduosityHard setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hHR n b D (hw n)

/-! ### Finite-control reduction from `modulusFactoringGame` to `HigherResiduosity` -/

private def hrFactorPrep : ℕ × (ℕ × ℕ × ℕ) × ℕ → ℕ × ℕ :=
  fun x => (x.1, x.2.1.1)

private def hrFactorPost : (ℕ × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Bool :=
  fun z => hrResidueTest z.1.2.1.1 z.1.2.1.2.1 z.1.2.2 z.2.1 z.2.2

private theorem computableInPolyTime_hrFactorPrep :
    ComputableInPolyTime hrFactorPrep encHigherResiduosityInput (encProd encUnary encNat) := by
  unfold hrFactorPrep
  fun_prop

private theorem computableInPolyTime_hrFactorPost :
    ComputableInPolyTime hrFactorPost
      (encProd encHigherResiduosityInput (encProd encNat encNat)) encBool := by
  unfold hrFactorPost
  exact computableInPolyTime_hrResidueTest (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- Explicit finite-control bound for `factorToHigherResiduosity F`: fixed reduction overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `F`, `B`, and `n` lift any
`WithinModulusFactoringControl` bound on `F` to `WithinHigherResiduosityControl` on
`factorToHigherResiduosity F` at
`wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B)`. -/
theorem exists_withinControlProfile_factorToHigherResiduosity :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)),
        WithinModulusFactoringControl n B F →
        WithinHigherResiduosityControl n
          (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B))
          (factorToHigherResiduosity F) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hprep⟩ :=
    exists_withinControlProfile_prepare computableInPolyTime_hrFactorPrep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hwrap⟩ := exists_withinControlProfile_wrap
    (ComputableInPolyTime.id' (encIn := encHigherResiduosityInput))
    computableInPolyTime_hrFactorPost
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B F hF => ?_⟩
  refine (hwrap n (prepareControlProfile k₁ s₁ c₁ d₁ B) (fun x => F x.1 x.2.1.1)
    (hprep n B (fun x => F x.1 x.2) hF)).congr fun x => ?_
  simp only [factorToHigherResiduosity, hrFactorPost, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- **Concrete finite-control factoring bound from higher residuosity:** under `1 < d.sigma` on
supported keys, concrete `WithinHigherResiduosityControl` security on the library's novel
`HigherResiduosityHard` setup implies a `WithinModulusFactoringControl` `Game.SuccWithin` bound
with existentially quantified fixed `ControlProfile` overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)`
independent of `setup`, `ε`, and the factorer (secondary to asymptotic
`HigherResiduosityHard.modulusFactoringHard`, `#4088`). -/
theorem modulusFactoring_succWithin_of_hrControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ {setup : ℕ → PMF KeyDesc} {ε : ℕ → ControlProfile → ℝ≥0},
        (∀ n, ∀ d ∈ (setup n).support, 1 < d.sigma) →
        Game.IndistinguishableWithin
          (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
          WithinHigherResiduosityControl ε →
        Game.SuccWithin (modulusFactoringGame fun k => (setup k).map KeyDesc.modulus)
          WithinModulusFactoringControl fun n B =>
            2 * ε n (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, htime⟩ :=
    exists_withinControlProfile_factorToHigherResiduosity
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun {setup} {ε} hσ hHR n B F hF => ?_⟩
  exact (succProbability_modulusFactoringGame_le_two_mul_advantage_hrGame setup F n (hσ n)).trans
    (mul_le_mul_of_nonneg_left (hHR n _ _ (htime n B F hF)) zero_le)

/-! ### Exact subgroup count and concrete cofactor-test probabilities -/

private theorem nat_gcd_mul_gcd_eq {σ x a b : ℕ} (hx : 0 < x) (hcop : Nat.Coprime σ x)
    (hmul : a * b = σ * x) : a.gcd x * b.gcd x = x := by
  set g := a.gcd x
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hx
  have hgb : x / g ∣ b.gcd x := Nat.dvd_gcd
    ((Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left hg).mp (by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a x), ← mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_left a x)]
        exact hmul ▸ dvd_mul_left x σ)))
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a x))
  exact Nat.dvd_antisymm (((hcop.coprime_dvd_right (Nat.gcd_dvd_right a x)).mul_right
    (hcop.coprime_dvd_right (Nat.gcd_dvd_right b x))).symm.dvd_of_dvd_mul_left
    (hmul ▸ Nat.mul_dvd_mul (Nat.gcd_dvd_left a x) (Nat.gcd_dvd_left b x)))
    (by have := Nat.mul_dvd_mul_left g hgb
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right a x)] at this)

private theorem card_pow_cofactor_eq_one_mul_eq (d : KeyDesc) :
    d.sigma * (Finset.univ.filter fun y : (ZMod d.modulus)ˣ =>
        y ^ (d.totient / d.sigma) = 1).card =
      Fintype.card (ZMod d.modulus)ˣ := by
  set cof : ℕ := d.totient / d.sigma
  have hk := d.validKey
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes hk.p_prime hk.q_prime).mpr hk.p_ne_q
  have _ : Fact d.p.Prime := ⟨hk.p_prime⟩
  have _ : Fact d.q.Prime := ⟨hk.q_prime⟩
  have heq_ker :
      (Finset.univ.filter fun y : (ZMod d.modulus)ˣ => y ^ cof = 1).card =
        Nat.card (powMonoidHom cof : (ZMod d.p)ˣ →* (ZMod d.p)ˣ).ker *
          Nat.card (powMonoidHom cof : (ZMod d.q)ˣ →* (ZMod d.q)ˣ).ker := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun ⟨y, hy⟩ =>
          (⟨(unitsChineseRemainder hcop y).1, by
            rw [MonoidHom.mem_ker, powMonoidHom_apply, ← Prod.pow_fst, ← map_pow, hy, map_one,
              Prod.fst_one]⟩,
           ⟨(unitsChineseRemainder hcop y).2, by
            rw [MonoidHom.mem_ker, powMonoidHom_apply, ← Prod.pow_snd, ← map_pow, hy, map_one,
              Prod.snd_one]⟩)
        invFun := fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ =>
          ⟨(unitsChineseRemainder hcop).symm (u₁, u₂), by
            apply (unitsChineseRemainder hcop).injective
            rw [map_pow, MulEquiv.apply_symm_apply, map_one]
            exact Prod.ext
              (by simpa [MonoidHom.mem_ker, powMonoidHom_apply] using hu₁)
              (by simpa [MonoidHom.mem_ker, powMonoidHom_apply] using hu₂)⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext ((unitsChineseRemainder hcop).symm_apply_apply y)
        right_inv := fun ⟨⟨u₁, _⟩, ⟨u₂, _⟩⟩ => by
          ext <;> simp [(unitsChineseRemainder hcop).apply_symm_apply (u₁, u₂)] }
  have htot_pos : 0 < d.totient :=
    Nat.mul_pos (Nat.sub_pos_of_lt hk.p_prime.one_lt) (Nat.sub_pos_of_lt hk.q_prime.one_lt)
  have hcof_pos : 0 < cof := Nat.div_pos (Nat.le_of_dvd htot_pos hk.sigma_dvd_totient)
    (msgModulus_pos fun i => (hk.s_prime i).pos)
  have hcof_eq : (d.p - 1).gcd cof * (d.q - 1).gcd cof = cof :=
    nat_gcd_mul_gcd_eq hcof_pos hk.coprime_sigma_cofactor
      (Nat.mul_div_cancel' hk.sigma_dvd_totient).symm
  rw [heq_ker, IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_ker,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient, Nat.totient_prime hk.p_prime, Nat.totient_prime hk.q_prime,
    hcof_eq, ZMod.card_units_eq_totient, ← d.totient_eq,
    Nat.mul_div_cancel' hk.sigma_dvd_totient]

/-- Fixed-descriptor cofactor distinguisher for `hrRealExperiment` and `hrRandomExperiment`:
tests `y ^ (d.totient / d.sigma) = 1`. -/
@[expose] def hrCofactorTest (d : KeyDesc) : (ZMod d.modulus)ˣ → Experiment :=
  fun y => pure (decide (y ^ (d.totient / d.sigma) = 1))

/-- In `hrRealExperiment d`, `hrCofactorTest d` always outputs `true`. -/
theorem eval_hrRealExperiment_hrCofactorTest (d : KeyDesc) :
    ProbComp.eval (hrRealExperiment d (hrCofactorTest d)) = PMF.pure true := by
  rw [hrRealExperiment]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, hrCofactorTest, ProbComp.eval_pure]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => by
    simp [pow_sigma_pow_cofactor]

/-- In `hrRandomExperiment d`, `hrCofactorTest d` outputs `true` with exact probability
`(d.sigma : ℝ≥0∞)⁻¹`. -/
theorem eval_hrRandomExperiment_hrCofactorTest_true (d : KeyDesc) :
    ProbComp.eval (hrRandomExperiment d (hrCofactorTest d)) true = (d.sigma : ℝ≥0∞)⁻¹ := by
  rw [hrRandomExperiment]
  simp only [hrCofactorTest, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    Probability.PMF.bind_pure_decide_apply_true, Probability.PMF.toOuterMeasure_uniformOfFintype,
    Set.mem_ofPred_eq]
  set c : ℕ := (Finset.univ.filter fun y : (ZMod d.modulus)ˣ =>
    y ^ (d.totient / d.sigma) = 1).card
  have heq : (c : ℝ≥0∞) * (d.sigma : ℝ≥0∞) = Fintype.card (ZMod d.modulus)ˣ := by
    exact_mod_cast (mul_comm _ _).trans (card_pow_cofactor_eq_one_mul_eq d)
  calc (c : ℝ≥0∞) * (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞)⁻¹
      = (c : ℝ≥0∞) * (d.sigma : ℝ≥0∞) * (d.sigma : ℝ≥0∞)⁻¹ *
          (Fintype.card (ZMod d.modulus)ˣ : ℝ≥0∞)⁻¹ := by
          rw [mul_assoc (c : ℝ≥0∞) _ _, ENNReal.mul_inv_cancel
            (by exact_mod_cast (msgModulus_pos fun i => (d.validKey.s_prime i).pos).ne')
            (ENNReal.natCast_ne_top _), mul_one]
    _ = (d.sigma : ℝ≥0∞)⁻¹ := by
          rw [heq, mul_right_comm, ENNReal.mul_inv_cancel
            (by exact_mod_cast Fintype.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- At any key descriptor `d`, `hrCofactorTest d` has exact advantage `1 - (d.sigma : ℝ≥0)⁻¹`. -/
theorem hrAdvantage_hrCofactorTest (d : KeyDesc) :
    Experiment.advantage (hrRealExperiment d (hrCofactorTest d))
      (hrRandomExperiment d (hrCofactorTest d)) = 1 - (d.sigma : ℝ≥0)⁻¹ := by
  rw [Experiment.advantage, eval_hrRealExperiment_hrCofactorTest, Game.advantage_pure_true_left,
    Game.failProbability_eq]
  ennreal_to_nnreal [Game.succProbability, eval_hrRandomExperiment_hrCofactorTest_true]

/-- On `higherResiduosityRealGame`, `factorToHigherResiduosity F` returns `true` with probability
`1` whenever every supported key has `1 < d.sigma` and every output of `F n d.modulus`
nontrivially factors `d.modulus`. -/
theorem higherResiduosityRealGame_factorToHigherResiduosity_eq_pure_true
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma)
    (hfac : ∀ d ∈ (setup n).support, ∀ ab ∈ (ProbComp.eval (F n d.modulus)).support,
      1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) :
    higherResiduosityRealGame setup (factorToHigherResiduosity F) n = PMF.pure true := by
  rw [higherResiduosityRealGame_factorToHigherResiduosity setup F n hσ, modulusFactoringGame]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun d hd => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ab hab => ?_
  obtain ⟨h1, h2, hmul⟩ := hfac d hd ab hab
  simp [h1, h2, hmul]

private theorem eval_hrRandomExperiment_of_factors (d : KeyDesc) (hσ : 1 < d.sigma)
    {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hmul : a * b = d.modulus) :
    ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun y =>
        PMF.pure (hrResidueTest d.modulus d.sigma (y : ZMod d.modulus).val a b)) =
      ProbComp.eval (hrRandomExperiment d (hrCofactorTest d)) := by
  simp only [hrRandomExperiment, hrCofactorTest, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  congr 1
  ext y
  simp [hrResidueTest_eq_decide d hσ y a b, ha, hb, hmul]

/-- In `higherResiduosityRandomGame`, `factorToHigherResiduosity F` outputs `true` with exact
probability `∑' d : KeyDesc, setup n d * (d.sigma : ℝ≥0∞)⁻¹` when supported keys satisfy
`1 < d.sigma` and `F n d.modulus` outputs nontrivial factors of every supported modulus. -/
theorem higherResiduosityRandomGame_factorToHigherResiduosity_apply_true
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma)
    (hfac : ∀ d ∈ (setup n).support, ∀ ab ∈ (ProbComp.eval (F n d.modulus)).support,
      1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) :
    higherResiduosityRandomGame setup (factorToHigherResiduosity F) n true =
      ∑' d : KeyDesc, setup n d * (d.sigma : ℝ≥0∞)⁻¹ := by
  unfold higherResiduosityRandomGame Game.withSetup factorToHigherResiduosity hrRandomExperiment
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_apply]
  refine Probability.PMF.tsum_mul_congr_support _ fun d hd => ?_
  rw [PMF.bind_comm]
  have hcongr : (ProbComp.eval (F n d.modulus)).bind (fun ab =>
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun y =>
        PMF.pure (hrResidueTest d.modulus d.sigma (y : ZMod d.modulus).val ab.1 ab.2)) =
      ProbComp.eval (hrRandomExperiment d (hrCofactorTest d)) := by
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun ab hab => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨h1, h2, hmul⟩ := hfac d hd ab hab
    exact eval_hrRandomExperiment_of_factors d (hσ d hd) h1 h2 hmul
  rw [hcongr, eval_hrRandomExperiment_hrCofactorTest_true d]

/-- When every supported key at parameter `n` has `σmin ≤ d.sigma` (`0 < σmin`),
`factorToHigherResiduosity F` outputs `true` in `higherResiduosityRandomGame` with probability
at most `(σmin : ℝ≥0)⁻¹` for every `F : ℕ → ℕ → ProbComp (ℕ × ℕ)`. -/
theorem succProbability_hrRandomGame_factorToHigherResiduosity_le
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n σmin : ℕ)
    (hσmin : 0 < σmin) (hle : ∀ d ∈ (setup n).support, σmin ≤ d.sigma) :
    Game.succProbability (higherResiduosityRandomGame setup (factorToHigherResiduosity F) n) ≤
      (σmin : ℝ≥0)⁻¹ := by
  have hinner (d : KeyDesc) (ab : ℕ × ℕ) :
      ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun y =>
        PMF.pure (hrResidueTest d.modulus d.sigma (y : ZMod d.modulus).val ab.1 ab.2)) true ≤
        (d.sigma : ℝ≥0∞)⁻¹ := by
    by_cases hvalid : 1 < d.sigma ∧ 1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus
    · rw [eval_hrRandomExperiment_of_factors d hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2,
        eval_hrRandomExperiment_hrCofactorTest_true d]
    · suffices ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun y =>
          PMF.pure (hrResidueTest d.modulus d.sigma (y : ZMod d.modulus).val ab.1 ab.2)) =
          PMF.pure false by
        simp [this]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ => congrArg PMF.pure ?_
      by_cases hσ : 1 < d.sigma
      · rw [hrResidueTest_eq_decide d hσ y ab.1 ab.2, decide_eq_false_iff_not]
        exact fun ⟨h₁, h₂, h₃, _⟩ => hvalid ⟨hσ, h₁, h₂, h₃⟩
      · simp [hrResidueTest, hσ]
  unfold higherResiduosityRandomGame Game.withSetup factorToHigherResiduosity hrRandomExperiment
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine Game.succProbability_bind_le_of_support _ _ fun d hd => ?_
  rw [PMF.bind_comm]
  refine Game.succProbability_bind_le_of_support _ _ fun ab _ =>
    Game.succProbability_le_iff_apply_true_le.mpr <| (hinner d ab).trans ?_
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hσmin.ne'), ENNReal.coe_natCast]
  exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle d hd))

/-- **Lower bound on higher-residuosity advantage of `factorToHigherResiduosity F`:** when
`F n d.modulus` produces nontrivial factors of every supported modulus and every supported key has
`0 < σmin ≤ d.sigma`, the distinguishing advantage of `factorToHigherResiduosity F` is at least
`1 - (σmin : ℝ≥0)⁻¹`. -/
theorem advantage_hrGame_factorToHigherResiduosity_ge
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n σmin : ℕ)
    (hσmin : 0 < σmin) (hle : ∀ d ∈ (setup n).support, σmin ≤ d.sigma)
    (hfac : ∀ d ∈ (setup n).support, ∀ ab ∈ (ProbComp.eval (F n d.modulus)).support,
      1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = d.modulus) :
    1 - (σmin : ℝ≥0)⁻¹ ≤
      Game.advantage (higherResiduosityRealGame setup (factorToHigherResiduosity F) n)
        (higherResiduosityRandomGame setup (factorToHigherResiduosity F) n) := by
  rcases Nat.eq_or_lt_of_le hσmin with rfl | hlt
  · simp
  · refine Game.tsub_le_advantage_of_le ?_
      (succProbability_hrRandomGame_factorToHigherResiduosity_le setup F n σmin hσmin hle)
    have hσ : ∀ d ∈ (setup n).support, 1 < d.sigma := fun d hd => lt_of_lt_of_le hlt (hle d hd)
    simp [higherResiduosityRealGame_factorToHigherResiduosity_eq_pure_true setup F n hσ hfac,
      Game.succProbability]

/-! ### Degenerate `d.sigma = 1` case: necessity of `1 < d.sigma` -/

namespace NaccacheStern

/-- Degenerate valid key descriptor with empty message-prime list (`sigma = 1`) for any distinct
primes `p ≠ q`. -/
@[expose] def KeyDesc.trivialOneSigma {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    KeyDesc where
  p := p
  q := q
  s := []
  gVal := 1
  g_lt := by have := hp.one_lt; have := hq.one_lt; nlinarith
  g_coprime := Nat.coprime_one_left _
  validKey :=
    { p_prime := hp
      q_prime := hq
      p_ne_q := hpq
      s_prime := fun i => Fin.elim0 i
      s_pairwise_ne := fun i => Fin.elim0 i
      sigma_dvd_totient := by simp [msgModulus]
      coprime_sigma_cofactor := by simp [msgModulus]
      gen_nontrivial := fun i => Fin.elim0 i }

end NaccacheStern

private theorem hrRealExperiment_eq_hrRandomExperiment_of_sigma_eq_one
    (d : KeyDesc) (hσ : d.sigma = 1) (D : (ZMod d.modulus)ˣ → Experiment) :
    hrRealExperiment d D = hrRandomExperiment d D := by
  simp [hrRealExperiment, hrRandomExperiment, hσ]

/-- When every key supported by `setup n` has `d.sigma = 1`, `higherResiduosityRealGame` and
`higherResiduosityRandomGame` coincide unconditionally (`ε = 0`) against arbitrary (even
unbounded) distinguishers under any admissibility predicate `Within`. -/
theorem higherResiduosity_indistinguishableWithin_zero_of_sigma_eq_one
    (setup : ℕ → PMF KeyDesc) (hσ : ∀ n, ∀ d ∈ (setup n).support, d.sigma = 1)
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (ℕ × ℕ × ℕ) × ℕ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
      Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : higherResiduosityRealGame setup D n = higherResiduosityRandomGame setup D n := by
    unfold higherResiduosityRealGame higherResiduosityRandomGame Game.withSetup
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
    exact congrArg ProbComp.eval (hrRealExperiment_eq_hrRandomExperiment_of_sigma_eq_one d
      (hσ n d hd) _)
  dsimp only
  rw [heq, Game.advantage_self]

/-- Any setup eventually supported on `d.sigma = 1` satisfies uniform strict-PPT
`HigherResiduosityHard` unconditionally. -/
theorem higherResiduosityHard_of_sigma_eq_one (setup : ℕ → PMF KeyDesc)
    (hσ : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, d.sigma = 1) :
    HigherResiduosityHard setup := by
  intro D _
  refine negligible_zero.congr' (hσ.mono fun n hn => ?_)
  have heq : higherResiduosityRealGame setup D n = higherResiduosityRandomGame setup D n := by
    unfold higherResiduosityRealGame higherResiduosityRandomGame Game.withSetup
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
    exact congrArg ProbComp.eval (hrRealExperiment_eq_hrRandomExperiment_of_sigma_eq_one d
      (hn d hd) _)
  dsimp only
  rw [heq, Game.advantage_self]

/-- **Necessity of `1 < d.sigma`:** there exists a key setup supported on `d.sigma = 1` satisfying
`HigherResiduosityHard` (unconditionally with `advantage = 0`) whose induced modulus distribution
fails `ModulusFactoringHard`. -/
theorem exists_higherResiduosityHard_not_modulusFactoringHard_sigma_eq_one :
    ∃ setup : ℕ → PMF KeyDesc,
      (∀ n, ∀ d ∈ (setup n).support, d.sigma = 1) ∧
      HigherResiduosityHard setup ∧
      ¬ ModulusFactoringHard (fun n => (setup n).map KeyDesc.modulus) := by
  let d₀ := KeyDesc.trivialOneSigma Nat.prime_two Nat.prime_three (by decide)
  have hσ : ∀ n : ℕ, ∀ d ∈ (PMF.pure d₀).support, d.sigma = 1 := fun _ d hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl
  refine ⟨fun _ => PMF.pure d₀, hσ,
    higherResiduosityHard_of_sigma_eq_one _ (.of_forall hσ), fun hfac => ?_⟩
  have hconst : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun _ : ℕ × ℕ => (pure (2, 3) : ProbComp (ℕ × ℕ))) :=
    (ComputableInPolyTime.const _).isPPTOn
  have hsucc : ∀ n, Game.succProbability
      (modulusFactoringGame (fun k => (PMF.pure d₀).map KeyDesc.modulus)
        (fun _ _ => pure (2, 3)) n) = 1 := fun n =>
    succProbability_modulusFactoringGame_pure_eq_one _ (fun _ _ => (2, 3)) n fun N hN => by
      simp only [PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hN
      subst hN
      simp [d₀, KeyDesc.trivialOneSigma, KeyDesc.modulus]
  exact not_negligible_const one_ne_zero ((hfac _ hconst).congr hsucc)

/-! ### Concrete and asymptotic refutations -/

/-- **Concrete factoring-oracle refutation:** for any polynomial-time factoring oracle `factorN`,
there is a fixed polynomially bounded `ControlProfile` `B` admitting
`factorToHigherResiduosity (fun _ N => pure (factorN N))` across all `m`, refuting any
`WithinHigherResiduosityControl` claim `ε n B < 1 - (σmin : ℝ≥0)⁻¹` whenever `factorN` factors
every modulus in `(setup n).support` and `1 < σmin ≤ d.sigma`. -/
theorem not_hrControlWithin_of_factoringOracle {factorN : ℕ → ℕ × ℕ}
    (hfacPoly : ComputableInPolyTime factorN encNat (encProd encNat encNat)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity fun _ N => pure (factorN N))) ∧
      ∀ (setup : ℕ → PMF KeyDesc) {ε : ℕ → ControlProfile → ℝ≥0} (n σmin : ℕ),
        1 < σmin → (∀ d ∈ (setup n).support, σmin ≤ d.sigma) →
        (∀ d ∈ (setup n).support,
          1 < (factorN d.modulus).1 ∧ 1 < (factorN d.modulus).2 ∧
            (factorN d.modulus).1 * (factorN d.modulus).2 = d.modulus) →
        ε n B < 1 - (σmin : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin
          (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
          WithinHigherResiduosityControl ε := by
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => (fun _ N => pure (factorN N)) input.1 input.2) :=
    (hfacPoly.comp (.snd _ _)).isPPTOn
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPTOn_factorToHigherResiduosity (F := fun _ N => pure (factorN N)) hF)
  refine ⟨B, hB, hw, fun setup ε n σmin hσmin hle hfac hε =>
    Game.IndistinguishableWithin.not_of_lt n B _ (hw n) (lt_of_lt_of_le hε ?_)⟩
  refine advantage_hrGame_factorToHigherResiduosity_ge setup (fun _ N => pure (factorN N))
    n σmin (by omega) hle fun d hd ab hab => ?_
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hab
  subst hab
  exact hfac d hd

/-- Any polynomial-time factoring oracle eventually returning nontrivial factors of `d.modulus`
across `(setup n).support` refutes `HigherResiduosityHard setup` when keys eventually satisfy
`1 < d.sigma`. -/
theorem not_higherResiduosityHard_of_factoringOracle {setup : ℕ → PMF KeyDesc}
    {factorN : ℕ → ℕ × ℕ}
    (hfacPoly : ComputableInPolyTime factorN encNat (encProd encNat encNat))
    (hσ : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, 1 < d.sigma)
    (hfac : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support,
      1 < (factorN d.modulus).1 ∧ 1 < (factorN d.modulus).2 ∧
        (factorN d.modulus).1 * (factorN d.modulus).2 = d.modulus) :
    ¬ HigherResiduosityHard setup := by
  intro hhr
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => (fun _ N => pure (factorN N)) input.1 input.2) :=
    (hfacPoly.comp (.snd _ _)).isPPTOn
  have hmod : ModulusFactoringHard (fun n => (setup n).map KeyDesc.modulus) :=
    hhr.modulusFactoringHard hσ
  refine not_negligible_const (c := 1) one_ne_zero
    ((hmod (fun _ N => pure (factorN N)) hF).congr' (hfac.mono fun n hn => ?_))
  refine succProbability_modulusFactoringGame_pure_eq_one _ (fun _ N => factorN N) n ?_
  intro N hN
  rw [PMF.mem_support_map_iff] at hN
  obtain ⟨d, hd, rfl⟩ := hN
  exact hn d hd

private theorem not_hrControlWithin_of_pptFactorer {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      fun input => F input.1 input.2) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B (factorToHigherResiduosity F)) ∧
      ∀ (setup : ℕ → PMF KeyDesc) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (M : ℝ≥0),
        (∀ d ∈ (setup n).support, 1 < d.sigma) →
        M ≤ Game.succProbability
          (modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n) →
        ε n B < M / 2 →
        ¬ Game.IndistinguishableWithin
          (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
          WithinHigherResiduosityControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPTOn_factorToHigherResiduosity hF)
  refine ⟨B, hB, hw, fun setup ε n M hσ hge hε =>
    Game.IndistinguishableWithin.not_of_lt n B _ (hw n) (lt_of_lt_of_le hε ?_)⟩
  exact (div_le_iff₀' (by norm_num : (0 : ℝ≥0) < 2)).mpr
    (hge.trans (succProbability_modulusFactoringGame_le_two_mul_advantage_hrGame setup F n hσ))

/-- **Concrete close-factor `WithinHigherResiduosityControl` refutation:** there exists a fixed
polynomially bounded `ControlProfile` `B` admitting
`factorToHigherResiduosity fermatFactorAdversary`, refuting `Game.IndistinguishableWithin` for any
setup whose keys satisfy `1 < d.sigma` whenever `ε n B` lies below half the `HasCloseFactors`
modulus mass at `n`. -/
theorem not_hrControlWithin_of_closeFactors :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity fermatFactorAdversary)) ∧
      ∀ (setup : ℕ → PMF KeyDesc) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        (∀ d ∈ (setup n).support, 1 < d.sigma) →
        ε n B < (((setup n).map KeyDesc.modulus).toOuterMeasure
          { N | HasCloseFactors N }).toNNReal / 2 →
        ¬ Game.IndistinguishableWithin
          (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
          WithinHigherResiduosityControl ε := by
  obtain ⟨B, hB, hw, href⟩ := not_hrControlWithin_of_pptFactorer isPPTOn_fermatFactorAdversary
  exact ⟨B, hB, hw, fun setup ε n hσ hε => href setup n _ hσ
    (succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
      (fun k => (setup k).map KeyDesc.modulus) n { N | HasCloseFactors N } fun _ hN => hN) hε⟩

/-- **Concrete shared-factor `WithinHigherResiduosityControl` refutation:** for any polynomial-time
companion modulus sequence `M₀`, there is a fixed polynomially bounded `ControlProfile` `B`
admitting `factorToHigherResiduosity (knownCompanionGcdAdversary M₀)`, refuting
`Game.IndistinguishableWithin` whenever `1 < d.sigma` on supported keys and `ε n B` lies below
half the `SharesFactorWith (M₀ n)` modulus mass. -/
theorem not_hrControlWithin_of_sharedFactor {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity (knownCompanionGcdAdversary M₀))) ∧
      ∀ (setup : ℕ → PMF KeyDesc) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        (∀ d ∈ (setup n).support, 1 < d.sigma) →
        ε n B < (((setup n).map KeyDesc.modulus).toOuterMeasure
          { N | SharesFactorWith (M₀ n) N }).toNNReal / 2 →
        ¬ Game.IndistinguishableWithin
          (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
          WithinHigherResiduosityControl ε := by
  obtain ⟨B, hB, hw, href⟩ :=
    not_hrControlWithin_of_pptFactorer (isPPTOn_knownCompanionGcdAdversary hM)
  exact ⟨B, hB, hw, fun setup ε n hσ hε => href setup n _ hσ
    (succProbability_modulusFactoringGame_knownCompanionGcd_ge_toOuterMeasure
      (fun k => (setup k).map KeyDesc.modulus) M₀ n { N | SharesFactorWith (M₀ n) N }
      fun _ hN => hN) hε⟩

private theorem advantage_hrGame_hardcoded_ge (d₀ : KeyDesc) (hσ₀ : 1 < d₀.sigma)
    (setup : ℕ → PMF KeyDesc) (n : ℕ) :
    (setup n d₀).toNNReal * (1 - (d₀.sigma : ℝ≥0)⁻¹) ≤
      Game.advantage
        (higherResiduosityRealGame setup
          (factorToHigherResiduosity fun _ _ => pure (d₀.p, d₀.q)) n)
        (higherResiduosityRandomGame setup
          (factorToHigherResiduosity fun _ _ => pure (d₀.p, d₀.q)) n) := by
  let F : ℕ → ℕ → ProbComp (ℕ × ℕ) := fun _ _ => pure (d₀.p, d₀.q)
  let realG (d : KeyDesc) : Game := ProbComp.eval (hrRealExperiment d fun y =>
    factorToHigherResiduosity F n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val))
  let randG (d : KeyDesc) : Game := ProbComp.eval (hrRandomExperiment d fun y =>
    factorToHigherResiduosity F n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val))
  have hres (d : KeyDesc) (y : (ZMod d.modulus)ˣ) :
      hrResidueTest d.modulus d.sigma (y : ZMod d.modulus).val d₀.p d₀.q =
        (decide (1 < d.sigma ∧ d₀.modulus = d.modulus) &&
          decide (y ^ (d.totient / d.sigma) = 1)) := by
    by_cases hσ : 1 < d.sigma
    · simp [hrResidueTest_eq_decide d hσ y d₀.p d₀.q, d₀.validKey.p_prime.one_lt,
        d₀.validKey.q_prime.one_lt, hσ, Bool.decide_and]
    · simp [hrResidueTest, hσ]
  have hreal_eq (d : KeyDesc) : realG d =
      PMF.pure (decide (1 < d.sigma ∧ d₀.modulus = d.modulus)) := by
    simp only [realG, hrRealExperiment, factorToHigherResiduosity, F, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => congrArg PMF.pure (by
      rw [hres d (r ^ d.sigma), pow_sigma_pow_cofactor, decide_eq_true rfl, Bool.and_true])
  have hrand_eq (d : KeyDesc) (hc : 1 < d.sigma ∧ d₀.modulus = d.modulus) :
      randG d = ProbComp.eval (hrRandomExperiment d (hrCofactorTest d)) := by
    simp only [randG, hrRandomExperiment, factorToHigherResiduosity, F, hrCofactorTest,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    congr 1
    funext y
    congr 1
    simp [hres d y, hc]
  refine (add_tsub_cancel_right _ (Game.succProbability _)).symm.trans_le
    (Game.tsub_le_advantage_of_le ?_ le_rfl)
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (_root_.PMF.apply_ne_top _ _), ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.coe_inv (by exact_mod_cast (by omega : d₀.sigma ≠ 0)), ENNReal.coe_natCast,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  unfold higherResiduosityRealGame higherResiduosityRandomGame Game.withSetup
  simp only [PMF.bind_apply]
  classical
  change setup n d₀ * (1 - (d₀.sigma : ℝ≥0∞)⁻¹) + ∑' d, setup n d * randG d true ≤
    ∑' d, setup n d * realG d true
  rw [tsum_eq_add_tsum_ite (b := d₀) (f := fun d => setup n d * randG d true),
    tsum_eq_add_tsum_ite (b := d₀) (f := fun d => setup n d * realG d true), ← add_assoc]
  refine add_le_add ?_ (tsum_le_tsum fun d => ?_)
  · simp only [hreal_eq, hrand_eq d₀ ⟨hσ₀, rfl⟩, hσ₀, and_self, decide_true, PMF.pure_apply,
      ↓reduceIte, eval_hrRandomExperiment_hrCofactorTest_true]
    rw [← mul_add, tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr
      (Nat.one_le_cast.mpr hσ₀.le)), mul_one]
  · split_ifs
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hc : 1 < d.sigma ∧ d₀.modulus = d.modulus
      · simp only [hreal_eq, hc, and_self, decide_true, PMF.pure_apply, ↓reduceIte]
        exact PMF.coe_le_one _ _
      · have hrand_false : randG d = PMF.pure false := by
          simp only [randG, hrRandomExperiment, factorToHigherResiduosity, F, ProbComp.eval_bind,
            ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
          exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ =>
            congrArg PMF.pure (by simp [hres, hc])
        simp [hreal_eq, hrand_false, hc]

/-- **Concrete positive key-mass `WithinHigherResiduosityControl` refutation:** for any key
descriptor `d₀` with `1 < d₀.sigma`, there exists a polynomially bounded `ControlProfile` `B`
(depending on `d₀`, with no bound on `B.states` in `d₀`'s encoded length) admitting the hardcoded
factorer `factorToHigherResiduosity fun _ _ => pure (d₀.p, d₀.q)`, refuting
`Game.IndistinguishableWithin` for any setup placing mass `(setup n d₀).toNNReal` on `d₀` with
`ε n B < (setup n d₀).toNNReal * (1 - (d₀.sigma : ℝ≥0)⁻¹)`. -/
theorem not_hrControlWithin_of_key_mass (d₀ : KeyDesc) (hσ₀ : 1 < d₀.sigma) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinHigherResiduosityControl m B
        (factorToHigherResiduosity fun _ _ => pure (d₀.p, d₀.q))) ∧
      ∀ (setup : ℕ → PMF KeyDesc) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        ε n B < (setup n d₀).toNNReal * (1 - (d₀.sigma : ℝ≥0)⁻¹) →
        ¬ Game.IndistinguishableWithin
          (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
          WithinHigherResiduosityControl ε := by
  let F : ℕ → ℕ → ProbComp (ℕ × ℕ) := fun _ _ => pure (d₀.p, d₀.q)
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPTOn_factorToHigherResiduosity (F := F) (ComputableInPolyTime.const _).isPPTOn)
  exact ⟨B, hB, hw, fun setup ε n hε =>
    Game.IndistinguishableWithin.not_of_lt n B _ (hw n)
      (lt_of_lt_of_le hε (advantage_hrGame_hardcoded_ge d₀ hσ₀ setup n))⟩

end Cslib.Crypto
