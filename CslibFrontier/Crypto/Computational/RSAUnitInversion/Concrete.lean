/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control bounds and refutation for RSA inversion

This module provides finite-control concrete `ControlProfile` admissibility
(`WithinRSAInversionControl`), asymptotic recovery of `RSAUnitOneWay` and `RSAOneWay`, a
constant-`1` trivial guessing break (`rsaUnitTrivialOneInverter`) with exact `φ(N)⁻¹` success
probability, and a concrete `Game.SuccWithin` refutation for `rsaUnitInversionGame`
(`CslibFrontier/Crypto/Computational/RSAUnitInversion.lean`,
`CslibFrontier/Crypto/Computational/RSATrapdoor.lean`; [BonehShoup2023], §10.3 & §10.6.2,
pp. 404–405, 416).

## Main definitions

* `Cslib.Crypto.WithinRSAInversionControl`: finite-control `ControlProfile` admissibility predicate
  on `RSAInverter`.
* `Cslib.Crypto.rsaUnitTrivialOneInverter`: constant `1`-returning uniform strict-PPT
  `RSAInverter`.

## Main results

* `Cslib.Crypto.rsaUnitOneWay_of_controlWithin`, `Cslib.Crypto.rsaOneWay_of_controlWithin`:
  asymptotic recovery of `RSAUnitOneWay` and `RSAOneWay` from negligible finite-control
  `WithinRSAInversionControl` bounds.
* `Cslib.Crypto.exists_withinRSAInversionControl_unitRSAToRSA`,
  `Cslib.Crypto.succWithin_rsaUnitInversionGame_of_rsaControlWithin`: adversary-independent
  finite-control lift for `unitRSAToRSA` and concrete Theorem 10.5 `Game.SuccWithin` transfer.
* `Cslib.Crypto.isPPT_rsaUnitTrivialOneInverter`,
  `Cslib.Crypto.succProbability_rsaUnitInversionGame_trivialOne`,
  `Cslib.Crypto.succProbability_rsaUnitInversionGame_trivialOne_ge`,
  `Cslib.Crypto.not_rsaUnitControlWithin_of_totient_le`: exact `φ(N)⁻¹` success probability and
  `(M : ℝ≥0)⁻¹` concrete `WithinRSAInversionControl` refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.3 & §10.6.2, pp. 404–405, 416.
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control RSA inversion and trivial guessing break -/

/-- An `RSAInverter` runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encRSAInput ⟨n, pk, y⟩`. -/
abbrev WithinRSAInversionControl (n : ℕ) (B : ControlProfile) (inverter : RSAInverter) : Prop :=
  WithinControlProfile encRSAInput encNat n B fun x =>
    Fin.val <$> inverter x.secParam x.publicKey x.challenge

/-- Recover uniform strict-PPT `RSAUnitOneWay` from finite-control `WithinRSAInversionControl`
bounds whose error surface is negligible for every polynomially bounded step profile. -/
theorem rsaUnitOneWay_of_controlWithin {gen : RSAGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    RSAUnitOneWay gen := by
  intro inverter hinverter
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hinverter
  exact negligible_of_le (hneg B hb) fun n => hconc n B inverter (hw n)

/-- Recover uniform strict-PPT `RSAOneWay` from finite-control `WithinRSAInversionControl`
bounds whose error surface is negligible for every polynomially bounded step profile. -/
theorem rsaOneWay_of_controlWithin {gen : RSAGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    RSAOneWay gen := by
  intro inverter hinverter
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hinverter
  exact negligible_of_le (hneg B hb) fun n => hconc n B inverter (hw n)

/-- **Adversary-independent finite-control lift for `unitRSAToRSA`:** universal machine overheads
`(kGlue, sGlue, c, d)` (`1 ≤ c`, `1 ≤ d`) lift every `WithinRSAInversionControl n B A` inverter to
`WithinRSAInversionControl n (keepPrepPostControlProfile kGlue sGlue c d B) (unitRSAToRSA A)`. -/
theorem exists_withinRSAInversionControl_unitRSAToRSA :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : RSAInverter),
        WithinRSAInversionControl n B A →
        WithinRSAInversionControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (unitRSAToRSA A) := by
  let post : RSAInput × ℕ → ℕ := fun z =>
    if Nat.Coprime z.1.challenge z.1.publicKey.N then z.2
    else rsaNonUnitRoot z.1.publicKey.N z.1.publicKey.e z.1.challenge
  have _ : ComputableInPolyTime
      (fun z : RSAInput × ℕ => Nat.gcd z.1.challenge z.1.publicKey.N)
      (encProd encRSAInput encNat) encNat :=
    ComputableInPolyTime.binary_gcd' (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun z : RSAInput × ℕ => rsaNonUnitRoot z.1.publicKey.N z.1.publicKey.e z.1.challenge)
      (encProd encRSAInput encNat) encNat :=
    computableInPolyTime_rsaNonUnitRoot (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun z => z.1.challenge.pos)
  have hpost : ComputableInPolyTime post (encProd encRSAInput encNat) encNat := by
    realize_ppt [post, Nat.Coprime]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost (ComputableInPolyTime.id' (encIn := encRSAInput))
      (ComputableInPolyTime.id' (encIn := encRSAInput)) hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => (hpp n B _ hA).congr fun x => ?_⟩
  by_cases hcop : Nat.Coprime x.challenge x.publicKey.N
  · simp only [post, unitRSAToRSA, ite_eq_left hcop, pmf_norm, PMF.bind_pure]
  · simp only [post, unitRSAToRSA, ite_eq_right hcop, pmf_norm, PMF.bind_const]

/-- **Concrete finite-control Theorem 10.5 transfer** ([BonehShoup2023], §10.6.2, p. 416):
universal machine overheads `(kGlue, sGlue, c, d)` (`1 ≤ c`, `1 ≤ d`), independent of `gen` and
`εRSA`, transfer every finite-control `WithinRSAInversionControl` bound on `rsaInversionGame gen`
to `rsaUnitInversionGame gen`. -/
theorem succWithin_rsaUnitInversionGame_of_rsaControlWithin :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl εRSA →
        Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl
          fun n B => εRSA n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hlift⟩ := exists_withinRSAInversionControl_unitRSAToRSA
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun gen εRSA hRSA n B A hA =>
    (succProbability_rsaUnitInversionGame_le gen A n).trans
      (hRSA n _ (unitRSAToRSA A) (hlift n B A hA))⟩

-- Checked input-reading non-vacuity witness for `WithinRSAInversionControl`: evaluating
-- `pk.eval y` (`y ^ e % N`) reads `pk.N`, `pk.e`, and `y` across all `n`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinRSAInversionControl n B fun _ pk y => pure (pk.eval y) := by
  have hcomp : ComputableInPolyTime
      (fun x : RSAInput => rsaEval x.publicKey.N x.publicKey.e x.challenge)
      encRSAInput encNat :=
    computableInPolyTime_rsaEval (by realize_ppt) (by realize_ppt) (by realize_ppt)
      fun x => x.challenge.pos
  simpa [WithinRSAInversionControl] using exists_withinControlProfile_of_isPPTOn hcomp.isPPTOn

/-- Trivial constant `1`-returning `RSAInverter` (falling back to `0` if `pk.N ≤ 1`): wins
`rsaUnitInversionGame` iff the unit preimage `x = 1`. -/
@[expose] def rsaUnitTrivialOneInverter : RSAInverter :=
  fun _ pk y => if h1 : 1 < pk.N then pure ⟨1, h1⟩ else pure ⟨0, y.pos⟩

/-- `rsaUnitTrivialOneInverter` is uniformly strict PPT. -/
theorem isPPT_rsaUnitTrivialOneInverter : rsaUnitTrivialOneInverter.IsPPT := by
  have hcond : IsPPTOn encRSAInput encNat (fun x : RSAInput =>
      if decide (1 < x.publicKey.N) then pure 1 else pure 0) := by
    realize_ppt
  refine hcond.congr fun x => ?_
  by_cases h : 1 < x.publicKey.N <;> simp [rsaUnitTrivialOneInverter, h]

private theorem rsaUnitInversionGame_trivialOne_apply_true (gen : RSAGen) (n : ℕ) :
    rsaUnitInversionGame gen rsaUnitTrivialOneInverter n true =
      ∑' desc : RSADesc, gen n desc * (desc.totient : ℝ≥0∞)⁻¹ := by
  rw [rsaUnitInversionGame_eq]
  simp only [Bind.bind, PMF.monad_pure_eq_pure, PMF.bind_apply, PMF.pure_apply,
    eq_comm (a := true)]
  refine tsum_congr fun desc => ?_
  congr 1
  have hlt : 1 < desc.modulus := desc.modulus_gt_one
  have : Fact (1 < desc.modulus) := ⟨hlt⟩
  have heq (x : (ZMod desc.modulus)ˣ) :
      ((⟨1, hlt⟩ : Fin desc.modulus) = desc.unitResidue x) ↔ x = 1 := by
    refine ⟨fun h => Units.ext (ZMod.val_injective _ ?_), fun hx => ?_⟩
    · have hv := congrArg Fin.val h
      simpa [RSADesc.unitResidue, ZMod.val_one] using hv.symm
    · subst hx
      ext
      simp [RSADesc.unitResidue, ZMod.val_one]
  have htot : desc.modulus.totient = (desc.p - 1) * (desc.q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
      Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]
  simp only [rsaUnitTrivialOneInverter, dite_eq_left hlt, ProbComp.eval_pure, PMF.pure_apply,
    decide_eq_true_eq, tsum_fintype, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp [heq, PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, RSADesc.totient, htot]

/-- Exact `φ(N)⁻¹`-weighted success probability of `rsaUnitTrivialOneInverter` in
`rsaUnitInversionGame`. -/
theorem succProbability_rsaUnitInversionGame_trivialOne (gen : RSAGen) (n : ℕ) :
    Game.succProbability (rsaUnitInversionGame gen rsaUnitTrivialOneInverter n) =
      (∑' desc : RSADesc, gen n desc * (desc.totient : ℝ≥0∞)⁻¹).toNNReal := by
  rw [Game.succProbability, rsaUnitInversionGame_trivialOne_apply_true]

/-- Whenever every supported modulus in `(gen n).support` has `desc.totient ≤ M`,
`rsaUnitTrivialOneInverter` succeeds with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_rsaUnitInversionGame_trivialOne_ge (gen : RSAGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.totient ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (rsaUnitInversionGame gen rsaUnitTrivialOneInverter n) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [rsaUnitInversionGame_trivialOne_apply_true, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM),
    ENNReal.coe_natCast]
  exact Probability.PMF.le_tsum_mul_of_support (gen n) fun desc hdesc =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle desc hdesc))

/-- **Concrete `WithinRSAInversionControl` refutation:** there exists a polynomially bounded
`ControlProfile` `B` such that `rsaUnitTrivialOneInverter` runs within `B` at every security
parameter, and whenever every supported key in `(gen n).support` has totient at most `M`,
any `Game.SuccWithin` bound strictly below `(M : ℝ≥0)⁻¹` at `n` is refuted. -/
theorem not_rsaUnitControlWithin_of_totient_le :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRSAInversionControl m B rsaUnitTrivialOneInverter) ∧
      ∀ (gen : RSAGen) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ desc ∈ (gen n).support, desc.totient ≤ M) →
        ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_rsaUnitTrivialOneInverter
  refine ⟨B, hB, hw, fun gen ε n M hle hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (succProbability_rsaUnitInversionGame_trivialOne_ge gen n M hle)

end Cslib.Crypto
