/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Benaloh.KeyGen
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational Security of Benaloh Encryption under Higher Residuosity

This file formalizes the decisional **Higher Residuosity** assumption (`HigherResiduosityHard`)
relative to a generator/law `setup : ℕ → PMF PrimeResiduosityDesc`, proves that it implies
modulus factoring hardness (`HigherResiduosityHard.modulusFactoringHard`), and reduces IND-CPA
security of the word-level Benaloh encryption scheme (`indcpaOn_benaloh_of_higherResiduosityHard`)
to `HigherResiduosityHard`.

## Main definitions

* `Cslib.Crypto.Benaloh.HRChallenge`, `Cslib.Crypto.Benaloh.encHRChallenge`,
  `Cslib.Crypto.Benaloh.encHRInput`: challenge triples `(N, r, z)` and binary encoding.
* `Cslib.Crypto.Benaloh.hrRealGame`, `Cslib.Crypto.Benaloh.hrIdealGame`,
  `Cslib.Crypto.Benaloh.HigherResiduosityHard`: decisional Higher Residuosity assumption
  (novel to this library).
* `Cslib.Crypto.Benaloh.hrEulerTest`, `Cslib.Crypto.Benaloh.factorToHR`: strict-PPT factoring
  reduction to Higher Residuosity.
* `Cslib.Crypto.Benaloh.hrDistinguisher`: strict-PPT IND-CPA-to-Higher-Residuosity reduction with
  `3 * Adv_HR` advantage scaling independent of `r`.

## Main results

* `Cslib.Crypto.Benaloh.HigherResiduosityHard.modulusFactoringHard`: Higher Residuosity hardness
  implies integer modulus factoring hardness.
* `Cslib.Crypto.Benaloh.advantage_benalohGameOn_le_higherResiduosity`: concrete
  `3 * Adv_HR + 17 / 2 ^ n` security bound.
* `Cslib.Crypto.Benaloh.indcpaOn_benaloh_of_higherResiduosityHard`: word-level IND-CPA security of
  `keyGen gen`, `encryptMsg`, `validMessages` under `HigherResiduosityHard`.
-/

namespace Cslib.Crypto.Benaloh

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

public section

/-! ### Higher Residuosity Assumption -/

/-- A challenge `(N, r, z)` for the Higher Residuosity problem. -/
structure HRChallenge where
  /-- The composite modulus `N = p * q`. -/
  modulus : ℕ
  /-- The prime block size `r` dividing `p - 1`. -/
  blockSize : ℕ
  /-- The challenge element `z ∈ (ZMod N)ˣ` represented in `{0, …, N - 1}`. -/
  challenge : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of an `HRChallenge` as `(N, (r, z))`. -/
enc_structure encHRChallenge : HRChallenge where
  modulus : encNat,
  blockSize : encNat,
  challenge : encNat

/-- Binary encoding of `(1ⁿ, ch)` inputs to Higher Residuosity distinguishers. -/
abbrev encHRInput : (ℕ × HRChallenge) ↪ List Bool :=
  encProd encUnary encHRChallenge

/-- The real Higher Residuosity game, where `z` is sampled uniformly from the `r`-th residues
modulo `N`. -/
@[expose] noncomputable def hrRealGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (adversary : ℕ → HRChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let z ← rthResidueDist d.modulus d.r
  ProbComp.eval (adversary n ⟨d.modulus, d.r, z.val.val⟩)

/-- The ideal Higher Residuosity game, where `z` is sampled uniformly from `(ZMod N)ˣ`. -/
@[expose] noncomputable def hrIdealGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (adversary : ℕ → HRChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let z ← PMF.uniformOfFintype (ZMod d.modulus)ˣ
  ProbComp.eval (adversary n ⟨d.modulus, d.r, z.val.val⟩)

/-- The decisional Higher Residuosity assumption relative to a descriptor law
`setup : ℕ → PMF PrimeResiduosityDesc`.

This formalization is novel to this library: no local cited source states this exact `(N, r, z)`
decisional `r`-th residuosity game over an arbitrary setup law `setup`. Every uniform strict-PPT
adversary given `(1^n, (N, r, z))` has negligible advantage in distinguishing uniform `r`-th
residues modulo `N` from uniform units in `(ZMod N)ˣ`. It implies integer factoring hardness for
`(setup k).map PrimeResiduosityDesc.modulus` (`HigherResiduosityHard.modulusFactoringHard`). -/
@[expose] def HigherResiduosityHard (setup : ℕ → PMF PrimeResiduosityDesc) : Prop :=
  Game.Indistinguishable (hrRealGame setup) (hrIdealGame setup)
    (fun adversary => IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => adversary n ch))

/-! ### Factoring Reduction -/

/-- Euler-type `r`-th residuosity test given candidate factors `(a, b)` of `N`. -/
@[expose] def hrEulerTest (N r z a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧ 0 < r ∧ powMod N z ((a - 1) * (b - 1) / r) = 1)

/-- Reduction from modulus factoring to Higher Residuosity using `hrEulerTest`. -/
@[expose] def factorToHR (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) (ch : HRChallenge) :
    ProbComp Bool := do
  let ab ← F n ch.modulus
  return hrEulerTest ch.modulus ch.blockSize ch.challenge ab.1 ab.2

attribute [local fun_prop]
  computableInPolyTime_powMod isPPTOn_sampleModNat computableInPolyTime_publicKey

/-- Any strict-PPT factoring algorithm yields a strict-PPT Higher Residuosity distinguisher. -/
theorem isPPTOn_factorToHR {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun ⟨n, nMod⟩ => F n nMod)) :
    IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => factorToHR F n ch) := by
  realize_ppt [factorToHR, hrEulerTest]

private lemma hrEulerTest_eq_decide (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ)
    (a b : ℕ) :
    hrEulerTest d.modulus d.r z.val.val a b =
      decide (1 < a ∧ 1 < b ∧ a * b = d.modulus ∧ z ^ d.decExp = 1) := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  simp only [hrEulerTest, powMod_of_ne_zero d.modulus_pos.ne', decide_eq_decide, d.prime_r.pos,
    true_and]
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hab => ?_
  rcases mul_eq_mul_primes_cases d.prime_p d.prime_q ha hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact val_pow_mod_eq_one_iff z d.decExp
  · rw [mul_comm (d.q - 1), val_pow_mod_eq_one_iff]

/-- The factoring success probability of `F` is at most twice the Higher Residuosity
distinguishing advantage of `factorToHR F`. -/
theorem succProbability_modulusFactoringGame_le_hr
    (setup : ℕ → PMF PrimeResiduosityDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map PrimeResiduosityDesc.modulus) F n) ≤
      2 * Game.advantage
        (hrRealGame setup (factorToHR F) n)
        (hrIdealGame setup (factorToHR F) n) := by
  have hreal : hrRealGame setup (factorToHR F) n =
      modulusFactoringGame (fun k => (setup k).map PrimeResiduosityDesc.modulus) F n := by
    simp only [hrRealGame, modulusFactoringGame, factorToHR, rthResidueDist, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
      Function.comp_def, hrEulerTest_eq_decide]
    peel_binds d
    simp only [show ∀ u : (ZMod d.modulus)ˣ, (u ^ d.r) ^ d.decExp = 1 from fun u => by
      rw [← pow_mul, d.r_mul_decExp, d.totient_eq, ← ZMod.card_units_eq_totient, pow_card_eq_one],
      and_true, PMF.bind_const]
  rw [hreal]
  refine Game.succProbability_le_two_mul_advantage ?_
  simpa only [hrIdealGame, factorToHR, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind] using
    two_mul_succProbability_uniform_factorTest_le (α := fun d => (ZMod d.modulus)ˣ)
      setup PrimeResiduosityDesc.modulus F n
      (fun d z ab => hrEulerTest d.modulus d.r z.val.val ab.1 ab.2) (fun d z => z ^ d.decExp = 1)
      (fun d _ z ab => hrEulerTest_eq_decide d z ab.1 ab.2) fun d _ => by
        obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
        have hcardR : (rthResidueFinset d.modulus d.r).card = d.decExp :=
          (d.toBenalohParams y0 hy0).card_rthResidueFinset
        have hr3 := d.three_le_r
        rw [show (Finset.univ.filter fun z : (ZMod d.modulus)ˣ => z ^ d.decExp = 1) =
            rthResidueFinset d.modulus d.r from Finset.ext fun z => by
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rthResidueFinset_iff]
                using (show z ^ d.decExp = 1 ↔ IsRthResidue d.modulus d.r z from
                  ((d.toBenalohParams y0 hy0).isRthResidue_iff_pow_decExp_eq_one z).symm),
          hcardR, ZMod.card_units_eq_totient, ← d.totient_eq, ← d.r_mul_decExp]
        exact Nat.mul_le_mul_right _ (by omega)

/-- Step toward integer factoring security: `HigherResiduosityHard setup` implies hardness of
factoring moduli drawn from `(setup k).map PrimeResiduosityDesc.modulus`. -/
theorem HigherResiduosityHard.modulusFactoringHard
    {setup : ℕ → PMF PrimeResiduosityDesc}
    (hHR : HigherResiduosityHard setup) :
    ModulusFactoringHard (fun k => (setup k).map PrimeResiduosityDesc.modulus) := by
  intro F hF
  have hD := hHR (factorToHR F) (isPPTOn_factorToHR hF)
  negligible using succProbability_modulusFactoringGame_le_hr setup F

/-! ### IND-CPA Reduction -/

private noncomputable def hrDistinguisherBody (adversary : AdversaryOf ℕ)
    (x : ℕ × HRChallenge) (coin : ℕ) : ProbComp Bool :=
  if coin < 2 * x.2.blockSize then
    keyDistinguisherOn validMessages encryptMsg adversary x.1
      (publicKey x.2.modulus x.2.blockSize x.2.challenge)
  else
    ProbComp.uniform Bool

/-- Uniformly strict-PPT Higher Residuosity distinguisher built from a Benaloh IND-CPA adversary.
When `3 ≤ ch.blockSize`, it samples a coin `coin < 3 * (ch.blockSize - 1)` and invokes
`Encryption.keyDistinguisherOn validMessages encryptMsg adversary` with probability
`(2 * r) / (3 * (r - 1))`, canceling `(r - 1) / r` against `2 / 3` across all `r`. -/
noncomputable def hrDistinguisher (adversary : AdversaryOf ℕ) (n : ℕ) (ch : HRChallenge) :
    ProbComp Bool :=
  if 3 ≤ ch.blockSize then
    do
      let coin ← ProbComp.sampleModNat (n + (encNat (3 * (ch.blockSize - 1))).length)
        (3 * (ch.blockSize - 1))
      hrDistinguisherBody adversary (n, ch) coin
  else
    ProbComp.uniform Bool

/-- If `adversary` is uniformly strict-PPT, then `hrDistinguisher adversary` is uniformly
strict-PPT. -/
theorem isPPTOn_hrDistinguisher {adversary : AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) :
    IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => hrDistinguisher adversary n ch) := by
  have _ := (Encryption.isPPT_keyDistinguisherOn computableInPolyTime_validMessages
    isPPTOn_encryptMsg hadv).on
  realize_ppt [hrDistinguisher, hrDistinguisherBody]

private noncomputable abbrev pubGame (L : PMF (List Bool)) (adversary : AdversaryOf ℕ)
    (bit : Bool) (n : ℕ) : Game :=
  Encryption.publicKeyGameOn validMessages L encryptMsg adversary bit n

private noncomputable abbrev nonRthDist (d : PrimeResiduosityDesc) : PMF (ZMod d.modulus)ˣ :=
  PMF.uniformOfFinset (nonRthResidueFinset d.modulus d.r) (nonRthResidueFinset_nonempty d)

private noncomputable abbrev pkOf (d : PrimeResiduosityDesc) (μ : PMF (ZMod d.modulus)ˣ) :
    PMF (List Bool) :=
  μ.map fun z => publicKey d.modulus d.r z.val.val

private noncomputable def rthResiduePublicKeyLaw
    (setup : ℕ → PMF PrimeResiduosityDesc) (n : ℕ) : PMF (List Bool) :=
  (setup n).bind fun d => pkOf d (rthResidueDist d.modulus d.r)

private noncomputable def hrCoinFinGame (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) : Game :=
  letI : NeZero (3 * (d.r - 1)) := ⟨by have := d.three_le_r; omega⟩
  (PMF.uniformOfFintype (ZMod (3 * (d.r - 1)))).bind fun coin =>
    if coin.val < 2 * d.r then
      ProbComp.eval (keyDistinguisherOn validMessages encryptMsg adversary n
        (publicKey d.modulus d.r z.val.val))
    else
      PMF.uniformOfFintype Bool

private noncomputable def hrFinGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (dist : ∀ d : PrimeResiduosityDesc, PMF (ZMod d.modulus)ˣ)
    (adversary : AdversaryOf ℕ) (n : ℕ) : Game :=
  (setup n).bind fun d => (dist d).bind (hrCoinFinGame adversary n d)

private lemma bind_hrCoinFinGame_toReal (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (μ : PMF (ZMod d.modulus)ˣ) :
    ((μ.bind (hrCoinFinGame adversary n d)) true).toReal =
      1 / 2 + ((d.r : ℝ) / (3 * ((d.r : ℝ) - 1))) *
        ((pubGame (pkOf d μ) adversary false n true).toReal -
          (pubGame (pkOf d μ) adversary true n true).toReal) := by
  have hr3 := d.three_le_r
  have : NeZero (3 * (d.r - 1)) := ⟨by omega⟩
  have h2r : 2 * d.r ≤ 3 * (d.r - 1) := by omega
  have hswap : μ.bind (hrCoinFinGame adversary n d) =
      (PMF.uniformOfFintype (Fin (3 * (d.r - 1)))).bind fun coin =>
        if coin.val < 2 * d.r then
          distinguishingGame (pkOf d μ) (keyDistinguisherOn validMessages encryptMsg adversary n)
        else PMF.uniformOfFintype Bool := by
    rw [PMF.uniformOfFintype_fin_bind (M := 3 * (d.r - 1))
      (f := fun c => if c < 2 * d.r then _ else _)]
    unfold hrCoinFinGame
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun coin => ?_)
    split_ifs <;> simp [distinguishingGame, Game.withSetup, pkOf, PMF.bind_map, PMF.bind_const,
      Function.comp_def]
  have hkd := Encryption.probability_keyDistinguisherOn validMessages (pkOf d μ)
    encryptMsg adversary n
  have hb_ne : ((3 * (d.r - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne (3 * (d.r - 1))
  rw [hswap, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Fintype.card_bool,
    apply_ite (fun g : Game => g true)]
  ennreal_to_real
  simp only [Game.coe_succProbability] at hkd
  simp only [hkd, mul_ite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, not_lt,
    Fin.card_filter_val_lt_of_le h2r, Cslib.ForMathlib.Fin.card_filter_le_val,
    Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_sub d.prime_r.one_le, Nat.cast_ofNat, Nat.cast_one]
  field_simp [sub_ne_zero.mpr (Nat.cast_ne_one.mpr d.prime_r.ne_one)]
  ring

private lemma uniformUnits_bind_toReal (d : PrimeResiduosityDesc)
    (g : (ZMod d.modulus)ˣ → Game) :
    (d.r : ℝ) * ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind g true).toReal =
      ((rthResidueDist d.modulus d.r).bind g true).toReal +
        ((d.r : ℝ) - 1) * ((nonRthDist d).bind g true).toReal := by
  obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
  have hcR : (rthResidueFinset d.modulus d.r).card = d.decExp :=
    (d.toBenalohParams y0 hy0).card_rthResidueFinset
  have hcU := (ZMod.card_units_eq_totient _).trans (d.totient_eq.symm.trans d.r_mul_decExp.symm)
  have hr1 : (d.r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr d.prime_r.ne_one)
  simp only [rthResidueDist_eq_uniformOfFinset, nonRthDist, PMF.bind_apply, tsum_fintype]
  ennreal_to_real
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : IsRthResidue d.modulus d.r z <;>
    simp [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, hcU, hcR,
      card_nonRthResidueFinset, mem_rthResidueFinset_iff, mem_nonRthResidueFinset_iff, hz,
      ENNReal.toReal_sub_of_le (Nat.one_le_cast.mpr d.prime_r.one_le) (ENNReal.natCast_ne_top _),
      mul_assoc, mul_left_comm _ ((d.decExp : ℝ)⁻¹), mul_inv_cancel_left₀ hr1,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr d.prime_r.pos.ne' : (d.r : ℝ) ≠ 0)]

private lemma publicKey_hr_real_identity
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    3 * hrFinGame setup (fun d => PMF.uniformOfFintype (ZMod d.modulus)ˣ) adversary n true +
        pubGame (rthResiduePublicKeyLaw setup n) adversary false n true +
        pubGame (publicKeyLaw setup n) adversary true n true =
      3 * hrFinGame setup (fun d => rthResidueDist d.modulus d.r) adversary n true +
        pubGame (rthResiduePublicKeyLaw setup n) adversary true n true +
        pubGame (publicKeyLaw setup n) adversary false n true := by
  have hsplit (f) (b) : pubGame ((setup n).bind f) adversary b n =
      (setup n).bind fun d => pubGame (f d) adversary b n := PMF.bind_bind _ _ _
  have hnon : publicKeyLaw setup n = (setup n).bind fun d => pkOf d (nonRthDist d) := by
    simp [publicKeyLaw, pkOf, nonRthDist, ← PMF.uniformOfFintype_finset_map_val, PMF.map]
  rw [rthResiduePublicKeyLaw, hnon, hsplit, hsplit, hsplit, hsplit, hrFinGame, hrFinGame,
    PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply]
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun d => ?_
  simp only [← mul_left_comm (setup n d), ← mul_add]
  refine congrArg (setup n d * ·) ?_
  ennreal_to_real
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr d.prime_r.pos.ne' : (d.r : ℝ) ≠ 0)
  rw [mul_add, mul_add, ← mul_assoc, mul_comm (d.r : ℝ) 3, mul_assoc,
    uniformUnits_bind_toReal, bind_hrCoinFinGame_toReal, bind_hrCoinFinGame_toReal]
  field_simp [sub_ne_zero.mpr (Nat.cast_ne_one.mpr d.prime_r.ne_one)]
  ring

private lemma advantage_hrDistinguisher_hrFinGame_le
    (setup : ℕ → PMF PrimeResiduosityDesc)
    (dist : ∀ d : PrimeResiduosityDesc, PMF (ZMod d.modulus)ˣ)
    (adversary : AdversaryOf ℕ) (n : ℕ) :
    Game.advantage
      ((setup n) >>= fun d => (dist d) >>= fun z =>
        ProbComp.eval (hrDistinguisher adversary n ⟨d.modulus, d.r, z.val.val⟩))
      (hrFinGame setup dist adversary n) ≤ 1 / 2 ^ n := by
  unfold hrFinGame
  peel_binds d z
  have hr3 := d.three_le_r
  have : NeZero (3 * (d.r - 1)) := ⟨by omega⟩
  rw [hrDistinguisher, ite_eq_left hr3, ProbComp.eval_bind, hrCoinFinGame]
  simpa only [hrDistinguisherBody, apply_ite ProbComp.eval, ProbComp.eval_uniform] using
    Game.advantage_sampleModNat_zmod_le (3 * (d.r - 1)) n _

private lemma advantage_publicKeyLaw_vs_rth_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    Game.advantage (pubGame (publicKeyLaw setup n) adversary false n)
        (pubGame (publicKeyLaw setup n) adversary true n) ≤
      3 * Game.advantage
        (hrRealGame setup (hrDistinguisher adversary) n)
        (hrIdealGame setup (hrDistinguisher adversary) n) +
      Game.advantage (pubGame (rthResiduePublicKeyLaw setup n) adversary false n)
        (pubGame (rthResiduePublicKeyLaw setup n) adversary true n) +
      6 / 2 ^ n := by
  have hfin_diff :
      Game.advantage (hrFinGame setup (fun d => PMF.uniformOfFintype (ZMod d.modulus)ˣ) adversary n)
          (hrFinGame setup (fun d => rthResidueDist d.modulus d.r) adversary n) ≤
        Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
          (hrIdealGame setup (hrDistinguisher adversary) n) + 2 / 2 ^ n := by
    game_trans [hrIdealGame setup (hrDistinguisher adversary) n,
        hrRealGame setup (hrDistinguisher adversary) n]
      using [show Game.advantage (hrIdealGame setup (hrDistinguisher adversary) n) _ ≤ _ from
          advantage_hrDistinguisher_hrFinGame_le setup _ adversary n, le_rfl,
        show Game.advantage (hrRealGame setup (hrDistinguisher adversary) n) _ ≤ _ from
          advantage_hrDistinguisher_hrFinGame_le setup _ adversary n]
  have hid := publicKey_hr_real_identity setup adversary n
  ennreal_to_real at hid
  rw [← NNReal.coe_le_coe] at hfin_diff ⊢
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    Game.coe_advantage, Game.coe_succProbability, abs_le] at hfin_diff ⊢
  have hy := abs_le.mp (le_rfl : |Pr[pubGame (rthResiduePublicKeyLaw setup n) adversary false n] -
    Pr[pubGame (rthResiduePublicKeyLaw setup n) adversary true n]| ≤ _)
  have h6 : (6 : ℝ) / 2 ^ n = 3 * (2 / 2 ^ n) := by ring
  constructor <;> linarith

private noncomputable def idealRthEncrypt (d : PrimeResiduosityDesc) : PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u => encNat (u ^ d.r).val.val

private noncomputable def idealRthPublicKeyGame
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) : Game :=
  (setup n) >>= fun d => (rthResidueDist d.modulus d.r) >>= fun y =>
    (ProbComp.eval (adversary.choose n (publicKey d.modulus d.r y.val.val))) >>= fun choice =>
      if validMessages n (publicKey d.modulus d.r y.val.val) choice.msg₀ choice.msg₁ then
        (idealRthEncrypt d) >>= fun c =>
          ProbComp.eval (adversary.guess n choice.state c)
      else
        PMF.pure false

private lemma advantage_rthPublicKeyGameOn_bit_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size) (bit : Bool) :
    Game.advantage (pubGame (rthResiduePublicKeyLaw setup n) adversary bit n)
      (idealRthPublicKeyGame setup adversary n) ≤ 5 / 2 ^ n := by
  simp only [pubGame, Encryption.publicKeyGameOn, rthResiduePublicKeyLaw, pkOf,
    idealRthPublicKeyGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]
  peel_binds d y choice
  by_cases hvalid : validMessages n (publicKey d.modulus d.r y.val.val)
      choice.msg₀ choice.msg₁ = true
  · simp only [hvalid, ↓reduceIte]
    obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp y_mem
    let m := if bit then choice.msg₁ else choice.msg₀
    let K (u : ℕ) : Game := ProbComp.eval (adversary.guess n choice.state
      (encNat (powMod d.modulus (w ^ d.r).val.val m *
        powMod d.modulus (unitOrOne d.modulus u) d.r % d.modulus)))
    have h2 : (idealRthEncrypt d).bind
        (fun c => ProbComp.eval (adversary.guess n choice.state c)) =
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun u => K u.val.val := by
      rw [idealRthEncrypt, PMF.bind_map]
      relabel_uniform ← (Equiv.mulLeft (w ^ m)) with u
      refine congrArg (fun t => ProbComp.eval (adversary.guess n choice.state (encNat t))) ?_
      rw [Equiv.coe_mulLeft, unitOrOne_val_coe_unit, ← Nat.mod_mod _ d.modulus, ← ZMod.val_natCast]
      congr 1
      simp only [mul_pow, Units.val_mul, Units.val_pow_eq_pow_val, ZMod.natCast_mod, Nat.cast_mul,
        natCast_powMod d.modulus_pos.ne', ZMod.natCast_zmod_val, pow_right_comm]
    rw [eval_encryptMsg, pkModulus_publicKey, pkBlockSize_publicKey, pkBase_publicKey, PMF.bind_map,
      h2]
    exact Game.advantage_sampleModNat_units_le d.prime_p d.prime_q d.p_ne_q
      (hsize d d_mem).1 (hsize d d_mem).2 K
  · simp only [hvalid, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

/-- Concrete IND-CPA bound for Benaloh encryption: for any key generator `gen` whose support has
`n`-bit prime factors, the word-level IND-CPA advantage is at most
`3 * Adv_HR + 17 / 2 ^ n`. -/
theorem advantage_benalohGameOn_le_higherResiduosity
    {gen : ℕ → ProbComp PrimeResiduosityDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Encryption.advantage (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary) n ≤
      3 * Game.advantage
        (hrRealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher adversary) n)
        (hrIdealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher adversary) n) +
      17 / 2 ^ n := by
  let setup := fun k => ProbComp.eval (gen k)
  have hhop (bit : Bool) : Game.advantage (ProbComp.eval (Encryption.gameOn validMessages
      (keyGen gen) encryptMsg adversary bit n))
      (pubGame (publicKeyLaw setup n) adversary bit n) ≤ 1 / 2 ^ (n + 1) :=
    Encryption.eval_gameOn_eq_publicKeyGameOn validMessages (keyGen gen) encryptMsg adversary bit
      n ▸ Game.advantage_bind_le_of_closeTo (closeTo_keyGen_publicKeyLaw gen n) _
  have hrth : Game.advantage (pubGame (rthResiduePublicKeyLaw setup n) adversary false n)
      (pubGame (rthResiduePublicKeyLaw setup n) adversary true n) ≤ 10 / 2 ^ n := by
    game_trans [idealRthPublicKeyGame setup adversary n]
      using [advantage_rthPublicKeyGameOn_bit_le setup adversary n hsize false,
        advantage_rthPublicKeyGameOn_bit_le setup adversary n hsize true]
  have htwo : (1 : ℝ≥0) / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) = 1 / 2 ^ n := by
    rw [pow_succ]
    ring
  game_trans [pubGame (publicKeyLaw setup n) adversary false n,
      pubGame (publicKeyLaw setup n) adversary true n]
    using [hhop false,
      (advantage_publicKeyLaw_vs_rth_le setup adversary n).trans
        (add_le_add (add_le_add le_rfl hrth) le_rfl),
      hhop true]

/-- Step toward #5293: if Higher Residuosity is hard relative to `fun k => ProbComp.eval (gen k)`
and `gen n` eventually generates primes of bit-length at least `n`, then `(keyGen gen, encryptMsg)`
is `INDCPAOn validMessages encNat`-secure against all uniform strict-PPT adversaries. -/
theorem indcpaOn_benaloh_of_higherResiduosityHard
    {gen : ℕ → ProbComp PrimeResiduosityDesc}
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hHR : HigherResiduosityHard fun k => ProbComp.eval (gen k)) :
    Encryption.INDCPAOn validMessages encNat (keyGen gen) encryptMsg := by
  intro adversary hadv
  have _ := hHR (hrDistinguisher adversary) (isPPTOn_hrDistinguisher hadv)
  negligible eventually hsize.mono fun n hn =>
    advantage_benalohGameOn_le_higherResiduosity hn adversary

end

end Cslib.Crypto.Benaloh
