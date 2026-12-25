/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AnonymousToken.RandomTarget
import CslibFrontier.Crypto.Protocols.CircuitPSI.SilentVOLE
import CslibFrontier.Crypto.Protocols.UOV.Attacks
import CslibFrontier.Crypto.Protocols.VOLE.RingMAC
import CslibFrontier.Foundations.Data.ZMod.PolynomialRoots
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Core VOLE, ring VOLE, PSI, and composition tests
-/

/-!
## Tests for VOLE correlations, IT-MACs, and a linear Sigma protocol

Concrete examples over `ZMod 5` and `ZMod 7` exercising `VOLECorrelation`, `voleSample`,
`voleIdealDist`, linear homomorphism (`add`, `smul`, `addConst`, `Valid.linearComb`), witness
commitment (`voleCommitWitness`, `voleAdjustReceiver`), IT-MAC unforgeability
(`voleOpen_unique_delta_of_ne`, `card_filter_voleVerifyOpening_le_one`,
`toOuterMeasure_voleVerifyOpening_le`), the Quicksilver / VOLE degree-2 multiplication check
(`voleMulCheck`), and `voleInTheHeadSigma`.
-/

namespace CslibFrontierTests.Crypto.VOLE

open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.VOLE

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A concrete length-2 VOLE correlation over `ZMod 5` with `u = ![2, 4]`, `v = ![1, 3]`, and
global key `Δ = 3`. -/
def sample5 : VOLECorrelation (ZMod 5) 2 :=
  voleSample ![2, 4] ![1, 3] 3

example : sample5.Valid := by decide
example : sample5.w 0 = 2 := by decide
example : sample5.w 1 = 0 := by decide

-- Ideal VOLE distribution support characterization and delta marginal over ZMod 5.
example : sample5 ∈ (voleIdealDist (ZMod 5) 2).support := by
  rw [mem_support_voleIdealDist_iff]
  decide

example :
    (voleIdealDist (ZMod 5) 2).map VOLECorrelation.delta =
      Cslib.Probability.PMF.uniformOfFintype (ZMod 5) :=
  voleIdealDist_map_delta 2

-- Linear homomorphism on concrete correlations over ZMod 5.
example : (sample5.add sample5).Valid :=
  (valid_voleSample _ _ _).add (valid_voleSample _ _ _) rfl

example : (sample5.smul 4).Valid :=
  (valid_voleSample _ _ _).smul 4

example : (sample5.addConst ![3, 1]).Valid :=
  (valid_voleSample _ _ _).addConst ![3, 1]

example (coeff : Fin 2 → ZMod 5) :
    ∑ i, coeff i * sample5.w i =
      (∑ i, coeff i * sample5.u i) * sample5.delta + ∑ i, coeff i * sample5.v i :=
  (valid_voleSample _ _ _).linearComb coeff

/-- Witness commitment to `x = ![1, 2]` over `ZMod 5` using `sample5`. -/
def witness5 : Fin 2 → ZMod 5 := ![1, 2]

example : voleCommitWitness witness5 sample5.u 0 = 4 := by decide
example : voleCommitWitness witness5 sample5.u 1 = 3 := by decide
example : (sample5.commitWitness witness5).Valid :=
  (valid_voleSample _ _ _).commitWitness witness5
example :
    voleVerifyOpening (sample5.commitWitness witness5).w sample5.delta witness5 sample5.v := by
  decide

-- Perfect hiding of witness commitment over ZMod 5.
example :
    (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → ZMod 5)).map (voleCommitWitness witness5) =
      Cslib.Probability.PMF.uniformOfFintype (Fin 2 → ZMod 5) :=
  voleCommitWitness_uniform witness5

example (x₂ : Fin 2 → ZMod 5) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → ZMod 5)).map (voleCommitWitness witness5) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → ZMod 5)).map (voleCommitWitness x₂) :=
  voleCommitWitness_indep witness5 x₂

/-- A forged opening `x' = ![0, 2] ≠ witness5` with `v' = ![4, 3]` over `ZMod 5` is accepted at
the unique global key `Δ = (4 - 1) / (1 - 0) = 3` and rejected at every other key in `ZMod 5`. -/
def forgedX5 : Fin 2 → ZMod 5 := ![0, 2]
def forgedV5 : Fin 2 → ZMod 5 := ![4, 3]

theorem forgedX5_ne_witness5 : forgedX5 ≠ witness5 := by
  intro h
  have h0 : forgedX5 0 = witness5 0 := congrFun h 0
  revert h0
  decide

example :
    (Finset.univ.filter fun delta : ZMod 5 =>
      ∀ i, witness5 i * delta + sample5.v i = forgedX5 i * delta + forgedV5 i) = {3} := by
  decide

example :
    (Finset.univ.filter fun delta : ZMod 5 =>
      ∀ i, witness5 i * delta + sample5.v i = forgedX5 i * delta + forgedV5 i).card ≤ 1 :=
  card_filter_voleVerifyOpening_le_one (v := sample5.v) (v' := forgedV5) forgedX5_ne_witness5

example :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod 5)).toOuterMeasure
      {delta : ZMod 5 |
        ∀ i, witness5 i * delta + sample5.v i = forgedX5 i * delta + forgedV5 i} ≤
      (Fintype.card (ZMod 5) : ENNReal)⁻¹ :=
  toOuterMeasure_voleVerifyOpening_le (v := sample5.v) (v' := forgedV5) forgedX5_ne_witness5

/-- Concrete Quicksilver / VOLE degree-2 multiplication check over `ZMod 7`:
`x = 3`, `y = 4`, `z = 3 * 4 = 5 (mod 7)` with MAC masks `v_x = 2`, `v_y = 6`, `v_z = 1`
and global key `Δ = 5`. -/
example :
    let x : ZMod 7 := 3
    let y : ZMod 7 := 4
    let z : ZMod 7 := 5
    let vx : ZMod 7 := 2
    let vy : ZMod 7 := 6
    let vz : ZMod 7 := 1
    let delta : ZMod 7 := 5
    let wx := x * delta + vx
    let wy := y * delta + vy
    let wz := z * delta + vz
    wx * wy - wz * delta =
      voleMulCrossTerm x vx y vy vz * delta + voleMulConstTerm vx vy :=
  voleMulCheck rfl rfl rfl (by decide)

-- Concrete instance of `voleInTheHeadSigma`, the linear Sigma protocol in VOLE notation, over
-- ZMod 5.
section SigmaTest

noncomputable abbrev linearMap5 : Unit → (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
  fun _ => Fintype.linearCombination (ZMod 5) ![1, 2]

abbrev target5 : Unit → ZMod 5 := fun _ => 0

noncomputable abbrev sigma5 :
    SigmaProtocol (Fin 2 → ZMod 5) Unit (ZMod 5) (ZMod 5) (Fin 2 → ZMod 5) :=
  voleInTheHeadSigma linearMap5 target5 (Function.Embedding.refl (ZMod 5))

example : sigma5.Complete fun x y => linearMap5 y x = target5 y :=
  voleInTheHeadSigma_complete linearMap5 target5 (Function.Embedding.refl (ZMod 5))

example :
    sigma5.SpecialSoundness (fun x y => linearMap5 y x = target5 y)
      (voleInTheHeadExtract (Function.Embedding.refl (ZMod 5))) :=
  voleInTheHeadSigma_specialSoundness linearMap5 target5 (Function.Embedding.refl (ZMod 5))

example :
    sigma5.SpecialHVZK (fun x y => linearMap5 y x = target5 y)
      (voleInTheHeadSimulate linearMap5 target5 (Function.Embedding.refl (ZMod 5))) :=
  voleInTheHeadSigma_specialHVZK linearMap5 target5 (Function.Embedding.refl (ZMod 5))

end SigmaTest

end CslibFrontierTests.Crypto.VOLE

/-!
## Tests for IT-MACs and the masked multiplication check over `ZMod n`

The bounds of `RingMAC.lean` are instantiated at the Damgård–Jurik
modulus `n = (3 * 5) ^ 2 = 225`, whose smallest prime factor is `3`. The binding bound `75` and the
quadratic bound `150` are attained, so the premises are satisfiable and the bounds are not
vacuous. Small cases over `ZMod 15` are checked by evaluation, and the masked multiplication check
is run on concrete values.
-/

namespace CslibFrontierTests.Crypto.VOLERing

open Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

/-- The smallest prime factor of the Damgård–Jurik modulus `(3 * 5) ^ 2 = 225` is `3`. -/
theorem minFac_225 : Nat.minFac 225 = 3 :=
  Cslib.ForMathlib.Nat.minFac_mul_pow (p := 3) (q := 5) (ζ := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### Root counts by evaluation over `ZMod 15` -/

-- `5 * Δ = 0` has the `5 = 15 / 3` roots `0, 3, 6, 9, 12`.
example : (Finset.univ.filter fun delta : ZMod 15 => 5 * delta = 0).card = 5 := by decide

-- `5 * χ ^ 2 - 5 * χ = 0` has `10 = 2 * (15 / 3)` roots.
example : (Finset.univ.filter fun χ : ZMod 15 => 5 * χ ^ 2 + -5 * χ + 0 = 0).card = 10 := by
  decide

/-! ### IT-MAC binding at `n = 225` -/

/-- A forged opening `x' = 1 ≠ 0 = x` passes for at most `75` keys. -/
example (m m' : ZMod 225) :
    (Finset.univ.filter fun delta : ZMod 225 => 0 * delta + m = 1 * delta + m').card ≤ 75 := by
  simpa [minFac_225] using card_filter_mac_eq_le (n := 225) (x := 0) (x' := 1) m m' (by decide)

/-- The bound `75` is attained by the value gap `ringMacGap 225 = 75`. -/
example : ringMacGap 225 = 75 := by
  simp [ringMacGap, minFac_225]

example : ringMacGap 225 ≠ 0 :=
  ringMacGap_ne_zero (by norm_num)

example (x m : ZMod 225) :
    (Finset.univ.filter fun delta : ZMod 225 =>
      x * delta + m = (x + ringMacGap 225) * delta + m).card = 75 := by
  simpa [minFac_225] using card_filter_mac_ringMacGap x m

/-- A forged vector opening passes under a uniform key with probability at most `1 / 3`. -/
example (v v' : Fin 2 → ZMod 225) :
    (PMF.uniformOfFintype (ZMod 225)).toOuterMeasure
      {delta : ZMod 225 | ∀ i, ![1, 2] i * delta + v i = ![1, 3] i * delta + v' i} ≤
      1 / 3 := by
  have h := toOuterMeasure_voleVerifyOpening_le_minFac (n := 225) (x := ![1, 2])
    (x' := ![1, 3]) (v := v) (v' := v') (by decide)
  rw [minFac_225] at h
  exact_mod_cast h

/-- The paper's form of Lemma 3 at `(p, q, ζ) = (3, 5, 2)`. -/
example (v v' : Fin 1 → ZMod ((3 * 5) ^ 2)) :
    (PMF.uniformOfFintype (ZMod ((3 * 5) ^ 2))).toOuterMeasure
      {delta | ∀ i, ![0] i * delta + v i = ![1] i * delta + v' i} ≤ 1 / (3 : ℝ≥0∞) := by
  have h := toOuterMeasure_voleVerifyOpening_le_inv_prime (p := 3) (q := 5) (ζ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (x := ![0]) (x' := ![1]) (v := v)
    (v' := v') (by decide)
  exact_mod_cast h

/-! ### Quadratic root bound at `n = 225` -/

/-- The paper's form of Lemma 4: at most `2 * 3 ^ 1 * 5 ^ 2 = 150` roots. -/
example (b c : ZMod ((3 * 5) ^ 2)) :
    (Finset.univ.filter fun χ : ZMod ((3 * 5) ^ 2) => 7 * χ ^ 2 + b * χ + c = 0).card ≤
      2 * 3 ^ (2 - 1) * 5 ^ 2 :=
  card_filter_quadratic_eq_zero_le_mul_pow (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) b c (by decide)

example (b c : ZMod 225) :
    (Finset.univ.filter fun χ : ZMod 225 => 7 * χ ^ 2 + b * χ + c = 0).card ≤ 150 := by
  simpa [minFac_225] using card_filter_quadratic_eq_zero_le (n := 225) (a := 7) b c (by decide)

/-- The bound `150` is attained. -/
example :
    (Finset.univ.filter fun χ : ZMod 225 =>
      ringMacGap 225 * χ ^ 2 + -ringMacGap 225 * χ + 0 = 0).card = 150 := by
  simpa [minFac_225] using card_filter_quadratic_ringMacGap (n := 225) (by norm_num)

/-- Fibres of `ZMod 225 → ZMod 3` have `75` elements. -/
example (r : ZMod 3) :
    (Finset.univ.filter fun x : ZMod 225 =>
      ZMod.castHom (show 3 ∣ 225 by norm_num) (ZMod 3) x = r).card = 75 :=
  Cslib.ForMathlib.ZMod.card_filter_castHom_eq _ r

/-! ### The masked multiplication check -/

/-- The honest coefficients for `x = 2`, `y = 3`, `z = 6` with masks `1, 4, 5` and `r = 7`,
`m_r = 8` pass at the key `Δ = 9` over `ZMod 225`. -/
example :
    RingMulCheckAccepts (2 * 9 + 1) (3 * 9 + 4) (6 * 9 + 5) (7 * 9 + 8) (9 : ZMod 225)
      (ringMulCheckReply 2 1 3 4 5 7 8) := by
  decide

example (m_x m_y m_z r m_r delta : ZMod 225) :
    RingMulCheckAccepts (2 * delta + m_x) (3 * delta + m_y) (6 * delta + m_z) (r * delta + m_r)
      delta (ringMulCheckReply 2 m_x 3 m_y m_z r m_r) :=
  ringMulCheck_complete m_x m_y m_z r m_r delta (by decide)

/-- The honest view of the true product `2 * 3 = 6` has the simulator's distribution. -/
example (m_x m_y m_z delta : ZMod 225) :
    (PMF.uniformOfFintype (ZMod 225 × ZMod 225)).map (ringMulCheckView 2 m_x 3 m_y m_z delta) =
      (PMF.uniformOfFintype (ZMod 225 × ZMod 225)).map
        (ringMulCheckSimulate (2 * delta + m_x) (3 * delta + m_y) (6 * delta + m_z) delta) :=
  ringMulCheckView_eq_simulate m_x m_y m_z delta (by decide)

/-- The false product `2 * 3 ≠ 7` passes under a uniform key with probability at most `2 / 3`. -/
example (m_x m_y m_z r m_r : ZMod 225) (reply : ZMod 225 × ZMod 225) :
    (PMF.uniformOfFintype (ZMod 225)).toOuterMeasure
      {delta | RingMulCheckAccepts (2 * delta + m_x) (3 * delta + m_y) (7 * delta + m_z)
        (r * delta + m_r) delta reply} ≤ 2 / 3 := by
  have h := toOuterMeasure_ringMulCheck_le (n := 225) (x := 2) (y := 3) (z := 7) m_x m_y m_z r
    m_r reply (by decide)
  rw [minFac_225] at h
  exact_mod_cast h

-- Over `ZMod 15`, the false product `1 * 1 ≠ 0` with zero masks and coefficients `(0, 0)`
-- accepts exactly when `Δ ^ 2 = 0`, that is only at `Δ = 0`, within the bound `2 * (15 / 3)`.
example :
    (Finset.univ.filter fun delta : ZMod 15 =>
      RingMulCheckAccepts (1 * delta + 0) (1 * delta + 0) (0 * delta + 0) (0 * delta + 0) delta
        (0, 0)).card = 1 := by
  decide

example :
    (Finset.univ.filter fun delta : ZMod 15 =>
      RingMulCheckAccepts (1 * delta + 0) (1 * delta + 0) (0 * delta + 0) (0 * delta + 0) delta
        (0, 0)).card ≤ 2 * (15 / Nat.minFac 15) :=
  card_filter_ringMulCheck_le 0 0 0 0 0 (0, 0) (by decide)

/-- A randomized prover that draws its value `x` uniformly and claims `x * 1 = 0` passes with
probability at most `2 / 3` over `ZMod 15`. -/
example :
    (do
      let s ← PMF.uniformOfFintype (ZMod 15)
      let delta ← PMF.uniformOfFintype (ZMod 15)
      return (s, delta)).toOuterMeasure
      {sd : ZMod 15 × ZMod 15 | sd.1 * 1 ≠ 0 ∧
        RingMulCheckAccepts (sd.1 * sd.2 + 0) (1 * sd.2 + 0) (0 * sd.2 + 0) (0 * sd.2 + 0) sd.2
          (0, 0)} ≤ 2 / 3 := by
  have h := toOuterMeasure_ringMulCheck_bind_le (n := 15) (PMF.uniformOfFintype (ZMod 15))
    id (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => (0, 0))
  rw [show Nat.minFac 15 = 3 by norm_num] at h
  exact_mod_cast h

end CslibFrontierTests.Crypto.VOLERing

/-!
## Concrete witnesses for the Unhashed Linear VOLE-PSI Core

Non-vacuity, computational `decide`, quantitative, boundary, and external `module` witnesses over
`ZMod 11` and `ZMod 101` exercising:
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput` (both exact recovery at `v = ![0, 1, 0]`
  and a `v = ![0, 0, 0]` collision boundary witness showing why randomness over `v` is required),
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist`,
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSISenderViewWorld_eq_uniform` (unfolding
  `volePSISenderViewProgram` to the explicit two-query VOLE session without `import all`),
* `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_falsePositive_le`.
-/
namespace CslibFrontierTests.Crypto.VOLEPSI

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
open Cslib.Probability
open scoped ENNReal

private local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private local instance fact_prime_one_hundred_one : Fact (Nat.Prime 101) := ⟨by norm_num⟩

private abbrev psiO : LinearOKVS (ZMod 11) (ZMod 11) 3 := vandermondeOKVS (ZMod 11) 3

private abbrev psiH : ZMod 11 → ZMod 11 := fun k => k ^ 3

private abbrev psiY : Fin 3 → ZMod 11 := ![2, 5, 7]

private abbrev psiX : Fin 3 → ZMod 11 := ![1, 2, 5]

private abbrev psiP : Fin 3 → ZMod 11 := ![4, 7, 3]

private def psiRightInv : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
  !![6, 5, 1; 8, 7, 7; 3, 9, 10]

private theorem psiO_mul_rightInv : psiO.rowMatrix psiY * psiRightInv = 1 := by decide

private theorem psiP_encodes : ∀ i, psiO.decode psiP (psiY i) = psiH (psiY i) := by decide

/-- Exact receiver-side intersection recovery at a concrete correlation: `X ∩ Y = {2, 5}`. -/
example : volePSIReceiverOutput psiO (voleSample ![1, 2, 3] ![0, 1, 0] 4)
    (voleSenderMessage psiO psiH (voleSample ![1, 2, 3] ![0, 1, 0] 4) psiP psiX) psiY =
    {2, 5} := by
  decide

/-- **Collision boundary witness**: fixing `v = ![0, 0, 0]` makes `receiverOPRF` collide across all
keys in `Y`, causing `7 ∈ Y \ X` to appear as a false positive in `volePSIReceiverOutput` for
every `Δ` (showing why exact recovery requires randomness over `v` in `voleIdealDist`). -/
example : volePSIReceiverOutput psiO (voleSample ![1, 2, 3] ![0, 0, 0] 4)
    (voleSenderMessage psiO psiH (voleSample ![1, 2, 3] ![0, 0, 0] 4) psiP psiX) psiY =
    {2, 5, 7} := by
  decide

/-- End-to-end exact receiver-side intersection recovery via `encodeDist`: under
`voleIdealDist (ZMod 11) 3`, `volePSIReceiverOutput` equals `{2, 5}` except with probability
`≤ 9 / 11`. -/
example :
    (voleIdealDist (ZMod 11) 3).toOuterMeasure
        {c | volePSIReceiverOutput psiO c (voleSenderMessage psiO psiH c psiP psiX) psiY ≠
          Finset.univ.image psiX ∩ Finset.univ.image psiY} ≤ (3 * 3 : ℝ≥0∞) / 11 := by
  have hmem : psiP ∈ (encodeDist (psiO.rowMatrix psiY) psiRightInv (psiH ∘ psiY)).support :=
    (mem_support_encodeDist_iff psiO_mul_rightInv (psiH ∘ psiY) psiP).2 (funext psiP_encodes)
  have h := volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist psiO psiH psiO_mul_rightInv hmem
    (X := psiX) (by decide)
  simpa [ZMod.card] using h

/-- External `module` accessibility check: `volePSISenderViewProgram` unfolds across the `module`
boundary without `import all`, so a client writing the two-query VOLE-PSI session directly
obtains uniformity in `voleWorld`. -/
example : (voleWorld (ZMod 11) 3).eval (do
      let uv ← Cslib.ProbOracleComp.query (Sum.inl ())
      let share ← Cslib.ProbOracleComp.query (Sum.inr ())
      return (share, voleCommitWitness psiP uv.1)) =
    PMF.uniformOfFintype ((ZMod 11 × (Fin 3 → ZMod 11)) × (Fin 3 → ZMod 11)) :=
  volePSISenderViewWorld_eq_uniform psiP

/-- Over `ZMod 101`, three-by-three non-member OPRF collisions occur with probability below
`1 / 10` over uniform `Δ`. -/
example (u v P : Fin 3 → ZMod 101) (X Y : Fin 3 → ZMod 101) :
    ((PMF.uniformOfFintype (ZMod 101)).toOuterMeasure
        {Δ | ∃ a b, (vandermondeOKVS (ZMod 101) 3).decode P (X a) ≠ X a ^ 3 ∧
          senderOPRF (vandermondeOKVS (ZMod 101) 3) (· ^ 3) (voleSample u v Δ) P (X a) =
            receiverOPRF (vandermondeOKVS (ZMod 101) 3) (voleSample u v Δ) (Y b)}).toReal <
      1 / 10 := by
  have h := voleOPRF_falsePositive_le (vandermondeOKVS (ZMod 101) 3) (· ^ 3) u v P X Y
  have h' := ENNReal.toReal_mono (ENNReal.div_lt_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3) (ENNReal.natCast_ne_top 3))
    (by simp [ZMod.card])).ne h
  refine lt_of_le_of_lt h' ?_
  simp [ZMod.card, ENNReal.toReal_div]
  norm_num

end CslibFrontierTests.Crypto.VOLEPSI

/-!
## Top-down clients of the credential and UOV game interfaces

The MQ client concatenates the two structured target blocks into the actual vector codomain
of the ideal UOV scheme. It uses the same optional-preimage certifier as the IHAT random-target
client in `AnonymousTokenRandomTarget`. The displayed ACT bound is the generic finite extracted
certificate partition; raw-target EUF-CMA is not assumed to hold for UOV.

The second client checks an exact attack probability with signer failures. A simple certifier
refuses one of two target values. The one-query collision strategy then succeeds with probability
one quarter, so silently assuming perfect oracle correctness would give the wrong answer.
-/

section

namespace CslibFrontierTests.Crypto.VOLEComposition

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Probability
open scoped NNReal

/-- Concatenate the ACT-MQ blocks for a UOV map with `k + g` output coordinates. -/
def mqTarget {F Opening : Type} [Field F] {k g : Nat}
    (front : Opening → Fin k → F) (tail : Opening → Fin g → F)
    (message : Fin k → F) (opening : Opening) : Fin (k + g) → F :=
  let blocks := UOV.structuredTarget front tail message opening
  Fin.append blocks.1 blocks.2

/-- The structured ACT target and ideal UOV optional-preimage scheme compose through the same
finite certification reduction as other target encoders. This assumes no target hardness. -/
theorem actMq_extracted_partition {F Opening : Type} [Field F] [Fintype F] [DecidableEq F]
    {v k g : Nat}
    (derive : UOV.IdealKeyMaterial F v (k + g) → (Fin (k + g) → F) →
      ProbComp (Option (Fin (v + (k + g)) → F)))
    (front : Opening → Fin k → F) (tail : Opening → Fin g → F)
    (A : ExtractedForger
      (MultivariateQuadraticMap F (Fin (v + (k + g))) (Fin (k + g)))
      (Fin k → F) Opening (Option (Fin (v + (k + g)) → F))) :
    Experiment.succProbability
      (extractedExperiment (UOV.idealRawScheme derive) (mqTarget front tail) A) ≤
    Experiment.succProbability ((UOV.idealRawScheme derive).eufCmaExperiment
      (targetForger (mqTarget front tail) A)) +
    Experiment.succProbability
      (bindingExperiment (UOV.idealRawScheme derive) (mqTarget front tail) A) :=
  extracted_succProbability_le _ _ _

/-- A small certifier whose failure probability is observable in its game. -/
def refusesTrue : Signature.Scheme Unit Unit Bool (Option Bool) where
  keyGen := pure ((), ())
  sign _ target := pure (if target then none else some false)
  verify _ target signature := match signature with
    | none => false
    | some answer => decide (answer = target)

/-- Retaining failed replies gives success `1/4`, rather than the collision probability `1/2`. -/
theorem collisionAttack_with_failures :
    Experiment.succProbability
        (Signature.oneMoreExperiment refusesTrue
          (fun _ => ProbComp.uniform (Fin 2 → Bool)) 1 Signature.collisionAttack) =
      1 / 4 := by
  have hfunctional : ∀ pk y z s,
      refusesTrue.verify pk y s = true → refusesTrue.verify pk z s = true → y = z := by
    intro pk y z s hy hz
    cases s with
    | none => simp [refusesTrue] at hy
    | some answer =>
      simp only [refusesTrue, decide_eq_true_eq] at hy hz
      exact hy.symm.trans hz
  rw [Signature.succProbability_collisionAttack_uniform refusesTrue hfunctional]
  norm_num [Signature.signingCorrectnessExperiment, refusesTrue, Experiment.succProbability,
    Game.succProbability, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_bool, ENNReal.toNNReal_ofNat]

end CslibFrontierTests.Crypto.VOLEComposition

end

/-!
## Silent-VOLE RS-OPPRF and Circuit-PSI integration tests

Integration tests exercising `RingBitDecomp.ofZMod`, `blockSumMatrix`, `failModBaseOT`, and all six
`CslibFrontier.Crypto.Protocols.CircuitPSI.SilentVOLE` theorems over `ZMod 2` and
non-characteristic-2 `ZMod 7` (ideal and failing-OT correctness plus NPROM privacy `< 1`).
-/

namespace CslibFrontierTests.Crypto.SilentVOLEIntegration

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.CircuitPSI Cslib.Crypto.Protocols.OT Cslib.Crypto.Protocols.VOLE
open Cslib.DataStructure.Dictionary.CuckooHashing Cslib.Probability
open scoped ENNReal Matrix NNReal

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def testG2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
  ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
private def testLeaf (F : Type) [Zero F] [One F] : BitString 1 → F := fun s => if s 0 then 1 else 0
private def testDerive (q : ℕ) : Unit → Fin 1 → Fin 1 → ZMod q := fun _ _ x => (x.val : ZMod q)

/-- Parameterized `1 / k`-failing 1-bit `BaseOTScheme` over `BitString 1`. -/
private noncomputable def failModBaseOT (k : ℕ) [NeZero k] :
    BaseOTScheme 1 (BitString 1) Unit Unit where
  exec m γ := do
    let b ← ProbComp.uniform (ZMod k)
    return ⟨(), fun i => if b = 0 then fun j => !(m i (γ i) j) else m i (γ i), ()⟩
  failProb := (k : ℝ≥0)⁻¹
  correct m γ := by
    simp only [closeTo_pure_iff, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
    rw [tsum_fintype, Finset.sum_eq_single (0 : ZMod k)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, ↓reduceIte, mul_ite, mul_one, mul_zero]
      split_ifs
      · rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne k)), ENNReal.coe_natCast]
      · exact bot_le
    · exact fun _ _ hb => by simp [hb]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- Direct 1-bin stash-0 `CuckooScheme` with `failBound = 0` on lists of length `≤ 1`. -/
private noncomputable def oneBinCuckoo : CuckooScheme (Fin 1) Unit ⟨1, 1⟩ where
  seedDist := PMF.pure ()
  maxItems := 1
  hashBin _ _ _ := 0
  cuckooPlace _
    | [] => some fun _ => none
    | [_] => some fun _ => some ⟨0, 0⟩
    | _ => none
  failBound := 0
  cuckooPlace_spec _ items table _ h := by
    match items with
    | [] =>
      cases h
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h,
        fun i => Fin.elim0 i, fun _ _ _ _ h => by simp at h⟩
    | [_] =>
      cases h
      exact ⟨fun _ _ h => (Option.some.inj h) ▸ Nat.zero_lt_one,
        fun _ _ _ => Subsingleton.elim _ _, fun i => ⟨0, 0, by simp [Fin.eq_zero i]⟩,
        fun b₁ b₂ _ _ _ _ _ => Subsingleton.elim b₁ b₂⟩
    | _ :: _ :: _ => cases h
  cuckooPlace_fail_le
    | [], _, _ => by simp
    | [_], _, _ => by simp
    | _ :: _ :: _, _, h => by simp at h

private theorem coe_add_eq {a b c : ℝ≥0} {x : ℝ≥0∞} (hx : x = b) (h : a + b = c) :
    (a : ℝ≥0∞) + x = (c : ℝ≥0∞) := by rw [hx, ← ENNReal.coe_add, h]

private theorem idealOT_closeTo_zero {d : ℕ} {Msg : Type} (m : Fin d → Bool → Msg)
    (γ : Fin d → Bool) :
    CloseTo ((ProbComp.eval ((idealBaseOTScheme d () ()).exec m γ)).map
        fun r => (r.senderTranscript, r.chosen))
      ((ProbComp.eval (pure () : ProbComp Unit)).map fun trS => (trS, fun i => m i (γ i)))
      ((0 : ℝ≥0) : ℝ≥0∞) := by
  simp [idealBaseOTScheme]

private theorem blockSumMatrix_lpn_closeTo_zero (F : Type) [CommRing F] [Fintype F] (t d : ℕ) :
    CloseTo ((PMF.uniformOfFintype (Fin t → BitString d)).bind fun α =>
        (ProbComp.eval (ProbComp.uniform (Fin t → F))).map fun uBase =>
          blockSumMatrix F t d *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin t → F)) ((0 : ℝ≥0) : ℝ≥0∞) := by
  simp only [ProbComp.eval_uniform, blockSumMatrix_mulVec_regularSparseVec, PMF.bind_const,
    ENNReal.coe_zero]
  rw [show (fun uBase : Fin t → F => uBase) = id from rfl, PMF.map_id]
  exact CloseTo.refl _

private theorem oneBinCuckoo_valid {α : Type} {n : ℕ} (s : List (Fin 1 × α)) (hs : s.length = n)
    (hsnd : (s.map Prod.fst).Nodup) : CircuitPSIVoleValid oneBinCuckoo n s [0] :=
  ⟨hsnd, hs, by decide, by decide⟩

/-- Forward Silent-VOLE RS-OPPRF & Circuit-PSI over `ZMod 2`: ideal (`1 / 2`) and failing
`failModBaseOT 4` (`failProb = 1 / 4 > 0`, `3 / 4 < 1`). -/
example :
    let bd2 : RingBitDecomp (ZMod 2) 1 := RingBitDecomp.ofZMod (by decide)
    let V (ot2 : BaseOTScheme 1 (BitString 1) Unit Unit) := silentVoleRealization bd2 ⟨id⟩
      (idealBaseOTScheme 1 () ()) testG2 (testLeaf (ZMod 2)) ot2 (blockSumMatrix (ZMod 2) 1 1)
      (ProbComp.uniform (Fin 1 → ZMod 2))
    let o1 := SeededLinearOKVS.ofVandermonde (ZMod 2) (le_refl 1)
    let o0 := SeededLinearOKVS.ofVandermonde (ZMod 2) (le_refl (0 * 1))
    let opS : OPPRF.RsOpprfSenderInput (ZMod 2) (ZMod 2) 2 1 := ⟨![0], fun _ _ => 1⟩
    let idOp := (ProbComp.eval (OPPRF.rsOpprfFunctionality 2 1 1 opS ![0])).map
      fun r => (r.out₀, r.out₁)
    let idCp := circuitPSIFunctionality (Fin 1 → ZMod 2) oneBinCuckoo [] [0]
    0 < (failModBaseOT 4).failProb ∧
    CloseTo (OPPRF.rsOpprfRealOutputsOfVole 2 (V (idealBaseOTScheme 1 () ())) o1 o1 opS ![0])
      idOp ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo (OPPRF.rsOpprfRealOutputsOfVole 2 (V (failModBaseOT 4)) o1 o1 opS ![0])
      idOp ((3 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo (circuitPSIVoleRealOutputsOfVole oneBinCuckoo (testDerive 2) 0 1 o1 o0
      (V (idealBaseOTScheme 1 () ())) [] [0]) idCp ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo (circuitPSIVoleRealOutputsOfVole oneBinCuckoo (testDerive 2) 0 1 o1 o0
      (V (failModBaseOT 4)) [] [0]) idCp ((3 / 4 : ℝ≥0) : ℝ≥0∞) ∧ ((3 / 4 : ℝ≥0) < 1) := by
  intro bd2 V o1 o0 opS idOp idCp
  have hOp : OPPRF.rsOpprfCorrectBound 2 o1 o1 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simp [OPPRF.rsOpprfCorrectBound, o1, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, ZMod.card]
  have hCp : circuitPSIVoleCorrectBound (ZMod 2) oneBinCuckoo 0 0 1 o1 o0 =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simp [circuitPSIVoleCorrectBound, circuitPSIHybridBound, OPPRF.rsOpprfCorrectBound,
      oneBinCuckoo, o1, o0, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound, ZMod.card]
  refine ⟨by norm_num [failModBaseOT],
    (rsOpprf_forwardSilentVole_correct_closeTo bd2 ⟨id⟩ _ testG2 _ _ _ _ o1 o1 opS ![0] (by decide)
      (by decide)).mono (le_of_eq (by simp [idealBaseOTScheme, hOp])),
    (rsOpprf_forwardSilentVole_correct_closeTo bd2 ⟨id⟩ _ testG2 _ (failModBaseOT 4) _ _ o1 o1 opS
      ![0] (by decide) (by decide)).mono
      (le_of_eq (coe_add_eq hOp (by norm_num [idealBaseOTScheme, failModBaseOT]))),
    (circuitPSIVole_forwardSilentVole_correct_closeTo (keyCollErr := 0) oneBinCuckoo (testDerive 2)
      o1 o0 bd2 ⟨id⟩ _ testG2 _ _ _ _ [] [0] (oneBinCuckoo_valid [] rfl (by decide))
      (by simp [Set.InjOn])).mono (le_of_eq (by simp [idealBaseOTScheme, hCp])),
    (circuitPSIVole_forwardSilentVole_correct_closeTo (keyCollErr := 0) oneBinCuckoo (testDerive 2)
      o1 o0 bd2 ⟨id⟩ _ testG2 _ (failModBaseOT 4) _ _ [] [0] (oneBinCuckoo_valid [] rfl (by decide))
      (by simp [Set.InjOn])).mono
      (le_of_eq (coe_add_eq hCp (by norm_num [idealBaseOTScheme, failModBaseOT]))), by norm_num⟩

/-- Reverse-Gilboa Silent-VOLE RS-OPPRF & Circuit-PSI over `ZMod 7`: ideal (`1 / 7`, `3 / 7`) and
failing `failModBaseOT 4` (`11 / 28`, `19 / 28 < 1`) correctness plus NPROM privacy (`0`, `3 / 7`).
-/
example :
    let bd7 : RingBitDecomp (ZMod 7) 3 := RingBitDecomp.ofZMod (by decide)
    let Hmat := blockSumMatrix (ZMod 7) 1 1
    let uD := ProbComp.uniform (Fin 1 → ZMod 7)
    let V (ot2 : BaseOTScheme 1 (BitString 1) Unit Unit) := revSilentVoleRealization bd7
      (idealBaseOTScheme 3 () ()) testG2 (testLeaf (ZMod 7)) ot2 Hmat uD
    let simR := revSilentVoleFsReceiverSim bd7 (fun _ => pure ()) testG2 (testLeaf (ZMod 7))
      (fun _ => pure ()) Hmat
    let o1 := SeededLinearOKVS.ofVandermonde (ZMod 7) (le_refl 1)
    let opS : OPPRF.RsOpprfSenderInput (ZMod 7) (ZMod 7) 2 1 := ⟨![0], fun _ _ => 3⟩
    let idOp := (ProbComp.eval (OPPRF.rsOpprfFunctionality 2 1 1 opS ![0])).map
      fun r => (r.out₀, r.out₁)
    let cS : List (Fin 1 × (Fin 1 → ZMod 7)) := [(0, fun _ => 3)]
    let idCp := circuitPSIFunctionality (Fin 1 → ZMod 7) oneBinCuckoo cS [0]
    let ro := Cslib.memoize fun _ : OPPRF.RsOpprfQuery (ZMod 7) (ZMod 7) =>
      PMF.uniformOfFintype (ZMod 7)
    ((2 : ZMod 7) ≠ 0) ∧
    CloseTo (OPPRF.rsOpprfRealOutputsOfVole 2 (V (idealBaseOTScheme 1 () ())) o1 o1 opS ![0])
      idOp ((1 / 7 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo (OPPRF.rsOpprfRealOutputsOfVole 2 (V (failModBaseOT 4)) o1 o1 opS ![0])
      idOp ((11 / 28 : ℝ≥0) : ℝ≥0∞) ∧
    Game.OracleAdvBound ro (ProbOracleComp.runWith ro ((OPPRF.rsOpprfFullSimSender 2 1 1 1 simR
        (pure ()) (pure ())).sim opS () ()) [])
      (OPPRF.rsOpprfRealSenderViewOfVole 2 (V (idealBaseOTScheme 1 () ())) o1 o1 opS ![0])
      (fun _ _ => 0) ∧
    CloseTo (circuitPSIVoleRealOutputsOfVole oneBinCuckoo (testDerive 7) 1 1 o1 o1
      (V (idealBaseOTScheme 1 () ())) cS [0]) idCp ((3 / 7 : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo (circuitPSIVoleRealOutputsOfVole oneBinCuckoo (testDerive 7) 1 1 o1 o1
      (V (failModBaseOT 4)) cS [0]) idCp ((19 / 28 : ℝ≥0) : ℝ≥0∞) ∧ ((19 / 28 : ℝ≥0) < 1) ∧
    MPC.TwoPartyNPROMAdvBound (circuitPSIVoleRealSenderOfVole oneBinCuckoo (testDerive 7) 1 1 o1 o1
        (V (idealBaseOTScheme 1 () ())))
      (circuitPSIFunctionalityComp (F := ZMod 7) oneBinCuckoo 1 (pure ())) 0
      (circuitPSIVoleFullSimSender (ID := Fin 1) (F := ZMod 7) (CSeed := Unit) ⟨1, 1⟩ 1 1 1 simR
        (pure ()) (pure ())) (CircuitPSIVoleValid oneBinCuckoo 1)
      (fun _ _ _ _ => 0 + circuitPSIVoleSenderBound (ZMod 7) oneBinCuckoo 0 1 1 o1 o1) ∧
    (0 + circuitPSIVoleSenderBound (ZMod 7) oneBinCuckoo 0 1 1 o1 o1 < 1) := by
  intro bd7 Hmat uD V simR o1 opS idOp cS idCp ro
  have hSD : ProbComp.eval (pure () : ProbComp Unit) = o1.seedDist := by
    simp [o1, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
  have hC : ∀ (s : List (Fin 1 × (Fin 1 → ZMod 7))) (r : List (Fin 1)),
      CircuitPSIVoleValid oneBinCuckoo 1 s r → oneBinCuckoo.seedDist.toOuterMeasure
        {θ | ¬ Set.InjOn (Function.uncurry (testDerive 7 θ))
          (Set.univ ×ˢ {x | x ∈ s.map Prod.fst ∨ x ∈ r})} ≤ 0 := fun _ _ _ => by simp [Set.InjOn]
  have hOp : OPPRF.rsOpprfCorrectBound 2 o1 o1 = ((1 / 7 : ℝ≥0) : ℝ≥0∞) := by
    simp [OPPRF.rsOpprfCorrectBound, o1, SeededLinearOKVS.ofVandermonde,
      SeededLinearOKVS.ofFailBound, ZMod.card]
  have hCp : circuitPSIVoleCorrectBound (ZMod 7) oneBinCuckoo 0 1 1 o1 o1 =
      ((3 / 7 : ℝ≥0) : ℝ≥0∞) := by
    simp only [circuitPSIVoleCorrectBound, circuitPSIHybridBound, OPPRF.rsOpprfCorrectBound,
      oneBinCuckoo, o1, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound, ZMod.card,
      show ¬ (1 + 1 : ℕ) ≤ 1 by decide, ↓reduceIte, zero_add, Nat.reduceAdd, Nat.reduceMul,
      show Nat.choose 1 2 = 0 by decide, show Nat.choose 2 2 = 1 by decide, Nat.cast_zero,
      ENNReal.zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat, ← ENNReal.coe_ofNat,
      ← ENNReal.coe_one, ← ENNReal.coe_div (by norm_num : (7 : ℝ≥0) ≠ 0)]
    exact_mod_cast (by norm_num : (1 : ℝ≥0) / 7 + 1 / 7 + 1 / 7 = 3 / 7)
  have hCpLt : circuitPSIVoleCorrectBound (ZMod 7) oneBinCuckoo 0 1 1 o1 o1 < 1 := by
    rw [hCp, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  refine ⟨by decide,
    (rsOpprf_revSilentVole_correct_closeTo bd7 _ testG2 _ _ Hmat uD o1 o1 opS ![0] (by decide)
      (by decide)).mono (le_of_eq (by simp [idealBaseOTScheme, hOp])),
    (rsOpprf_revSilentVole_correct_closeTo bd7 _ testG2 _ (failModBaseOT 4) Hmat uD o1 o1 opS ![0]
      (by decide) (by decide)).mono
      (le_of_eq (coe_add_eq hOp (by norm_num [idealBaseOTScheme, failModBaseOT]))),
    by simpa only [o1, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound, mul_zero,
        add_zero, min_eq_left zero_le_one, ENNReal.toNNReal_zero] using
      rsOpprf_revSilentVole_sender_marginal_privacy_nprom_bound_of_closeTo bd7 _ (fun _ => pure ())
        testG2 _ _ (fun _ => pure ()) Hmat uD idealOT_closeTo_zero idealOT_closeTo_zero
        (blockSumMatrix_lpn_closeTo_zero (ZMod 7) 1 1) o1 o1 (pure ()) (pure ()) hSD hSD opS ![0]
        (by decide),
    (circuitPSIVole_revSilentVole_correct_closeTo (nS := 1) (keyCollErr := 0) oneBinCuckoo
      (testDerive 7) o1 o1 bd7 _ testG2 _ _ Hmat uD cS [0] (oneBinCuckoo_valid cS rfl (by decide))
      (by simp [Set.InjOn])).mono (le_of_eq (by simp [idealBaseOTScheme, hCp])),
    (circuitPSIVole_revSilentVole_correct_closeTo (nS := 1) (keyCollErr := 0) oneBinCuckoo
      (testDerive 7) o1 o1 bd7 _ testG2 _ (failModBaseOT 4) Hmat uD cS [0]
      (oneBinCuckoo_valid cS rfl (by decide)) (by simp [Set.InjOn])).mono
      (le_of_eq (coe_add_eq hCp (by norm_num [idealBaseOTScheme, failModBaseOT]))), by norm_num,
    by simpa only [mul_zero, add_zero] using
      circuitPSIVole_revSilentVole_sender_nprom_bound_of_closeTo (nS := 1) oneBinCuckoo
        (testDerive 7) o1 o1 bd7 _ (fun _ => pure ()) testG2 _ _ (fun _ => pure ()) Hmat uD
        idealOT_closeTo_zero idealOT_closeTo_zero (blockSumMatrix_lpn_closeTo_zero (ZMod 7) 1 1)
        (pure ()) (pure ()) (pure ()) (by simp [oneBinCuckoo]) hSD hSD (fun _ _ => 0) hC,
    by
      have hfb : o1.failBound = 0 := by
        simp [o1, SeededLinearOKVS.ofVandermonde, SeededLinearOKVS.ofFailBound]
      rw [zero_add, circuitPSIVoleSenderBound, hfb, add_zero, min_eq_left hCpLt.le]
      exact (ENNReal.toNNReal_lt_toNNReal (ne_top_of_lt hCpLt) ENNReal.one_ne_top).mpr hCpLt⟩

/-- Negative witness for compressive statistical dual-LPN (`hLPN`): for `F = ZMod 7`, `t = 1`,
`dPprf = 1`, and `mBase = 4`, the image of `Hmat *ᵥ regularSparseVec α uBase` has at most
`2^1 * 7 = 14` vectors out of `7^4 = 2401`, forcing `εLPN ≥ 2387 / 2401` for every `Hmat` and
`uDist` (`¬ CloseTo ... εLPN` for every `εLPN < 2387 / 2401`). -/
example (Hmat : Matrix (Fin 4) (Fin (1 * 2 ^ 1)) (ZMod 7)) (uDist : ProbComp (Fin 1 → ZMod 7))
    {εLPN : ℝ≥0} (hε : εLPN < 2387 / 2401) :
    ¬ CloseTo
      ((PMF.uniformOfFintype (Fin 1 → BitString 1)).bind fun α =>
        (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase)
      (PMF.uniformOfFintype (Fin 4 → ZMod 7)) εLPN := by
  classical
  intro hClose
  let f : (Fin 1 → BitString 1) × (Fin 1 → ZMod 7) → (Fin 4 → ZMod 7) :=
    fun p => Hmat *ᵥ regularSparseVec p.1 p.2
  have h1 : ((PMF.uniformOfFintype (Fin 1 → BitString 1)).bind fun α =>
      (ProbComp.eval uDist).map fun uBase => Hmat *ᵥ regularSparseVec α uBase).toOuterMeasure
        (Set.range f) = 1 := by
    rw [PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_map_apply,
      show ∀ α, (fun uBase => Hmat *ᵥ regularSparseVec α uBase) ⁻¹' Set.range f = Set.univ from
        fun α => Set.eq_univ_of_forall fun uBase => ⟨(α, uBase), rfl⟩,
      (PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).mpr (Set.subset_univ _), mul_one]
    exact (PMF.uniformOfFintype (Fin 1 → BitString 1)).tsum_coe
  have hcard : (Finset.univ.filter (· ∈ Set.range f)).card ≤ 14 := by
    refine (Finset.card_le_card (t := Finset.univ.image f) fun y hy => ?_).trans
      (Finset.card_image_le.trans_eq ?_)
    · rcases (Finset.mem_filter.mp hy).2 with ⟨p, rfl⟩
      exact Finset.mem_image_of_mem f (Finset.mem_univ p)
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, BitString, Fintype.card_bool,
        ZMod.card, Finset.prod_const, Fintype.card_fin]
      decide
  have h2 : (PMF.uniformOfFintype (Fin 4 → ZMod 7)).toOuterMeasure (Set.range f) ≤
      ((14 / 2401 : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      show ∑ x : Fin 4 → ZMod 7,
          (Set.range f).indicator (PMF.uniformOfFintype (Fin 4 → ZMod 7)) x =
        ∑ _x ∈ Finset.univ.filter (· ∈ Set.range f),
          (Fintype.card (Fin 4 → ZMod 7) : ℝ≥0∞)⁻¹ by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ Set.range f <;> simp [hx, PMF.uniformOfFintype_apply],
      Finset.sum_const, nsmul_eq_mul,
      show Fintype.card (Fin 4 → ZMod 7) = 2401 by
        simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        decide,
      ENNReal.coe_div (by norm_num : (2401 : ℝ≥0) ≠ 0), div_eq_mul_inv, ENNReal.coe_ofNat,
      ENNReal.coe_ofNat]
    simpa only [Nat.cast_ofNat] using mul_le_mul_left ((Nat.cast_le (α := ℝ≥0∞)).mpr hcard) _
  have hbound : (1 : ℝ≥0∞) ≤ ((14 / 2401 + εLPN : ℝ≥0) : ℝ≥0∞) := by
    rw [← h1, ENNReal.coe_add]
    exact (hClose (Set.range f)).trans (add_le_add h2 le_rfl)
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe] at hbound
  have hsum : (14 / 2401 : ℝ≥0) + εLPN < 1 :=
    (add_lt_add_of_le_of_lt (le_refl (14 / 2401 : ℝ≥0)) hε).trans_eq
      (by norm_num : (14 / 2401 : ℝ≥0) + 2387 / 2401 = 1)
  exact not_lt_of_ge hbound hsum

end CslibFrontierTests.Crypto.SilentVOLEIntegration
