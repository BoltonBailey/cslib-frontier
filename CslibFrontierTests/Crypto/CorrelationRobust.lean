/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.DDHOT
import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Family
import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.MPC.IKNP.Family
import CslibFrontier.Crypto.Computational.CorrelationRobust.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.MPC.KOS15.Concrete
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# DDH-OT, IKNP, Correlation-Robustness, and KOS '15 Field-VOLE Tests

Consolidated concrete, encoding (`encGuessInput`, `encSimInput`, `encDDHOTReceiverViewWords`,
`encIKNPReceiverViewWords`), PPT environment witness, IKNP, correlation-robustness
counterexample, and KOS '15 consistency-check and concrete-security tests.
-/

set_option linter.privateModule false

section

section

namespace CslibFrontierTests.Crypto.DDHOT

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC

private theorem zmod5_card : Fintype.card (ZMod 5) = 5 := ZMod.card 5

private theorem zmod5_gen : ∀ y : ZMod 5, ∃ k : ZMod 5, k • (1 : ZMod 5) = y := by decide

-- Pointwise decryption check across all choices of σ, sender messages, and receiver mask in ZMod 5.
example : ∀ (σ : Bool) (m₀ m₁ b : ZMod 5),
    let c₀ : DDHOTSenderCoins 5 := ⟨2, 1, 3, 4, 2⟩
    let u := c₀.exponent • (1 : ZMod 5)
    let v := ddhOTReceiverMsg (1 : ZMod 5) σ b u
    let reply := ddhOTSenderReply (1 : ZMod 5) (m₀, m₁) c₀ v
    ddhOTReceiverOutput σ b reply = (if σ then m₁ else m₀) := by
  decide

-- Simultaneous recovery of both sender messages on the unchecked variant in ZMod 5.
example : ∀ (m₀ m₁ b₀ b₁ : ZMod 5),
    let c₀ : DDHOTSenderCoins 5 := ⟨2, 1, 3, 4, 2⟩
    let v := ddhOTAttackMsg (1 : ZMod 5) b₀ b₁
    let reply := ddhOTSenderReplyUnchecked (1 : ZMod 5) (m₀, m₁) c₀ v
    ddhOTAttackBothMessages b₀ b₁ reply = (m₀, m₁) := by
  decide

-- Correctness: in every run of the three-message DDH OT protocol over ZMod 5, the outputs equal
-- `otOutputs x`.
example (x : (i : Fin 2) → OTIn (ZMod 5) i)
    {r : ((i : Fin 2) → PartyView (OTIn (ZMod 5)) (DDHOTCoins 5) (ddhOTSchedule (ZMod 5)) i) ×
      ((i : Fin 2) → OTOut (ZMod 5) i)}
    (hr : r ∈ ((ddhOTProtocol (1 : ZMod 5) 5).evalWith noOracleWorld x).support) :
    r.2 = otOutputs x :=
  ddhOTProtocolWith_output_of_mem_support (1 : ZMod 5) 5 x hr

-- Perfect privacy against a corrupted sender over ZMod 5.
example (x : (i : Fin 2) → OTIn (ZMod 5) i) :
    ProbComp.eval (idealJoint (otFunctionality (ZMod 5)) {0}
        (ddhOTSenderSim (1 : ZMod 5) 5) x) =
      (ddhOTProtocol (1 : ZMod 5) 5).realJoint noOracleWorld {0} x :=
  idealJoint_ddhOT_sender (1 : ZMod 5) 5 x

-- Zero semi-honest advantage against a corrupted sender over ZMod 5.
example (x : (i : Fin 2) → OTIn (ZMod 5) i)
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (OTIn (ZMod 5)) (DDHOTCoins 5) (ddhOTSchedule (ZMod 5)) i) ×
      ((i : Fin 2) → OTOut (ZMod 5) i) → ProbComp Bool) :
    semiHonestAdvantage (ddhOTProtocol (1 : ZMod 5) 5) noOracleWorld
        (otFunctionality (ZMod 5)) {0} (ddhOTSenderSim (1 : ZMod 5) 5) x D = 0 :=
  semiHonestAdvantage_ddhOT_sender (1 : ZMod 5) 5 x D

-- Tight DDH reduction for a corrupted receiver over ZMod 5.
example (x : (i : Fin 2) → OTIn (ZMod 5) i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (ZMod 5)) (DDHOTCoins 5) (ddhOTSchedule (ZMod 5)) i) ×
      ((i : Fin 2) → OTOut (ZMod 5) i) → ProbComp Bool) :
    semiHonestAdvantage (ddhOTProtocol (1 : ZMod 5) 5) noOracleWorld
        (otFunctionality (ZMod 5)) {1} (ddhOTReceiverSim (1 : ZMod 5) 5) x D =
      ddhAdvantage 5 (1 : ZMod 5) (ddhOTReduction (1 : ZMod 5) 5 x D) :=
  semiHonestAdvantage_ddhOT_receiver_eq (1 : ZMod 5) 5 zmod5_gen x D

-- Unchecked malicious-receiver separation against any simulator choosing one query bit τ.
example (b₀ b₁ : ZMod 5) (S : ProbComp (Bool × (ZMod 5 → ProbComp (ZMod 5 × ZMod 5)))) :
    1 - (5 : ℝ)⁻¹ ≤
      (Game.advantage (ProbComp.eval (ddhOTUncheckedRealGame (1 : ZMod 5) 5 b₀ b₁))
        (ProbComp.eval (ddhOTUncheckedIdealGame S)) : ℝ) := by
  simpa [zmod5_card] using
    ddhOTUnchecked_malicious_receiver_advantage (1 : ZMod 5) 5 b₀ b₁ S

end CslibFrontierTests.Crypto.DDHOT

end

section

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal

namespace CslibFrontierTests.Crypto.DDHOTFamily

-- The encoded words of a guessing-stage input: the unary security parameter, the group
-- parameters, the state, the word of the corrupted receiver's view and the word of the outputs,
-- all but the last framed.
example (F : PrimeOrderGroupFamily) (y : GuessInput F.ddhOTProbFamily {1}) :
    encGuessInput F.ddhOTEncoding y =
      encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
        (y.secParam, y.desc, y.state,
          F.ddhOTEncoding.view.encCoalition y.secParam y.desc {1} y.views,
          F.ddhOTEncoding.output.encAll y.secParam y.desc y.outputs) :=
  encGuessInput_apply _ y

-- Distinct raw coin bit strings (`[]` vs `[false]`) with identical `ZMod (F.order d)` residue `0`
-- remain distinct in `PartyView` and under `ddhOTEncoding.view`.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (u : F.Carrier d)
    (reply : (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d)) :
    (BitString.binaryValue ([] : List Bool) : ZMod (F.order d)) =
      (BitString.binaryValue [false] : ZMod (F.order d)) ∧
    F.ddhOTEncoding.view.enc 1
      (F.ddhOTEncoding.view.rep n d 1
        (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) false [] u reply)) ≠
    F.ddhOTEncoding.view.enc 1
      (F.ddhOTEncoding.view.rep n d 1
        (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) false [false] u reply)) := by
  refine ⟨rfl, fun h => ?_⟩
  have hv := (F.ddhOTEncoding.view.rep n d 1).injective
    ((F.ddhOTEncoding.view.enc 1).injective h)
  cases hv

/-- The inputs of the environment below: the messages `0` and `g` and the choice bit `false`. -/
noncomputable def constantInputs (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (i : Fin 2) → OTIn (F.Carrier d) i :=
  fun i => Fin.cases (motive := fun i => OTIn (F.Carrier d) i) (0, F.generator d) (fun _ => false) i

/-- A receiver-corrupting environment for `ddhOTProbFamily` that sends the messages `0` and `g`
with choice bit `false`, and always guesses `true`. -/
noncomputable def constantProbEnvironment (F : PrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} :
    Environment F.ddhOTProbFamily setup {1} where
  choose _ d _ := pure ⟨constantInputs F d, []⟩
  guess _ _ _ _ := pure true

-- The class of PPT environments for `ddhOTProbFamily` is not empty.
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) :
    (constantProbEnvironment F (setup := setup)).IsPPT F.ddhOTEncoding where
  choose := by
    refine (isPPTOn_encSupportedDesc_of_total (ComputableInPolyTime.isPPTOn
      (f := fun p : ℕ × F.Desc =>
        ((fun i => F.ddhOTEncoding.input.rep p.1 p.2 i (constantInputs F p.2 i)), ([] : List Bool)))
      ((ComputableInPolyTime.dpi fun i => ?_).prod (.const [])))).congr fun _ => rfl
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i
    · exact (computableInPolyTime_encode_zero (d := fun p : ℕ × F.Desc => p.2) (by fun_prop)).prod
        (computableInPolyTime_encode_generator (d := fun p : ℕ × F.Desc => p.2) (by fun_prop))
    · exact ComputableInPolyTime.const false
  guess := (ComputableInPolyTime.const true).isPPTOn

end CslibFrontierTests.Crypto.DDHOTFamily

end

section

namespace CslibFrontierTests.Crypto.IKNP

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability

/- ### Correlation robustness -/

/-- The constant family on one query. -/
def constHash : Fin 1 → BitString 1 → Bool := fun _ _ => false

/-- The test that accepts when the output is `true`. -/
def outputTest : CorrelationRobust.Adversary 1 (BitString 1) Bool := fun p => pure (p.2 0)

-- The constant family is distinguishable from uniform: the advantage is `1 / 2`.
example : CorrelationRobust.advantage constHash outputTest ≠ 0 := by
  have hreal : CorrelationRobust.realGame constHash outputTest = PMF.pure false := by
    simp only [CorrelationRobust.realGame, constHash, outputTest, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const]
  have hideal : CorrelationRobust.idealGame outputTest = PMF.uniformOfFintype Bool := by
    simp only [CorrelationRobust.idealGame, outputTest, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_const]
    exact (PMF.bind_pure_comp _ _).trans
      (Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool))
  rw [CorrelationRobust.advantage, hreal, hideal, ne_eq, Game.advantage_pure_false_left]
  simp [Game.succProbability, ENNReal.toNNReal_eq_zero_iff]

/- ### The protocol's algebra -/

-- The sender's row on the receiver's choice is the receiver's row.
example : ∀ (r : Fin 1 → Bool) (T : Fin 1 → BitString 1) (s : BitString 1) (b : Bool),
    (if b then iknpRows (fun i => iknpColumns r T i (s i)) 0 + s
      else iknpRows (fun i => iknpColumns r T i (s i)) 0) =
      if b = r 0 then T 0 else T 0 + s := by
  decide

-- The receiver unmasks its chosen value, by computation on every input and coin.
example : ∀ (X : Fin 1 → Bool → BitString 1) (r : Fin 1 → Bool) (T : Fin 1 → BitString 1)
    (s : BitString 1),
    iknpMasked (fun _ t => t) X s (fun i => iknpColumns r T i (s i)) 0 (r 0) - T 0 =
      X 0 (r 0) := by
  decide

/- ### The theorems at concrete parameters -/

/-- A toy hash from `2`-bit rows to `3`-bit values; it is not correlation robust. -/
def toyHash : Fin 4 → BitString 2 → BitString 3 := fun j t i => t 0 && (decide (i = 0) || j = 1)

-- Correctness: four transfers of `3`-bit values from two base transfers of `4`-bit strings.
example (x : (i : Fin 2) → (batchOTSpec 4 (BitString 3)).Query () i)
    {res : ((i : Fin 2) → PartyView ((batchOTSpec 4 (BitString 3)).Query ()) (IKNPCoins 2 4)
        (iknpSchedule 2 4 (BitString 3)) i) ×
      ((i : Fin 2) → (batchOTSpec 4 (BitString 3)).Answer () i)}
    (hres : res ∈ ((iknpProtocol toyHash).evalWith (batchOTWorld 2 (BitString 4)) x).support) :
    res.2 = batchOTAnswer x :=
  iknp_output_of_mem_support toyHash x hres

-- A corrupted sender has advantage zero, whatever the hash.
example (x : (i : Fin 2) → (batchOTSpec 4 (BitString 3)).Query () i)
    (D : ((i : ({0} : Finset (Fin 2))) → PartyView ((batchOTSpec 4 (BitString 3)).Query ())
        (IKNPCoins 2 4) (iknpSchedule 2 4 (BitString 3)) i) ×
      ((i : Fin 2) → (batchOTSpec 4 (BitString 3)).Answer () i) → ProbComp Bool) :
    semiHonestAdvantage (iknpProtocol toyHash) (batchOTWorld 2 (BitString 4))
      (batchOTFunctionality 4 (BitString 3)) {0} (iknpSenderSim 2 4 (BitString 3)) x D = 0 :=
  semiHonestAdvantage_iknp_sender toyHash x D

-- A bound `ε` on the correlation-robustness advantage of every test bounds a corrupted receiver's
-- advantage by `ε`.
example (x : (i : Fin 2) → (batchOTSpec 4 (BitString 3)).Query () i)
    (D : ((i : ({1} : Finset (Fin 2))) → PartyView ((batchOTSpec 4 (BitString 3)).Query ())
        (IKNPCoins 2 4) (iknpSchedule 2 4 (BitString 3)) i) ×
      ((i : Fin 2) → (batchOTSpec 4 (BitString 3)).Answer () i) → ProbComp Bool)
    (ε : NNReal) (hε : ∀ A, CorrelationRobust.advantage toyHash A ≤ ε) :
    semiHonestAdvantage (iknpProtocol toyHash) (batchOTWorld 2 (BitString 4))
      (batchOTFunctionality 4 (BitString 3)) {1} (iknpReceiverSim toyHash) x D ≤ ε :=
  (semiHonestAdvantage_iknp_receiver toyHash x D).trans_le (hε _)

end CslibFrontierTests.Crypto.IKNP

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.CorrelationRobust

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-- The constant hash: every word hashes to `false`. -/
def constHash : List Bool → Bool := fun _ => false

/-- One query at every level. -/
abbrev oneQuery : ℕ → ℕ := fun _ => 1

theorem oneQuery_polynomiallyBounded : PolynomiallyBounded oneQuery :=
  ⟨0, Filter.Eventually.of_forall fun _ => le_rfl⟩

/-- Accept when the first output bit is `false`. -/
noncomputable def firstBitZero : CorrelationRobust.Distinguisher oneQuery :=
  fun _ p => pure !(p.2 0)

theorem firstBitZero_isPPT : firstBitZero.IsPPT := by
  have hout : ComputableInPolyTime
      (fun x : CorrelationRobust.Input oneQuery => encBitString (oneQuery x.level) x.outputs)
      (CorrelationRobust.encInput oneQuery) encBits :=
    CorrelationRobust.encInput_outputs_polyTime oneQuery .id'
  have hbit : ComputableInPolyTime
      (fun x : CorrelationRobust.Input oneQuery =>
        !((encBitString (oneQuery x.level) x.outputs).headD true))
      (CorrelationRobust.encInput oneQuery) encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) true).comp hout)
  refine hbit.isPPTOn.congr fun x => ?_
  simp [firstBitZero, List.ofFn_succ]

/-- Against the constant hash `firstBitZero` always accepts. -/
theorem realGame_firstBitZero (k : ℕ) :
    CorrelationRobust.realGame (CorrelationRobust.atLevel constHash k (oneQuery k))
      (firstBitZero k) = PMF.pure true := by
  simp only [CorrelationRobust.realGame, CorrelationRobust.atLevel, constHash, firstBitZero,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, Bool.not_false, PMF.bind_const]

/-- Against uniform output bits `firstBitZero` accepts with probability `1 / 2`. -/
theorem idealGame_firstBitZero (k : ℕ) :
    CorrelationRobust.idealGame (firstBitZero k) = PMF.uniformOfFintype Bool := by
  have hbit : (PMF.uniformOfFintype (BitString (oneQuery k))).map (fun u => u 0) =
      PMF.uniformOfFintype Bool := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
    ext b
    cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [CorrelationRobust.idealGame, firstBitZero, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_const]
  rw [← hnot, ← hbit, PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- **The constant hash is not correlation robust**: with one query per level, `firstBitZero` is
PPT and its advantage is `1 / 2` at every level. -/
theorem not_correlationRobust_constHash : ¬ CorrelationRobust constHash := by
  intro h
  have hneg := h.secure oneQuery oneQuery_polynomiallyBounded firstBitZero firstBitZero_isPPT
  simp only [realGame_firstBitZero, idealGame_firstBitZero] at hneg
  refine not_negligible_const ?_ hneg
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- External-module unfolding witnesses evaluating `bruteForceAdversary`,
`bruteForceDistinguisher`, and `shiftCoherentDistinguisher` on concrete `(t, u)` pairs. -/
example :
    CorrelationRobust.bruteForceAdversary (CorrelationRobust.atLevel constHash 1 1)
      (fun _ _ => false, fun _ => false) = pure true ∧
    CorrelationRobust.bruteForceAdversary (CorrelationRobust.atLevel constHash 1 1)
      (fun _ _ => false, fun _ => true) = pure false := by
  constructor
  · simp [CorrelationRobust.bruteForceAdversary, CorrelationRobust.atLevel, constHash]
  · simp [CorrelationRobust.bruteForceAdversary, CorrelationRobust.atLevel, constHash, funext_iff]

example :
    CorrelationRobust.bruteForceDistinguisher constHash oneQuery 1
      (fun _ _ => false, fun _ => false) = pure true ∧
    CorrelationRobust.bruteForceDistinguisher constHash oneQuery 1
      (fun _ _ => false, fun _ => true) = pure false :=
  ⟨congrArg pure (by decide), congrArg pure (by decide)⟩

example :
    CorrelationRobust.shiftCoherentDistinguisher constHash (fun _ => 2) 1
      (fun _ _ => false, ![true, true]) = pure true ∧
    CorrelationRobust.shiftCoherentDistinguisher constHash (fun _ => 2) 1
      (fun _ _ => false, ![true, false]) = pure false :=
  ⟨congrArg pure (by decide), congrArg pure (by decide)⟩

end CslibFrontierTests.Crypto.CorrelationRobust

end

end

section

namespace CslibFrontierTests.Crypto.KOS15

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability

/- ### 1. Positive non-vacuous subfield-VOLE checks over `BinaryField 2` (`GF(4)`, `3 / 4 < 1`) -/

example :
    let h2ne0 : (2 : ℕ) ≠ 0 := by decide
    let α : BinaryField 2 := (BinaryField.equivFin h2ne0).symm 2
    let T_main : Fin 2 → Fin 2 → Bool := ![ ![true, false], ![false, true] ]
    let T_pad : Fin 2 → BinaryField 2 := ![1, α]
    let r : Fin 2 → Bool := ![true, false]
    let x_pad : BinaryField 2 := α
    let Δ : Fin 2 → Bool := ![true, false]
    let χ : Fin 2 → BinaryField 2 := ![1, α]
    let X : Fin 2 → Bool → BinaryField 2 :=
      fun j b => if j = 0 then (if b then α else 1) else (if b then 1 else 0)
    let H : Fin 2 → (Fin 2 → BinaryField 2) → BinaryField 2 := fun _ v => v 0 + v 1
    let T := kos15SubfieldCols T_main T_pad
    let Q_honest := kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r j)
      T_pad (fun i => T_pad i + x_pad)
    let U_mal : Fin 2 → Fin 2 → Bool :=
      ![fun j => T_main 0 j ^^ ![true, false] j, fun j => T_main 1 j ^^ ![false, false] j]
    let d_mal := kos15ColDiff T_main U_mal T_pad T_pad
    let advChi : (Fin 2 → Fin 3 → BinaryField 2) → (Fin 2 → BinaryField 2) :=
      fun Q => ![Q 0 0, Q 1 1]
    (kos15Check Δ Q_honest χ (kos15LinComb χ (Fin.snoc (kos15BitVec r) x_pad))
        (kos15CheckTags χ T) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q_honest) = ![α, 0]) ∧
    ((PMF.uniformOfFintype (Fin 2 → Bool)).toOuterMeasure
        {Δ' | kos15Check Δ' (kos15SenderMatrix Δ' T_main U_mal T_pad T_pad)
          ![1, 0] 0 ![0, 0]}).toReal ≤ (2 : ℝ) ^ (-(1 : ℤ)) ∧
    ((PMF.uniformOfFintype (Fin 2 → BinaryField 2)).toOuterMeasure
        {χ' | ∃ x_check, 0 ∉ kos15BadCols d_mal χ' x_check ∧
          1 ∉ kos15BadCols d_mal χ' x_check}).toReal = (4 : ℝ)⁻¹ ∧
    (∀ advX : (Fin 2 → BinaryField 2) → BinaryField 2,
      ((PMF.uniformOfFintype (Fin 2 → BinaryField 2)).toOuterMeasure
          {χ' | kos15Check ![true, true] (kos15SenderMatrix ![true, true] T_main U_mal T_pad T_pad)
            χ' (advX χ') (kos15CheckTags χ' T)}).toReal ≤ (4 : ℝ)⁻¹) ∧
    (∀ (advX : (Fin 2 → BinaryField 2) → BinaryField 2)
       (advT : (Fin 2 → BinaryField 2) → Fin 2 → BinaryField 2),
      ((PMF.uniformOfFintype ((Fin 2 → Bool) × (Fin 2 → BinaryField 2))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 T_main U_mal T_pad T_pad)
            p.2 (advX p.2) (advT p.2)}).toReal ≤
        (1 : ℝ) / 4 + (2 : ℝ) ^ (-(1 : ℤ)) ∧
        (1 : ℝ) / 4 + (2 : ℝ) ^ (-(1 : ℤ)) < 1) ∧
    kos15SubfieldVOLERealSenderCheckView r Δ advChi =
      kos15SubfieldVOLEMaliciousSenderCheckSim Δ advChi := by
  intro h2ne0 α T_main T_pad r x_pad Δ χ X H T Q_honest U_mal d_mal advChi
  have hcard : Fintype.card (BinaryField 2) = 4 := BinaryField.card h2ne0
  have hd0 : (fun j : Fin 2 => d_mal 0 j.castSucc) = kos15BitVec ![true, false] :=
    (kos15ColDiff_main_eq_bitVec_xor T_main U_mal T_pad T_pad 0).trans
      (congrArg kos15BitVec (by decide))
  have hd1 : (fun j : Fin 2 => d_mal 1 j.castSucc) = kos15BitVec ![false, false] :=
    (kos15ColDiff_main_eq_bitVec_xor T_main U_mal T_pad T_pad 1).trans
      (congrArg kos15BitVec (by decide))
  have hne01 : d_mal 0 (0 : Fin 2).castSucc ≠ d_mal 1 (0 : Fin 2).castSucc := by
    rw [congrFun hd0 0, congrFun hd1 0]
    simp [kos15BitVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, kos15SubfieldVOLE_maliciousSender_checkView_eq r Δ advChi⟩
  · obtain ⟨hchk, _, hout⟩ := kos15SubfieldVOLE_correct H X r x_pad T_main T_pad Δ χ
    refine ⟨hchk, ?_⟩
    rw [hout]
    funext j
    fin_cases j <;> rfl
  · have h0mem : (0 : Fin 2) ∈ kos15BadCols d_mal ![1, 0] (0 : BinaryField 2) := by
      have h0 : d_mal 0 (Fin.castSucc 0) = 1 := by
        simpa [kos15BitVec] using congrFun hd0 0
      have hpad : d_mal 0 (Fin.last 2) = 0 := by
        change kos15SubfieldCols U_mal T_pad 0 (Fin.last 2) -
          kos15SubfieldCols T_main T_pad 0 (Fin.last 2) = 0
        simp only [kos15SubfieldCols, Fin.snoc_last, sub_self]
      simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, kos15LinComb,
        hpad, zero_add, Fin.sum_univ_two]
      rw [h0]
      simp
    have h1le : 1 ≤ (kos15BadCols d_mal ![1, 0] (0 : BinaryField 2)).card :=
      Finset.one_le_card.mpr ⟨0, h0mem⟩
    exact (kos15SubfieldVOLE_selectiveFailure_bound T_main U_mal T_pad T_pad ![1, 0]
      (0 : BinaryField 2) ![0, 0]).trans
      (zpow_le_zpow_right₀ (by norm_num) (Int.neg_le_neg (Nat.cast_le.mpr h1le)))
  · simpa [hcard] using kos15SubfieldVOLE_inconsistent_columns_prob_eq (d := d_mal) hne01
  · intro advX
    simpa [hcard] using kos15SubfieldVOLE_maliciousReceiver_soundness_honestTCheck
      (T_main := T_main) (U_main := U_mal) (T_pad := T_pad) (U_pad := T_pad)
      (Δ := ![true, true]) (i₁ := 0) (i₂ := 1) (j₀ := 0) rfl rfl hne01 advX
  · intro advX advT
    let r_ref : Fin 2 → Bool := ![true, false]
    let S : Finset (Fin 2) := {1}
    have hS_ne : ∀ i ∈ S, ∃ j : Fin 2, d_mal i j.castSucc ≠ kos15BitVec r_ref j := by
      intro i hi
      simp only [S, Finset.mem_singleton] at hi
      subst hi
      exact ⟨0, by simpa [r_ref, kos15BitVec] using (congrFun hd1 0).trans_ne zero_ne_one⟩
    have hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin 2 =>
        ∀ j : Fin 2, d_mal i j.castSucc = kos15BitVec r_ref j).card := by
      have h0mem : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 =>
          ∀ j : Fin 2, d_mal i j.castSucc = kos15BitVec r_ref j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun j => congrFun hd0 j
      simpa [S] using Finset.card_pos.mpr ⟨0, h0mem⟩
    refine ⟨?_, by norm_num⟩
    simpa [S, hcard] using
      kos15SubfieldVOLE_maliciousReceiver_soundness r_ref S hS_ne hS_maj advX advT

/- ### 2. Universal-disagreement witness over `BinaryField 3` (`GF(8)`, `κ = 3, w = 2`, `< 1`) -/

example :
    let T_main : Fin 3 → Fin 2 → Bool := fun _ _ => false
    let U_main : Fin 3 → Fin 2 → Bool := ![ ![false, false], ![true, false], ![false, true] ]
    let Z_pad : Fin 3 → BinaryField 3 := 0
    ∀ (advX : (Fin 2 → BinaryField 3) → BinaryField 3)
      (advT : (Fin 2 → BinaryField 3) → Fin 3 → BinaryField 3),
      ((PMF.uniformOfFintype ((Fin 3 → Bool) × (Fin 2 → BinaryField 3))).toOuterMeasure
          {p | kos15Check p.1 (kos15SenderMatrix p.1 T_main U_main Z_pad Z_pad)
            p.2 (advX p.2) (advT p.2)}).toReal ≤
        (2 : ℝ) / 8 + (2 : ℝ) ^ (-(2 : ℤ)) ∧
      (2 : ℝ) / 8 + (2 : ℝ) ^ (-(2 : ℤ)) < 1 := by
  intro T_main U_main Z_pad advX advT
  have hcard : Fintype.card (BinaryField 3) = 8 := BinaryField.card (by decide)
  have hdis : ∀ r_ref : Fin 2 → Bool,
      2 ≤ (Finset.univ.filter fun i : Fin 3 =>
        ∃ j : Fin 2,
          kos15ColDiff T_main U_main Z_pad Z_pad i j.castSucc ≠ kos15BitVec r_ref j).card := by
    intro r_ref
    have hle1 : (Finset.univ.filter fun i : Fin 3 =>
        ∀ j : Fin 2,
          kos15ColDiff T_main U_main Z_pad Z_pad i j.castSucc = kos15BitVec r_ref j).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi k hk => ?_
      have hrow (idx : Fin 3) (j : Fin 2) :
          kos15ColDiff T_main U_main Z_pad Z_pad idx j.castSucc = kos15BitVec (U_main idx) j := by
        simpa [T_main] using
          congrFun (kos15ColDiff_main_eq_bitVec_xor T_main U_main Z_pad Z_pad idx) j
      have heq0 : kos15BitVec (U_main i) 0 = (kos15BitVec (U_main k) 0 : BinaryField 3) := by
        rw [← hrow i 0, ← hrow k 0, (Finset.mem_filter.mp hi).2 0, (Finset.mem_filter.mp hk).2 0]
      have heq1 : kos15BitVec (U_main i) 1 = (kos15BitVec (U_main k) 1 : BinaryField 3) := by
        rw [← hrow i 1, ← hrow k 1, (Finset.mem_filter.mp hi).2 1, (Finset.mem_filter.mp hk).2 1]
      fin_cases i <;> fin_cases k <;> simp [U_main, kos15BitVec] at heq0 heq1 <;> rfl
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (p := fun i : Fin 3 =>
        ∀ j : Fin 2, kos15ColDiff T_main U_main Z_pad Z_pad i j.castSucc = kos15BitVec r_ref j)
    have hneg :
        (Finset.univ.filter fun i : Fin 3 =>
          ¬ ∀ j : Fin 2,
            kos15ColDiff T_main U_main Z_pad Z_pad i j.castSucc = kos15BitVec r_ref j) =
        (Finset.univ.filter fun i : Fin 3 =>
          ∃ j : Fin 2,
            kos15ColDiff T_main U_main Z_pad Z_pad i j.castSucc ≠ kos15BitVec r_ref j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  refine ⟨?_, by norm_num⟩
  simpa [hcard] using
    kos15SubfieldVOLE_maliciousReceiver_soundness_of_forall_disagree (w := 2) hdis advX advT

/- ### 3. Binary-extension soundness witness over `GaloisField 2 3` (`|F| = 8`) & VOLE validity -/

example :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let T_main : Fin 2 → Fin 2 → Bool := fun _ _ => false
    let U_main : Fin 2 → Fin 2 → Bool := ![ ![false, false], ![true, false] ]
    let Z_pad : Fin 2 → GaloisField 2 3 := 0
    (kos15ColumnVOLE ![true, false] T_main U_main Z_pad Z_pad 0).Valid ∧
    ∀ advX : (Fin 2 → GaloisField 2 3) → GaloisField 2 3,
      ((PMF.uniformOfFintype (Fin 2 → GaloisField 2 3)).toOuterMeasure
          {χ | kos15Check ![true, true] (kos15SenderMatrix ![true, true] T_main U_main Z_pad Z_pad)
            χ (advX χ) (kos15CheckTags χ (kos15SubfieldCols T_main Z_pad))}).toReal ≤
        (8 : ℝ)⁻¹ := by
  intro _ _ T_main U_main Z_pad
  refine ⟨kos15ColumnVOLE_valid ![true, false] T_main U_main Z_pad Z_pad 0, fun advX => ?_⟩
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card]
    simpa using GaloisField.card 2 3 (by decide)
  have hne : kos15ColDiff T_main U_main Z_pad Z_pad 0 (0 : Fin 2).castSucc ≠
      kos15ColDiff T_main U_main Z_pad Z_pad 1 (0 : Fin 2).castSucc := by
    simp [kos15ColDiff, kos15SubfieldCols, kos15BitVec, T_main, U_main]
  simpa [hcard] using
    kos15SubfieldVOLE_maliciousReceiver_soundness_honestTCheck
      (T_main := T_main) (U_main := U_main) (T_pad := Z_pad) (U_pad := Z_pad)
      (Δ := ![true, true]) (i₁ := 0) (i₂ := 1) (j₀ := 0) rfl rfl hne advX

/- ### 4. Negative check, non-Boolean choice bypass prevention, and `[CharP F 2]` boundary -/

example :
    let h2ne0 : (2 : ℕ) ≠ 0 := by decide
    let α : BinaryField 2 := (BinaryField.equivFin h2ne0).symm 2
    let T_main : Fin 2 → Fin 2 → Bool := fun _ _ => false
    let U_mal : Fin 2 → Fin 2 → Bool := ![ ![false, false], ![true, false] ]
    let Z_pad : Fin 2 → BinaryField 2 := 0
    (∀ x_check : BinaryField 2,
      ¬ kos15Check ![true, true] (kos15SenderMatrix ![true, true] T_main U_mal Z_pad Z_pad)
          ![1, 0] x_check (kos15CheckTags ![1, 0] (kos15SubfieldCols T_main Z_pad))) ∧
    (∀ (Tm Um : Fin 2 → Fin 1 → Bool) (Tp Up : Fin 2 → BinaryField 2) (i : Fin 2),
      (fun j : Fin 1 => kos15ColDiff Tm Um Tp Up i j.castSucc) =
        kos15BitVec (fun j => Um i j ^^ Tm i j) ∧
      kos15ColDiff Tm Um Tp Up i (0 : Fin 1).castSucc ≠ α) := by
  intro h2ne0 α T_main U_mal Z_pad
  have hvalα : (BinaryField.equivFin h2ne0 α).val = 2 := by
    simp [α]
  have hα0 : α ≠ 0 := by
    intro h
    have hval0 : (BinaryField.equivFin h2ne0 0).val = 0 := by
      simpa [polyOfCode_zero] using
        BinaryField.val_equivFin_mk_polyOfCode h2ne0 (c := 0) (by decide)
    exact absurd ((h ▸ hvalα).symm.trans hval0) (by decide)
  have hα1 : α ≠ 1 := by
    intro h
    have hval1 : (BinaryField.equivFin h2ne0 1).val = 1 := by
      simpa [polyOfCode_one] using
        BinaryField.val_equivFin_mk_polyOfCode h2ne0 (c := 1) (by decide)
    exact absurd ((h ▸ hvalα).symm.trans hval1) (by decide)
  refine ⟨fun x_check hchk => ?_, fun Tm Um Tp Up i => ⟨
    kos15ColDiff_main_eq_bitVec_xor Tm Um Tp Up i, ?_⟩⟩
  · have h0 := hchk 0
    have h1 := hchk 1
    simp only [kos15CheckTags, kos15SenderMatrix, kos15LinComb, Fin.sum_univ_two, T_main, U_mal,
      Z_pad] at h0 h1
    have heq := h1.trans h0.symm
    simp only [kos15SubfieldCols, kos15BitVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, Fin.snoc_last,
      Fin.snoc_castSucc, mul_zero, mul_one, add_zero, zero_add] at heq
    exact one_ne_zero heq
  · rw [congrFun (kos15ColDiff_main_eq_bitVec_xor Tm Um Tp Up i) 0]
    cases hU : Um i 0 <;> cases hT : Tm i 0 <;> simp [kos15BitVec, hU, hT, hα0.symm, hα1.symm]

-- Over `ZMod 5` (`CharP ≠ 2`), binary rows `T_main = true, U_main = false` yield difference
-- `4 ≠ kos15BitVec (false ^^ true)`, and an untyped non-binary `x_raw = fun _ => 3` passes raw
-- `kos15Check` while shifting `kos15Masked` to `3 • Δ` and `2 • Δ` outside `{0, +Δ, -Δ}`.
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Tm5 : Fin 1 → Fin 1 → Bool := fun _ _ => true
    let Um5 : Fin 1 → Fin 1 → Bool := fun _ _ => false
    let U_raw : Fin 1 → Fin 2 → ZMod 5 := fun _ => Fin.snoc (fun _ => (3 : ZMod 5)) 0
    let Δ1 : Fin 1 → Bool := fun _ => true
    kos15ColDiff Tm5 Um5 (0 : Fin 1 → ZMod 5) 0 0 (0 : Fin 1).castSucc = (4 : ZMod 5) ∧
    kos15ColDiff Tm5 Um5 (0 : Fin 1 → ZMod 5) 0 0 (0 : Fin 1).castSucc ≠
      kos15BitVec (fun j => Um5 0 j ^^ Tm5 0 j) 0 ∧
    (∀ (Δ : Fin 1 → Bool) (χ : Fin 1 → ZMod 5),
      kos15Check Δ (fun i => if Δ i then U_raw i else 0) χ
        (kos15LinComb χ (Fin.snoc (fun _ => (3 : ZMod 5)) 0)) 0) ∧
    ¬ (∀ x_ref : Fin 1 → ZMod 5,
      1 ≤ (Finset.univ.filter fun i : Fin 1 =>
        ∃ j : Fin 1, U_raw i j.castSucc ≠ x_ref j).card) ∧
    kos15MainRow U_raw 0 ∉
      ({0, kos15BitVec Δ1, -kos15BitVec Δ1} : Set (Fin 1 → ZMod 5)) ∧
    (kos15MainRow U_raw 0 - kos15BitVec Δ1) ∉
      ({0, kos15BitVec Δ1, -kos15BitVec Δ1} : Set (Fin 1 → ZMod 5)) := by
  intro _ Tm5 Um5 U_raw Δ1
  refine ⟨by decide, by decide, fun Δ χ i => ?_, ?_, ?_, ?_⟩
  · cases hΔ : Δ i <;> simp [kos15CheckTags, kos15LinComb, U_raw, hΔ]
  · intro hall
    have h3 := hall (fun _ => (3 : ZMod 5))
    revert h3
    decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, funext_iff]
    decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, funext_iff]
    decide

/-! ### 5. Concrete-security bounds, parameter regimes, and separations (`MPC.KOS15.Concrete`) -/

section Concrete

open scoped NNReal

example :
    1 ≤ kos15SoundnessError 4 (Fintype.card (ZMod 2)) ∧
      kos15SoundnessError 1 (Fintype.card (BinaryField 2)) < 1 := by
  have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have h4 : Fintype.card (BinaryField 2) = 4 := BinaryField.card (by decide)
  refine ⟨?_, ?_⟩
  · rw [h2]
    exact kos15SoundnessError_ge_one_of_card_le_two 4 (by decide) (by decide)
  · rw [h4]
    exact (kos15SoundnessError_lt_one_iff 1 (by decide)).mpr (by decide)

example :
    kos15SoundnessError 129 (2 ^ 137) ≤ ((2 : ℝ≥0)⁻¹) ^ 128 := by
  refine kos15SoundnessError_le_inv_two_pow (σ := 128) (w := 129) (q := 2 ^ 137) (by decide) ?_
  calc 129 * 2 ^ (128 + 1) ≤ 2 ^ 8 * 2 ^ 129 := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ 137 := by rw [← pow_add]

example :
    let m : ℕ → ℕ := fun _ => 3
    let κ : ℕ → ℕ := fun _ => 4
    let w : ℕ → ℕ := fun _ => 2
    let F : ℕ → Type := fun _ => BinaryField 2
    Game.SuccWithin (kos15SelectiveFailureGame m κ w F) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 : ℝ≥0) / 4) ∧
      Game.succProbability
          (kos15SelectiveFailureGame m κ w F (kos15SelectiveFailureTightAdv m κ w F) 0) =
        1 / 4 := by
  intro m κ w F
  have hsucc : Game.SuccWithin (kos15SelectiveFailureGame m κ w F)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 4) := by
    have h0 := kos15SubfieldVOLE_selectiveFailure_succWithin m κ w F (fun _ (_ : Unit) _ => True)
    simpa [w, (by norm_num : ((2 : ℝ≥0)⁻¹) ^ 2 = (1 : ℝ≥0) / 4)] using h0
  have htight : Game.succProbability
      (kos15SelectiveFailureGame m κ w F (kos15SelectiveFailureTightAdv m κ w F) 0) = 1 / 4 := by
    simpa [w, (by norm_num : ((2 : ℝ≥0)⁻¹) ^ 2 = (1 : ℝ≥0) / 4)] using
      succProbability_kos15SelectiveFailureGame_tight m κ w F (n := 0) (by decide)
  exact ⟨hsucc, htight⟩

example :
    Game.Indistinguishable
      (kos15SelectiveFailureGame (fun _ => 2) (fun n => n) (fun n => n) (fun _ => BinaryField 2))
      (fun _ _ => PMF.pure false)
      (fun _ => True) :=
  kos15SubfieldVOLE_selectiveFailure_indistinguishable (c := 1) (by decide)
    (Filter.Eventually.of_forall fun _ => by simp)

example :
    let m : ℕ → ℕ := fun _ => 3
    let κ : ℕ → ℕ := fun _ => 4
    let w : ℕ → ℕ := fun _ => 1
    let F : ℕ → Type := fun _ => BinaryField 2
    Game.SuccWithin (kos15SubfieldVOLEMaliciousReceiverGame m κ w F) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (3 : ℝ≥0) / 4) ∧
      Game.succProbability
          (kos15SubfieldVOLEMaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) 0) =
        (5 : ℝ≥0) / 8 ∧
      Game.succProbability
          (kos15SubfieldVOLEZeroChallengeGame m κ w F (kos15MultiColCheatAdv m κ w F) 0) = 1 := by
  intro m κ w F
  have hcard : Fintype.card (BinaryField 2) = 4 := BinaryField.card (by decide)
  have hbound : Game.SuccWithin (kos15SubfieldVOLEMaliciousReceiverGame m κ w F)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0) / 4) := by
    have h0 := kos15SubfieldVOLE_maliciousReceiver_succWithin m κ w F (fun _ (_ : Unit) _ => True)
    have herr : kos15SoundnessError 1 (Fintype.card (BinaryField 2)) = (3 : ℝ≥0) / 4 := by
      rw [hcard, kos15SoundnessError, ← NNReal.coe_inj]
      push_cast
      norm_num
    intro n _ A hA
    exact (h0 n () A hA).trans_eq herr
  have hcheat : Game.succProbability
      (kos15SubfieldVOLEMaliciousReceiverGame m κ w F (kos15MultiColCheatAdv m κ w F) 0) =
        (5 : ℝ≥0) / 8 := by
    have h0 := succProbability_kos15SubfieldVOLEMaliciousReceiverGame_cheat m κ w F (n := 0)
      (by decide) (by decide)
    have hval : (4 : ℝ≥0)⁻¹ + ((4 - 1 : ℕ) : ℝ≥0) / ((4 : ℝ≥0) * (2 : ℝ≥0) ^ 1) =
        (5 : ℝ≥0) / 8 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    simp only [m, κ, w, F, hcard, Nat.cast_ofNat] at h0
    exact h0.trans hval
  have hzero : Game.succProbability
      (kos15SubfieldVOLEZeroChallengeGame m κ w F (kos15MultiColCheatAdv m κ w F) 0) = 1 :=
    succProbability_kos15SubfieldVOLEZeroChallengeGame_cheat_eq_one m κ w F (n := 0)
      (by decide) (by decide)
  exact ⟨hbound, hcheat, hzero⟩

example :
    Game.Indistinguishable
      (kos15SubfieldVOLEMaliciousReceiverGame (fun _ => 2) (fun n => 2 * (2 ^ n))
        (fun n => 2 ^ n) (fun n => BinaryField (n + 2)))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine kos15SubfieldVOLE_maliciousReceiver_indistinguishable (c := 1) (d := 1) (by decide)
    (Filter.Eventually.of_forall fun n => by
      simpa using Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
    (by decide) (Filter.Eventually.of_forall fun n => ?_)
  rw [BinaryField.card (by omega)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

example :
    let m : ℕ → ℕ := fun n => n
    let κ : ℕ → ℕ := fun n => 2 * n
    let F : ℕ → Type := fun _ => BinaryField 2
    let Δ : ∀ n : ℕ, Fin (κ n) → Bool := fun _ _ => true
    Game.SuccWithin (kos15SubfieldVOLEHonestTCheckGame m κ F Δ) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (4 : ℝ≥0)⁻¹) ∧
      Game.succProbability
          (kos15SubfieldVOLEHonestTCheckGame m κ F Δ
            (kos15HonestTCheckTightAdv m κ F (fun _ => 1)) 2) =
        (4 : ℝ≥0)⁻¹ := by
  intro m κ F Δ
  have hcard : Fintype.card (BinaryField 2) = 4 := BinaryField.card (by decide)
  have hsucc : Game.SuccWithin (kos15SubfieldVOLEHonestTCheckGame m κ F Δ)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0)⁻¹) := by
    have h0 := kos15SubfieldVOLE_honestTCheck_succWithin m κ F Δ (fun _ (_ : Unit) _ => True)
    simpa [F, hcard] using h0
  have htight : Game.succProbability
      (kos15SubfieldVOLEHonestTCheckGame m κ F Δ
        (kos15HonestTCheckTightAdv m κ F (fun _ => 1)) 2) =
        (4 : ℝ≥0)⁻¹ := by
    have h0 := succProbability_kos15SubfieldVOLEHonestTCheckGame_tight m κ F Δ (fun _ => 1)
      (n := 2) (by decide) (⟨2, by decide⟩ : Fin (κ 2)) (by decide) (by decide) rfl rfl
    simpa [F, hcard] using h0
  exact ⟨hsucc, htight⟩

example :
    Game.Indistinguishable
      (kos15SubfieldVOLEHonestTCheckGame (fun _ => 2) (fun _ : ℕ => 2)
        (fun n => BinaryField (n + 2)) (fun _ _ => true))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine kos15SubfieldVOLE_honestTCheck_indistinguishable (fun _ _ => true) (d := 1) (by decide)
    (Filter.Eventually.of_forall fun n => ?_)
  rw [BinaryField.card (by omega)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

example :
    let m : ℕ → ℕ := fun n => n
    let κ : ℕ → ℕ := fun n => 2 * n
    let F : ℕ → Type := fun _ => BinaryField 2
    let r₀ : ∀ n : ℕ, Fin (m n) → Bool := fun _ j => decide (j.val = 1)
    let r₁ : ∀ n : ℕ, Fin (m n) → Bool := fun _ _ => false
    Game.Indistinguishable (kos15SubfieldVOLESenderCheckRealGame m κ F r₀)
        (kos15SubfieldVOLESenderCheckSimGame m κ F)
        (fun (_ : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) => True) ∧
      kos15SubfieldVOLESenderCheckRealGame m κ F r₀
        (kos15SenderCheckVerifyAdv m κ F (fun _ _ => true) (fun _ _ => 1)) 2 = PMF.pure true ∧
      Game.advantage
          (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₀ (kos15NoPadSimDistAdv m κ F) 2)
          (kos15SubfieldVOLESenderCheckSimGame m κ F (kos15NoPadSimDistAdv m κ F) 2) =
        (3 : ℝ≥0) / 4 ∧
      Game.advantage
          (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₀
            (kos15NoPadInputSepAdv m κ F (fun _ => 1) (fun _ => 1)) 2)
          (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₁
            (kos15NoPadInputSepAdv m κ F (fun _ => 1) (fun _ => 1)) 2) = 1 := by
  intro m κ F r₀ r₁
  have hcard : Fintype.card (BinaryField 2) = 4 := BinaryField.card (by decide)
  have hsim : Game.Indistinguishable (kos15SubfieldVOLESenderCheckRealGame m κ F r₀)
      (kos15SubfieldVOLESenderCheckSimGame m κ F)
      (fun (_ : ∀ n, KOS15SenderAdv (m n) (κ n) (F n)) => True) :=
    kos15SubfieldVOLE_senderCheckView_indistinguishable r₀
  have hver : kos15SubfieldVOLESenderCheckRealGame m κ F r₀
      (kos15SenderCheckVerifyAdv m κ F (fun _ _ => true) (fun _ _ => 1)) 2 = PMF.pure true :=
    kos15SubfieldVOLESenderCheckRealGame_verify_eq_pure_true m κ F r₀ (fun _ _ => true)
      (fun _ _ => 1) 2
  have hadvSim : Game.advantage
      (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₀ (kos15NoPadSimDistAdv m κ F) 2)
      (kos15SubfieldVOLESenderCheckSimGame m κ F (kos15NoPadSimDistAdv m κ F) 2) =
        (3 : ℝ≥0) / 4 := by
    have h0 := advantage_kos15SubfieldVOLENoPadSenderRealSim_eq m κ F r₀ 2
    have hv : (1 : ℝ≥0) - (4 : ℝ≥0)⁻¹ = (3 : ℝ≥0) / 4 := by
      rw [← NNReal.coe_inj, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
      push_cast
      norm_num
    simp only [m, κ, F, hcard, Nat.cast_ofNat] at h0
    exact h0.trans hv
  have hadvSep : Game.advantage
      (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₀
        (kos15NoPadInputSepAdv m κ F (fun _ => 1) (fun _ => 1)) 2)
      (kos15SubfieldVOLENoPadSenderCheckRealGame m κ F r₁
        (kos15NoPadInputSepAdv m κ F (fun _ => 1) (fun _ => 1)) 2) = 1 := by
    refine advantage_kos15SubfieldVOLENoPadSenderRealGame_eq_one m κ F (fun _ => 1) (fun _ => 1)
      r₀ r₁ (n := 2) (by decide) ?_ ?_
    · simp [m, r₀, kos15BitVec]
    · dsimp [m, r₀, r₁]; decide
  exact ⟨hsim, hver, hadvSim, hadvSep⟩

end Concrete

end CslibFrontierTests.Crypto.KOS15

end

section

namespace CslibFrontierTests.Crypto.MPCViewEncodings

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.PrimeOrderGroupFamily
  Turing.MultiTapeTM

-- The encoded words of a DDH-OT simulator's input: the unary security parameter, the group
-- parameters and the words of the coalition's inputs and outputs, all but the last framed.
example (F : PrimeOrderGroupFamily) (x : SimInput F.ddhOTProbFamily {1}) :
    encSimInput F.ddhOTEncoding x =
      encProd encUnary (encProd F.encDesc (encProd encBits encBits))
        (x.secParam, x.desc, F.ddhOTEncoding.input.encCoalition x.secParam x.desc {1} x.inputs,
          F.ddhOTEncoding.output.encCoalition x.secParam x.desc {1} x.outputs) :=
  encSimInput_apply _ x

-- The encoded words of a DDH-OT receiver's view, with `coinBits` encoded directly via `encBits`.
example (w : DDHOTReceiverViewWords) :
    encDDHOTReceiverViewWords w =
      encProd encBool (encProd encBits (encProd encBits (encProd encBits (encProd encBits
        (encProd encBits encBits)))))
        (w.choiceBit, w.coinBits, w.firstMessage, w.ephemeral₀, w.body₀, w.ephemeral₁, w.body₁) :=
  encDDHOTReceiverViewWords_apply w

-- The encoded words of an IKNP receiver's view: its choice bits, its rows and the two masked
-- words, all but the last framed.
example (w : IKNPReceiverViewWords) :
    encIKNPReceiverViewWords w =
      encProd encBits (encProd (encList encBits) (encProd encBits encBits))
        (w.choices, w.rows, w.masked₀, w.masked₁) :=
  encIKNPReceiverViewWords_apply w

end CslibFrontierTests.Crypto.MPCViewEncodings

end
