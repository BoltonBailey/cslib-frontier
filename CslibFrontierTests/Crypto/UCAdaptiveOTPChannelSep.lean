/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.MaskConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPre
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation
import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.PolyTime

/-!
# UC adaptive OTP channel separation, erasing DDH, dynamic concrete, and dummy-adversary tests
-/

set_option linter.privateModule false

/-!
## Behavioral and non-vacuity tests for `UCAdaptiveOTPChannel.{Core,Separation}`

Module-mode client exercising only `Core` and `Separation` (zero imports of `Erasing*` or the
barrel) on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)` via
`schnorrDecodableGroups`: satisfiability and non-vacuity of the write-once separation against
`(fsmtGroupAdaptive ...).withWriteOnce .nonErasing`, authenticated-slot injection and rejection
boundaries (`bhDeliverA`, `bhDeliverB`, `bhDeliverC` on empty vs populated `pubC`, and adaptive
`fsmtGroupAdaptive` sender overwrite before `live` vs lock after `live`), write-once coin
extraction, and
concrete `bhSepCheck` acceptance/rejection exclusivity on a real DH transcript.
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveOTPChannelSep

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

private abbrev g23 : schnorrDecodableGroups.Carrier d23 :=
  schnorrDecodableGroups.generator d23

-- Satisfiability witness: honest completeness on `d23` with non-identity message `g23`.
example (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (bhHonestEnv schnorrDecodableGroups constD23 (fun _ => g23)) κ z).eval = PMF.pure true :=
  eval_adaptiveExec_bhOTP_honest_complete schnorrDecodableGroups constD23 (fun _ => g23) κ z

-- Satisfiability witness: concrete impossibility at `ε = 1 / 4 < 1 / 2`.
example (g : Polynomial ℕ) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        g (fun _ _ _ => 1 / 4) :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce schnorrDecodableGroups constD23 g
    (fun _ _ _ => 1 / 4) 0 (by norm_num)

-- Non-vacuity witness: `(fsmtGroupAdaptive ...).withWriteOnce .nonErasing` is emulatable by
-- itself (`AdaptiveEmulates.refl`), whereas `(bhOTPChannel ...).withWriteOnce .nonErasing` cannot
-- adaptively emulate it.
example :
    let Fwo := (fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing
    AdaptiveEmulates .adaptive Fwo Fwo ∧
    ¬ AdaptiveEmulates .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing) Fwo :=
  ⟨AdaptiveEmulates.refl .adaptive _,
   not_adaptiveEmulates_bhOTP_withWriteOnce schnorrDecodableGroups constD23⟩

-- Authenticated `0 → 1` slot: once `pubA = some wA`, `bhDeliverA` rejects any `w ≠ wA`.
example (wA w : List Bool) (hne : wA ≠ w) :
    let st : BHState := { pubA := some wA }
    bhDeliverA schnorrDecodableGroups d23 w st = pure (.ack, st) := by
  intro st
  simp only [bhDeliverA, st, Option.isNone_some, Bool.false_and, Bool.or_false, Option.some.injEq,
    hne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Authenticated `1 → 0` slot: once `pubB = some wB`, `bhDeliverB` rejects any `w ≠ wB`.
example (wB w : List Bool) (hne : wB ≠ w) :
    let st : BHState := { pubB := some wB }
    bhDeliverB schnorrDecodableGroups d23 w st = st := by
  intro st
  simp only [bhDeliverB, st, Option.isNone_some, Bool.false_and, Bool.or_false, Option.some.injEq,
    hne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Positive adaptive-corruption witness: when sender `0` is corrupted after round 1 while `pubC` is
-- still `none` (even with `pendingMsg` already recorded), `bhDeliverC` accepts a valid injected
-- ciphertext `wC' = encode (g + K)`, decrypts `g`, and erases `recvKey`.
private theorem bhDeliverC_corrupt_inject_after_send (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (kElem : F.Carrier desc) :
    let g := F.generator desc
    let wK := F.encode desc kElem
    let wC' := F.encode desc (g + kElem)
    let st : BHState :=
      { pendingMsg := some (F.encode desc 0), recvKey := some wK, corrupted := {0} }
    bhDeliverC F desc wC' st =
      { st with recvKey := none, delivered := some (F.encode desc g) } := by
  intro g wK wC' st
  simp [bhDeliverC, st, wK, wC', F.decode_encode]

example :
    ∃ w0 wC',
      let wK := schnorrDecodableGroups.encode d23 g23
      let st : BHState := { pendingMsg := some w0, recvKey := some wK, corrupted := {0} }
      bhDeliverC schnorrDecodableGroups d23 wC' st =
        { st with recvKey := none, delivered := some (schnorrDecodableGroups.encode d23 g23) } :=
  ⟨_, _, bhDeliverC_corrupt_inject_after_send schnorrDecodableGroups d23 g23⟩

-- Negative authenticated-slot boundary: once `pubC = some wC` is populated, `bhDeliverC` rejects
-- any `wC' ≠ wC` even when sender `0` is corrupted.
example (wC wC' wK : List Bool) (hne : wC ≠ wC') :
    let st : BHState := { pubC := some wC, recvKey := some wK, corrupted := {0} }
    bhDeliverC schnorrDecodableGroups d23 wC' st = st := by
  intro st
  simp only [bhDeliverC, st, Option.isNone_none, Option.isNone_some, Option.some.injEq, hne,
    decide_false, Bool.false_and, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Adaptive `fsmtGroupAdaptive` overwrite vs. post-`live` lock witness: corrupting sender `0`
-- (`onCorrupt _ 0`) allows `.send w'` to overwrite `msg` while `!live && !delivered`, whereas once
-- `live = true`, `.send w'` leaves `msg` unchanged.
private theorem fsmtGroupAdaptive_corrupt_overwrite_and_live_lock
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    let w0 := F.encode (d 0) 0
    let w1 := F.encode (d 0) (F.generator (d 0))
    let dom := fun k w => F.isElem (d k, w)
    let sPre : AdaptiveSmtState :=
      (fsmtGroupAdaptive F d).onCorrupt 0 0 { smt := { secParam := 0, msg := some w0 } }
    let sLive : AdaptiveSmtState := { sPre with smt := { sPre.smt with live := true } }
    w0 ≠ w1 ∧
      (AdaptiveSmtState.input dom 0 (.send w1) sPre).2.smt.msg = some w1 ∧
      (AdaptiveSmtState.input dom 0 (.send w1) sLive).2.smt.msg = some w0 := by
  intro w0 w1 dom sPre sLive
  refine ⟨fun h => F.generator_ne_zero (d 0) (F.encode_injective (d 0) h.symm), ?_, ?_⟩
  · simp [AdaptiveSmtState.input, sPre, fsmtGroupAdaptive, dom, w1, F.isElem_encode]
  · simp [AdaptiveSmtState.input, sLive, sPre, fsmtGroupAdaptive]

example :
    ∃ w0 w1, w0 ≠ w1 ∧
      let dom := fun k w => schnorrDecodableGroups.isElem (constD23 k, w)
      let sPre : AdaptiveSmtState :=
        (fsmtGroupAdaptive schnorrDecodableGroups constD23).onCorrupt 0 0
          { smt := { secParam := 0, msg := some w0 } }
      let sLive : AdaptiveSmtState := { sPre with smt := { sPre.smt with live := true } }
      (AdaptiveSmtState.input dom 0 (.send w1) sPre).2.smt.msg = some w1 ∧
        (AdaptiveSmtState.input dom 0 (.send w1) sLive).2.smt.msg = some w0 :=
  ⟨_, _, fsmtGroupAdaptive_corrupt_overwrite_and_live_lock schnorrDecodableGroups constD23⟩

-- Write-once coin extraction: returns `none` on `none`/empty tape and extracts the first logged
-- `ProbComp.unifFin` draw on a one-record tape.
example : firstLoggedCoin (In := SmtInput) (Out := List Bool) (View := BHView) none = none := rfl

example :
    firstLoggedCoin (In := SmtInput) (Out := List Bool) (View := BHView) (some []) = none := rfl

example :
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none, coins := [⟨10, ⟨3, by decide⟩⟩],
        postView := .receiver none none }
    firstLoggedCoin (some [r]) = some 3 := rfl

-- `bhSepCheck` rejects an `.erasing` report (`tape := none`).
example :
    bhSepCheck schnorrDecodableGroups d23 false [] [] []
      { current := { current := .receiver none none, tape := none }, history := none } = false := by
  simp only [bhSepCheck, bhSepCheckElem, firstLoggedCoin]
  cases schnorrDecodableGroups.decode d23 [] <;> rfl

-- Concrete DH exclusivity witness on `d23`: for the actual honest transcript `(A, B, c)` produced
-- by `bhHonestStateC` on `(m = g23, a = 2, b = 3)` with logged coin `b = 3`, `bhSepCheck` accepts
-- `bit = true` (`m = g23`) and rejects `bit = false` (`m = 0`).
private theorem bhSepCheck_honestStateC_exclusivity (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (a b : ℕ) (hb : b < F.order desc - 1 + 1) :
    let st := bhHonestStateC F desc (F.generator desc) a b
    let wA := st.pubA.getD []
    let wB := st.pubB.getD []
    let wC := st.pubC.getD []
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none, coins := [⟨F.order desc - 1, ⟨b, hb⟩⟩],
        postView := .receiver none none }
    let rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView) :=
      { current := { current := .receiver none none, tape := some [r] }, history := none }
    bhSepCheck F desc true wA wB wC rep = true ∧
    bhSepCheck F desc false wA wB wC rep = false := by
  intro st wA wB wC r rep
  have hne : (b : ZMod (F.order desc)) • ((a : ZMod (F.order desc)) • F.generator desc) ≠
      F.generator desc + (a : ZMod (F.order desc)) • ((b : ZMod (F.order desc)) •
        F.generator desc) := fun h => by
    rw [smul_smul, smul_smul, mul_comm] at h
    exact F.generator_ne_zero desc (add_right_cancel (h.symm.trans (zero_add _).symm))
  simp only [bhSepCheck, bhSepCheckElem, firstLoggedCoin, wA, wB, wC, st, bhHonestStateC,
    Option.getD_some, r, rep, F.decode_encode, ↓reduceIte, Bool.false_eq_true, zero_add,
    decide_eq_true_eq, decide_eq_false_iff_not, not_and]
  exact ⟨⟨trivial, by rw [smul_smul, smul_smul, mul_comm]⟩, fun _ => hne⟩

example :
    let st := bhHonestStateC schnorrDecodableGroups d23 g23 2 3
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none,
        coins := [⟨schnorrDecodableGroups.order d23 - 1, ⟨3, by decide⟩⟩],
        postView := .receiver none none }
    let rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView) :=
      { current := { current := .receiver none none, tape := some [r] }, history := none }
    bhSepCheck schnorrDecodableGroups d23 true (st.pubA.getD []) (st.pubB.getD [])
        (st.pubC.getD []) rep = true ∧
    bhSepCheck schnorrDecodableGroups d23 false (st.pubA.getD []) (st.pubB.getD [])
        (st.pubC.getD []) rep = false :=
  bhSepCheck_honestStateC_exclusivity schnorrDecodableGroups d23 2 3 (by decide)

private def bhTestMachine (replay : Bool) (wA wB wC : List Bool)
    (rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView)) :
    Machine OracleSpec.empty (adaptiveExecSpec 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView))) where
  State := Unit
  init := pure ()
  handle q _ := match q with
    | .inl (.party _ _) => pure (none, ())
    | .inl .status => pure ((∅ : Finset (Fin 2)), ())
    | .inr (.party _ _) => pure (.party none, ())
    | .inr (.net .leakA) => pure (.net (cond replay (.leak (some wA)) .ack), ())
    | .inr (.net .leakB) => pure (.net (cond replay (.leak (some wB)) .ack), ())
    | .inr (.net .leakC) => pure (.net (cond replay (.leak (some wC)) .ack), ())
    | .inr (.net _) => pure (.net .ack, ())
    | .inr (.corrupt _) => pure (.corrupt (cond replay (some rep) none), ())

private theorem bhReplayMachine_closeEval (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (wA wB wC : List Bool)
    (rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView))
    (hk0 : bhSepCheck F (d 0) false wA wB wC rep = false)
    (hk1 : bhSepCheck F (d 0) true wA wB wC rep = true) :
    (Machine.closeEval
      ((bhTestMachine true wA wB wC rep).runFrom
        (bhWriteOnceSepEnv F d 0 []) ())).map Prod.fst true = 2⁻¹ := by
  rw [bhWriteOnceSepEnv_eq_gen, bhWriteOnceSepEnvGen_apply]
  erw [Machine.closeEval_runFrom_sample_bind]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run, pure_bind, bhTestMachine,
    Bool.cond_true]
  rw [PMF.map_apply, tsum_eq_single (true, ())]
  · simp only [↓reduceIte, PMF.bind_apply, ProbComp.eval_unifFin, PNat.natPred, PNat.val_ofNat]
    rw [tsum_fintype, Fin.sum_univ_two]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query]
    simp only [StateT.run]
    erw [pure_bind, pure_bind]
    simp only [decide_true, ↓reduceIte, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, Machine.closeEval_pure, StateT.run, pure_bind, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul]
    simp [PMF.pure_apply, show bhSepCheckElem F (d 0) 0 wA wB wC rep = false from hk0,
      show bhSepCheckElem F (d 0) (F.generator (d 0)) wA wB wC rep = true from hk1]
  · rintro ⟨b, ⟨⟩⟩ hb
    split_ifs with h
    · exact absurd (congrArg (·, ()) h.symm) hb
    · rfl

-- Downstream module-mode verification of `bhWriteOnceSepEnv_eq_gen` and
-- `bhWriteOnceSepEnvGen_apply` on concrete `d23` transcript `(a = 2, b = 3)`:
-- 1) under `bhTestMachine true ...`, `bhWriteOnceSepEnv` accepts iff `k : Fin 2` equals `1`,
--    giving mass `1/2`;
-- 2) when `.leakA` returns `.net .ack` (`bhTestMachine false ...`), `bhWriteOnceSepEnv` rejects
--    with `PMF.pure false`.
example :
    let st := bhHonestStateC schnorrDecodableGroups d23 g23 2 3
    let wA := st.pubA.getD []
    let wB := st.pubB.getD []
    let wC := st.pubC.getD []
    let r : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := .recv, output := none,
        coins := [⟨schnorrDecodableGroups.order d23 - 1, ⟨3, by decide⟩⟩],
        postView := .receiver none none }
    let rep : CorruptionReport (WriteOnceView SmtInput (List Bool) BHView) :=
      { current := { current := .receiver none none, tape := some [r] }, history := none }
    (Machine.closeEval
      ((bhTestMachine true wA wB wC rep).runFrom
        (bhWriteOnceSepEnv schnorrDecodableGroups constD23 0 []) ())).map
        Prod.fst true = 2⁻¹ ∧
    (Machine.closeEval
      ((bhTestMachine false [] [] [] rep).runFrom
        (bhWriteOnceSepEnv schnorrDecodableGroups constD23 0 []) ())).map
        Prod.fst = PMF.pure false := by
  intro st wA wB wC r rep
  have hex := bhSepCheck_honestStateC_exclusivity schnorrDecodableGroups d23 2 3 (by decide)
  exact ⟨bhReplayMachine_closeEval schnorrDecodableGroups constD23 wA wB wC rep hex.2 hex.1, by
    rw [bhWriteOnceSepEnv_eq_gen, bhWriteOnceSepEnvGen_apply]
    erw [Machine.closeEval_runFrom_sample_bind]
    simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      Machine.closeEval_pure, StateT.run, pure_bind, bhTestMachine, Bool.cond_false, PMF.bind_const,
      PMF.pure_map]⟩

end CslibFrontierTests.Crypto.UCAdaptiveOTPChannelSep

/-!
## Concrete tests for `UCAdaptiveOTPChannel` DDH hybrid hop (`p = 23, q = 11`)

Reachable trace regressions and non-triviality checks for `ErasingMid`, `ErasingPre`, and
`ErasingDDH` on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)` via
`schnorrDecodableGroups`:

* Ghost-flag initialization (`bhMidInit`), fresh pre-emission corruption (`bhMidHandle`), and
  early-corruption delegation (`bhPreHandle`).
* Reachable post-emission corruption views produced by `bhMidFinishSender` from `bhHonestStateBDel`,
  checking sender erasure (`sender none none true`), live receiver key before `deliverC`, and
  receiver key erasure after `deliverC` (all preserving `earlyCorrupt = false`).
* Concrete zero-pad distinguishing trace (`bhZeroPadEnv` from `UCAdaptiveOTPChannel.Concrete`)
  on the order-11 group: checks exact real acceptance `21 / 121` (`bhOTPChannel`), exact
  random-hybrid acceptance `11 / 121` (`bhMidWorld ... true`), exact advantage `10 / 121`, and
  concrete lower bound `10 / 121` on the DDH advantage of `bhDDHDistinguisher`.
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

/-! ### Ghost-flag initialization and pre-emission corruption boundaries -/

example : (bhMidInit ∅).earlyCorrupt = false ∧ (bhMidInit ∅).bothHonestAtSend = false :=
  ⟨rfl, rfl⟩

example : (bhMidInit {0}).earlyCorrupt = true ∧ (bhMidInit {0}).inner.corrupted = {0} :=
  ⟨rfl, rfl⟩

example :
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.corrupt 0)) (bhMidInit ∅) =
      pure (.corrupt (some { current := bhViewOf 0 { corrupted := {0} }, history := none }),
        { inner := { corrupted := {0} }, earlyCorrupt := true, bothHonestAtSend := false }) := by
  simp only [bhMidHandle, bhMidInit, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty,
    Bool.not_false, Bool.or_true]

example (a b z : ZMod (schnorrDecodableGroups.order d23)) :
    let ps : BHPreState (schnorrDecodableGroups.order d23) := ⟨a, b, z, bhMidInit {0}⟩
    bhPreHandle schnorrDecodableGroups d23 false (.inl .status) ps =
      pure (({0} : Finset (Fin 2)), ps) := by
  simp only [bhPreHandle, bhMidHandle, bhMidInit, ne_eq, pure_bind, ite_self]; rfl

/-! ### Reachable post-emission corruption views (before and after `deliverC`) -/

private theorem reachable_postEmission_views (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a b : ℕ) :
    let q := F.order desc; let g := F.generator desc
    let stBDel : BHMidState :=
      { inner := bhHonestStateBDel F desc 0 a b, earlyCorrupt := false, bothHonestAtSend := false }
    let stC : BHMidState :=
      { inner := bhHonestStateC F desc 0 a b, earlyCorrupt := false, bothHonestAtSend := true }
    let wK := F.encode desc ((b : ZMod q) • ((a : ZMod q) • g))
    let wC := F.encode desc (0 + (a : ZMod q) • ((b : ZMod q) • g))
    let stDel : BHMidState :=
      { stC with inner := { stC.inner with recvKey := none, delivered := some (F.encode desc 0) } }
    bhMidFinishSender F desc false stBDel = pure stC ∧
    bhMidHandle F desc false (.inr (.corrupt 0)) stC =
      pure (.corrupt (some { current := .sender none none true, history := none }),
        { stC with inner := { stC.inner with corrupted := {0} } }) ∧
    bhMidHandle F desc false (.inr (.corrupt 1)) stC =
      pure (.corrupt (some { current := .receiver (some wK) none, history := none }),
        { stC with inner := { stC.inner with corrupted := {1} } }) ∧
    bhMidHandle F desc false (.inr (.net (.deliverC wC))) stC = pure (.net .ack, stDel) ∧
    bhMidHandle F desc false (.inr (.corrupt 1)) stDel =
      pure (.corrupt (some { current := .receiver none (some (F.encode desc 0)), history := none }),
        { stDel with inner := { stDel.inner with corrupted := {1} } }) := by
  intro q g stBDel stC wK wC stDel
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [bhMidFinishSender, bhFinishArgs, stBDel, stC, bhHonestStateBDel, bhHonestStateC,
      F.decode_encode, Finset.notMem_empty, Bool.not_false, and_self, not_false_eq_true, ↓reduceIte,
      Bool.false_eq_true]
  · simp only [bhMidHandle, stC, bhHonestStateC, bhViewOf, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, ↓reduceIte]
  · simp only [bhMidHandle, stC, bhHonestStateC, bhViewOf, wK, g, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, h10, ↓reduceIte]
  · simp only [bhMidHandle, bhNetStep, bhDeliverC, stC, stDel, bhHonestStateC, wC, g,
      F.decode_encode, Option.isNone_none, Option.bind_some, decide_true, Bool.true_or,
      Bool.true_and, ↓reduceIte, smul_smul, mul_comm, add_sub_cancel_right, pure_bind]
  · simp only [bhMidHandle, stDel, stC, bhHonestStateC, bhViewOf, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, h10, ↓reduceIte]

/-! ### Exact `21 / 121` vs `11 / 121` (advantage `10 / 121`) trace on `d23` -/

-- Independently known numerical regression on the order-11 Schnorr group (`p = 23, q = 11, g = 2`):
-- real acceptance is `21 / 121`, random-hybrid acceptance is `11 / 121`, their exact advantage is
-- `10 / 121`, and `bhZeroPadEnv_ddh_lower_bound` yields `10 / 121 ≤ DDH advantage`.
example :
    let test := ⟨bhZeroPadEnv schnorrDecodableGroups constD23, []⟩
    let realG := adaptiveWorld .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) test 0
    let randG := bhMidWorld schnorrDecodableGroups constD23 (fun _ => ∅) true test 0
    (realG true).toReal = 21 / 121 ∧
    (randG true).toReal = 11 / 121 ∧
    Game.advantage realG randG = (10 / 121 : ℝ≥0) ∧
    (10 / 121 : ℝ≥0) ≤ Game.advantage
      (schnorrDecodableGroups.ddhRealGame (fun n => PMF.pure (constD23 n))
        (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
          (bhZeroPadEnv schnorrDecodableGroups constD23) []) 0)
      (schnorrDecodableGroups.ddhRandomGame (fun n => PMF.pure (constD23 n))
        (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
          (bhZeroPadEnv schnorrDecodableGroups constD23) []) 0) := by
  intro test realG randG
  have hrealS : Game.succProbability realG = (21 / 121 : ℝ≥0) := by
    rw [bhZeroPadEnv_real_succProbability schnorrDecodableGroups constD23 [] 0]
    change ((2 * 11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (21 / 121 : ℝ≥0)
    norm_num
  have hrandS : Game.succProbability randG = (11 / 121 : ℝ≥0) := by
    rw [bhZeroPadEnv_mid_true_succProbability schnorrDecodableGroups constD23 [] 0]
    change (11 : ℝ≥0)⁻¹ = (11 / 121 : ℝ≥0)
    norm_num
  have hrealR : (realG true).toReal = 21 / 121 := by
    rw [← Game.coe_succProbability, hrealS]
    norm_num
  have hrandR : (randG true).toReal = 11 / 121 := by
    rw [← Game.coe_succProbability, hrandS]
    norm_num
  have hadv : Game.advantage realG randG = (10 / 121 : ℝ≥0) := by
    rw [bhZeroPadEnv_advantage_eq schnorrDecodableGroups constD23 [] 0]
    change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0)
    norm_num
  refine ⟨hrealR, hrandR, hadv, ?_⟩
  have hddh := bhZeroPadEnv_ddh_lower_bound schnorrDecodableGroups constD23 [] 0
  rwa [show ((schnorrDecodableGroups.order (constD23 0) - 1 : ℕ) : ℝ≥0) /
      (schnorrDecodableGroups.order (constD23 0) : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0) by
    change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = (10 / 121 : ℝ≥0)
    norm_num] at hddh

/-! ### `ErasingSim`: concrete lazy `c - m` equivocation against live `adaptiveRouter` on `d23` -/

-- Concrete lazy equivocation (`lazyRecvKey = true`) on `d23` (`q = 11`) against the real
-- `adaptiveRouter .adaptive (fsmtGroupAdaptive ...)` from a live undelivered `SmtState`: given
-- simulated ciphertext `c = 2•g` and live ideal plaintext `m = 7•g`, `bhSimBody (.corrupt 1)`
-- corrupts party `1` on the router, triggers `.net .deliver`, reads `m` via `.party 1 .recv`
-- (exercising both `1 ∈ corrupted` and `delivered = true`), computes the wrap-around key
-- `2•g - 7•g = 6•g (mod 11)`, clears `lazyRecvKey := false`, and leaves `corrupted = {1}` and
-- `delivered = true` on the router.
example :
    let g := schnorrDecodableGroups.generator d23
    let q := schnorrDecodableGroups.order d23
    let wC := schnorrDecodableGroups.encode d23 ((2 : ZMod q) • g)
    let wM := schnorrDecodableGroups.encode d23 ((7 : ZMod q) • g)
    let wK := schnorrDecodableGroups.encode d23 ((6 : ZMod q) • g)
    let stLazy : BHSimState :=
      { bh := { pubC := some wC, senderSent := true }, lazyRecvKey := true }
    let smt0 : AdaptiveSmtState :=
      { smt := { secParam := 0, msg := some wM, armed := true, live := true,
                 receiverActive := true, delivered := false } }
    let rs0 : AdaptiveRouterState
        ((fsmtGroupAdaptive schnorrDecodableGroups constD23).machine 0).State
        (Option (List Bool)) 2 :=
      { inner := smt0, corrupted := ∅, trace := fun _ => [] }
    (Machine.closeEval
      ((adaptiveRouter .adaptive (fsmtGroupAdaptive schnorrDecodableGroups constD23) 0 ∅).runFrom
        (liftAdaptiveNet (bhSimBody schnorrDecodableGroups d23 (.corrupt 1) stLazy))
        rs0)).map (fun (res, rs') => (res, rs'.corrupted, rs'.inner.smt.delivered)) =
      PMF.pure
        ((.corrupt (some { current := .receiver (some wK) none, history := none }),
          { bh := { pubC := some wC, senderSent := true, corrupted := {1}, recvKey := some wK },
            lazyRecvKey := false }),
         ({1} : Finset (Fin 2)), true) := by
  intro g q wC wM wK stLazy smt0 rs0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsub : ((2 : ZMod q) • g) - ((7 : ZMod q) • g) = ((6 : ZMod q) • g) := by
    rw [← sub_smul]
    congr 1
  simp only [bhSimBody, stLazy, rs0, smt0, bhViewOf, queryNet, liftAdaptiveNet,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_pure, Machine.liftRightProgram_query,
    Finset.notMem_empty, Finset.insert_empty, Finset.mem_singleton,
    h10, ↓reduceIte, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    adaptiveRouter, fsmtGroupAdaptive, AdaptiveProtocol.recordSnapshot,
    AdaptiveSmtState.backdoor, AdaptiveSmtState.input, SmtState.backdoor, StateT.run,
    pure_bind, Option.bind_some, schnorrDecodableGroups.decode_encode, fsmtPartyOutOf, hsub,
    Machine.closeEval_pure, PMF.pure_map, wK, wC, wM]

/-! ### `ErasingPPT`: strict-PPT certification, early-corruption abort, and asymptotic DDH hop -/

section ErasingPPT

open Cslib.Probability Turing.MultiTapeTM

-- Concrete strict-PPT certification of the exact `10 / 121`-advantage `d23` zero-padding
-- distinguisher (`bhDDHDistinguisher` and `bhDDHDistinguisherSampled`).
example :
    (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
      (bhZeroPadEnv schnorrDecodableGroups constD23) []).IsPPT ∧
    (bhDDHDistinguisherSampled schnorrDecodableGroups (fun _ => ∅)
      (bhZeroPadEnv schnorrDecodableGroups constD23) (fun _ => pure [])).IsPPT :=
  have hZ := isOraclePPTOn_bhZeroPadEnv schnorrDecodableGroups
    (ComputableInPolyTime.const (schnorrDecodableGroups.encode d23 0))
  ⟨isPPT_bhDDHDistinguisher schnorrDecodableGroups (.const _) hZ [],
   isPPT_bhDDHDistinguisherSampled schnorrDecodableGroups (.const _) hZ
     (ComputableInPolyTime.const []).isPPTOn⟩

-- Auxiliary-input-reading adaptive environment exercising both sides of `bhDummyInterface`
-- (`.inl .status` on `bhAdaptivePartyInterface` and `.inr (.corrupt 0)` on `bhAdaptiveNetPort`).
private def bhAuxEarlyCorruptEnv : AdaptiveEnvironment 2 SmtInput (List Bool)
    (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  fun _ z => do
    let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl .status)
    if z.headD false then
      let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.corrupt 0))
      return true
    else
      return false

private theorem isOraclePPTOn_bhAuxEarlyCorruptEnv :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound
        (bhAuxEarlyCorruptEnv e.secParam e.aux) := by
  let chS : bhDummyInterface.Channel := .inl (.inr ())
  let chN : bhDummyInterface.Channel := .inr ()
  have hpure (b : Bool) : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (pure b) :=
    (ComputableInPolyTime.const b).isOraclePPTOn.congr fun _ _ _ _ => by
      rw [ProbOracleComp.lowerWith_pure]
  have hcor := bhDummyInterface.isOraclePPTOn_lowerWith_queryIgnore (ea := encEnvParam)
    (lim := EnvParam.replyBound) (fun _ => .inr (.corrupt 0)) (.const chN) (.const _)
    (by polytime) (hpure true)
  have hbranch : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound
        (if e.aux.headD false then
          ProbOracleComp.query (spec := BHDummySpec) (.inr (.corrupt 0)) >>= fun _ => pure true
        else pure false) :=
    (IsOraclePPTOn.cond (by polytime : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool) hcor (hpure false)).congr fun e _ _ _ => by
        cases e.aux.headD false <;> rfl
  exact bhDummyInterface.isOraclePPTOn_lowerWith_queryIgnore (ea := encEnvParam)
    (lim := EnvParam.replyBound) (fun _ => .inl .status) (.const chS) (.const _)
    (by polytime) hbranch

-- External-`module` behavioral boundary check + asymptotic DDH hop instantiation:
-- 1) on `z = [true]`, `bhAuxEarlyCorruptEnv` corrupts party `0` before `pubC` is sent, so
--    `bhDDHDistinguisher` aborts and outputs `PMF.pure false` despite the environment returning
--    `true`;
-- 2) under `PrimeOrderGroupFamily.DDH` for any `d` with polytime encoded identity
--    `fun κ => F.encode (d κ) 0` and arbitrary initial corruption schedule `C₀`,
--    `close_bhReal_bhMid_true_of_ddh` applies to both `bhZeroPadEnv F d` and the
--    auxiliary-input-reading `bhAuxEarlyCorruptEnv`.
example :
    let g := schnorrDecodableGroups.generator d23
    (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅) bhAuxEarlyCorruptEnv [true]
      0 d23 g g g).eval = PMF.pure false := by
  intro g
  change Machine.closeEval _ = PMF.pure false
  simp only [bhDDHMachine, bhAuxEarlyCorruptEnv, List.headD_cons, ↓reduceIte,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, bhDDHHandle, StateT.run,
    pure_bind, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, Bool.not_false,
    Machine.closeEval_pure]

example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (hzero : ComputableInPolyTime (fun κ => F.encode (d κ) 0) encUnary encBits)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannel F d) (adaptiveDummyAdversary C₀ BHNetQ BHNetR)
        (bhZeroPadEnv F d))
      (fun κ z => (bhMidMachine F (d κ) (C₀ κ) true).run (bhZeroPadEnv F d κ z)) ∧
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannel F d) (adaptiveDummyAdversary C₀ BHNetQ BHNetR)
        bhAuxEarlyCorruptEnv)
      (fun κ z => (bhMidMachine F (d κ) (C₀ κ) true).run (bhAuxEarlyCorruptEnv κ z)) :=
  ⟨close_bhReal_bhMid_true_of_ddh F hddh (isOraclePPTOn_bhZeroPadEnv F hzero),
   close_bhReal_bhMid_true_of_ddh F hddh isOraclePPTOn_bhAuxEarlyCorruptEnv⟩

end ErasingPPT

end CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH

/-!
## Concrete tests for adaptive UC OTP channel separation and `ReceiverAnd`

Exercises `UCAdaptiveOTPChannel.Separation` and `ReceiverAnd.MaskConcrete` on concrete instances
with zero computational assumptions:

1. Prime-order Schnorr group `d23` (`p = 23, q = 11, g = 2`) in `schnorrDecodableGroups`:
   `10 / 11` adaptive advantage (strictly tightening `1 / 2`), `¬ AdaptiveEmulatesWithin` against
   `9 / 10`, direct `Game.IndistinguishableWithin.not_of_lt` refutation at the sharp `10`-query
   external budget (`Game.WithinQueries`).
2. `ReceiverAnd.inOTNoRecvMask` (`C = {0}`): direct `Game.IndistinguishableWithin.not_of_lt`
   refutation at `4` external queries (`Game.WithinQueries`, threshold `1 / 2 < 1`).
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

private theorem order_d23 : schnorrDecodableGroups.order d23 = 11 := by
  decide

/-! ### Amplified adaptive separation on `d23` (`10 / 11 > 1 / 2`, `10` external queries) -/

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
    (AdaptiveNetQ 2 SmtInput BHNetQ)
    (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView)))
    (κ : ℕ) :
    (10 / 11 : ℝ≥0) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11) κ [] := by
  have h := advantage_bhOTP_withWriteOnce_ge_one_sub_inv schnorrDecodableGroups constD23 S
    (M := 11) κ (by simp [constD23, order_d23]) []
  simp only [PNat.val_ofNat, Nat.cast_ofNat] at h
  have heq : (1 : ℝ≥0) - (11 : ℝ≥0)⁻¹ = 10 / 11 :=
    (tsub_eq_iff_eq_add_of_le (by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num)).mpr (by
        rw [← NNReal.coe_inj]
        push_cast
        norm_num)
  exact heq ▸ h

example (g : Polynomial ℕ) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
        g (fun _ _ _ => 9 / 10) :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound schnorrDecodableGroups constD23 g
    (fun _ _ _ => 9 / 10) (M := 11) 0 (by simp [constD23, order_d23])
    (lt_tsub_iff_right.mpr (by
      rw [PNat.val_ofNat, Nat.cast_ofNat, ← NNReal.coe_lt_coe]
      push_cast
      norm_num))

example (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (WriteOnceView SmtInput (List Bool) (Option (List Bool)))
    (AdaptiveNetQ 2 SmtInput BHNetQ)
    (AdaptiveNetR (List Bool) BHNetR (WriteOnceView SmtInput (List Bool) BHView))) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (adaptiveExec .adaptive
          ((bhOTPChannel schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z k []).eval)
        (fun Z k => (adaptiveExec .adaptive
          ((fsmtGroupAdaptive schnorrDecodableGroups constD23).withWriteOnce .nonErasing)
          S Z k []).eval)
        Game.WithinQueries (fun _ _ => 9 / 10) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 10
    (bhWriteOnceSepEnvGen schnorrDecodableGroups constD23 11)
    (bhWriteOnceSepEnvGen_isQueryBounded schnorrDecodableGroups constD23 11 0 []) ?_
  have h := advantage_bhOTP_withWriteOnce_ge_one_sub_inv schnorrDecodableGroups constD23 S
    (M := 11) 0 (by simp [constD23, order_d23]) []
  simp only [PNat.val_ofNat, Nat.cast_ofNat] at h
  refine lt_of_lt_of_le ?_ h
  exact lt_tsub_iff_right.mpr (by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num)

/-! ### Direct `4`-query `Game.IndistinguishableWithin` refutation for `inOTNoRecvMask` -/

example (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply
    ReceiverAnd.NetQ ReceiverAnd.NetR) :
    ¬ Game.IndistinguishableWithin
        (fun Z k => (exec (compose ReceiverAnd.inOTNoRecvMask (fot Bool).toProtocol)
          (dummyAdversary 2 _ _) {0} Z k []).eval)
        (fun Z k => (exec ReceiverAnd.functionality.toProtocol S {0} Z k []).eval)
        Game.WithinQueries (fun _ _ => 1 / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 4 ReceiverAnd.noRecvMaskSepEnv
    (ReceiverAnd.noRecvMaskSepEnv_isQueryBounded 0 []) ?_
  rw [← advantage, ReceiverAnd.advantage_noRecvMask_eq_one]
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

end CslibFrontierTests.Crypto.UCAdaptiveOTPSeparationConcrete

/-!
## Checks for `AdaptiveConcrete`, `DynamicMultiSessionConcrete`, and `SigmaZK.Concrete`

Standalone private test module providing:
1. Direct `Game.IndistinguishableWithin` adaptive UC non-vacuity separation (`probePartyZeroEnv`
   achieving `1 > 1 / 4` at `qZ = 1`), alongside round-trip bridges (`adaptiveEmulatesDummyWithin`,
   `adaptiveEmulatesDummy`, `adaptiveEmulatesWithin`, `adaptiveEmulates`), `compAdaptiveSim`, and
   `composeAdaptive` concrete composition with non-constant `κ`-dependent simulator schedules.
2. Concrete `SigmaZK` instantiation on the **non-surjective** relation
   `schnorr7Rel w x := w • (1, 0) = x` in `ZMod 7 × ZMod 7` (with checked invalid statement
   `(0, 1)` and valid witness `(3, 0)`), using fully explicit `ProbComp.uniform` parallel
   commitment and simulator samplers for `46`-fold repetition achieving
   `(7 : ℝ≥0)⁻¹ ^ 46 ≤ (2 : ℝ≥0)⁻¹ ^ 128`, plus parametric dummy and general-adversary vertical
   composition over any concrete commitment realization `π_com` of `fcomVal 1 (Fin 46 → ZMod 7)`.
3. Concrete dynamic multi-session composition (`SID = ℕ`) via
   `indistinguishableWithin_composeDyn_dummy_of_routerBound` instantiated with single-round
   `schnorr7` `sigmaZKProtocol` (genuine nonzero concrete error `((b + 1 : ℕ) : ℝ≥0) * 7⁻¹`,
   strictly below `1` for `b ≤ 5`).

(Behavioral equivocation and `n = 4, t = 1` threshold tightness separation for Dolev–Strong live in
`CslibFrontierTests/Crypto/UCDolevStrongProtocol.lean`.)
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveDynConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. Adaptive concrete UC witnesses (`AdaptiveConcrete`) -/

private def trivialIdFunc : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure none
  onBackdoor _ := pure ()

private def trivialIdProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  trivialIdFunc.toAdaptive fun _ _ _ => ()

private def idleErasingHybrid : AdaptiveHybridProtocol 1 Unit Bool Unit Unit Unit Bool Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | Sum.inl _ => pure (none, ())
      | Sum.inr _ => pure ((), ())
  }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private theorem trivialIdProto_adaptiveConcrete_roundTrip :
    (∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)),
        (∀ κ, (S_D.machine κ).IsBounded (κ + 2)) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto)
              (adaptiveDummyAdversary C₀ (Unit ⊕ RoutedNetQ 1 Unit Unit)
                (Unit ⊕ RoutedNetR Bool Unit)))
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S_D)
            AdaptiveEnvWithin (fun _ _ => 0)) ∧
      AdaptiveEmulatesDummy .adaptive trivialIdProto trivialIdProto ∧
      AdaptiveEmulates .adaptive trivialIdProto trivialIdProto := by
  have hDW : AdaptiveEmulatesDummyWithin .adaptive trivialIdProto trivialIdProto 1
      (fun _ _ => 0) :=
    fun C₀ => ⟨adaptiveDummyAdversary C₀ Unit Unit,
      fun κ => by simpa using adaptiveDummyAdversary_polyBounded C₀ Unit Unit κ,
      fun _ _ _ _ _ => by simp [adaptiveAdvantage]⟩
  have hHybridB : ∀ κ, (idleErasingHybrid.machine κ).IsBounded 0 := fun _ =>
    ⟨.pure _ _, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  have hDummy : ∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
          (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)),
        (∀ κ, (S_D.machine κ).IsBounded (κ + 2)) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto)
              (adaptiveDummyAdversary C₀ _ _))
            (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S_D)
            AdaptiveEnvWithin (fun _ _ => 0) := fun C₀ => by
    obtain ⟨S_D, hSD, hIndD⟩ := adaptiveEmulatesDummyWithin_to_game hDW C₀
    have hSD' : ∀ κ, (S_D.machine κ).IsBounded (κ + 1) := fun κ =>
      (hSD κ).mono (by simp only [Polynomial.eval_one]; omega)
    obtain ⟨hHD, hComp⟩ := composeAdaptive_dummy_indistinguishableWithin (.of_erasing rfl)
      (.of_erasing rfl) (.of_erasing rfl) hHybridB hSD' hIndD
    exact ⟨adaptiveHybridSim .adaptive C₀ S_D, hHD, hComp⟩
  have hDummy0 : ∀ C₀ : ℕ → Finset (Fin 1),
      ∃ S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
          (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit),
        (∀ κ, (S_D.machine κ).IsBounded 1) ∧
          Game.IndistinguishableWithin
            (adaptiveWorld .adaptive trivialIdProto (adaptiveDummyAdversary C₀ Unit Unit))
            (adaptiveWorld .adaptive trivialIdProto S_D) AdaptiveEnvWithin (fun _ _ => 0) :=
    fun C₀ =>
      let ⟨S_D, hSD, hInd⟩ := adaptiveEmulatesDummyWithin_to_game hDW C₀
      ⟨S_D, fun κ => by simpa only [Polynomial.eval_one] using hSD κ, hInd⟩
  have _ : AdaptiveEmulatesDummyWithin .adaptive trivialIdProto trivialIdProto 1 (fun _ _ => 0) :=
    adaptiveEmulatesDummyWithin_of_game fun C₀ =>
      let ⟨S_D, hSD, hInd⟩ := hDummy0 C₀
      ⟨S_D, fun κ => by simpa only [Polynomial.eval_one] using hSD κ, hInd⟩
  have hDummyAsym : AdaptiveEmulatesDummy .adaptive trivialIdProto trivialIdProto :=
    adaptiveEmulatesDummy_of_game (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩)
      (fun _ => negligible_zero) hDummy0
  have _ : AdaptiveEmulatesWithin .adaptive trivialIdProto trivialIdProto Polynomial.X
      (fun _ _ _ => 0) :=
    adaptiveEmulatesWithin_of_game (g := Polynomial.X) fun _ _ A qA hA => by
      obtain ⟨S, hS, hInd⟩ := adaptiveEmulatesWithin_to_game
        (AdaptiveEmulatesWithin.refl .adaptive trivialIdProto) A qA hA
      exact ⟨S, fun κ => by simpa only [Polynomial.eval_X] using hS κ, hInd⟩
  have _ : ∀ (AdvQ AdvR : Type)
      (A : AdaptiveAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
        (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit) AdvQ AdvR)
      (qA : ℕ → ℕ), (∀ κ, (A.machine κ).IsBounded (qA κ)) →
      ∃ S, (∀ κ, (S.machine κ).IsBounded (adaptiveCompSimBound 2 (qA κ))) ∧
        Game.IndistinguishableWithin
          (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) A)
          (adaptiveWorld .adaptive (composeAdaptive idleErasingHybrid trivialIdProto) S)
          AdaptiveEnvWithin (fun _ _ => 0) := by
    intro AdvQ AdvR A qA hA
    obtain ⟨S_D, hSD, hIndD⟩ := hDummy0 A.initial
    exact ⟨_, composeAdaptive_indistinguishableWithin A (.of_erasing rfl) (.of_erasing rfl)
      (.of_erasing rfl) hHybridB hSD hA hIndD⟩
  have hAsym : AdaptiveEmulates .adaptive trivialIdProto trivialIdProto :=
    adaptiveEmulates_of_game (simOverhead := fun _ q => q)
      (fun _ _ A qA hA => ⟨A, hA, Game.IndistinguishableWithin.refl _ _⟩)
      (fun pA => ⟨pA, fun _ => le_rfl⟩) (fun _ _ => negligible_zero)
  exact ⟨hDummy, hDummyAsym, hAsym⟩

private def trueOutputProto : AdaptiveProtocol 1 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | Sum.inl _ => pure (some true, ())
      | Sum.inr _ => pure ((), ())
  }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private def probePartyZeroEnv : AdaptiveEnvironment 1 Unit Bool
    (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit) := fun _ _ => do
  let out : Option Bool ← ProbOracleComp.query
    (spec := adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (Sum.inl (AdaptivePartyQ.party 0 ()))
  pure (match out with | some true => true | _ => false)

private theorem probePartyZeroEnv_bounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (probePartyZeroEnv κ z) 1 := by
  change OracleComp.IsQueryBounded
    (OracleComp.query (spec := probOracleSpec
      (adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)))
      (Sum.inr (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))) >>= fun out =>
        pure (match out with | some true => true | _ => false)) 1
  exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem eval_trueOutputProto_dummy :
    (adaptiveExec .adaptive trueOutputProto (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      probePartyZeroEnv 0 []).eval true = 1 := by
  rw [adaptiveExec_dummyAdversary]
  simp only [probePartyZeroEnv]
  have hstep :
      ((adaptiveRouter .adaptive trueOutputProto 0 ∅).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run
        { inner := (), corrupted := ∅, trace := fun _ => [()] } =
      pure (some true,
        { inner := (), corrupted := ∅, trace := fun _ => [(), ()] }) := by
    simp [adaptiveRouter, trueOutputProto, AdaptiveProtocol.recordSnapshot, StateT.run]
    rfl
  rw [Machine.run]
  change (Machine.closeProgram (ProbOracleComp.sample _ >>= fun s =>
    Prod.fst <$> (adaptiveRouter .adaptive trueOutputProto 0 ∅).runFrom
      (ProbOracleComp.query
        (spec := adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit)
          (AdaptiveNetR Bool Unit Unit))
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ())) >>= fun out =>
        pure (match out with | some true => true | _ => false)) s)).eval true = 1
  have hinit : (adaptiveRouter .adaptive trueOutputProto 0 ∅).init =
      pure { inner := (), corrupted := ∅, trace := fun _ => [()] } := by
    simp [adaptiveRouter, trueOutputProto, AdaptiveProtocol.applyInitialCorruptions]
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    hstep, pure_bind, Machine.runFrom_pure, map_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_apply]
  simp

private theorem eval_trivialIdProto_any
    (S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)) :
    (adaptiveExec .adaptive trivialIdProto S_D probePartyZeroEnv 0 []).eval true = 0 := by
  have hnone : ∀ s, ∃ s',
      ((adaptiveRouter .adaptive trivialIdProto 0 (S_D.initial 0)).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run s =
      pure (none, s') := fun s => by
    simp only [adaptiveRouter, trivialIdProto, IdealFunctionality.toAdaptive, trivialIdFunc,
      StateT.run]
    split_ifs
    · exact ⟨s, rfl⟩
    · exact ⟨_, rfl⟩
  have hstep : ∀ s, ∃ s',
      ((adaptiveExecMachine .adaptive trivialIdProto S_D 0).handle
        (Sum.inl (AdaptivePartyQ.party (0 : Fin 1) ()))).run s =
      pure (none, s') := fun s => by
    obtain ⟨s', hs'⟩ := hnone s.2
    refine ⟨(s.1, s'), ?_⟩
    simp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      StateT.run, StateT.lift]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hs', pure_bind, Machine.runFrom_pure,
      map_pure]
    rfl
  have hzero : ∀ s,
      (Machine.closeProgram (Prod.fst <$>
        (adaptiveExecMachine .adaptive trivialIdProto S_D 0).runFrom
          (probePartyZeroEnv 0 []) s)).eval true = 0 := fun s => by
    obtain ⟨s', hs'⟩ := hstep s
    simp only [probePartyZeroEnv]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hs', pure_bind, Machine.runFrom_pure,
      map_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_apply]
    simp
  rw [adaptiveExec, Machine.run, Machine.link, Machine.closeProgram_bind, ProbComp.eval_bind,
    PMF.bind_apply, tsum_eq_zero_iff]
  intro s
  rw [hzero s, mul_zero]

private theorem not_adaptiveWorld_indistinguishableWithin_leak
    (S_D : AdaptiveAdversary 1 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Unit Unit)) :
    ¬ Game.IndistinguishableWithin
      (adaptiveWorld .adaptive trueOutputProto (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
      (adaptiveWorld .adaptive trivialIdProto S_D)
      AdaptiveEnvWithin (fun _ _ => 1 / 4) := by
  intro hadv
  have hle := hadv 0 1 ⟨probePartyZeroEnv, []⟩ (probePartyZeroEnv_bounded 0 [])
  have hadv1 : Game.advantage
      (adaptiveWorld .adaptive trueOutputProto
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨probePartyZeroEnv, []⟩ 0)
      (adaptiveWorld .adaptive trivialIdProto S_D ⟨probePartyZeroEnv, []⟩ 0) = 1 := by
    rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    simp only [adaptiveWorld]
    rw [eval_trueOutputProto_dummy, eval_trivialIdProto_any S_D]
    norm_num
  rw [hadv1, ← NNReal.coe_le_coe] at hle
  norm_num at hle

/-! ### 2. Non-surjective `ZMod 7 × ZMod 7` Schnorr `SigmaZK` (`2 ^ (-128)`) -/

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev schnorr7Gen : ZMod 7 × ZMod 7 := (1, 0)

private def schnorr7Rel (w : ZMod 7) (x : ZMod 7 × ZMod 7) : Prop :=
  w • schnorr7Gen = x

private instance : DecidableRel schnorr7Rel := fun w x =>
  inferInstanceAs (Decidable (w • schnorr7Gen = x))

private theorem schnorr7Rel_mem_and_not_mem :
    (∃ w : ZMod 7, schnorr7Rel w (3, 0)) ∧ ¬ ∃ w : ZMod 7, schnorr7Rel w (0, 1) := by
  refine ⟨⟨3, by decide⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h2 := congrArg Prod.snd hw
  simp [schnorr7Gen] at h2

private noncomputable abbrev schnorr7 :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) schnorr7Gen

private noncomputable def schnorr7ParCommit (k : ℕ) (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((Fin k → ZMod 7 × ZMod 7) × (Fin k → ZMod 7)) := do
  let r ← ProbComp.uniform (Fin k → ZMod 7)
  return (fun i => r i • schnorr7Gen, r)

private noncomputable def schnorr7ParSim (k : ℕ) (x : ZMod 7 × ZMod 7) (e : Fin k → ZMod 7) :
    ProbComp ((Fin k → ZMod 7 × ZMod 7) × (Fin k → ZMod 7)) := do
  let z ← ProbComp.uniform (Fin k → ZMod 7)
  return (fun i => z i • schnorr7Gen - e i • x, z)

private theorem schnorr7ParCommit_realized (k : ℕ) :
    (schnorr7.parallelRepetition k).CommitRealizedBy (schnorr7ParCommit k) := by
  classical
  intro w x
  simp only [schnorr7ParCommit, SigmaProtocol.parallelRepetition, schnorr7, schnorr, linear,
    LinearMap.toSpanSingleton_apply, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    Probability.PMF.iid_map, Probability.PMF.iid_uniformOfFintype, PMF.map_comp, Function.comp_def]
  rfl

private theorem schnorr7ParSim_eval (k : ℕ) (x : ZMod 7 × ZMod 7) (e : Fin k → ZMod 7) :
    (schnorr7ParSim k x e).eval =
      SigmaProtocol.parallelSimulate
        (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7Gen)
          id (Function.Embedding.refl (ZMod 7))) k x e := by
  classical
  simp only [schnorr7ParSim, SigmaProtocol.parallelSimulate, linearSimulate,
    LinearMap.toSpanSingleton_apply, Function.Embedding.refl_apply, id_eq, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, Probability.PMF.piFin_eq_pi,
    Probability.PMF.pi_map, Probability.PMF.pi_uniformOfFintype, PMF.map_comp, Function.comp_def]
  rfl

private theorem sigmaZK_schnorr46_128bit {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7))
      (SigmaZKFullNetQ (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7)
        (Fin 46 → ZMod 7))
      (SigmaZKFullNetR (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7)
        (Fin 46 → ZMod 7))
      AdvQ AdvR) :
    Game.IndistinguishableWithin
      (ucGame (sigmaZKProtocol
        (constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46))) A)
      (ucGame (fzkMembership schnorr7Rel).toProtocol
        (compSim (sigmaZKSim
          (constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46))
          fun _ => schnorr7ParSim 46) A))
      (fun (_ _ : ℕ) _ => True)
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 128) := by
  have hrep := sigmaZK_parallelRepetition_indistinguishableWithin 46 schnorr7
    (schnorr7ParCommit 46) (schnorr7ParSim 46) (schnorr7ParCommit_realized 46)
    schnorr_specialSoundness schnorr_specialHVZK (schnorr7ParSim_eval 46) A
    (Within := fun (_ _ : ℕ) _ => True)
  refine hrep.mono fun _ _ => ?_
  rw [ZMod.card, ← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem sigmaZK_schnorr46_compose_128bit {NQ NR : Type}
    {π_com : Protocol 2 (ValComInput (Fin 46 → ZMod 7)) (ValComOutput (Fin 46 → ZMod 7)) NQ NR}
    (S_com : Adversary 2
      (RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) NQ)
      (RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) NR)
      (RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) CommitmentBackdoor)
      (RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) (Option (ValComOutput (Fin 46 → ZMod 7)))))
    {ε_com : ℕ → ℕ → ℝ≥0}
    (hcom : Game.IndistinguishableWithin
      (ucDummyGame π_com) (ucGame (fcomVal 1 (Fin 46 → ZMod 7)).toProtocol S_com)
      ucWithinCalls ε_com) :
    let cfg := constParams schnorr7Rel (schnorr7.parallelRepetition 46) (schnorr7ParCommit 46)
    Game.IndistinguishableWithin
      (ucDummyGame (compose (sigmaZKHybrid cfg) π_com))
      (ucGame (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg fun _ => schnorr7ParSim 46) (hybridSim S_com)))
      ucWithinCalls
      (fun κ qZ => ε_com κ (ucAbsorbBound qZ 4) + (2 : ℝ≥0)⁻¹ ^ 128) ∧
      ∀ (AdvQ AdvR : Type)
        (A : ExecAdversary 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7))
          (SigmaZKNetQ (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7) ⊕
            RoutedNetQ 2 (ValComInput (Fin 46 → ZMod 7)) NQ)
          (SigmaZKNetR (ZMod 7 × ZMod 7) (Fin 46 → ZMod 7 × ZMod 7) (Fin 46 → ZMod 7) ⊕
            RoutedNetR (ValComOutput (Fin 46 → ZMod 7)) NR) AdvQ AdvR)
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        Game.IndistinguishableWithin
          (ucGame (compose (sigmaZKHybrid cfg) π_com) A)
          (ucGame (fzkMembership cfg.rel).toProtocol
            (compSim (compSim (sigmaZKSim cfg fun _ => schnorr7ParSim 46) (hybridSim S_com)) A))
          ucWithinCalls
          (fun κ qZ => ε_com κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) 4) +
            (2 : ℝ≥0)⁻¹ ^ 128) := by
  classical
  intro cfg
  have hsec := sigmaZKSecurity_const (R := schnorr7Rel) (schnorr7.parallelRepetition 46)
    (schnorr7ParCommit 46) (schnorr7ParSim 46) (schnorr7ParCommit_realized 46)
    (SigmaProtocol.parallelRepetition_specialSoundness schnorr_specialSoundness)
    (SigmaProtocol.parallelRepetition_specialHVZK schnorr_specialHVZK) (schnorr7ParSim_eval 46)
  have hCom : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded 1 := fun _ _ _ => by
    simp only [cfg, constParams, schnorr7ParCommit]
    exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded 1 := fun _ =>
    ProbComp.isQueryBounded_uniform _
  have h7 : (Fintype.card (Fin 46 → ZMod 7) : ℝ≥0)⁻¹ ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, inv_pow, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  refine ⟨?_, fun _ _ A _ hA => ?_⟩
  · refine (sigmaZK_compose_indistinguishableWithin_dummy cfg hsec hCom hCh S_com hcom).mono
      fun _ _ => ?_
    rw [show 1 + 1 + 2 = 4 from rfl, max_eq_right zero_le]
    exact add_le_add_right h7 _
  · refine (sigmaZK_compose_indistinguishableWithin cfg hsec hCom hCh S_com A hA hcom).mono
      fun _ _ => ?_
    rw [show 1 + 1 + 2 = 4 from rfl, max_eq_right zero_le]
    exact add_le_add_right h7 _

/-! ### 3. Concrete dynamic multi-session UC with genuine `7⁻¹` single-session error -/

private noncomputable def schnorr7Commit (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let r ← ProbComp.uniform (ZMod 7)
  return (r • schnorr7Gen, r)

private noncomputable def schnorr7Sim (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let z ← ProbComp.uniform (ZMod 7)
  return (z • schnorr7Gen - e • x, z)

private def idleSchnorrDynHybrid : DynHybridProtocol ℕ 2 Unit Unit Unit Unit
    (ZKInput (ZMod 7 × ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7 × ZMod 7)) := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q _ => match q with
    | Sum.inl _ => pure (none, ())
    | Sum.inr _ => pure ((), ())
}

private theorem composeDyn_schnorr7_routerBound :
    let cfg := constParams schnorr7Rel schnorr7 schnorr7Commit
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn idleSchnorrDynHybrid (sigmaZKProtocol cfg)))
      (ucGame (composeDyn idleSchnorrDynHybrid (fzkMembership schnorr7Rel).toProtocol)
        (dynHybridSim (sigmaZKSim cfg fun _ => schnorr7Sim)))
      (StaticDynRouterWithin idleSchnorrDynHybrid)
      (fun _κ b => ((b + 1 : ℕ) : ℝ≥0) * (7 : ℝ≥0)⁻¹) ∧
      ∀ (AdvQ AdvR : Type)
        (A : ExecAdversary 2 Unit Unit
          (DynNetQ ℕ Unit (RoutedNetQ 2 (ZKInput (ZMod 7 × ZMod 7) (ZMod 7))
            (SigmaZKFullNetQ (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7))))
          (Unit ⊕ RoutedNetR (ZKOutput (ZMod 7 × ZMod 7))
            (SigmaZKFullNetR (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7)))
          AdvQ AdvR)
        (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
        Game.IndistinguishableWithin
          (ucGame (composeDyn idleSchnorrDynHybrid (sigmaZKProtocol cfg)) A)
          (ucGame (composeDyn idleSchnorrDynHybrid (fzkMembership schnorr7Rel).toProtocol)
            (compSim (dynHybridSim (sigmaZKSim cfg fun _ => schnorr7Sim)) A))
          ucWithinCalls
          (fun κ qZ =>
            ((ucAbsorbBound (ucAbsorbBound qZ (qA κ)) 0 + 1 : ℕ) : ℝ≥0) * (7 : ℝ≥0)⁻¹) := by
  intro cfg
  have hcom : schnorr7.CommitRealizedBy schnorr7Commit := fun w x => by
    simp only [schnorr7Commit, schnorr7, schnorr, linear, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply]
  have hsim : ∀ x e, (schnorr7Sim x e).eval =
      linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7Gen)
        id (Function.Embedding.refl (ZMod 7)) x e := fun x e => by
    simp only [schnorr7Sim, linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply,
      Function.Embedding.refl_apply, id_eq]
  have hsec := sigmaZKSecurity_const (R := schnorr7Rel) schnorr7 schnorr7Commit schnorr7Sim
    hcom schnorr_specialSoundness schnorr_specialHVZK hsim
  have hComB : ∀ κ w x, (cfg.sampleCommit κ w x).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ _ _ => by
      simp only [cfg, constParams, schnorr7Commit, Polynomial.eval_one]
      exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hChB : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ => by
      simp only [cfg, Polynomial.eval_one]
      exact ProbComp.isQueryBounded_uniform _
  have hSimB : ∀ κ x e, (schnorr7Sim x e).IsQueryBounded ((1 : Polynomial ℕ).eval κ) :=
    fun _ _ _ => by
      simp only [schnorr7Sim, Polynomial.eval_one]
      exact (ProbComp.isQueryBounded_uniform _).bind fun _ => .pure _ 0
  have hρ : ∀ κ C, (idleSchnorrDynHybrid κ C).IsBounded 0 := fun _ _ =>
    ⟨.pure _ _, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  have hπ : ∀ κ C, (sigmaZKProtocol cfg κ C).IsBounded 5 := fun κ C => by
    simpa [sigmaZKProtocol] using compose_polyBounded (sigmaZKHybrid_polyBounded cfg hComB hChB)
      (fcomVal_polyBounded 1 (ZMod 7)) κ C
  have hφ : ∀ κ C, ((fzkMembership schnorr7Rel).toProtocol κ C).IsBounded 0 := fun κ C => by
    simpa using fzkMembership_polyBounded schnorr7Rel κ C
  have hS : ∀ κ C, (sigmaZKSim cfg (fun _ => schnorr7Sim) κ C).IsBounded 4 := fun κ C => by
    simpa using sigmaZKSim_polyBounded cfg hChB hSimB κ C
  have hInd1 := (sigmaZK_indistinguishableWithin_dummy cfg hsec (Within := ucWithinCalls)).mono
    (fun _ _ => by rw [max_eq_right zero_le, ZMod.card])
  refine ⟨indistinguishableWithin_composeDyn_dummy_of_routerBound (SID := ℕ)
      (ρ := idleSchnorrDynHybrid) hπ hφ hS hInd1, fun _ _ A _ hA => ?_⟩
  exact indistinguishableWithin_composeDyn (SID := ℕ) A hρ hπ hφ hS hA hInd1

end CslibFrontierTests.Crypto.UCAdaptiveDynConcrete

/-!
## Module-mode client of `AdaptiveToStatic` and `AdaptiveDummyAdversary`

Ordinary `module` client exercising `AdaptiveAdversary.clampStatic`, the static-from-adaptive
emulation bridges (`AdaptiveEmulatesWithin.static_of_adaptive`,
`AdaptiveEmulates.static_of_adaptive`), and adaptive dummy-adversary completeness
(`adaptiveDummyAdversary`, `compAdaptiveSim`, `absorbAdaptiveAdversary`,
`adaptiveEmulates_iff_adaptiveEmulatesDummy`) through public exports alone.
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveDummyModule

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

-- Clamping any adversary enforces `NoNewCorrupt` and preserves `PolyBounded`, and `.static`
-- execution matches `.adaptive` execution with `clampStatic`.
example (P : AdaptiveProtocol 1 Unit Unit Unit Unit Unit)
    (Z : AdaptiveEnvironment 1 Unit Unit Unit (AdaptiveNetR Unit Unit Unit))
    (κ : ℕ) (z : List Bool) :
    let eagerCorruptAdv : AdaptiveAdversary 1 Unit Unit Unit Unit Unit
        Unit (AdaptiveNetR Unit Unit Unit) :=
      { initial := fun _ => ∅
        machine := fun _ =>
          { State := Unit
            init := pure ()
            handle := fun _ _ => do
              let r ← ProbOracleComp.query
                (spec := netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Unit))
                (.corrupt 0)
              pure (r, ()) } }
    eagerCorruptAdv.clampStatic.NoNewCorrupt ∧
      (eagerCorruptAdv.PolyBounded 1 → eagerCorruptAdv.clampStatic.PolyBounded 1) ∧
      adaptiveExec .static P eagerCorruptAdv Z κ z =
        adaptiveExec .adaptive P eagerCorruptAdv.clampStatic Z κ z := by
  intro eagerCorruptAdv
  exact ⟨eagerCorruptAdv.noNewCorrupt_clampStatic,
    fun hA => hA.clampStatic,
    adaptiveExec_static_eq_adaptive_clampStatic P eagerCorruptAdv Z κ z⟩

-- An ordinary client can compose `AdaptiveEmulatesWithin.refl`, `static_of_adaptive`, and
-- `emulatesDummyWithin` / `adaptiveEmulates_iff_adaptiveEmulatesDummy`.
example :
    let trivialIdeal : IdealFunctionality 1 Unit Unit Unit Unit :=
      { State := Unit
        init := fun _ _ => pure ()
        onInput := fun _ _ => pure none
        onBackdoor := fun _ => pure () }
    let trivialProtocol : AdaptiveProtocol 1 Unit Unit Unit Unit Unit :=
      trivialIdeal.toAdaptive fun _ _ _ => ()
    AdaptiveEmulatesWithin .static trivialProtocol trivialProtocol Polynomial.X (fun _ _ _ => 0) ∧
      AdaptiveEmulates .static trivialProtocol trivialProtocol ∧
      AdaptiveEmulatesDummyWithin .adaptive trivialProtocol trivialProtocol
        (Polynomial.X.comp (Polynomial.X + 1)) (fun _ _ => 0) ∧
      AdaptiveEmulatesDummy .adaptive trivialProtocol trivialProtocol := by
  intro trivialIdeal trivialProtocol
  have hwithin := AdaptiveEmulatesWithin.refl .adaptive trivialProtocol
  have hemul : AdaptiveEmulates .adaptive trivialProtocol trivialProtocol :=
    hwithin.emulates fun _ _ _ => by simp
  exact ⟨hwithin.static_of_adaptive, hemul.static_of_adaptive,
    hwithin.emulatesDummyWithin,
    (adaptiveEmulates_iff_adaptiveEmulatesDummy .adaptive trivialProtocol trivialProtocol).mp hemul⟩

-- Dummy-adversary execution and simulator composition work through ordinary imports.
example (P : AdaptiveProtocol 1 Unit Unit Unit Unit Unit)
    (A : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit (AdaptiveNetR Unit Unit Unit))
    (Zdummy : AdaptiveEnvironment 1 Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Unit))
    (Z : AdaptiveEnvironment 1 Unit Unit Unit (AdaptiveNetR Unit Unit Unit))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .adaptive P (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        Zdummy κ z =
      (adaptiveRouter .adaptive P κ ∅).run (Zdummy κ z) ∧
      adaptiveAdvantage .adaptive P P A
        (compAdaptiveSim (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) A)
        Z κ z =
      adaptiveAdvantage .adaptive P P
        (adaptiveDummyAdversary A.initial Unit Unit)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (absorbAdaptiveAdversary A Z) κ z :=
  ⟨adaptiveExec_dummyAdversary .adaptive P (fun _ => ∅) Zdummy κ z,
    adaptiveAdvantage_compAdaptiveSim .adaptive P P
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) A Z κ z⟩

section ConcreteAdaptiveToStatic

private def noisyBitReal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Bool
    init := (· == (0 : Fin 4)) <$> ProbComp.unifFin 3
    handle
      | .inl (_, _), b => pure (some b, b)
      | .inr _, b => pure ((), b) }
  view _ _ _ := ()
  onCorrupt _ _ b := b
  memory := .erasing

private def noisyBitIdeal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Bool
    init := pure false
    handle
      | .inl (_, _), b => pure (some b, b)
      | .inr _, b => pure ((), b) }
  view _ _ _ := ()
  onCorrupt _ _ b := b
  memory := .erasing

private theorem applyInitialCorruptions_const_onCorrupt
    (P : AdaptiveProtocol 2 Unit Bool Unit Unit Unit)
    (hcor : ∀ κ i s, P.onCorrupt κ i s = s)
    (κ : ℕ) (C : Finset (Fin 2)) (s : (P.machine κ).State) :
    P.applyInitialCorruptions κ C s = s := by
  simp only [AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hcor, ite_self]

private theorem noisyBitReal_runFrom_eq_ideal {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 Unit Bool Unit Unit Unit AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (sA : (A.machine κ).State) (b : Bool) :
    Prod.fst <$> (adaptiveExecMachine .adaptive noisyBitReal A κ).runFrom (Z κ z)
        (sA, { inner := b, corrupted := A.initial κ, trace := fun _ => [()] }) =
      Prod.fst <$> (adaptiveExecMachine .adaptive noisyBitIdeal A κ).runFrom (Z κ z)
        (sA, { inner := b, corrupted := A.initial κ, trace := fun _ => [()] }) := by
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine _ _ (fun _ => True) (· = ·) (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ _ rfl _ _ (fun _ _ _ h => by rw [h])
    fun q x₁ x₂ k₁ k₂ _ hx hcont => by
      subst hx
      rcases x₁ with ⟨sA₁, r₁⟩
      rcases q with (⟨i, u⟩ | _) | a
      · rw [show ((adaptiveExecMachine .adaptive noisyBitReal A κ).handle
              (.inl (.party i u))).run (sA₁, r₁) = _ from
            adaptiveExecMachine_handle_inl_party ..]
        exact bind_congr fun r => hcont r.1 r.2 r.2 rfl
      · rw [show ((adaptiveExecMachine .adaptive noisyBitReal A κ).handle
              (.inl .status)).run (sA₁, r₁) = _ from
            adaptiveExecMachine_handle_inl_status ..]
        exact bind_congr fun r => hcont r.1 r.2 r.2 rfl
      · dsimp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
          StateT.run]
        refine Eq.trans (bind_map_left _ _ _) (Eq.trans ?_ (bind_map_left _ _ _).symm)
        refine Machine.runFrom_intertwine _ _ (fun _ => True) (· = ·) _
          (OracleComp.QueriesSatisfy.of_forall (fun rq => by cases rq <;> trivial) _)
          _ _ rfl _ _ (fun r s₁' s₂' h => hcont r.1 (r.2, s₁') (r.2, s₂') (by rw [h]))
          fun rq r₁' r₂' _ _ _ hr hrc => by
            subst hr
            dsimp only [adaptiveRouter, noisyBitReal, noisyBitIdeal]
            exact bind_congr fun r => hrc r.1 r.2 r.2 rfl

private theorem noisyBitReal_adaptiveEmulates_quarter :
    AdaptiveEmulatesWithin .adaptive noisyBitReal noisyBitIdeal Polynomial.X
      (fun _ _ _ => (1 / 4 : ℝ≥0)) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, fun κ => by simp only [Polynomial.eval_X]; omega, fun Z _ _ κ z => ?_⟩
  let runAt (b : Bool) : PMF Bool :=
    Machine.closeEval (ProbOracleComp.sample (A.machine κ).init >>= fun sA =>
      Prod.fst <$> (adaptiveExecMachine .adaptive noisyBitReal A κ).runFrom (Z κ z)
        (sA, { inner := b, corrupted := A.initial κ, trace := fun _ => [()] }))
  have hreal : (adaptiveExec .adaptive noisyBitReal A Z κ z).eval =
      ((Probability.PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4))).bind runAt := by
    refine (congrArg Machine.closeEval
      (sample_adaptiveExecMachine_init .adaptive noisyBitReal A κ _)).trans ?_
    rw [Machine.closeEval_bind]
    have hinit : Machine.closeEval (ProbOracleComp.sample (noisyBitReal.machine κ).init) =
        (Probability.PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4)) := by
      change (noisyBitReal.machine κ).init.eval = _
      dsimp only [noisyBitReal]
      rw [ProbComp.eval_map, ProbComp.eval_unifFin]
    rw [hinit]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    simp only [applyInitialCorruptions_const_onCorrupt noisyBitReal (fun _ _ _ => rfl), runAt]
    rfl
  have hideal : (adaptiveExec .adaptive noisyBitIdeal A Z κ z).eval = runAt false := by
    refine (congrArg Machine.closeEval
      (sample_adaptiveExecMachine_init .adaptive noisyBitIdeal A κ _)).trans ?_
    simp only [applyInitialCorruptions_const_onCorrupt noisyBitIdeal (fun _ _ _ => rfl)]
    dsimp only [noisyBitIdeal]
    rw [ProbOracleComp.sample_pure, pure_bind]
    refine congrArg Machine.closeEval (bind_congr fun sA => ?_)
    exact (noisyBitReal_runFrom_eq_ideal A Z κ z sA false).symm
  rw [adaptiveAdvantage, hreal, hideal, ← NNReal.coe_le_coe, Game.coe_advantage,
    Game.succProbability, Game.succProbability]
  have hprob :
      ((((Probability.PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4))).bind runAt)
          true).toReal =
        (1 / 4 : ℝ) * (runAt true true).toReal + (3 / 4 : ℝ) * (runAt false true).toReal := by
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      Fin.sum_univ_four]
    simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Function.comp_apply]
    change (4 : ℝ)⁻¹ * (runAt true true).toReal + (4 : ℝ)⁻¹ * (runAt false true).toReal +
        (4 : ℝ)⁻¹ * (runAt false true).toReal + (4 : ℝ)⁻¹ * (runAt false true).toReal = _
    ring
  change
    |((((Probability.PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4))).bind runAt)
          true).toReal -
        ((runAt false) true).toReal| ≤
      _
  rw [hprob]
  have hbd (b : Bool) : 0 ≤ (runAt b true).toReal ∧ (runAt b true).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
  have ⟨_, ht1⟩ := hbd true
  have ⟨hf0, hf1⟩ := hbd false
  have hle : |(1 / 4 : ℝ) * (runAt true true).toReal +
      (3 / 4 : ℝ) * (runAt false true).toReal - (runAt false true).toReal| ≤ 1 / 4 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa using hle

private def adaptiveProbeProg :
    ProbOracleComp (netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
      (Unit × Unit) := do
  let _ ← ProbOracleComp.query
    (spec := netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (AdaptiveNetQ.corrupt (NetQ := Unit) (1 : Fin 2))
  let _ ← ProbOracleComp.query
    (spec := netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (AdaptiveNetQ.party (0 : Fin 2) ())
  let _ ← ProbOracleComp.query
    (spec := netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (AdaptiveNetQ.net ())
  pure ((), ())

private def adaptiveProbeAdv (C : ℕ → Finset (Fin 2)) :
    AdaptiveAdversary 2 Unit Bool Unit Unit Unit Unit Unit where
  initial := C
  machine _ := {
    State := Unit
    init := pure ()
    handle _ _ := adaptiveProbeProg }

private def staticProbeProg :
    ProbOracleComp (netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (Unit × Unit) := do
  let _ ← ProbOracleComp.query
    (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (.inl ((0 : Fin 2), ()))
  let _ ← ProbOracleComp.query
    (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (.inr ())
  pure ((), ())

private def staticProbeAdv : ExecAdversary 2 Unit Bool Unit Unit Unit Unit :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ _ := staticProbeProg }

private theorem adaptiveProbeProg_isQueryBounded :
    OracleComp.IsQueryBounded adaptiveProbeProg 3 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 2) fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private theorem staticProbeProg_isQueryBounded :
    OracleComp.IsQueryBounded staticProbeProg 2 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private def staticCheckEnv : Environment 2 Unit Bool Unit Unit :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Unit) (.inr ())
    let out : Option Bool ←
      ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Unit) (.inl ((1 : Fin 2), ()))
    pure (out == some true)

private theorem staticProbeAdv_polyBounded :
    staticProbeAdv.PolyBounded (Polynomial.C 2) := fun κ _ => by
  rw [Polynomial.eval_C]
  exact ⟨OracleComp.IsCostBounded.pure _ 2, fun _ _ => staticProbeProg_isQueryBounded⟩

private theorem staticCheckEnv_polyBounded :
    staticCheckEnv.PolyBounded (Polynomial.C 2) := fun κ _ => by
  rw [Polynomial.eval_C]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private theorem adaptiveProbeProg_lift_runFrom (κ : ℕ) :
    (adaptiveRouter .static noisyBitIdeal κ {0}).runFrom
        (liftAdaptiveNet (n := 2) (In := Unit) (Out := Bool) adaptiveProbeProg)
        { inner := false, corrupted := {0}, trace := fun _ => [()] } =
      pure (((), ()),
        { inner := false, corrupted := {0}, trace := fun _ => [(), (), ()] }) := by
  let rs0 : AdaptiveRouterState Bool Unit 2 :=
    { inner := false, corrupted := {0}, trace := fun _ => [()] }
  let rs1 : AdaptiveRouterState Bool Unit 2 :=
    { inner := false, corrupted := {0}, trace := fun _ => [(), ()] }
  let rs2 : AdaptiveRouterState Bool Unit 2 :=
    { inner := false, corrupted := {0}, trace := fun _ => [(), (), ()] }
  have hL :
      liftAdaptiveNet (n := 2) (In := Unit) (Out := Bool) adaptiveProbeProg =
        (ProbOracleComp.query (.inr (AdaptiveNetQ.corrupt (1 : Fin 2))) >>= fun _ =>
          ProbOracleComp.query (.inr (AdaptiveNetQ.party (0 : Fin 2) ())) >>= fun _ =>
          ProbOracleComp.query (.inr (AdaptiveNetQ.net ())) >>= fun _ =>
          pure ((), ())) := by
    simp only [liftAdaptiveNet, Machine.liftRightProgram, adaptiveProbeProg,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      OracleComp.sumHandler, ProbOracleComp.query]
  have h1 : ((adaptiveRouter .static noisyBitIdeal κ {0}).handle
      (.inr (AdaptiveNetQ.corrupt (1 : Fin 2)))).run rs0 =
      pure (AdaptiveNetR.corrupt none, rs0) := by
    simp only [adaptiveRouter, StateT.run, rs0]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  have h2 : ((adaptiveRouter .static noisyBitIdeal κ {0}).handle
      (.inr (AdaptiveNetQ.party (0 : Fin 2) ()))).run rs0 =
      pure (AdaptiveNetR.party (some false), rs1) := by
    simp only [adaptiveRouter, noisyBitIdeal, AdaptiveProtocol.recordSnapshot, StateT.run, rs0, rs1]
    split_ifs with h
    · rfl
    · exact absurd (by decide) h
  have h3 : ((adaptiveRouter .static noisyBitIdeal κ {0}).handle
      (.inr (AdaptiveNetQ.net ()))).run rs1 =
      pure (AdaptiveNetR.net (), rs2) := by
    simp only [adaptiveRouter, noisyBitIdeal, AdaptiveProtocol.recordSnapshot, StateT.run, rs1, rs2]
    rfl
  change (adaptiveRouter .static noisyBitIdeal κ {0}).runFrom
      (liftAdaptiveNet (n := 2) (In := Unit) (Out := Bool) adaptiveProbeProg) rs0 =
    pure (((), ()), rs2)
  rw [hL, Machine.runFrom_query_bind_of_pure _ h1, Machine.runFrom_query_bind_of_pure _ h2,
    Machine.runFrom_query_bind_of_pure _ h3]
  rfl

-- Budget bounds, `ucGame` lifting, and `toStaticUnit` non-vacuous execution.
example (κ : ℕ) (z : List Bool) :
    ((adaptiveProbeAdv (fun _ => {0})).clampStatic.machine κ).IsBounded 3 ∧
      ((AdaptiveAdversary.ofStatic (View := Unit) staticProbeAdv (fun _ => {0})).machine
        κ).IsBounded 2 ∧
      ((adaptiveProbeAdv (fun _ => {0})).toStaticUnit κ {0}).IsBounded 3 ∧
      ucGame noisyBitReal.toStatic staticProbeAdv ⟨{0}, staticCheckEnv, z⟩ κ =
        adaptiveWorld .adaptive noisyBitReal
          (AdaptiveAdversary.ofStatic staticProbeAdv (fun _ => {0}))
          (⟨{0}, staticCheckEnv, z⟩ : UCTest 2 Unit Bool Unit Unit).toAdaptive κ ∧
      ucGame noisyBitIdeal.toStatic (adaptiveProbeAdv (fun _ => {0})).toStaticUnit
          ⟨{0}, staticCheckEnv, z⟩ κ =
        PMF.pure false := by
  have hA : ((adaptiveProbeAdv (fun _ => {0})).machine κ).IsBounded 3 :=
    ⟨OracleComp.IsCostBounded.pure _ 3, fun _ _ => adaptiveProbeProg_isQueryBounded⟩
  have hSt : (staticProbeAdv κ {0}).IsBounded 2 :=
    ⟨OracleComp.IsCostBounded.pure _ 2, fun _ _ => staticProbeProg_isQueryBounded⟩
  refine ⟨AdaptiveAdversary.isBounded_clampStatic hA, AdaptiveAdversary.isBounded_ofStatic hSt,
    AdaptiveAdversary.isBounded_toStaticUnit hA,
    ucGame_toStatic_eq_adaptiveWorld_ofStatic .adaptive noisyBitReal staticProbeAdv
      (fun _ => {0}) ⟨{0}, staticCheckEnv, z⟩ κ rfl, ?_⟩
  change (exec noisyBitIdeal.toStatic (adaptiveProbeAdv (fun _ => {0})).toStaticUnit
    ((adaptiveProbeAdv (fun _ => {0})).initial κ) staticCheckEnv κ z).eval = PMF.pure false
  rw [exec_toStatic_eq_adaptiveExec_static_toStaticUnit noisyBitIdeal rfl
    (adaptiveProbeAdv (fun _ => {0})) staticCheckEnv κ z]
  refine (congrArg Machine.closeEval (sample_adaptiveExecMachine_init .static noisyBitIdeal
    (adaptiveProbeAdv (fun _ => {0})) κ _)).trans ?_
  simp only [applyInitialCorruptions_const_onCorrupt noisyBitIdeal (fun _ _ _ => rfl)]
  dsimp only [noisyBitIdeal, adaptiveProbeAdv, liftAdaptiveAdversary]
  rw [ProbOracleComp.sample_pure, pure_bind, ProbOracleComp.sample_pure, pure_bind]
  let M := adaptiveExecMachine .static noisyBitIdeal (adaptiveProbeAdv (fun _ => {0})) κ
  let rs0 : AdaptiveRouterState Bool Unit 2 :=
    { inner := false, corrupted := {0}, trace := fun _ => [()] }
  let rs2 : AdaptiveRouterState Bool Unit 2 :=
    { inner := false, corrupted := {0}, trace := fun _ => [(), (), ()] }
  have hZ : staticCheckEnv.toAdaptive κ z =
      (ProbOracleComp.query (.inr ()) >>= fun _ =>
        ProbOracleComp.query (.inl (AdaptivePartyQ.party (1 : Fin 2) ())) >>=
          fun (out : Option Bool) => pure (out == some true)) := by
    simp only [Environment.toAdaptive, staticCheckEnv, liftPartyQuery,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      OracleComp.sumHandler, ProbOracleComp.query]
    rfl
  have hadv : (M.handle (.inr ())).run ((), rs0) = pure ((), ((), rs2)) :=
    (congrArg (Equiv.prodAssoc _ _ _ <$> ·) (adaptiveProbeProg_lift_runFrom κ)).trans rfl
  have hparty : (M.handle (.inl (AdaptivePartyQ.party (1 : Fin 2) ()))).run ((), rs2) =
      pure (some false,
        ((), { inner := false, corrupted := {0}, trace := fun _ => [(), (), (), ()] })) := by
    refine (adaptiveExecMachine_handle_inl_party ..).trans ?_
    simp only [noisyBitIdeal, AdaptiveProtocol.recordSnapshot, StateT.run, rs2]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  have hrun : M.runFrom (staticCheckEnv.toAdaptive κ z) ((), rs0) =
      pure (false,
        ((), { inner := false, corrupted := {0}, trace := fun _ => [(), (), (), ()] })) := by
    rw [hZ, Machine.runFrom_query_bind_of_pure _ hadv]
    exact Machine.runFrom_query_bind_of_pure _ hparty _
  change Machine.closeEval (Prod.fst <$> M.runFrom (staticCheckEnv.toAdaptive κ z) ((), rs0)) =
    PMF.pure false
  rw [hrun]
  exact (congrArg Machine.closeEval (map_pure _ _)).trans (Machine.closeEval_pure false)

-- Universe-polymorphic (`ULift.{1} ℕ`) concrete transfers, multi-corruption `{0}` / `{0, 1}`,
-- and exact `κ = 0` (`ε = 2 ≥ 1`) vs. `κ = 1` (`ε = 1 / 4`) boundary.
example (κ : ℕ) (z : List Bool) :
    (∃ S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit Unit Unit, S.NoNewCorrupt ∧
      (∀ κ', (S.machine κ').IsBounded (κ' + (2 ^ κ' + 3))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld .static noisyBitReal (adaptiveProbeAdv (fun _ => {0})))
        (adaptiveWorld .static noisyBitIdeal S)
        (fun κ' (r : ULift.{1} ℕ) test => AdaptiveEnvWithin κ' r.down test)
        (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ S_ad : AdaptiveAdversary 2 Unit Bool Unit Unit Unit Unit Unit,
      (∀ κ', (S_ad.machine κ').IsBounded (κ' + (2 ^ κ' + 2))) ∧
      Game.IndistinguishableWithin (ucGame noisyBitReal.toStatic staticProbeAdv)
        (fun test κ' => adaptiveWorld .adaptive noisyBitIdeal S_ad test.toAdaptive κ')
        (fun κ' (r : ULift.{1} ℕ) test => test.corrupted = {0} ∧ ucWithinCalls κ' r.down test)
        (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ S_st : ExecAdversary 2 Unit Bool Unit Unit Unit Unit,
      (∀ κ' C', (S_st κ' C').IsBounded (κ' + (2 ^ κ' + 2))) ∧
      Game.IndistinguishableWithin (ucGame noisyBitReal.toStatic staticProbeAdv)
        (ucGame noisyBitIdeal.toStatic S_st)
        (fun κ' (r : ULift.{1} ℕ) test => ucWithinCalls κ' r.down test)
        (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      Game.advantage (ucGame noisyBitReal.toStatic staticProbeAdv ⟨{0}, staticCheckEnv, z⟩ κ)
        (ucGame noisyBitIdeal.toStatic S_st ⟨{0}, staticCheckEnv, z⟩ κ) ≤ 1 / 4 ∧
      Game.advantage (ucGame noisyBitReal.toStatic staticProbeAdv ⟨{0, 1}, staticCheckEnv, z⟩ κ)
        (ucGame noisyBitIdeal.toStatic S_st ⟨{0, 1}, staticCheckEnv, z⟩ κ) ≤ 1 / 4) ∧
    (∃ S_bd : ExecAdversary 2 Unit Bool Unit Unit Unit Unit,
      advantage noisyBitReal.toStatic noisyBitIdeal.toStatic staticProbeAdv S_bd {0}
        staticCheckEnv 0 z ≤ 2 ∧
      advantage noisyBitReal.toStatic noisyBitIdeal.toStatic staticProbeAdv S_bd {0}
        staticCheckEnv 1 z ≤ 1 / 4) := by
  have hA : ∀ κ', ((adaptiveProbeAdv (fun _ => {0})).machine κ').IsBounded (2 ^ κ' + 3) :=
    fun κ' => ⟨OracleComp.IsCostBounded.pure _ (2 ^ κ' + 3),
      fun _ _ => adaptiveProbeProg_isQueryBounded.mono (Nat.le_add_left 3 (2 ^ κ'))⟩
  have hS_bd : ∀ κ' C', (staticProbeAdv κ' C').IsBounded (2 ^ κ' + 2) := fun κ' _ =>
    ⟨OracleComp.IsCostBounded.pure _ (2 ^ κ' + 2),
      fun _ _ => staticProbeProg_isQueryBounded.mono (Nat.le_add_left 2 (2 ^ κ'))⟩
  obtain ⟨S, hno, hS, hInd1⟩ := adaptiveEmulatesWithin_to_static_game
    noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive
    (adaptiveProbeAdv (fun _ => {0})) (fun κ' => 2 ^ κ' + 3) hA
    (Resource := ULift.{1} ℕ) (Within := fun κ' r test => AdaptiveEnvWithin κ' r.down test)
    (fun _ r => r.down) (fun _ _ _ h => h)
  obtain ⟨S_ad, hSad, hInd2⟩ := adaptiveEmulatesWithin_to_staticUC_game
    noisyBitReal_adaptiveEmulates_quarter staticProbeAdv (fun _ => {0}) (fun κ' => 2 ^ κ' + 2)
    (fun κ' => hS_bd κ' {0}) (Resource := ULift.{1} ℕ)
    (Within := fun κ' r test => test.corrupted = {0} ∧ ucWithinCalls κ' r.down test)
    (fun _ r => r.down) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)
  obtain ⟨S_st, hSst, hInd3⟩ := adaptiveEmulatesWithin_to_ucGame_of_unitErasing
    (Q := noisyBitIdeal) rfl noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive
    staticProbeAdv (fun κ' => 2 ^ κ' + 2) hS_bd (Resource := ULift.{1} ℕ)
    (Within := fun κ' r test => ucWithinCalls κ' r.down test) (fun _ r => r.down) (fun _ _ _ h => h)
  have hZ : ucWithinCalls (n := 2) (In := Unit) (Out := Bool) (AdvQ := Unit) (AdvR := Unit)
      κ 2 ⟨{0}, staticCheckEnv, z⟩ :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0
  have hlarge : AdaptiveEmulatesWithin .static noisyBitReal noisyBitIdeal Polynomial.X
      (fun _ _ κ' => if κ' = 0 then (2 : ℝ≥0) else (1 / 4 : ℝ≥0)) :=
    noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive.mono
      (fun _ _ κ' => by
        split_ifs
        · rw [← NNReal.coe_le_coe]
          norm_num
        · exact le_rfl)
  obtain ⟨S_bd, _, _, _, hadv⟩ :=
    (adaptiveEmulatesWithin_to_static_emulatesWithin_of_unitErasing
      (Q := noisyBitIdeal) rfl hlarge) Unit Unit staticProbeAdv (Polynomial.C 2)
      staticProbeAdv_polyBounded
  exact ⟨⟨S, hno, fun κ' => by simpa only [Polynomial.eval_X] using hS κ', hInd1⟩,
    ⟨S_ad, fun κ' => by simpa only [Polynomial.eval_X] using hSad κ', hInd2⟩,
    ⟨S_st, fun κ' C' => by simpa only [Polynomial.eval_X] using hSst κ' C', hInd3,
      hInd3 κ (ULift.up 2) ⟨{0}, staticCheckEnv, z⟩ hZ,
      hInd3 κ (ULift.up 2) ⟨{0, 1}, staticCheckEnv, z⟩ hZ⟩,
    ⟨S_bd, by simpa using hadv {0} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded 0 z,
      by simpa using hadv {0} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded 1 z⟩⟩

-- Sharp `= 1` adaptive-vs-static separation and `< 3 / 4` `not_of_lt` refutations.
example (S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit
    (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (z : List Bool) :
    ∃ P Q : AdaptiveProtocol 2 Unit Bool Unit Unit Unit,
      AdaptiveEmulatesWithin .static P Q Polynomial.X (fun _ _ _ => 0) ∧
      (∃ S_st : ExecAdversary 2 Unit Bool Unit Unit Unit Unit,
        advantage P.toStatic Q.toStatic staticProbeAdv S_st {0} staticCheckEnv κ z = 0) ∧
      ¬ Game.IndistinguishableWithin
        (adaptiveWorld .adaptive P (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (adaptiveWorld .adaptive Q S)
        (fun κ (r : ULift.{1} ℕ) test => AdaptiveEnvWithin κ r.down test)
        (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      (∀ g : Polynomial ℕ,
        ¬ AdaptiveEmulatesWithin .adaptive P Q g (fun _ _ _ => (3 / 4 : ℝ≥0))) := by
  obtain ⟨P, Q, Z, _, _, hAdSt, hSt, hWithin, hAdv⟩ :=
    exists_unitErasing_static_eq_adaptive_advantage_one
  obtain ⟨S_st, _, _, _, hadv⟩ := hSt Unit Unit staticProbeAdv (Polynomial.C 2)
    staticProbeAdv_polyBounded
  refine ⟨P, Q, hAdSt,
    ⟨S_st, nonpos_iff_eq_zero.mp
      (hadv {0} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded κ z)⟩, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt κ (ULift.up 3) ⟨Z, z⟩ (hWithin κ z) ?_
    rw [hAdv S κ z]
    norm_num
  · intro g hem
    obtain ⟨S', _, _, _, hadv'⟩ := hem _ _
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) 1
      (adaptiveDummyAdversary_polyBounded (fun _ => ∅) Unit Unit)
    have hZ3 : Z.PolyBounded (Polynomial.C 3) := fun κ' z' => by
      rw [Polynomial.eval_C]
      exact hWithin κ' z'
    have hle := hadv' Z (Polynomial.C 3) hZ3 κ z
    have h1 := hAdv S' κ z
    rw [adaptiveWorld, adaptiveWorld] at h1
    rw [adaptiveAdvantage, h1] at hle
    exact absurd hle (by norm_num)

end ConcreteAdaptiveToStatic

end CslibFrontierTests.Crypto.UCAdaptiveDummyModule
