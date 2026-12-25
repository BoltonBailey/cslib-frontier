/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulReal
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulKernel
import CslibFrontier.Crypto.Protocols.UC.Machine.RunsTo

/-!
# Honest-Run Completeness Witness for `hComMulProtocol`

Constructs an explicit honest-execution environment `hComMulHonestEnv cap a b` (for `C = ∅` and
any capacity with `4 ≤ cap κ`) driving a complete session `mId = 0` of `hComMulProtocol cap` on
slot specification `⟨0, 1, 2, 3⟩` with inputs `(a, b)`:

* Initial commitments `(0, a)` and `(1, b)`, matching `reqMul 0 ⟨0, 1, 2, 3⟩` requests, and
  `initR 0` with bank-`0` commitment delivery of `slotR`.
* All `mulCheckReps κ` cut-and-choose OT setup rounds (`startOT0`, `startOT1`, string-OT delivery,
  `commitOT1`, auxiliary commitment deliveries, and `check0Com`).
* All `mulCheckReps κ` two-sided `K`-bit linear-check challenge rounds (`sendChal1`,
  `respondChal1`, `(linY1, linA1)` openings, `verifyChal1`, `sendChal2`, `(linY2, linA2)`
  openings, `respondChal2`, `linB2` openings, and `verifyChal2`).
* Beaver multiplication (`openD`, `openE`, `commitU`, `commitV`, `finish0`, `finish1`), verifying
  `queryMul 0` share reconstruction `(u ^^ v) = (a && b)` and peer linear openings of output slots
  `[2]` and `[3]`.

The proof transfers execution from `hComMulProtocol cap` to `fHComMul cap` paired with
`hComMulSim cap` via `eval_exec_hComMul_bothHonest`, then evaluates the ideal-world schedule by
continuation-passing Hoare triples (`Machine.RunsTo`) over setup and challenge loop invariants.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulHonestEnv`: explicit honest-execution environment driving a
  full multiplication session and output-opening check on `hComMulProtocol cap` at `C = ∅`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hComMulHonestEnv`: for every `cap`, `κ` with `4 ≤ cap κ`,
  `a b : Bool`, and `z : List Bool`, `hComMulHonestEnv cap a b` outputs `true` with probability `1`
  against `hComMulProtocol cap` and `dummyAdversary` at `C = ∅`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability

/-! ### Environment query shorthands and honest-execution environment -/

/-- Party-port query shorthand in `HComMulExecSpec`. -/
private abbrev hmulP (i : Fin 2) (x : HComMulInput) :
    ProbOracleComp HComMulExecSpec (Option HComMulOutput) :=
  ProbOracleComp.query (spec := HComMulExecSpec) (.inl (i, x))

/-- Outer protocol-network query shorthand in `HComMulExecSpec`. -/
private abbrev hmulOut (q : MulNetQ) :
    ProbOracleComp HComMulExecSpec (RoutedNetR HComMulOutput HComMulCompNetR) :=
  ProbOracleComp.query (spec := HComMulExecSpec) (.inr (.inr (.outer q)))

/-- Subroutine-`0` (`fHComAnd`) backdoor query shorthand in `HComMulExecSpec`. -/
private abbrev hmulSub0 (bq : HComAndBackdoor) :
    ProbOracleComp HComMulExecSpec (RoutedNetR HComMulOutput HComMulCompNetR) :=
  ProbOracleComp.query (spec := HComMulExecSpec) (.inr (.inr (.sub 0 (.inr bq))))

/-- Subroutine-`1` (`fotFixedLen.multiSession`) backdoor query shorthand in `HComMulExecSpec`. -/
private abbrev hmulSub1 (bq : SubSessionBackdoor MulOTSID OTBackdoor) :
    ProbOracleComp HComMulExecSpec (RoutedNetR HComMulOutput HComMulCompNetR) :=
  ProbOracleComp.query (spec := HComMulExecSpec) (.inr (.inr (.sub 1 (.inr bq))))

/-- Canonical distinct four-slot specification `⟨0, 1, 2, 3⟩` used by `hComMulHonestEnv`. -/
private abbrev hmulSpec0 : MulSpec := ⟨0, 1, 2, 3⟩

/-- Extracts the challenge bit-list from an outer `.challenge (some es)` network reply. -/
private abbrev hmulUnChal (r : RoutedNetR HComMulOutput HComMulCompNetR) : List Bool :=
  match r with
  | .inr (.inl (.challenge (some es))) => es
  | _ => []

/-- Honest-execution environment (`C = ∅`, `4 ≤ cap κ`) driving a full session `mId = 0` of
`hComMulProtocol cap` on slot specification `⟨0, 1, 2, 3⟩` with inputs `(a, b)`, delivering all
auxiliary commitments, string-OT outputs, two-sided `K`-bit linear-check openings, and Beaver
multiplication checks, then verifying `queryMul 0` share reconstruction `(u ^^ v) = (a && b)` and
peer linear openings of output slots `[2]` and `[3]`. -/
def hComMulHonestEnv (cap : ℕ → ℕ) (a b : Bool) :
    Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR) := fun κ _ => do
  let c := cap κ
  let K := mulCheckReps κ
  let L := mulOTLen κ
  let _ ← hmulP 0 (.commit 0 a)
  let _ ← hmulP 1 (.commit 1 b)
  let _ ← hmulP 0 (.reqMul 0 hmulSpec0)
  let _ ← hmulP 1 (.reqMul 0 hmulSpec0)
  let _ ← hmulOut (.initR 0)
  let _ ← hmulSub0 (.hcom ⟨0, .deliverCommit (slotR c κ 0)⟩)
  (List.range K).forM fun j => do
    let _ ← hmulOut (.startOT0 0 j)
    let _ ← hmulOut (.startOT1 0 j)
    let _ ← hmulSub1 ⟨⟨hmulSpec0, 0, j⟩, .deliver⟩
    let _ ← hmulOut (.commitOT1 0 j)
    (List.range (2 * K)).forM fun t => do
      let _ ← hmulSub0 (.hcom ⟨0, .deliverCommit (slotMaskR c κ 0 j t)⟩)
      pure ()
    (List.range L).forM fun t => do
      let _ ← hmulSub0 (.hcom ⟨0, .deliverCommit (slotMaskU c κ 0 j t)⟩)
      pure ()
    let _ ← hmulSub0 (.hcom ⟨1, .deliverCommit (slotChoiceC c κ 0 j)⟩)
    (List.range L).forM fun t => do
      let _ ← hmulSub0 (.hcom ⟨1, .deliverCommit (slotRecvV c κ 0 j t)⟩)
      pure ()
    let _ ← hmulOut (.check0Com 0 j)
    pure ()
  (List.range K).forM fun j => do
    let r1 ← hmulOut (.sendChal1 0 j)
    let es1 := hmulUnChal r1
    let _ ← hmulOut (.respondChal1 0 j es1)
    (List.range K).forM fun t => do
      let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linY1 c κ 0 j t (es1.getD t false))⟩)
      let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linA1 c κ 0 j t (es1.getD t false))⟩)
      pure ()
    let _ ← hmulOut (.verifyChal1 0 j)
    let r2 ← hmulOut (.sendChal2 0 j)
    let es2 := hmulUnChal r2
    (List.range K).forM fun t => do
      let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linY2 c κ 0 j t (es2.getD t false))⟩)
      let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linA2 c κ 0 j t (es2.getD t false))⟩)
      pure ()
    let _ ← hmulOut (.respondChal2 0 j es2)
    (List.range K).forM fun t => do
      let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen (linB2 c κ 0 j t (es2.getD t false) false)⟩)
      let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen (linB2 c κ 0 j t (es2.getD t false) true)⟩)
      pure ()
    let _ ← hmulOut (.verifyChal2 0 j)
    pure ()
  let _ ← hmulOut (.openD 0)
  let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linD c κ 0 0)⟩)
  let _ ← hmulOut (.openE 0)
  let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen (linE c κ 0 1)⟩)
  let _ ← hmulOut (.commitU 0)
  let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linCheckU c κ 0 2 false)⟩)
  let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linCheckU c κ 0 2 true)⟩)
  let _ ← hmulOut (.commitV 0)
  let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen (linCheckV c κ 0 3 false)⟩)
  let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen (linCheckV c κ 0 3 true)⟩)
  let _ ← hmulOut (.finish0 0)
  let _ ← hmulOut (.finish1 0)
  let o0 ← hmulP 0 (.queryMul 0)
  let o1 ← hmulP 1 (.queryMul 0)
  let _ ← hmulP 0 (.openLin [2])
  let _ ← hmulP 1 (.openLin [3])
  let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen [2]⟩)
  let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen [3]⟩)
  let op2 ← hmulP 1 (.queryOpen [2])
  let op3 ← hmulP 0 (.queryOpen [3])
  match o0, o1 with
  | some (.mulShare 0 u), some (.mulShare 0 v) =>
    pure ((u ^^ v) == (a && b) && op2 == some (.openedLin [2] u) &&
      op3 == some (.openedLin [3] v))
  | _, _ => pure false

/-! ### Ideal-world machine and query-stepping helpers -/

/-- Closed ideal-world UC execution machine for `(fHComMul cap)` and `hComMulSim cap` at `C = ∅`. -/
private abbrev hmulIdealM (cap : ℕ → ℕ) (κ : ℕ) :=
  execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ ∅

private theorem hmul_step_P {cap : ℕ → ℕ} {κ : ℕ} {β : Type}
    {sS : HComMulSimState} {sF : HComMulState} (i : Fin 2) (x : HComMulInput)
    {k : Option HComMulOutput → ProbOracleComp HComMulExecSpec β}
    {Q : β × (HComMulSimState × HComMulState) → Prop}
    (hk : (hmulIdealM cap κ).RunsTo (sS, (sF.stepInput i x).2) (k (sF.stepInput i x).1) Q) :
    (hmulIdealM cap κ).RunsTo (sS, sF) (hmulP i x >>= k) Q :=
  Machine.RunsTo.query_bind_of_eq
    ((closeEval_sim_inl cap κ ∅ i x sS sF).trans (by
      simp only [Finset.notMem_empty, ↓reduceIte]
      rfl)) hk

private theorem hmul_step_sub0 {cap : ℕ → ℕ} {κ : ℕ} {β : Type}
    {sS : HComMulSimState} {sF : HComMulState} (bq : HComAndBackdoor) (hcap : sF.cap = cap κ)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {Q : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r, (hmulIdealM cap κ).RunsTo
      ({ sS with hcom := (simSub0Pure (cap κ) ∅ (.inr bq) sS.hcom sF.hcomAnd).2.1 },
       { sF with hcomAnd := (simSub0Pure (cap κ) ∅ (.inr bq) sS.hcom sF.hcomAnd).2.2 })
      (k r) Q) :
    (hmulIdealM cap κ).RunsTo (sS, sF) (hmulSub0 bq >>= k) Q :=
  Machine.RunsTo.query_bind_of_eq
    (closeEval_sim_sub0 cap κ ∅ (.inr bq) sS sF hcap) (hk _)

private theorem hmul_step_sub1 {cap : ℕ → ℕ} {κ : ℕ} {β : Type}
    {sS : HComMulSimState} {sF : HComMulState} (sid : MulOTSID)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {Q : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r, (hmulIdealM cap κ).RunsTo
      ({ sS with ot := (multiOTStepBack ⟨sid, .deliver⟩ sS.ot).2 }, sF) (k r) Q) :
    (hmulIdealM cap κ).RunsTo (sS, sF) (hmulSub1 ⟨sid, .deliver⟩ >>= k) Q := by
  rcases sid with ⟨spec, mId, rep⟩
  exact Machine.RunsTo.query_bind_of_eq
    ((closeEval_sim_sub1 cap κ ∅ (.inr ⟨⟨spec, mId, rep⟩, .deliver⟩) sS sF).trans (by
      simp only [hComMulSimSub1, Finset.notMem_empty, decide_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, simEval_pure]
      rfl))
    (hk _)

private theorem hmul_step_out_eq {cap : ℕ → ℕ} {κ : ℕ} {β : Type}
    {sS sS' : HComMulSimState} {sF sF' : HComMulState} {q : MulNetQ} {r : MulNetR}
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {Q : β × (HComMulSimState × HComMulState) → Prop}
    (hq : ((hComMulSim cap κ ∅).handle (.inr (.outer q))).run sS = simOutTag <$> prog)
    (heval : simEval cap κ ∅ simOutTag prog sF = PMF.pure (.inr (.inl r), (sS', sF')))
    (hk : (hmulIdealM cap κ).RunsTo (sS', sF') (k (.inr (.inl r))) Q) :
    (hmulIdealM cap κ).RunsTo (sS, sF) (hmulOut q >>= k) Q :=
  Machine.RunsTo.query_bind_of_eq
    ((closeEval_sim_outer cap κ ∅ q sS sF hq).trans heval) hk

private theorem hmul_step_out_bind {cap : ℕ → ℕ} {κ : ℕ} {β ι : Type}
    {sS : HComMulSimState} {sF : HComMulState} {q : MulNetQ}
    {prog : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (μ : PMF ι)
    (g : ι → RoutedNetR HComMulOutput HComMulCompNetR × (HComMulSimState × HComMulState))
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {Q : β × (HComMulSimState × HComMulState) → Prop}
    (hq : ((hComMulSim cap κ ∅).handle (.inr (.outer q))).run sS = simOutTag <$> prog)
    (heval : simEval cap κ ∅ simOutTag prog sF = μ.bind fun x => PMF.pure (g x))
    (hk : ∀ x ∈ μ.support, (hmulIdealM cap κ).RunsTo (g x).2 (k (g x).1) Q) :
    (hmulIdealM cap κ).RunsTo (sS, sF) (hmulOut q >>= k) Q :=
  Machine.RunsTo.query_bind_of_pmf_bind μ g
    ((closeEval_sim_outer cap κ ∅ q sS sF hq).trans heval) hk

/-! ### Pure `HComMulSim` loop specifications -/

private theorem commitListPure_comDeliv_aborted (i : Fin 2) (slotFn : ℕ → ℕ)
    (bs : List Bool) (n : ℕ) (h : HComAndState) :
    ((commitListPure i slotFn bs n h).hcom.bank i).comDelivered = (h.hcom.bank i).comDelivered ∧
    ((commitListPure i slotFn bs n h).hcom.bank i).aborted = (h.hcom.bank i).aborted := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    dsimp only [commitListPure]
    rw [stepInput_commit_eq]
    split_ifs <;> simp [HComAndState.setBit, ih.1, ih.2]

private theorem pollCommitsPure_of_deliv {party : Fin 2} {slotFn : ℕ → ℕ} {N : ℕ} {h : HComAndState}
    (hdel : ∀ t < N, (h.hcom.bank (1 - party)).comDelivered (slotFn t) = true) :
    pollCommitsPure party slotFn N h = true :=
  (pollCommitsPure_eq_true_iff party slotFn N h).mpr fun t ht => by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hdel t ht]

private theorem setOpenedPairLoop_spec {linY linA : ℕ → Bool → List ℕ}
    {es ys as : List Bool} {K : ℕ}
    (hY : ∀ t₁ < K, ∀ t₂ < K, linY t₁ (es.getD t₁ false) = linY t₂ (es.getD t₂ false) → t₁ = t₂)
    (hA : ∀ t₁ < K, ∀ t₂ < K, linA t₁ (es.getD t₁ false) = linA t₂ (es.getD t₂ false) → t₁ = t₂)
    (hYA : ∀ t₁ < K, ∀ t₂ < K, linY t₁ (es.getD t₁ false) ≠ linA t₂ (es.getD t₂ false))
    (n : ℕ) (hn : n ≤ K) (h : HComAndState) :
    (setOpenedPairLoop linY linA es ys as n h).hcom.bank 1 = h.hcom.bank 1 ∧
    ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).cap = (h.hcom.bank 0).cap ∧
    ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).bits = (h.hcom.bank 0).bits ∧
    ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).comDelivered =
      (h.hcom.bank 0).comDelivered ∧
    ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).aborted = (h.hcom.bank 0).aborted ∧
    ∀ t < n,
      ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).opened
        (linY t (es.getD t false)) = some (ys.getD t false) ∧
      ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).opened
        (linA t (es.getD t false)) = some (as.getD t false) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨hb1, hcap, hbits, hcd, hab, hop⟩ := ih (Nat.le_of_succ_le hn)
    have hnK : n < K := Nat.lt_of_succ_le hn
    dsimp only [setOpenedPairLoop]
    refine ⟨by simp [HComAndState.setOpened, hb1], by simp [HComAndState.setOpened, hcap],
      by simp [HComAndState.setOpened, hbits], by simp [HComAndState.setOpened, hcd],
      by simp [HComAndState.setOpened, hab], fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · have htK : t < K := Nat.lt_trans hlt hnK
      have hneY1 : linY t (es.getD t false) ≠ linA n (es.getD n false) := hYA t htK n hnK
      have hneY2 : linY t (es.getD t false) ≠ linY n (es.getD n false) :=
        fun he => Nat.ne_of_lt hlt (hY t htK n hnK he)
      have hneA1 : linA t (es.getD t false) ≠ linA n (es.getD n false) :=
        fun he => Nat.ne_of_lt hlt (hA t htK n hnK he)
      have hneA2 : linA t (es.getD t false) ≠ linY n (es.getD n false) := (hYA n hnK t htK).symm
      dsimp only [HComAndState.setOpened]
      simp only [Function.update_self, Function.update_of_ne hneY1, Function.update_of_ne hneY2,
        Function.update_of_ne hneA1, Function.update_of_ne hneA2, (hop t hlt).1, (hop t hlt).2,
        and_self]
    · have hneYA : linY t (es.getD t false) ≠ linA t (es.getD t false) := hYA t hnK t hnK
      dsimp only [HComAndState.setOpened]
      simp only [Function.update_self, Function.update_of_ne hneYA, and_self]

private theorem checkRecvHonestPure_eq_passed {linY linA : ℕ → Bool → List ℕ}
    {es ys as : List Bool} {K : ℕ} {h : HComAndState}
    (hly : ys.length = K) (hla : as.length = K)
    (hY : ∀ t < K, (h.hcom.bank 0).opened (linY t (es.getD t false)) = some (ys.getD t false) ∧
      (h.hcom.bank 0).openDelivered (linY t (es.getD t false)) = true)
    (hA : ∀ t < K, (h.hcom.bank 0).opened (linA t (es.getD t false)) = some (as.getD t false) ∧
      (h.hcom.bank 0).openDelivered (linA t (es.getD t false)) = true) :
    checkRecvHonestPure linY linA es K h = .passed ys as := by
  have qOpen (ids : List ℕ) (v : Bool)
      (hp : (h.hcom.bank 0).opened ids = some v ∧ (h.hcom.bank 0).openDelivered ids = true) :
      (h.stepInput 1 (.queryOpen ids)).1 = some (.openedLin ids v) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hp.1, hp.2]
  suffices ∀ n ≤ K, checkRecvHonestPure linY linA es n h = .passed (ys.take n) (as.take n) by
    simpa only [List.take_of_length_le hly.le, List.take_of_length_le hla.le] using this K le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnK : n < K := Nat.lt_of_succ_le hn
    dsimp only [checkRecvHonestPure]
    rw [ih (Nat.le_of_succ_le hn), qOpen _ _ (hY n hnK), qOpen _ _ (hA n hnK)]
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hly ▸ hnK), List.getElem?_eq_getElem (hla ▸ hnK),
      Option.getD_some, Option.getD_some,
      ← List.take_succ_eq_append_getElem (hly ▸ hnK),
      ← List.take_succ_eq_append_getElem (hla ▸ hnK)]

private theorem setOpenedB2Loop_spec {c κ mId j : ℕ} (hj : j < mulCheckReps κ)
    {es ys as : List Bool} (n : ℕ) (hn : n ≤ mulCheckReps κ) (h : HComAndState) :
    (setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 0 = h.hcom.bank 0 ∧
    ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 1).cap = (h.hcom.bank 1).cap ∧
    ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 1).bits = (h.hcom.bank 1).bits ∧
    ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 1).comDelivered =
      (h.hcom.bank 1).comDelivered ∧
    ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 1).aborted = (h.hcom.bank 1).aborted ∧
    ∀ t < n, ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 1).opened
      (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) = some (as.getD t false) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨hb0, hcap, hbits, hcd, hab, hop⟩ := ih (Nat.le_of_succ_le hn)
    have hnK : n < mulCheckReps κ := Nat.lt_of_succ_le hn
    dsimp only [setOpenedB2Loop]
    refine ⟨by simp [HComAndState.setOpened, hb0], by simp [HComAndState.setOpened, hcap],
      by simp [HComAndState.setOpened, hbits], by simp [HComAndState.setOpened, hcd],
      by simp [HComAndState.setOpened, hab], fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · have hne : linB2 c κ mId j t (es.getD t false) (ys.getD t false) ≠
          linB2 c κ mId j n (es.getD n false) (ys.getD n false) := fun he => by
        have hh := congrArg List.head? he
        simp only [linB2, List.head?_cons, Option.some.injEq] at hh
        have hidx := (slotRecvV_inj hj (by unfold mulOTLen; omega)
          hj (by unfold mulOTLen; omega) hh).2.2
        omega
      dsimp only [HComAndState.setOpened]
      simp only [Function.update_self, Function.update_of_ne hne, hop t hlt]
    · dsimp only [HComAndState.setOpened]
      simp only [Function.update_self]

private theorem verifyB2SimPure_eq_passed {c κ mId j : ℕ} {es ys as : List Bool} {h : HComAndState}
    (hB2 : ∀ t < mulCheckReps κ,
      (h.hcom.bank 1).opened (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) =
        some (as.getD t false) ∧
      (h.hcom.bank 1).openDelivered (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) = true)
    (n : ℕ) (hn : n ≤ mulCheckReps κ) :
    verifyB2SimPure c κ mId j es ys as n h = .passed [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnK : n < mulCheckReps κ := Nat.lt_of_succ_le hn
    dsimp only [verifyB2SimPure]
    rw [ih (Nat.le_of_succ_le hn)]
    have qB : (h.stepInput 0
        (.queryOpen (linB2 c κ mId j n (es.getD n false) (ys.getD n false)))).1 =
        some (.openedLin (linB2 c κ mId j n (es.getD n false) (ys.getD n false))
          (as.getD n false)) := by
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
      simp only [show (1 - (0 : Fin 2) : Fin 2) = 1 from rfl, (hB2 n hnK).1, (hB2 n hnK).2,
        ↓reduceIte, Option.map_some, HComOutput.toAnd]
    rw [qB]
    simp

private theorem linYA_distinct (p2 : Bool) (c κ mId : ℕ) {j : ℕ} (hj : j < mulCheckReps κ)
    (es : List Bool) :
    let linY := if p2 then linY2 c κ mId j else linY1 c κ mId j
    let linA := if p2 then linA2 c κ mId j else linA1 c κ mId j
    (∀ t₁ < mulCheckReps κ, ∀ t₂ < mulCheckReps κ,
      linY t₁ (es.getD t₁ false) = linY t₂ (es.getD t₂ false) → t₁ = t₂) ∧
    (∀ t₁ < mulCheckReps κ, ∀ t₂ < mulCheckReps κ,
      linA t₁ (es.getD t₁ false) = linA t₂ (es.getD t₂ false) → t₁ = t₂) ∧
    (∀ t₁ < mulCheckReps κ, ∀ t₂ < mulCheckReps κ,
      linY t₁ (es.getD t₁ false) ≠ linA t₂ (es.getD t₂ false)) := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ he => ?_, fun t₁ ht₁ t₂ ht₂ he => ?_, fun t₁ ht₁ t₂ ht₂ he => ?_⟩
  · cases p2
    · have hh : slotMaskR c κ mId j t₁ = slotMaskR c κ mId j t₂ := by
        simpa [linY1] using congrArg List.head? he
      exact (slotMaskR_inj hj (by omega) hj (by omega) hh).2.2
    · have hh : slotMaskR c κ mId j (mulCheckReps κ + t₁) =
          slotMaskR c κ mId j (mulCheckReps κ + t₂) := by
        simpa [linY2] using congrArg List.head? he
      have hidx := (slotMaskR_inj hj (by omega) hj (by omega) hh).2.2
      omega
  · cases p2
    · have hh : slotMaskU c κ mId j (t₁ + 1) = slotMaskU c κ mId j (t₂ + 1) := by
        simpa [linA1] using congrArg List.head? he
      have hidx := (slotMaskU_inj hj (by unfold mulOTLen; omega) hj
        (by unfold mulOTLen; omega) hh).2.2
      omega
    · have hh : slotMaskU c κ mId j (mulCheckReps κ + t₁ + 1) =
          slotMaskU c κ mId j (mulCheckReps κ + t₂ + 1) := by
        simpa [linA2] using congrArg List.head? he
      have hidx := (slotMaskU_inj hj (by unfold mulOTLen; omega) hj
        (by unfold mulOTLen; omega) hh).2.2
      omega
  · cases p2
    · have hh : slotMaskR c κ mId j t₁ = slotMaskU c κ mId j (t₂ + 1) := by
        simpa [linY1, linA1] using congrArg List.head? he
      exact slotMaskR_ne_slotMaskU hj (by omega) hj (by unfold mulOTLen; omega) hh
    · have hh : slotMaskR c κ mId j (mulCheckReps κ + t₁) =
          slotMaskU c κ mId j (mulCheckReps κ + t₂ + 1) := by
        simpa [linY2, linA2] using congrArg List.head? he
      exact slotMaskR_ne_slotMaskU hj (by omega) hj (by unfold mulOTLen; omega) hh

/-! ### Auxiliary commitment-delivery and opening-delivery helpers -/

private structure AuxComPost (i : Fin 2) (h₀ h₁ : HComAndState) (P : ℕ → Prop) : Prop where
  other : h₁.hcom.bank (1 - i) = h₀.hcom.bank (1 - i)
  cap_eq : (h₁.hcom.bank i).cap = (h₀.hcom.bank i).cap
  bits_eq : (h₁.hcom.bank i).bits = (h₀.hcom.bank i).bits
  opened_eq : (h₁.hcom.bank i).opened = (h₀.hcom.bank i).opened
  openDeliv_eq : (h₁.hcom.bank i).openDelivered = (h₀.hcom.bank i).openDelivered
  aborted_false : (h₁.hcom.bank i).aborted = false
  mono : ∀ k, (h₀.hcom.bank i).comDelivered k = true → (h₁.hcom.bank i).comDelivered k = true
  deliv : ∀ k, P k → (h₁.hcom.bank i).comDelivered k = true

private theorem stepBackdoor_deliverCommit_aux {h : HComAndState} (i : Fin 2) (id : ℕ)
    (hab : (h.hcom.bank i).aborted = false) (hb : ((h.hcom.bank i).bits id).isSome = true) :
    AuxComPost i h (h.stepBackdoor (.hcom ⟨i, .deliverCommit id⟩)).2 (· = id) := by
  have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  simp only [hab, hb, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact ⟨Function.update_of_ne hne _ _, by simp, by simp, by simp, by simp, by simp,
    fun k hk => by by_cases hke : k = id <;> simp [hke, hk],
    fun k hk => by simp [hk]⟩

private theorem runs_deliverCommit_one {cap : ℕ → ℕ} {κ : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (i : Fin 2) (id : ℕ) (hcap : sF.cap = cap κ) (hge : cap κ ≤ id)
    (hab : (sS.hcom.hcom.bank i).aborted = false)
    (hb : ((sS.hcom.hcom.bank i).bits id).isSome = true) :
    (hmulIdealM cap κ).RunsTo (sS, sF) (hmulSub0 (.hcom ⟨i, .deliverCommit id⟩))
      fun ⟨_, sS', sF'⟩ =>
      sF' = sF ∧ sS'.hyb = sS.hyb ∧ sS'.ot = sS.ot ∧
      sS'.chal1Data = sS.chal1Data ∧ sS'.chal2Data = sS.chal2Data ∧
      AuxComPost i sS.hcom sS'.hcom (· = id) :=
  hmul_step_sub0 _ hcap fun _ => Machine.RunsTo.pure <| by
    have hlt : ¬ id < cap κ := Nat.not_lt.mpr hge
    simp only [simSub0Pure, hlt, ↓reduceIte, true_and]
    exact ⟨rfl, stepBackdoor_deliverCommit_aux i id hab hb⟩

private theorem runs_deliverCommit_loop {cap : ℕ → ℕ} {κ : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (i : Fin 2) (slotFn : ℕ → ℕ) (N : ℕ) (hcap : sF.cap = cap κ)
    (hge : ∀ t < N, cap κ ≤ slotFn t) (hab : (sS.hcom.hcom.bank i).aborted = false)
    (hb : ∀ t < N, ((sS.hcom.hcom.bank i).bits (slotFn t)).isSome = true) :
    (hmulIdealM cap κ).RunsTo (sS, sF)
      ((List.range N).forM fun t => do
        let _ ← hmulSub0 (.hcom ⟨i, .deliverCommit (slotFn t)⟩)
        pure ())
      fun ⟨_, sS', sF'⟩ =>
        sF' = sF ∧ sS'.hyb = sS.hyb ∧ sS'.ot = sS.ot ∧
        sS'.chal1Data = sS.chal1Data ∧ sS'.chal2Data = sS.chal2Data ∧
        AuxComPost i sS.hcom sS'.hcom (fun k => ∃ t < N, k = slotFn t) := by
  refine Machine.RunsTo.forRange (hmulIdealM cap κ)
    (fun n ⟨sS', sF'⟩ => sF' = sF ∧ sS'.hyb = sS.hyb ∧ sS'.ot = sS.ot ∧
      sS'.chal1Data = sS.chal1Data ∧ sS'.chal2Data = sS.chal2Data ∧
      AuxComPost i sS.hcom sS'.hcom (fun k => ∃ t < n, k = slotFn t))
    _ N (fun t ht ⟨sS1, sF1⟩ ⟨hsF1, hhyb, hot, hc1, hc2, hp⟩ => ?_) N le_rfl (sS, sF)
      ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, hab, fun _ h => h,
        fun _ ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩⟩
  refine Machine.RunsTo.bind
    (runs_deliverCommit_one i (slotFn t) (hsF1 ▸ hcap) (hge t ht) hp.aborted_false
      (hp.bits_eq ▸ hb t ht))
    fun _ ⟨sS2, sF2⟩ ⟨hsF2, hh2, ho2, hc12, hc22, hp2⟩ => Machine.RunsTo.pure
      ⟨hsF2.trans hsF1, hh2.trans hhyb, ho2.trans hot, hc12.trans hc1, hc22.trans hc2,
        ⟨hp2.other.trans hp.other, hp2.cap_eq.trans hp.cap_eq, hp2.bits_eq.trans hp.bits_eq,
          hp2.opened_eq.trans hp.opened_eq, hp2.openDeliv_eq.trans hp.openDeliv_eq,
          hp2.aborted_false, fun k hk => hp2.mono k (hp.mono k hk), fun k ⟨t', ht', hk⟩ => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
            · exact hp2.mono k (hp.deliv k ⟨t', hlt, hk⟩)
            · exact hp2.deliv k hk⟩⟩

private structure AuxOpenPost (i : Fin 2) (h₀ h₁ : HComAndState) (P : List ℕ → Prop) : Prop where
  other : h₁.hcom.bank (1 - i) = h₀.hcom.bank (1 - i)
  cap_eq : (h₁.hcom.bank i).cap = (h₀.hcom.bank i).cap
  bits_eq : (h₁.hcom.bank i).bits = (h₀.hcom.bank i).bits
  comDeliv_eq : (h₁.hcom.bank i).comDelivered = (h₀.hcom.bank i).comDelivered
  opened_eq : (h₁.hcom.bank i).opened = (h₀.hcom.bank i).opened
  aborted_false : (h₁.hcom.bank i).aborted = false
  mono : ∀ l, (h₀.hcom.bank i).openDelivered l = true → (h₁.hcom.bank i).openDelivered l = true
  deliv : ∀ l, P l → ((h₀.hcom.bank i).opened l).isSome = true →
    (h₁.hcom.bank i).openDelivered l = true

private theorem runs_deliverOpen_one {cap : ℕ → ℕ} {κ : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (i : Fin 2) (ids : List ℕ) (hcap : sF.cap = cap κ)
    (hnu : ids.all (· < cap κ) = false) (hab : (sS.hcom.hcom.bank i).aborted = false) :
    (hmulIdealM cap κ).RunsTo (sS, sF) (hmulSub0 (.hcom ⟨i, .deliverOpen ids⟩)) fun ⟨_, sS', sF'⟩ =>
      sF' = sF ∧ sS'.hyb = sS.hyb ∧ sS'.ot = sS.ot ∧
      sS'.chal1Data = sS.chal1Data ∧ sS'.chal2Data = sS.chal2Data ∧
      AuxOpenPost i sS.hcom sS'.hcom (· = ids) :=
  hmul_step_sub0 _ hcap fun _ => Machine.RunsTo.pure <| by
    have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    simp only [simSub0Pure, hnu, Bool.false_eq_true, ↓reduceIte, true_and]
    refine ⟨rfl, ?_⟩
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    cases ho : ((sS.hcom.hcom.bank i).opened ids).isSome <;>
      simp only [hab, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Function.update_eq_self]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, hab, fun _ h => h,
        fun l hl hs => nomatch (hl ▸ hs).symm.trans ho⟩
    · exact ⟨Function.update_of_ne hne _ _, by simp, by simp, by simp, by simp, by simp,
        fun l hl => by by_cases hle : l = ids <;> simp [hle, hl],
        fun l hl _ => by simp [hl]⟩

private theorem runs_deliverOpen2_loop {cap : ℕ → ℕ} {κ : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (i : Fin 2) (f0 f1 : ℕ → List ℕ) (K : ℕ)
    (hcap : sF.cap = cap κ)
    (hnu0 : ∀ t, (f0 t).all (· < cap κ) = false)
    (hnu1 : ∀ t, (f1 t).all (· < cap κ) = false)
    (hab : (sS.hcom.hcom.bank i).aborted = false) :
    (hmulIdealM cap κ).RunsTo (sS, sF)
      ((List.range K).forM fun t => do
        let _ ← hmulSub0 (.hcom ⟨i, .deliverOpen (f0 t)⟩)
        let _ ← hmulSub0 (.hcom ⟨i, .deliverOpen (f1 t)⟩)
        pure ())
      fun ⟨_, sS', sF'⟩ =>
        sF' = sF ∧ sS'.hyb = sS.hyb ∧ sS'.ot = sS.ot ∧
        sS'.chal1Data = sS.chal1Data ∧ sS'.chal2Data = sS.chal2Data ∧
        AuxOpenPost i sS.hcom sS'.hcom (fun l => ∃ t < K, l = f0 t ∨ l = f1 t) := by
  refine Machine.RunsTo.forRange (hmulIdealM cap κ)
    (fun n ⟨sS', sF'⟩ => sF' = sF ∧ sS'.hyb = sS.hyb ∧ sS'.ot = sS.ot ∧
      sS'.chal1Data = sS.chal1Data ∧ sS'.chal2Data = sS.chal2Data ∧
      AuxOpenPost i sS.hcom sS'.hcom (fun l => ∃ t < n, l = f0 t ∨ l = f1 t))
    _ K (fun t _ ⟨sS1, sF1⟩ ⟨hsF1, hhyb, hot, hc1, hc2, hp⟩ => ?_) K le_rfl (sS, sF)
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, hab, fun _ h => h,
      fun _ ⟨_, h, _⟩ _ => absurd h (Nat.not_lt_zero _)⟩⟩
  refine Machine.RunsTo.bind (runs_deliverOpen_one i _ (hsF1 ▸ hcap) (hnu0 t) hp.aborted_false)
    fun _ ⟨sS2, sF2⟩ ⟨hsF2, hh2, ho2, hc12, hc22, hp2⟩ =>
    Machine.RunsTo.bind
      (runs_deliverOpen_one i _ (hsF2.trans hsF1 ▸ hcap) (hnu1 t) hp2.aborted_false)
    fun _ ⟨sS3, sF3⟩ ⟨hsF3, hh3, ho3, hc13, hc23, hp3⟩ => Machine.RunsTo.pure
      ⟨hsF3.trans (hsF2.trans hsF1), hh3.trans (hh2.trans hhyb), ho3.trans (ho2.trans hot),
        hc13.trans (hc12.trans hc1), hc23.trans (hc22.trans hc2),
        ⟨hp3.other.trans (hp2.other.trans hp.other),
          hp3.cap_eq.trans (hp2.cap_eq.trans hp.cap_eq),
          hp3.bits_eq.trans (hp2.bits_eq.trans hp.bits_eq),
          hp3.comDeliv_eq.trans (hp2.comDeliv_eq.trans hp.comDeliv_eq),
          hp3.opened_eq.trans (hp2.opened_eq.trans hp.opened_eq), hp3.aborted_false,
          fun l hl => hp3.mono l (hp2.mono l (hp.mono l hl)),
          fun l ⟨t', ht', hl⟩ hs => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
            · exact hp3.mono l (hp2.mono l (hp.deliv l ⟨t', hlt, hl⟩ hs))
            · rcases hl with hl | hl
              · exact hp3.mono l (hp2.deliv l hl (hp.opened_eq ▸ hs))
              · exact hp3.deliv l hl (hp2.opened_eq ▸ hp.opened_eq ▸ hs)⟩⟩

private theorem runs_deliverOpenPair_loop {cap : ℕ → ℕ} {κ : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (linY linA : ℕ → Bool → List ℕ) (es ys as : List Bool) (K : ℕ)
    (hcap : sF.cap = cap κ) (hly : ys.length = K) (hla : as.length = K)
    (hnuY : ∀ t, (linY t (es.getD t false)).all (· < cap κ) = false)
    (hnuA : ∀ t, (linA t (es.getD t false)).all (· < cap κ) = false)
    (hab : (sS.hcom.hcom.bank 0).aborted = false)
    (hop : ∀ t < K,
      (sS.hcom.hcom.bank 0).opened (linY t (es.getD t false)) = some (ys.getD t false) ∧
      (sS.hcom.hcom.bank 0).opened (linA t (es.getD t false)) = some (as.getD t false)) :
    (hmulIdealM cap κ).RunsTo (sS, sF)
      ((List.range K).forM fun t => do
        let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linY t (es.getD t false))⟩)
        let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linA t (es.getD t false))⟩)
        pure ())
      fun ⟨_, sS', sF'⟩ =>
        sF' = sF ∧ sS'.hyb = sS.hyb ∧ sS'.ot = sS.ot ∧
        sS'.chal1Data = sS.chal1Data ∧ sS'.chal2Data = sS.chal2Data ∧
        sS'.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1 ∧
        (sS'.hcom.hcom.bank 0).cap = (sS.hcom.hcom.bank 0).cap ∧
        (sS'.hcom.hcom.bank 0).bits = (sS.hcom.hcom.bank 0).bits ∧
        (sS'.hcom.hcom.bank 0).comDelivered = (sS.hcom.hcom.bank 0).comDelivered ∧
        (sS'.hcom.hcom.bank 0).aborted = false ∧
        checkRecvHonestPure linY linA es K sS'.hcom = .passed ys as :=
  Machine.RunsTo.mono
    (runs_deliverOpen2_loop 0 (fun t => linY t (es.getD t false))
      (fun t => linA t (es.getD t false)) K hcap hnuY hnuA hab)
    fun ⟨_, _, _⟩ ⟨hsF', hhyb, hot, hc1, hc2, hp⟩ =>
      ⟨hsF', hhyb, hot, hc1, hc2, hp.other, hp.cap_eq, hp.bits_eq, hp.comDeliv_eq,
        hp.aborted_false,
        checkRecvHonestPure_eq_passed hly hla
          (fun t ht => ⟨hp.opened_eq ▸ (hop t ht).1,
            hp.deliv _ ⟨t, ht, Or.inl rfl⟩ (by rw [(hop t ht).1]; rfl)⟩)
          (fun t ht => ⟨hp.opened_eq ▸ (hop t ht).2,
            hp.deliv _ ⟨t, ht, Or.inr rfl⟩ (by rw [(hop t ht).2]; rfl)⟩)⟩

/-! ### Phase 1: initialization and cut-and-choose setup (`HMulSetupInv`) -/

/-- Initial honest two-party commitments `(0, a)` and `(1, b)` followed by matching `reqMul 0 sp`
submissions evaluate to `(((init c ∅).setBankBit 0 0 a).setBankBit 1 1 b).setMul 0
{ req := fun _ => some sp }` whenever `2 ≤ c` and `sp.inBounds c = true`. -/
private theorem stepInput_init_pair_reqMul_eq {c : ℕ} (hc : 2 ≤ c) {sp : MulSpec}
    (hinB : sp.inBounds c = true) (a b : Bool) :
    (((((HComMulState.init c ∅).stepInput 0 (.commit 0 a)).2.stepInput
      1 (.commit 1 b)).2.stepInput 0 (.reqMul 0 sp)).2.stepInput
      1 (.reqMul 0 sp)).2 =
      (((HComMulState.init c ∅).setBankBit 0 0 a).setBankBit 1 1 b).setMul 0
        { req := fun _ => some sp } := by
  have hc0 : 0 < c := by omega
  have hc1 : 1 < c := by omega
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [HComMulState.stepInput_commit_eq (i := 0) hc0 rfl,
    HComMulState.stepInput_commit_eq (i := 1)
      (by simpa [HComMulState.setBankBit, HComMulState.init, HComAndState.init, HCom2State.init,
        h10] using hc1)
      (by simp [HComMulState.setBankBit, HComMulState.init, HComAndState.init, HCom2State.init,
        h10]),
    HComMulState.stepInput_reqMul_eq (i := 0)
      (by simpa [HComMulState.cap, HComMulState.setBankBit, HComMulState.init, HComAndState.init,
        HCom2State.init] using hc0)
      (by simpa [HComMulState.cap, HComMulState.setBankBit, HComMulState.init, HComAndState.init,
        HCom2State.init] using hinB) rfl,
    HComMulState.stepInput_reqMul_eq (i := 1)
      (by simpa [HComMulState.cap, HComMulState.setMul, HComMulState.setBankBit, HComMulState.init,
        HComAndState.init, HCom2State.init] using hc0)
      (by simpa [HComMulState.cap, HComMulState.setMul, HComMulState.setBankBit, HComMulState.init,
        HComAndState.init, HCom2State.init] using hinB)
      (by simp [HComMulState.setMul, HComMulState.setBankBit, HComMulState.init, h10])]
  have hreq : Function.update (Function.update (fun (_ : Fin 2) => (none : Option MulSpec))
      0 (some sp)) 1 (some sp) = fun _ => some sp := by
    funext i
    fin_cases i <;> rfl
  simp [HComMulState.setMul, Function.update_idem, HComMulState.setBankBit, HComMulState.init, hreq]

/-- Base ideal state after parties `0` and `1` commit `(0, a)` and `(1, b)` and both submit
`reqMul 0 hmulSpec0`. -/
private def hmulIdealBase (c : ℕ) (a b : Bool) : HComMulState :=
  (((HComMulState.init c ∅).setBankBit 0 0 a).setBankBit 1 1 b).setMul 0
    { req := fun _ => some hmulSpec0 }

private theorem hmulIdealBase_props (c : ℕ) (a b : Bool) :
    (hmulIdealBase c a b).cap = c ∧ (hmulIdealBase c a b).corrupt = ∅ ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 0).cap = c ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 1).cap = c ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 0).aborted = false ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 1).aborted = false ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 0).bits 0 = some a ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 0).bits 2 = none ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 1).bits 1 = some b ∧
    ((hmulIdealBase c a b).hcomAnd.hcom.bank 1).bits 3 = none ∧
    (hmulIdealBase c a b).mulSlots 0 = { req := fun _ => some hmulSpec0 } := by
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h31 : (3 : ℕ) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [hmulIdealBase, HComMulState.cap, HComMulState.setMul, HComMulState.setBankBit,
    HComMulState.init, HComAndState.init, HCom2State.init, h20, h31, h10, h01]

/-- Loop invariant after `n` iterations of the `mulCheckReps κ` OT-setup and commitment-delivery
rounds on session `0`. -/
private structure HMulSetupInv (c κ : ℕ) (a b : Bool) (n : ℕ)
    (sS : HComMulSimState) (sF : HComMulState) : Prop where
  sf_eq : sF = hmulIdealBase c a b
  capS0 : (sS.hcom.hcom.bank 0).cap = c + c * mulSlotStride κ
  capS1 : (sS.hcom.hcom.bank 1).cap = c + c * mulSlotStride κ
  abS0 : (sS.hcom.hcom.bank 0).aborted = false
  abS1 : (sS.hcom.hcom.bank 1).aborted = false
  delivR : (sS.hcom.hcom.bank 0).comDelivered (slotR c κ 0) = true
  p0_req : sS.hyb.p0.req 0 = some hmulSpec0
  p0_rBit : sS.hyb.p0.rBit 0 = some false
  p0_ab : sS.hyb.p0.aborted 0 = false
  p1_ab : sS.hyb.p1.aborted 0 = false
  p1_req : 0 < n → sS.hyb.p1.req 0 = some hmulSpec0
  done_ot0 : ∀ k < n, (sS.hyb.p0.otData 0 k).isSome = true
  done_ch1 : ∀ k < n, sS.hyb.p1.choice 0 k = some false
  done_rv1 : ∀ k < n, (sS.hyb.p1.recvV 0 k).isSome = true
  done_rd0 : ∀ k < n, sS.hyb.p1.ready0 0 k = true
  done_delC : ∀ k < n, (sS.hcom.hcom.bank 1).comDelivered (slotChoiceC c κ 0 k) = true
  done_delV : ∀ k < n, ∀ t < mulOTLen κ,
    (sS.hcom.hcom.bank 1).comDelivered (slotRecvV c κ 0 k t) = true
  fresh_ot0 : ∀ k, n ≤ k → sS.hyb.p0.otData 0 k = none
  fresh_ch1 : ∀ k, n ≤ k → sS.hyb.p1.choice 0 k = none
  fresh_rv1 : ∀ k, n ≤ k → sS.hyb.p1.recvV 0 k = none
  fresh_rd0 : ∀ k, n ≤ k → sS.hyb.p1.ready0 0 k = false
  fresh_otSub : ∀ k, n ≤ k → sS.ot ⟨hmulSpec0, 0, k⟩ = { msgLen := mulOTLen κ }
  fresh_chal : sS.hyb.p1.chal1 0 = (fun _ => none) ∧ sS.hyb.p0.chal1Done 0 = (fun _ => false) ∧
    sS.hyb.p1.check1Ok 0 = (fun _ => none) ∧ sS.hyb.p0.chal2 0 = (fun _ => none) ∧
    sS.chal2Data 0 = (fun _ => none) ∧ sS.hyb.p1.check2Ok 0 = (fun _ => none) ∧
    sS.hyb.p0.sessOk 0 = (fun _ => none)
  fresh_beav : sS.hyb.p0.beaverD 0 = none ∧ sS.hyb.p0.beaverU 0 = none ∧
    sS.hyb.p0.outShare 0 = none ∧ sS.hyb.p1.beaverE 0 = none ∧
    sS.hyb.p1.beaverV 0 = none ∧ sS.hyb.p1.outShare 0 = none

/-- Steps initial commitments `(0, a)` and `(1, b)`, both `reqMul 0 ⟨0, 1, 2, 3⟩` requests,
`initR 0`, and `deliverCommit (slotR (cap κ) κ 0)` into `HMulSetupInv (cap κ) κ a b 0`. -/
private theorem runs_hmul_init {cap : ℕ → ℕ} {κ : ℕ} {β : Type} (hc : 4 ≤ cap κ) (a b : Bool)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r sS sF, HMulSetupInv (cap κ) κ a b 0 sS sF →
      (hmulIdealM cap κ).RunsTo (sS, sF) (k r) R) :
    (hmulIdealM cap κ).RunsTo (HComMulSimState.init (cap κ) κ, HComMulState.init (cap κ) ∅)
      (do
        let _ ← hmulP 0 (.commit 0 a)
        let _ ← hmulP 1 (.commit 1 b)
        let _ ← hmulP 0 (.reqMul 0 hmulSpec0)
        let _ ← hmulP 1 (.reqMul 0 hmulSpec0)
        let _ ← hmulOut (.initR 0)
        let r ← hmulSub0 (.hcom ⟨0, .deliverCommit (slotR (cap κ) κ 0)⟩)
        k r)
      R := by
  have hc0 : 0 < cap κ := by omega
  have hinB : hmulSpec0.inBounds (cap κ) = true := by
    simp only [MulSpec.inBounds, decide_eq_true_eq]
    omega
  refine hmul_step_P 0 (.commit 0 a) <| hmul_step_P 1 (.commit 1 b) <|
    hmul_step_P 0 (.reqMul 0 hmulSpec0) <| hmul_step_P 1 (.reqMul 0 hmulSpec0) ?_
  rw [stepInput_init_pair_reqMul_eq (by omega) hinB a b]
  change (hmulIdealM cap κ).RunsTo (_, hmulIdealBase (cap κ) a b) _ _
  have hbp := hmulIdealBase_props (cap κ) a b
  let sS0 := HComMulSimState.init (cap κ) κ
  let sS1 : HComMulSimState :=
    { sS0 with
      hyb := { sS0.hyb with p0 := { sS0.hyb.p0 with
        req := Function.update sS0.hyb.p0.req 0 (some hmulSpec0)
        rBit := Function.update sS0.hyb.p0.rBit 0 (some false) } }
      hcom := (sS0.hcom.stepInput 0 (.commit (slotR (cap κ) κ 0) false)).2 }
  refine hmul_step_out_eq (sS' := sS1) (sF' := hmulIdealBase (cap κ) a b) (r := .ack) rfl
    (by
      simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, decide_true, sS0,
        HComMulSimState.init, Option.isNone_none, Bool.not_false, Bool.and_self,
        simEval_qIdealBack_bind, HComMulState.stepBackdoor, hbp.1, hbp.2.2.2.2.2.2.2.2.2.2,
        ProbComp.eval_pure, PMF.pure_bind, simEval_pure, sS1]) ?_
  have hrLt : slotR (cap κ) κ 0 < cap κ + cap κ * mulSlotStride κ := slotR_lt hc0
  have hbR : ((sS1.hcom.hcom.bank 0).bits (slotR (cap κ) κ 0)).isSome = true := by
    simp [sS1, sS0, HComMulSimState.init, HComAndState.init, HCom2State.init,
      HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hrLt]
  have hab1 : (sS1.hcom.hcom.bank 0).aborted = false := by
    simp [sS1, sS0, HComMulSimState.init, HComAndState.init, HCom2State.init,
      HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hrLt]
  refine Machine.RunsTo.bind
    (runs_deliverCommit_one 0 (slotR (cap κ) κ 0) hbp.1 (c_le_slotR ..) hab1 hbR)
    fun r ⟨sS2, sF2⟩ ⟨hsF2, hhyb, hot, _, hc2D, hp⟩ => hk r sS2 sF2 ?_
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hbk1 : sS2.hcom.hcom.bank 1 = sS1.hcom.hcom.bank 1 := hp.other
  have h0lt {P : Prop} {n : ℕ} (h : n < 0) : P := absurd h (Nat.not_lt_zero _)
  exact ⟨hsF2,
    hp.cap_eq.trans (by simp [sS1, sS0, HComMulSimState.init, HComAndState.init,
      HCom2State.init, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, hrLt]),
    by simp [hbk1, sS1, sS0, HComMulSimState.init, HComAndState.init, HCom2State.init,
      HComAndState.stepInput, HCom2State.stepInput, h10],
    hp.aborted_false,
    by simp [hbk1, sS1, sS0, HComMulSimState.init, HComAndState.init, HCom2State.init,
      HComAndState.stepInput, HCom2State.stepInput, h10],
    hp.deliv _ rfl, by simp [hhyb, sS1], by simp [hhyb, sS1],
    by simp [hhyb, sS1, sS0, HComMulSimState.init],
    by simp [hhyb, sS1, sS0, HComMulSimState.init],
    h0lt, fun _ => h0lt, fun _ => h0lt, fun _ => h0lt, fun _ => h0lt, fun _ => h0lt,
    fun _ h _ _ => h0lt h,
    fun _ _ => by simp [hhyb, sS1, sS0, HComMulSimState.init],
    fun _ _ => by simp [hhyb, sS1, sS0, HComMulSimState.init],
    fun _ _ => by simp [hhyb, sS1, sS0, HComMulSimState.init],
    fun _ _ => by simp [hhyb, sS1, sS0, HComMulSimState.init],
    fun _ _ => by simp [hot, sS1, sS0, HComMulSimState.init],
    by simp [hhyb, hc2D, sS1, sS0, HComMulSimState.init],
    by simp [hhyb, sS1, sS0, HComMulSimState.init]⟩

/-- Simulator state after `startOT0 0 j`, `startOT1 0 j`, `sub 1 .deliver`, and `commitOT1 0 j` at
`C = ∅`. -/
private def hmulSetupOTState (c κ j : ℕ) (sS : HComMulSimState) : HComMulSimState :=
  let zsR := List.replicate (2 * mulCheckReps κ) false
  let zsU := List.replicate (mulOTLen κ) false
  let hc0a := commitListPure 0 (slotMaskR c κ 0 j) zsR (2 * mulCheckReps κ) sS.hcom
  let hc0b := commitListPure 0 (slotMaskU c κ 0 j) zsU (mulOTLen κ) hc0a
  let hc1a := (hc0b.stepInput 1 (.commit (slotChoiceC c κ 0 j) false)).2
  let hc1b := commitListPure 1 (slotRecvV c κ 0 j) zsU (mulOTLen κ) hc1a
  let ot1 := (multiOTStepIn 0 ⟨⟨hmulSpec0, 0, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2
  let ot2 := (multiOTStepIn 1 ⟨⟨hmulSpec0, 0, j⟩, .choose false⟩ ot1).2
  let ot3 := (multiOTStepBack ⟨⟨hmulSpec0, 0, j⟩, .deliver⟩ ot2).2
  { sS with
    hyb :=
      { p0 := { sS.hyb.p0 with
          otData := Function.update sS.hyb.p0.otData 0
            (Function.update (sS.hyb.p0.otData 0) j (some (zsR, zsU))) }
        p1 := { sS.hyb.p1 with
          req := Function.update sS.hyb.p1.req 0 (some hmulSpec0)
          choice := Function.update sS.hyb.p1.choice 0
            (Function.update (sS.hyb.p1.choice 0) j (some false))
          recvV := Function.update sS.hyb.p1.recvV 0
            (Function.update (sS.hyb.p1.recvV 0) j (some zsU)) } }
    hcom := hc1b
    ot := ot3 }

/-- Steps `startOT0 0 j`, `startOT1 0 j`, `sub 1 .deliver`, and `commitOT1 0 j` into
`hmulSetupOTState (cap κ) κ j sS`. -/
private theorem runs_setup_ot_steps {cap : ℕ → ℕ} {κ j : ℕ} {β : Type} (hc : 4 ≤ cap κ)
    (hj : j < mulCheckReps κ) {a b : Bool} {sS : HComMulSimState} {sF : HComMulState}
    (hI : HMulSetupInv (cap κ) κ a b j sS sF)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r sS' sF', sS' = hmulSetupOTState (cap κ) κ j sS ∧ sF' = sF →
      (hmulIdealM cap κ).RunsTo (sS', sF') (k r) R) :
    (hmulIdealM cap κ).RunsTo (sS, sF)
      (do
        let _ ← hmulOut (.startOT0 0 j)
        let _ ← hmulOut (.startOT1 0 j)
        let _ ← hmulSub1 ⟨⟨hmulSpec0, 0, j⟩, .deliver⟩
        let r ← hmulOut (.commitOT1 0 j)
        k r)
      R := by
  have hc0 : 0 < cap κ := by omega
  have hbp := hmulIdealBase_props (cap κ) a b
  have hsf := hI.sf_eq
  let zsR := List.replicate (2 * mulCheckReps κ) false
  let zsU := List.replicate (mulOTLen κ) false
  let hc0a := commitListPure 0 (slotMaskR (cap κ) κ 0 j) zsR (2 * mulCheckReps κ) sS.hcom
  let hc0b := commitListPure 0 (slotMaskU (cap κ) κ 0 j) zsU (mulOTLen κ) hc0a
  let ot1 := (multiOTStepIn 0 ⟨⟨hmulSpec0, 0, j⟩, .send ⟨zsU, zsU⟩⟩ sS.ot).2
  let sS1 : HComMulSimState :=
    { sS with
      hyb := { sS.hyb with p0 := { sS.hyb.p0 with
        otData := Function.update sS.hyb.p0.otData 0
          (Function.update (sS.hyb.p0.otData 0) j (some (zsR, zsU))) } }
      hcom := hc0b, ot := ot1 }
  refine hmul_step_out_eq (sS' := sS1) (sF' := sF) (r := .ack) rfl
    (by simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true,
      hI.fresh_ot0 j le_rfl, Option.isNone_none, hI.p0_ab, Bool.not_false, Bool.and_self,
      hI.p0_req, hI.p0_rBit, simEval_pure, sS1, hc0b, hc0a, ot1, zsR, zsU]) ?_
  let ot2 := (multiOTStepIn 1 ⟨⟨hmulSpec0, 0, j⟩, .choose false⟩ ot1).2
  let p1a : MulP1State := { sS.hyb.p1 with
    req := Function.update sS.hyb.p1.req 0 (some hmulSpec0)
    choice := Function.update sS.hyb.p1.choice 0
      (Function.update (sS.hyb.p1.choice 0) j (some false)) }
  let sS2 : HComMulSimState := { sS1 with hyb := { sS1.hyb with p1 := p1a }, ot := ot2 }
  refine hmul_step_out_eq (sS' := sS2) (sF' := sF) (r := .ack) rfl
    (by simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true, sS1,
      hI.fresh_ch1 j le_rfl, Option.isNone_none, hI.p1_ab, Bool.not_false, Bool.and_self,
      simEval_qIdealBack_bind, HComMulState.stepBackdoor, hsf, hbp.1, hbp.2.2.2.2.2.2.2.2.2.2,
      ProbComp.eval_pure, PMF.pure_bind, simEval_pure, sS2, p1a, ot2]) ?_
  let ot3 := (multiOTStepBack ⟨⟨hmulSpec0, 0, j⟩, .deliver⟩ ot2).2
  refine hmul_step_sub1 ⟨hmulSpec0, 0, j⟩ fun _ => ?_
  have hotJ : (multiOTStepIn 1 ⟨⟨hmulSpec0, 0, j⟩, .query⟩ ot3).1 = some (.delivered zsU) := by
    have hfresh := hI.fresh_otSub j le_rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [ot3, ot2, ot1, multiOTStepBack, multiOTStepIn, fotFixedLenBackdoor, fotFixedLenInput,
      hfresh, zsU, fitOTMessages_eq (msgs := ⟨zsU, zsU⟩)
        List.length_replicate List.length_replicate,
      OTState.receiverOutput, OTMessages.select, h10]
  exact hmul_step_out_eq (sS' := hmulSetupOTState (cap κ) κ j sS) (sF' := sF) (r := .ack) rfl
    (by simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true, sS2,
      sS1, p1a, hI.fresh_rv1 j le_rfl, Option.isNone_none, hI.p1_ab, Bool.not_false,
      Bool.and_self, Function.update_self, hotJ, zsU, List.length_replicate, simEval_pure,
      hmulSetupOTState, hc0b, hc0a, ot3, ot2, ot1, zsR])
    (hk _ _ _ ⟨rfl, rfl⟩)

/-- Bank occupancy and OT-freshness invariants satisfied by `hmulSetupOTState c κ j sS`. -/
private structure HMulSetupOTPost (c κ j : ℕ) (s1 : HComMulSimState) : Prop where
  fresh_ot : ∀ k, j + 1 ≤ k → s1.ot ⟨hmulSpec0, 0, k⟩ = { msgLen := mulOTLen κ }
  cap0 : (s1.hcom.hcom.bank 0).cap = c + c * mulSlotStride κ
  cap1 : (s1.hcom.hcom.bank 1).cap = c + c * mulSlotStride κ
  ab0 : (s1.hcom.hcom.bank 0).aborted = false
  ab1 : (s1.hcom.hcom.bank 1).aborted = false
  delR : (s1.hcom.hcom.bank 0).comDelivered (slotR c κ 0) = true
  delC : ∀ k < j, (s1.hcom.hcom.bank 1).comDelivered (slotChoiceC c κ 0 k) = true
  delV : ∀ k < j, ∀ t < mulOTLen κ,
    (s1.hcom.hcom.bank 1).comDelivered (slotRecvV c κ 0 k t) = true
  bMR : ∀ t < 2 * mulCheckReps κ,
    ((s1.hcom.hcom.bank 0).bits (slotMaskR c κ 0 j t)).isSome = true
  bMU : ∀ t < mulOTLen κ, ((s1.hcom.hcom.bank 0).bits (slotMaskU c κ 0 j t)).isSome = true
  bC : ((s1.hcom.hcom.bank 1).bits (slotChoiceC c κ 0 j)).isSome = true
  bV : ∀ t < mulOTLen κ, ((s1.hcom.hcom.bank 1).bits (slotRecvV c κ 0 j t)).isSome = true

/-- Establishes `HMulSetupOTPost c κ j (hmulSetupOTState c κ j sS)` from `HMulSetupInv`. -/
private theorem setup_ot_state_bank {c κ j : ℕ} (hc0 : 0 < c) (hj : j < mulCheckReps κ)
    {a b : Bool} {sS : HComMulSimState} {sF : HComMulState}
    (hI : HMulSetupInv c κ a b j sS sF) :
    HMulSetupOTPost c κ j (hmulSetupOTState c κ j sS) := by
  dsimp only [hmulSetupOTState]
  let zsR := List.replicate (2 * mulCheckReps κ) false
  let zsU := List.replicate (mulOTLen κ) false
  let hc0a := commitListPure 0 (slotMaskR c κ 0 j) zsR (2 * mulCheckReps κ) sS.hcom
  let hc0b := commitListPure 0 (slotMaskU c κ 0 j) zsU (mulOTLen κ) hc0a
  let hc1a := (hc0b.stepInput 1 (.commit (slotChoiceC c κ 0 j) false)).2
  let hc1b := commitListPure 1 (slotRecvV c κ 0 j) zsU (mulOTLen κ) hc1a
  have hfrR := commitListPure_frame 0 (slotMaskR c κ 0 j) zsR (2 * mulCheckReps κ) sS.hcom
  have hfrU := commitListPure_frame 0 (slotMaskU c κ 0 j) zsU (mulOTLen κ) hc0a
  have hbk0Eq : hc1b.hcom.bank 0 = hc0b.hcom.bank 0 := commitOT1_bank0 c κ 0 j hc0b
  have hbk1Pre : hc0b.hcom.bank 1 = sS.hcom.hcom.bank 1 :=
    (hfrU.2.2.1 1 (by decide)).trans (hfrR.2.2.1 1 (by decide))
  have hcap1_0b : (hc0b.hcom.bank 1).cap = c + c * mulSlotStride κ :=
    (congrArg HComState.cap hbk1Pre).trans hI.capS1
  have hcm1 := commitOT1_bank1 hc0 hj hc0b hcap1_0b
  have hcd0a := commitListPure_comDeliv_aborted 0 (slotMaskR c κ 0 j) zsR
    (2 * mulCheckReps κ) sS.hcom
  have hcd0b := commitListPure_comDeliv_aborted 0 (slotMaskU c κ 0 j) zsU (mulOTLen κ) hc0a
  have hcd1a := commitListPure_comDeliv_aborted 1 (fun _ => slotChoiceC c κ 0 j) [false] 1 hc0b
  have hcd1b := commitListPure_comDeliv_aborted 1 (slotRecvV c κ 0 j) zsU (mulOTLen κ) hc1a
  have hcd1Eq : (hc1b.hcom.bank 1).comDelivered = (sS.hcom.hcom.bank 1).comDelivered :=
    hcd1b.1.trans (hcd1a.1.trans (congrArg HComState.comDelivered hbk1Pre))
  refine ⟨fun k hk => ?_,
    (congrArg HComState.cap hbk0Eq).trans ((hfrU.1 0).trans ((hfrR.1 0).trans hI.capS0)),
    ((commitListPure_frame 1 (slotRecvV c κ 0 j) zsU (mulOTLen κ) hc1a).1 1).trans
      (((commitListPure_frame 1 (fun _ => slotChoiceC c κ 0 j) [false] 1 hc0b).1 1).trans
        hcap1_0b),
    (congrArg HComState.aborted hbk0Eq).trans ((hcd0b.2.trans hcd0a.2).trans hI.abS0),
    (hcd1b.2.trans (hcd1a.2.trans (congrArg HComState.aborted hbk1Pre))).trans hI.abS1,
    (congrArg (·.comDelivered (slotR c κ 0)) hbk0Eq).trans ((hcd0b.1.trans hcd0a.1) ▸ hI.delivR),
    fun k hk => hcd1Eq ▸ hI.done_delC k hk, fun k hk t ht => hcd1Eq ▸ hI.done_delV k hk t ht,
    fun t ht => ?_, fun t ht => ?_, hcm1.1, hcm1.2.1⟩
  · have hne : (⟨hmulSpec0, 0, k⟩ : MulOTSID) ≠ ⟨hmulSpec0, 0, j⟩ :=
      fun he => Nat.ne_of_gt hk (congrArg MulOTSID.rep he)
    simp [multiOTStepBack, multiOTStepIn, Function.update_of_ne hne,
      hI.fresh_otSub k (Nat.le_of_succ_le hk)]
  · rw [congrArg HComState.bits hbk0Eq,
      hfrU.2.2.2.1 _ (fun t' ht' => slotMaskR_ne_slotMaskU hj ht hj ht')]
    exact hfrR.2.2.2.2 t ht (hI.capS0 ▸ slotMaskR_lt hc0 hj ht)
  · rw [congrArg HComState.bits hbk0Eq]
    exact hfrU.2.2.2.2 t ht ((hfrR.1 0).trans hI.capS0 ▸ slotMaskU_lt hc0 hj ht)

/-- Postcondition after delivering all auxiliary commitments for repetition `j` (`slotMaskR`,
`slotMaskU`, `slotChoiceC`, and `slotRecvV`). -/
private structure HMulSetupDelivPost (c κ j : ℕ) (sS1 sS5 : HComMulSimState)
    (sF sF5 : HComMulState) : Prop where
  sf_eq : sF5 = sF
  hyb_eq : sS5.hyb = sS1.hyb
  ot_eq : sS5.ot = sS1.ot
  c2_eq : sS5.chal2Data = sS1.chal2Data
  cap0_eq : (sS5.hcom.hcom.bank 0).cap = (sS1.hcom.hcom.bank 0).cap
  cap1_eq : (sS5.hcom.hcom.bank 1).cap = (sS1.hcom.hcom.bank 1).cap
  ab0 : (sS5.hcom.hcom.bank 0).aborted = false
  ab1 : (sS5.hcom.hcom.bank 1).aborted = false
  mono0 : ∀ k, (sS1.hcom.hcom.bank 0).comDelivered k = true →
    (sS5.hcom.hcom.bank 0).comDelivered k = true
  mono1 : ∀ k, (sS1.hcom.hcom.bank 1).comDelivered k = true →
    (sS5.hcom.hcom.bank 1).comDelivered k = true
  delMR : ∀ t < 2 * mulCheckReps κ,
    (sS5.hcom.hcom.bank 0).comDelivered (slotMaskR c κ 0 j t) = true
  delMU : ∀ t < mulOTLen κ,
    (sS5.hcom.hcom.bank 0).comDelivered (slotMaskU c κ 0 j t) = true
  delCj : (sS5.hcom.hcom.bank 1).comDelivered (slotChoiceC c κ 0 j) = true
  delVj : ∀ t < mulOTLen κ,
    (sS5.hcom.hcom.bank 1).comDelivered (slotRecvV c κ 0 j t) = true

/-- Delivers all auxiliary commitments (`slotMaskR`, `slotMaskU`, `slotChoiceC`, `slotRecvV`) for
setup repetition `j`. -/
private theorem runs_setup_deliver_aux {cap : ℕ → ℕ} {κ j : ℕ} {β : Type} {a b : Bool}
    {sS sS1 : HComMulSimState} {sF : HComMulState}
    (hI : HMulSetupInv (cap κ) κ a b j sS sF)
    (hb : HMulSetupOTPost (cap κ) κ j sS1)
    {k : Unit → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ u sS5 sF5, HMulSetupDelivPost (cap κ) κ j sS1 sS5 sF sF5 →
      (hmulIdealM cap κ).RunsTo (sS5, sF5) (k u) R) :
    (hmulIdealM cap κ).RunsTo (sS1, sF)
      (do
        (List.range (2 * mulCheckReps κ)).forM fun t => do
          let _ ← hmulSub0 (.hcom ⟨0, .deliverCommit (slotMaskR (cap κ) κ 0 j t)⟩)
          pure ()
        (List.range (mulOTLen κ)).forM fun t => do
          let _ ← hmulSub0 (.hcom ⟨0, .deliverCommit (slotMaskU (cap κ) κ 0 j t)⟩)
          pure ()
        let _ ← hmulSub0 (.hcom ⟨1, .deliverCommit (slotChoiceC (cap κ) κ 0 j)⟩)
        let u ← (List.range (mulOTLen κ)).forM fun t => do
          let _ ← hmulSub0 (.hcom ⟨1, .deliverCommit (slotRecvV (cap κ) κ 0 j t)⟩)
          pure ()
        k u)
      R := by
  have hcapF : sF.cap = cap κ := hI.sf_eq ▸ (hmulIdealBase_props (cap κ) a b).1
  refine Machine.RunsTo.bind
    (runs_deliverCommit_loop 0 (slotMaskR (cap κ) κ 0 j) (2 * mulCheckReps κ) hcapF
      (fun _ _ => c_le_slotMaskR ..) hb.ab0 hb.bMR)
    fun _ ⟨sS2, sF2⟩ ⟨hsF2, hh2, ho2, _, hc2_2, hpR⟩ =>
    Machine.RunsTo.bind
    (runs_deliverCommit_loop 0 (slotMaskU (cap κ) κ 0 j) (mulOTLen κ) (hsF2 ▸ hcapF)
      (fun _ _ => c_le_slotMaskU ..) hpR.aborted_false (hpR.bits_eq ▸ hb.bMU))
    fun _ ⟨sS3, sF3⟩ ⟨hsF3, hh3, ho3, _, hc2_3, hpU⟩ => ?_
  have hbk1_3 : sS3.hcom.hcom.bank 1 = sS1.hcom.hcom.bank 1 := hpU.other.trans hpR.other
  refine Machine.RunsTo.bind
    (runs_deliverCommit_one 1 (slotChoiceC (cap κ) κ 0 j) (hsF3.trans hsF2 ▸ hcapF)
      (c_le_slotChoiceC ..) (hbk1_3.symm ▸ hb.ab1) (hbk1_3.symm ▸ hb.bC))
    fun _ ⟨sS4, sF4⟩ ⟨hsF4, hh4, ho4, _, hc2_4, hpC⟩ =>
    Machine.RunsTo.bind
    (runs_deliverCommit_loop 1 (slotRecvV (cap κ) κ 0 j) (mulOTLen κ)
      (hsF4.trans (hsF3.trans hsF2) ▸ hcapF) (fun _ _ => c_le_slotRecvV ..) hpC.aborted_false
      (fun t ht => by rw [hpC.bits_eq, hbk1_3]; exact hb.bV t ht))
    fun u ⟨sS5, sF5⟩ ⟨hsF5, hh5, ho5, _, hc2_5, hpV⟩ => hk u sS5 sF5 ?_
  have hbk0_5 : sS5.hcom.hcom.bank 0 = sS3.hcom.hcom.bank 0 := hpV.other.trans hpC.other
  exact ⟨hsF5.trans (hsF4.trans (hsF3.trans hsF2)),
    hh5.trans (hh4.trans (hh3.trans hh2)), ho5.trans (ho4.trans (ho3.trans ho2)),
    hc2_5.trans (hc2_4.trans (hc2_3.trans hc2_2)),
    (congrArg HComState.cap hbk0_5).trans (hpU.cap_eq.trans hpR.cap_eq),
    hpV.cap_eq.trans (hpC.cap_eq.trans (congrArg HComState.cap hbk1_3)),
    (congrArg HComState.aborted hbk0_5).trans hpU.aborted_false, hpV.aborted_false,
    fun k hk => (congrArg (·.comDelivered k) hbk0_5).trans (hpU.mono k (hpR.mono k hk)),
    fun k hk => hpV.mono k (hpC.mono k ((congrArg (·.comDelivered k) hbk1_3).trans hk)),
    fun t ht =>
      (congrArg (·.comDelivered (slotMaskR (cap κ) κ 0 j t)) hbk0_5).trans
        (hpU.mono _ (hpR.deliv _ ⟨t, ht, rfl⟩)),
    fun t ht =>
      (congrArg (·.comDelivered (slotMaskU (cap κ) κ 0 j t)) hbk0_5).trans
        (hpU.deliv _ ⟨t, ht, rfl⟩),
    hpV.mono _ (hpC.deliv _ rfl), fun t ht => hpV.deliv _ ⟨t, ht, rfl⟩⟩

/-- Steps `check0Com 0 j` after auxiliary commitment delivery and advances `HMulSetupInv` from `j`
to `j + 1`. -/
private theorem runs_setup_check0Com {cap : ℕ → ℕ} {κ j : ℕ} (hc : 4 ≤ cap κ)
    (hj : j < mulCheckReps κ) {a b : Bool} {sS sS5 : HComMulSimState} {sF sF5 : HComMulState}
    (hI : HMulSetupInv (cap κ) κ a b j sS sF)
    (hb : HMulSetupOTPost (cap κ) κ j (hmulSetupOTState (cap κ) κ j sS))
    (hd : HMulSetupDelivPost (cap κ) κ j (hmulSetupOTState (cap κ) κ j sS) sS5 sF sF5) :
    (hmulIdealM cap κ).RunsTo (sS5, sF5)
      (do
        let _ ← hmulOut (.check0Com 0 j)
        pure ())
      fun ⟨_, sS', sF'⟩ => HMulSetupInv (cap κ) κ a b (j + 1) sS' sF' := by
  have hc0 : 0 < cap κ := by omega
  rcases hd with ⟨rfl, hhyb5, hot5, hc2_5, hcap0_5, hcap1_5, hab0_5, hab1_5,
    hmono0, hmono1, hdelMR, hdelMU, hdelC_j, hdelV_j⟩
  have hoR : (sS5.hcom.stepInput 1 (.queryCommit (slotR (cap κ) κ 0))).1 =
      some (.committed (slotR (cap κ) κ 0)) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hmono0 _ hb.delR]
  let p1f : MulP1State := { sS5.hyb.p1 with
    ready0 := Function.update sS5.hyb.p1.ready0 0 (Function.update (sS5.hyb.p1.ready0 0) j true) }
  let sS6 : HComMulSimState := { sS5 with hyb := { sS5.hyb with p1 := p1f } }
  refine hmul_step_out_eq (sS' := sS6) (sF' := sF5) (r := .ack) rfl
    (by simp only [hComMulSimNetP1, Finset.notMem_empty, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, hc0, hj, decide_true, hhyb5, hmulSetupOTState,
      Function.update_self, Option.isSome_some, hI.fresh_rd0 j le_rfl, hI.p1_ab, Bool.not_false,
      Bool.and_self, hoR, beq_self_eq_true, pollCommitsPure_of_deliv (party := 1) hdelMR,
      pollCommitsPure_of_deliv (party := 1) hdelMU, simEval_pure, sS6, p1f])
    (Machine.RunsTo.pure ?_)
  exact ⟨hI.sf_eq, hcap0_5.trans hb.cap0, hcap1_5.trans hb.cap1, hab0_5, hab1_5,
    hmono0 _ hb.delR, by simp [sS6, hhyb5, hmulSetupOTState, hI.p0_req],
    by simp [sS6, hhyb5, hmulSetupOTState, hI.p0_rBit],
    by simp [sS6, hhyb5, hmulSetupOTState, hI.p0_ab],
    by simp [sS6, p1f, hhyb5, hmulSetupOTState, hI.p1_ab],
    fun _ => by simp [sS6, p1f, hhyb5, hmulSetupOTState],
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => by simpa [sS6, hhyb5, hmulSetupOTState, Nat.ne_of_lt h] using hI.done_ot0 k h)
      (fun h => by simp [h, sS6, hhyb5, hmulSetupOTState]),
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => by simpa [sS6, p1f, hhyb5, hmulSetupOTState, Nat.ne_of_lt h] using hI.done_ch1 k h)
      (fun h => by simp [h, sS6, p1f, hhyb5, hmulSetupOTState]),
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => by simpa [sS6, p1f, hhyb5, hmulSetupOTState, Nat.ne_of_lt h] using hI.done_rv1 k h)
      (fun h => by simp [h, sS6, p1f, hhyb5, hmulSetupOTState]),
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => by simpa [sS6, p1f, hhyb5, hmulSetupOTState, Nat.ne_of_lt h] using hI.done_rd0 k h)
      (fun h => by simp [h, sS6, p1f, hhyb5, hmulSetupOTState]),
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => hmono1 _ (hb.delC k h)) (fun h => h ▸ hdelC_j),
    fun k hk t ht => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => hmono1 _ (hb.delV k h t ht)) (fun h => h ▸ hdelV_j t ht),
    fun k hk => by
      simpa [sS6, hhyb5, hmulSetupOTState, Nat.ne_of_gt hk] using hI.fresh_ot0 k (Nat.le_of_lt hk),
    fun k hk => by
      simpa [sS6, p1f, hhyb5, hmulSetupOTState, Nat.ne_of_gt hk] using
        hI.fresh_ch1 k (Nat.le_of_lt hk),
    fun k hk => by
      simpa [sS6, p1f, hhyb5, hmulSetupOTState, Nat.ne_of_gt hk] using
        hI.fresh_rv1 k (Nat.le_of_lt hk),
    fun k hk => by
      simpa [sS6, p1f, hhyb5, hmulSetupOTState, Nat.ne_of_gt hk] using
        hI.fresh_rd0 k (Nat.le_of_lt hk),
    fun k hk => by simpa [sS6, hot5] using hb.fresh_ot k hk,
    by simp [sS6, p1f, hhyb5, hc2_5, hmulSetupOTState, hI.fresh_chal],
    by simp [sS6, p1f, hhyb5, hmulSetupOTState, hI.fresh_beav]⟩

/-! ### Phase 2: two-sided challenge phase (`HMulChalInv`) -/

/-- Loop invariant after `n` iterations of the `mulCheckReps κ` two-sided challenge-response
rounds (`sendChal1` through `verifyChal2`) on session `0`. -/
private structure HMulChalInv (c κ : ℕ) (a b : Bool) (n : ℕ)
    (sS : HComMulSimState) (sF : HComMulState) : Prop where
  sf_eq : sF = hmulIdealBase c a b
  abS0 : (sS.hcom.hcom.bank 0).aborted = false
  abS1 : (sS.hcom.hcom.bank 1).aborted = false
  p0_req : sS.hyb.p0.req 0 = some hmulSpec0
  p0_rBit : sS.hyb.p0.rBit 0 = some false
  p1_req : sS.hyb.p1.req 0 = some hmulSpec0
  p0_ab : sS.hyb.p0.aborted 0 = false
  p1_ab : sS.hyb.p1.aborted 0 = false
  all_ready0 : allNat (fun j' => sS.hyb.p1.ready0 0 j') (mulCheckReps κ) = true
  all_ot0 : ∀ k < mulCheckReps κ, (sS.hyb.p0.otData 0 k).isSome = true
  all_ch1 : ∀ k < mulCheckReps κ, sS.hyb.p1.choice 0 k = some false
  all_rv1 : ∀ k < mulCheckReps κ, (sS.hyb.p1.recvV 0 k).isSome = true
  all_delC : ∀ k < mulCheckReps κ, (sS.hcom.hcom.bank 1).comDelivered (slotChoiceC c κ 0 k) = true
  all_delV : ∀ k < mulCheckReps κ, ∀ t < mulOTLen κ,
    (sS.hcom.hcom.bank 1).comDelivered (slotRecvV c κ 0 k t) = true
  done_ok0 : ∀ k < n, sS.hyb.p0.sessOk 0 k = some true
  done_c2 : ∀ k < n, sS.hyb.p1.check2Ok 0 k = some true
  fresh_c1 : ∀ k, n ≤ k → sS.hyb.p1.chal1 0 k = none ∧ sS.hyb.p0.chal1Done 0 k = false ∧
    sS.hyb.p1.check1Ok 0 k = none
  fresh_c2 : ∀ k, n ≤ k → sS.hyb.p0.chal2 0 k = none ∧ sS.chal2Data 0 k = none ∧
    sS.hyb.p1.check2Ok 0 k = none ∧ sS.hyb.p0.sessOk 0 k = none
  fresh_beav : sS.hyb.p0.beaverD 0 = none ∧ sS.hyb.p0.beaverU 0 = none ∧
    sS.hyb.p0.outShare 0 = none ∧ sS.hyb.p1.beaverE 0 = none ∧
    sS.hyb.p1.beaverV 0 = none ∧ sS.hyb.p1.outShare 0 = none

/-- Converts the completed setup invariant `HMulSetupInv c κ a b (mulCheckReps κ)` into the initial
challenge invariant `HMulChalInv c κ a b 0`. -/
private theorem hmulChalInv_of_setup {c κ : ℕ} {a b : Bool} {sS : HComMulSimState}
    {sF : HComMulState} (h : HMulSetupInv c κ a b (mulCheckReps κ) sS sF) :
    HMulChalInv c κ a b 0 sS sF :=
  ⟨h.sf_eq, h.abS0, h.abS1, h.p0_req, h.p0_rBit, h.p1_req (Nat.succ_pos κ), h.p0_ab, h.p1_ab,
    (allNat_eq_true_iff _ _).mpr h.done_rd0, h.done_ot0, h.done_ch1, h.done_rv1, h.done_delC,
    h.done_delV, fun _ hk => absurd hk (Nat.not_lt_zero _),
    fun _ hk => absurd hk (Nat.not_lt_zero _),
    fun k _ => ⟨congrFun h.fresh_chal.1 k, congrFun h.fresh_chal.2.1 k,
      congrFun h.fresh_chal.2.2.1 k⟩,
    fun k _ => ⟨congrFun h.fresh_chal.2.2.2.1 k, congrFun h.fresh_chal.2.2.2.2.1 k,
      congrFun h.fresh_chal.2.2.2.2.2.1 k, congrFun h.fresh_chal.2.2.2.2.2.2 k⟩,
    h.fresh_beav⟩

private noncomputable abbrev uniformPairPMF (K : ℕ) : PMF (List Bool × List Bool) :=
  (uniformList K).bind fun ys => (uniformList K).bind fun as => PMF.pure (ys, as)

private theorem mem_support_uniformPairPMF {K : ℕ} {p : List Bool × List Bool}
    (hp : p ∈ (uniformPairPMF K).support) : p.1.length = K ∧ p.2.length = K := by
  obtain ⟨ys, hys, hp1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨as, has, hp2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp1
  cases (PMF.mem_support_pure_iff _ _).mp hp2
  exact ⟨length_of_mem_support_uniformList hys, length_of_mem_support_uniformList has⟩

private noncomputable abbrev uniformTriplePMF (K : ℕ) : PMF (List Bool × List Bool × List Bool) :=
  (uniformList K).bind fun es => (uniformList K).bind fun ys =>
    (uniformList K).bind fun as => PMF.pure (es, ys, as)

private theorem mem_support_uniformTriplePMF {K : ℕ} {p : List Bool × List Bool × List Bool}
    (hp : p ∈ (uniformTriplePMF K).support) :
    p.1.length = K ∧ p.2.1.length = K ∧ p.2.2.length = K := by
  obtain ⟨es, hes, hp1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨ys, hys, hp2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp1
  obtain ⟨as, has, hp3⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp2
  cases (PMF.mem_support_pure_iff _ _).mp hp3
  exact ⟨length_of_mem_support_uniformList hes, length_of_mem_support_uniformList hys,
    length_of_mem_support_uniformList has⟩

/-- Postcondition after the first half of challenge round `j` (`sendChal1`, `respondChal1`,
`linY1`/`linA1` opening delivery, and `verifyChal1`). -/
private structure HMulChal1Post (j : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (sS1 : HComMulSimState) (sF1 : HComMulState) : Prop where
  sf_eq : sF1 = sF
  ab0 : (sS1.hcom.hcom.bank 0).aborted = false
  bk1_eq : sS1.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1
  c2_eq : sS1.chal2Data = sS.chal2Data
  p0_upd : ∃ c1', sS1.hyb.p0 = { sS.hyb.p0 with
    chal1Done := Function.update sS.hyb.p0.chal1Done 0
      (Function.update (sS.hyb.p0.chal1Done 0) j c1') }
  p1_upd : ∃ es1, sS1.hyb.p1 = { sS.hyb.p1 with
    chal1 := Function.update sS.hyb.p1.chal1 0
      (Function.update (sS.hyb.p1.chal1 0) j (some es1))
    check1Ok := Function.update sS.hyb.p1.check1Ok 0
      (Function.update (sS.hyb.p1.check1Ok 0) j (some true)) }

/-- Steps `sendChal1 0 j`, `respondChal1 0 j`, `(linY1, linA1)` opening deliveries, and
`verifyChal1 0 j`. -/
private theorem runs_chal1_half {cap : ℕ → ℕ} {κ j : ℕ} {β : Type} (hc : 4 ≤ cap κ)
    (hj : j < mulCheckReps κ) {a b : Bool} {sS : HComMulSimState} {sF : HComMulState}
    (hI : HMulChalInv (cap κ) κ a b j sS sF)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r sS' sF', HMulChal1Post j sS sF sS' sF' →
      (hmulIdealM cap κ).RunsTo (sS', sF') (k r) R) :
    (hmulIdealM cap κ).RunsTo (sS, sF)
      (do
        let r1 ← hmulOut (.sendChal1 0 j)
        let es1 := hmulUnChal r1
        let _ ← hmulOut (.respondChal1 0 j es1)
        (List.range (mulCheckReps κ)).forM fun t => do
          let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linY1 (cap κ) κ 0 j t (es1.getD t false))⟩)
          let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linA1 (cap κ) κ 0 j t (es1.getD t false))⟩)
          pure ()
        let r ← hmulOut (.verifyChal1 0 j)
        k r)
      R := by
  have hc0 : 0 < cap κ := by omega
  have hcapF : sF.cap = cap κ := hI.sf_eq ▸ (hmulIdealBase_props (cap κ) a b).1
  have hfc1 := hI.fresh_c1 j le_rfl
  let mkS1 (es1 : List Bool) : HComMulSimState :=
    { sS with hyb := { sS.hyb with p1 := { sS.hyb.p1 with
        chal1 := Function.update sS.hyb.p1.chal1 0
          (Function.update (sS.hyb.p1.chal1 0) j (some es1)) } } }
  refine hmul_step_out_bind (uniformList (mulCheckReps κ))
    (fun es1 => (.inr (.inl (.challenge (some es1))), (mkS1 es1, sF))) rfl
    (by simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true,
      hI.p1_ab, Bool.not_false, Bool.and_self, hfc1.1, hI.all_ready0, simEval_sample_bind,
      eval_uniformBits, simEval_pure, mkS1]) fun es1 hes1 => ?_
  have hlen1 : es1.length = mulCheckReps κ := length_of_mem_support_uniformList hes1
  dsimp only [hmulUnChal]
  let sS1 := mkS1 es1
  let mkS2 (ya : List Bool × List Bool) : HComMulSimState :=
    { sS1 with
      hyb := { sS1.hyb with p0 := { sS1.hyb.p0 with
        chal1Done := Function.update sS1.hyb.p0.chal1Done 0
          (Function.update (sS1.hyb.p0.chal1Done 0) j true) } }
      hcom := setOpenedPairLoop (linY1 (cap κ) κ 0 j) (linA1 (cap κ) κ 0 j)
        es1 ya.1 ya.2 (mulCheckReps κ) sS1.hcom
      chal1Data := Function.update sS1.chal1Data 0
        (Function.update (sS1.chal1Data 0) j (some (es1, ya.1, ya.2))) }
  refine hmul_step_out_bind (uniformPairPMF (mulCheckReps κ))
    (fun ya => (.inr (.inl .ack), (mkS2 ya, sF))) rfl
    (by simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true, sS1,
      mkS1, hI.all_ot0 j hj, hfc1.2.1, hlen1, hI.p0_ab, Bool.not_false, Bool.and_self, hI.p0_req,
      sampleOrDeriveA, decide_false, Bool.false_and, Bool.false_eq_true, simEval_sample_bind,
      eval_uniformBits, simEval_pure, uniformPairPMF, PMF.bind_bind, PMF.pure_bind, mkS2])
    fun ya hya => ?_
  obtain ⟨hly, hla⟩ := mem_support_uniformPairPMF hya
  have hd1 := linYA_distinct false (cap κ) κ 0 hj es1
  simp only [Bool.false_eq_true, ↓reduceIte] at hd1
  have hsp1 := setOpenedPairLoop_spec (es := es1) (ys := ya.1) (as := ya.2)
    hd1.1 hd1.2.1 hd1.2.2 (mulCheckReps κ) le_rfl sS1.hcom
  refine Machine.RunsTo.bind
    (runs_deliverOpenPair_loop (sS := mkS2 ya) (linY1 (cap κ) κ 0 j) (linA1 (cap κ) κ 0 j)
      es1 ya.1 ya.2 (mulCheckReps κ) hcapF hly hla
      (fun _ => linY1_not_user ..) (fun _ => linA1_not_user ..)
      (hsp1.2.2.2.2.1.trans hI.abS0) hsp1.2.2.2.2.2)
    fun _ ⟨sS3, sF3⟩ ⟨hsF3, hh3, _, _, hc2_3, hbk1_3, _, _, _, hab0_3, hpass⟩ => ?_
  subst sF3
  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp (hI.all_rv1 j hj)
  let p1v : MulP1State := { sS3.hyb.p1 with
    check1Ok := Function.update sS3.hyb.p1.check1Ok 0
      (Function.update (sS3.hyb.p1.check1Ok 0) j (some true)) }
  exact hmul_step_out_eq (sS' := { sS3 with hyb := { sS3.hyb with p1 := p1v } })
    (sF' := sF) (r := .ack) rfl
    (by simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true, hh3,
      mkS2, sS1, mkS1, hfc1.2.2, Option.isNone_none, hI.p1_ab, Bool.not_false, Bool.and_self,
      hI.all_ch1 j hj, hrv, Function.update_self, hpass, simEval_pure, p1v])
    (hk _ _ _ ⟨rfl, hab0_3, hbk1_3.trans hsp1.1, hc2_3,
      ⟨true, by simp [hh3, mkS2, sS1, mkS1]⟩, ⟨es1, by simp [p1v, hh3, mkS2, sS1, mkS1]⟩⟩)

/-- Postcondition after `sendChal2 0 j` and `(linY2, linA2)` opening deliveries. -/
private structure HMulChal2SendPost (c κ j : ℕ) (sS sS1 : HComMulSimState) (sF : HComMulState)
    (es2 ys2 as2 : List Bool) (sS3 : HComMulSimState) (sF3 : HComMulState) : Prop where
  len_eq : es2.length = mulCheckReps κ
  sf_eq : sF3 = sF
  ab0 : (sS3.hcom.hcom.bank 0).aborted = false
  bk1_eq : sS3.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1
  c2_eq : sS3.chal2Data = Function.update sS.chal2Data 0
    (Function.update (sS.chal2Data 0) j (some (es2, ys2, as2)))
  p0_eq : sS3.hyb.p0 = { sS1.hyb.p0 with
    chal2 := Function.update sS.hyb.p0.chal2 0
      (Function.update (sS.hyb.p0.chal2 0) j (some es2)) }
  p1_eq : sS3.hyb.p1 = sS1.hyb.p1
  pass2 : checkRecvHonestPure (linY2 c κ 0 j) (linA2 c κ 0 j)
    es2 (mulCheckReps κ) sS3.hcom = .passed ys2 as2

/-- Steps `sendChal2 0 j` and `(linY2, linA2)` opening deliveries. -/
private theorem runs_chal2_send {cap : ℕ → ℕ} {κ j : ℕ} {β : Type} (hc : 4 ≤ cap κ)
    (hj : j < mulCheckReps κ) {a b : Bool} {sS sS1 : HComMulSimState} {sF sF1 : HComMulState}
    (hI : HMulChalInv (cap κ) κ a b j sS sF)
    (h1 : HMulChal1Post j sS sF sS1 sF1)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → Unit → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r2 u sS3 sF3 ys2 as2,
      HMulChal2SendPost (cap κ) κ j sS sS1 sF (hmulUnChal r2) ys2 as2 sS3 sF3 →
      (hmulIdealM cap κ).RunsTo (sS3, sF3) (k r2 u) R) :
    (hmulIdealM cap κ).RunsTo (sS1, sF1)
      (do
        let r2 ← hmulOut (.sendChal2 0 j)
        let es2 := hmulUnChal r2
        let u ← (List.range (mulCheckReps κ)).forM fun t => do
          let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linY2 (cap κ) κ 0 j t (es2.getD t false))⟩)
          let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linA2 (cap κ) κ 0 j t (es2.getD t false))⟩)
          pure ()
        k r2 u)
      R := by
  rcases h1 with ⟨rfl, hab0_1, hbk1_1, hc2_1, ⟨c1', hp0_1⟩, _⟩
  have hc0 : 0 < cap κ := by omega
  have hcapF : sF1.cap = cap κ := hI.sf_eq ▸ (hmulIdealBase_props (cap κ) a b).1
  have hfc2 := hI.fresh_c2 j le_rfl
  have hoc : (sS1.hcom.stepInput 0 (.queryCommit (slotChoiceC (cap κ) κ 0 j))).1 =
      some (.committed (slotChoiceC (cap κ) κ 0 j)) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hbk1_1, hI.all_delC j hj]
  have hov : pollCommitsPure 0 (slotRecvV (cap κ) κ 0 j) (mulOTLen κ) sS1.hcom = true :=
    pollCommitsPure_of_deliv fun t ht => by simpa [hbk1_1] using hI.all_delV j hj t ht
  refine hmul_step_out_bind (uniformTriplePMF (mulCheckReps κ))
    (fun eya => (.inr (.inl (.challenge (some eya.1))),
      ({ sS1 with
          hyb := { sS1.hyb with p0 := { sS1.hyb.p0 with
            chal2 := Function.update sS.hyb.p0.chal2 0
              (Function.update (sS.hyb.p0.chal2 0) j (some eya.1)) } }
          hcom := setOpenedPairLoop (linY2 (cap κ) κ 0 j) (linA2 (cap κ) κ 0 j)
            eya.1 eya.2.1 eya.2.2 (mulCheckReps κ) sS1.hcom
          chal2Data := Function.update sS.chal2Data 0
            (Function.update (sS.chal2Data 0) j (some (eya.1, eya.2.1, eya.2.2))) }, sF1))) rfl
    (by simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true, hp0_1,
      hc2_1, hI.p0_ab, Bool.not_false, Bool.and_self, hfc2.1, hI.all_ot0 j hj, hI.p0_req, hoc,
      beq_self_eq_true, hov, sampleOrDeriveA, decide_false, Bool.false_and, Bool.false_eq_true,
      simEval_sample_bind, eval_uniformBits, simEval_pure, uniformTriplePMF, PMF.bind_bind,
      PMF.pure_bind])
    fun eya heya => ?_
  obtain ⟨hle2, hly2, hla2⟩ := mem_support_uniformTriplePMF heya
  dsimp only [hmulUnChal]
  have hd2 := linYA_distinct true (cap κ) κ 0 hj eya.1
  simp only [↓reduceIte] at hd2
  have hsp2 := setOpenedPairLoop_spec (es := eya.1) (ys := eya.2.1) (as := eya.2.2)
    hd2.1 hd2.2.1 hd2.2.2 (mulCheckReps κ) le_rfl sS1.hcom
  exact Machine.RunsTo.bind
    (runs_deliverOpenPair_loop (sS := { sS1 with
        hyb := { sS1.hyb with p0 := { sS1.hyb.p0 with
          chal2 := Function.update sS.hyb.p0.chal2 0
            (Function.update (sS.hyb.p0.chal2 0) j (some eya.1)) } }
        hcom := setOpenedPairLoop (linY2 (cap κ) κ 0 j) (linA2 (cap κ) κ 0 j)
          eya.1 eya.2.1 eya.2.2 (mulCheckReps κ) sS1.hcom
        chal2Data := Function.update sS.chal2Data 0
          (Function.update (sS.chal2Data 0) j (some (eya.1, eya.2.1, eya.2.2))) })
      (linY2 (cap κ) κ 0 j) (linA2 (cap κ) κ 0 j)
      eya.1 eya.2.1 eya.2.2 (mulCheckReps κ) hcapF hly2 hla2
      (fun _ => linY2_not_user ..) (fun _ => linA2_not_user ..)
      (hsp2.2.2.2.2.1.trans hab0_1) hsp2.2.2.2.2.2)
    fun u ⟨sS3, sF3⟩ ⟨hsF3, hh3, _, _, hc2_3, hbk1_3, _, _, _, hab0_3, hpass2⟩ =>
      hk (.inr (.inl (.challenge (some eya.1)))) u sS3 sF3 eya.2.1 eya.2.2
        ⟨hle2, hsF3, hab0_3, hbk1_3.trans (hsp2.1.trans hbk1_1), hc2_3,
          by simp [hh3], by simp [hh3], hpass2⟩

/-- Postcondition after `respondChal2 0 j es2` and `linB2` opening deliveries. -/
private structure HMulChal2RespPost (c κ j : ℕ) (sS sS1 sS3 : HComMulSimState) (sF : HComMulState)
    (es2 ys2 as2 : List Bool) (sS5 : HComMulSimState) (sF5 : HComMulState) : Prop where
  sf_eq : sF5 = sF
  ab0 : (sS5.hcom.hcom.bank 0).aborted = false
  ab1 : (sS5.hcom.hcom.bank 1).aborted = false
  cd1_eq : (sS5.hcom.hcom.bank 1).comDelivered = (sS.hcom.hcom.bank 1).comDelivered
  c2_eq : sS5.chal2Data = sS3.chal2Data
  p0_eq : sS5.hyb.p0 = sS3.hyb.p0
  p1_eq : sS5.hyb.p1 = { sS1.hyb.p1 with
    check2Ok := Function.update sS.hyb.p1.check2Ok 0
      (Function.update (sS.hyb.p1.check2Ok 0) j (some true)) }
  vB2 : verifyB2SimPure c κ 0 j es2 ys2 as2 (mulCheckReps κ) sS5.hcom = .passed []

/-- Steps `respondChal2 0 j es2` and the `linB2` opening-delivery loop. -/
private theorem runs_chal2_step_respond {cap : ℕ → ℕ} {κ j : ℕ} {β : Type} (hc : 4 ≤ cap κ)
    (hj : j < mulCheckReps κ) {a b : Bool}
    {sS sS1 sS3 : HComMulSimState} {sF sF1 sF3 : HComMulState}
    {es2 ys2 as2 : List Bool}
    (hI : HMulChalInv (cap κ) κ a b j sS sF)
    (h1 : HMulChal1Post j sS sF sS1 sF1)
    (h2 : HMulChal2SendPost (cap κ) κ j sS sS1 sF es2 ys2 as2 sS3 sF3)
    {k : Unit → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ u sS5 sF5, HMulChal2RespPost (cap κ) κ j sS sS1 sS3 sF es2 ys2 as2 sS5 sF5 →
      (hmulIdealM cap κ).RunsTo (sS5, sF5) (k u) R) :
    (hmulIdealM cap κ).RunsTo (sS3, sF3)
      (do
        let _ ← hmulOut (.respondChal2 0 j es2)
        let u ← (List.range (mulCheckReps κ)).forM fun t => do
          let _ ← hmulSub0 (.hcom
            ⟨1, .deliverOpen (linB2 (cap κ) κ 0 j t (es2.getD t false) false)⟩)
          let _ ← hmulSub0 (.hcom
            ⟨1, .deliverOpen (linB2 (cap κ) κ 0 j t (es2.getD t false) true)⟩)
          pure ()
        k u)
      R := by
  rcases h1 with ⟨_, _, _, _, _, ⟨es1, hp1_1⟩⟩
  rcases h2 with ⟨hle2, rfl, hab0_3, hbk1_3, _, _, hp1_3, hpass2⟩
  have hc0 : 0 < cap κ := by omega
  have hcapF : sF3.cap = cap κ := hI.sf_eq ▸ (hmulIdealBase_props (cap κ) a b).1
  have hfc2 := hI.fresh_c2 j le_rfl
  obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp (hI.all_rv1 j hj)
  let sS4 : HComMulSimState :=
    { sS3 with
      hyb := { sS3.hyb with p1 := { sS3.hyb.p1 with
        check2Ok := Function.update sS.hyb.p1.check2Ok 0
          (Function.update (sS.hyb.p1.check2Ok 0) j (some true)) } }
      hcom := setOpenedB2Loop (cap κ) κ 0 j es2 ys2 as2 (mulCheckReps κ) sS3.hcom }
  refine hmul_step_out_eq (sS' := sS4) (sF' := sF3) (r := .ack) rfl
    (by simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true, hp1_3,
      hp1_1, Function.update_self, beq_self_eq_true, hfc2.2.2.1, Option.isNone_none, hle2,
      hI.p1_ab, Bool.not_false, Bool.and_self, hI.all_ch1 j hj, hrv, hpass2, simEval_pure, sS4])
    ?_
  have hspB2 := setOpenedB2Loop_spec (c := cap κ) (mId := 0) hj
    (es := es2) (ys := ys2) (as := as2) (mulCheckReps κ) le_rfl sS3.hcom
  exact Machine.RunsTo.bind
    (runs_deliverOpen2_loop (sS := sS4) 1
      (fun t => linB2 (cap κ) κ 0 j t (es2.getD t false) false)
      (fun t => linB2 (cap κ) κ 0 j t (es2.getD t false) true)
      (mulCheckReps κ) hcapF (fun _ => linB2_not_user ..) (fun _ => linB2_not_user ..)
      (hspB2.2.2.2.2.1.trans (by simpa [hbk1_3] using hI.abS1)))
    fun u ⟨sS5, sF5⟩ ⟨hsF5, hh5, _, _, hc2_5, hp⟩ =>
      hk u sS5 sF5
        ⟨hsF5, (congrArg HComState.aborted (hp.other.trans hspB2.1)).trans hab0_3,
          hp.aborted_false,
          hp.comDeliv_eq.trans (hspB2.2.2.2.1.trans (congrArg HComState.comDelivered hbk1_3)),
          hc2_5, by simp [hh5, sS4], by simp [hh5, sS4, hp1_3],
          verifyB2SimPure_eq_passed
            (fun t ht => ⟨hp.opened_eq ▸ hspB2.2.2.2.2.2 t ht,
              hp.deliv _ ⟨t, ht, by cases ys2.getD t false <;> simp⟩
                (by rw [hspB2.2.2.2.2.2 t ht]; rfl)⟩) _ le_rfl⟩

/-- Steps `verifyChal2 0 j` and advances `HMulChalInv` from `j` to `j + 1`. -/
private theorem runs_chal2_verify {cap : ℕ → ℕ} {κ j : ℕ} (hc : 4 ≤ cap κ)
    (hj : j < mulCheckReps κ) {a b : Bool}
    {sS sS1 sS3 sS5 : HComMulSimState} {sF sF1 sF3 sF5 : HComMulState}
    {es2 ys2 as2 : List Bool}
    (hI : HMulChalInv (cap κ) κ a b j sS sF)
    (h1 : HMulChal1Post j sS sF sS1 sF1)
    (h2 : HMulChal2SendPost (cap κ) κ j sS sS1 sF es2 ys2 as2 sS3 sF3)
    (h3 : HMulChal2RespPost (cap κ) κ j sS sS1 sS3 sF es2 ys2 as2 sS5 sF5) :
    (hmulIdealM cap κ).RunsTo (sS5, sF5)
      (do
        let _ ← hmulOut (.verifyChal2 0 j)
        pure ())
      fun ⟨_, sS', sF'⟩ => HMulChalInv (cap κ) κ a b (j + 1) sS' sF' := by
  have hc0 : 0 < cap κ := by omega
  have hfc2 := hI.fresh_c2 j le_rfl
  rcases h1 with ⟨_, _, _, _, ⟨c1', hp0_1⟩, ⟨es1, hp1_1⟩⟩
  rcases h2 with ⟨_, _, _, _, hc2_3, hp0_3, _, _⟩
  rcases h3 with ⟨rfl, hab0_5, hab1_5, hcd1_eq, hc2_5, hp0_5, hp1_5, hvB2⟩
  let sS6 : HComMulSimState :=
    { sS5 with hyb := { sS5.hyb with p0 := { sS5.hyb.p0 with
        sessOk := Function.update sS.hyb.p0.sessOk 0
          (Function.update (sS.hyb.p0.sessOk 0) j (some true)) } } }
  refine hmul_step_out_eq (sS' := sS6) (sF' := sF5) (r := .ack) rfl
    (by simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, hj, decide_true,
      hp0_5, hp0_3, hp0_1, hfc2.2.2.2, Option.isNone_none, hI.p0_ab, Bool.not_false,
      Bool.and_self, hc2_5, hc2_3, Function.update_self, hvB2, simEval_pure, sS6])
    (Machine.RunsTo.pure ?_)
  exact ⟨hI.sf_eq, hab0_5, hab1_5,
    by simp [sS6, hp0_5, hp0_3, hp0_1, hI.p0_req], by simp [sS6, hp0_5, hp0_3, hp0_1, hI.p0_rBit],
    by simp [sS6, hp1_5, hp1_1, hI.p1_req], by simp [sS6, hp0_5, hp0_3, hp0_1, hI.p0_ab],
    by simp [sS6, hp1_5, hp1_1, hI.p1_ab], by simp [sS6, hp1_5, hp1_1, hI.all_ready0],
    fun k hk => by simp [sS6, hp0_5, hp0_3, hp0_1, hI.all_ot0 k hk],
    fun k hk => by simp [sS6, hp1_5, hp1_1, hI.all_ch1 k hk],
    fun k hk => by simp [sS6, hp1_5, hp1_1, hI.all_rv1 k hk],
    fun k hk => hcd1_eq ▸ hI.all_delC k hk, fun k hk t ht => hcd1_eq ▸ hI.all_delV k hk t ht,
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => by simpa [sS6, Nat.ne_of_lt h] using hI.done_ok0 k h) (fun h => by simp [h, sS6]),
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun h => by simpa [sS6, hp1_5, Nat.ne_of_lt h] using hI.done_c2 k h)
      (fun h => by simp [h, sS6, hp1_5]),
    fun k hk => by
      have hne : k ≠ j := Nat.ne_of_gt hk
      have hf := hI.fresh_c1 k (Nat.le_of_lt hk)
      exact ⟨by simp [sS6, hp1_5, hp1_1, hne, hf.1],
        by simp [sS6, hp0_5, hp0_3, hp0_1, hne, hf.2.1], by simp [sS6, hp1_5, hp1_1, hne, hf.2.2]⟩,
    fun k hk => by
      have hne : k ≠ j := Nat.ne_of_gt hk
      have hf := hI.fresh_c2 k (Nat.le_of_lt hk)
      exact ⟨by simp [sS6, hp0_5, hp0_3, hne, hf.1], by simp [sS6, hc2_5, hc2_3, hne, hf.2.1],
        by simp [sS6, hp1_5, hne, hf.2.2.1], by simp [sS6, hne, hf.2.2.2]⟩,
    by simp [sS6, hp0_5, hp0_3, hp0_1, hp1_5, hp1_1, hI.fresh_beav]⟩

/-! ### Phase 3: Beaver multiplication and output-opening verification -/

/-- Postcondition after `openD 0`, `deliverOpen linD`, `openE 0`, and `deliverOpen linE`. -/
private structure HMulBeaverMasksPost (c κ : ℕ) (a b d e : Bool)
    (sS : HComMulSimState) (sF : HComMulState) : Prop where
  sf_eq : sF = hmulIdealBase c a b
  ab0 : (sS.hcom.hcom.bank 0).aborted = false
  ab1 : (sS.hcom.hcom.bank 1).aborted = false
  p0_req : sS.hyb.p0.req 0 = some hmulSpec0
  p0_rBit : sS.hyb.p0.rBit 0 = some false
  p1_req : sS.hyb.p1.req 0 = some hmulSpec0
  p0_ab : sS.hyb.p0.aborted 0 = false
  p1_ab : sS.hyb.p1.aborted 0 = false
  bu_none : sS.hyb.p0.beaverU 0 = none
  os0_none : sS.hyb.p0.outShare 0 = none
  bv_none : sS.hyb.p1.beaverV 0 = none
  os1_none : sS.hyb.p1.outShare 0 = none
  bd_eq : sS.hyb.p0.beaverD 0 = some d
  be_eq : sS.hyb.p1.beaverE 0 = some e
  opD : (sS.hcom.hcom.bank 0).opened (linD c κ 0 0) = some d
  delD : (sS.hcom.hcom.bank 0).openDelivered (linD c κ 0 0) = true
  opE : (sS.hcom.hcom.bank 1).opened (linE c κ 0 1) = some e
  delE : (sS.hcom.hcom.bank 1).openDelivered (linE c κ 0 1) = true

/-- Steps `openD 0`, `deliverOpen (linD (cap κ) κ 0 0)`, `openE 0`, and
`deliverOpen (linE (cap κ) κ 0 1)` after all `mulCheckReps κ` challenge rounds succeed. -/
private theorem runs_beaver_masks {cap : ℕ → ℕ} {κ : ℕ} {β : Type} (hc : 4 ≤ cap κ) {a b : Bool}
    {sS : HComMulSimState} {sF : HComMulState}
    (hI : HMulChalInv (cap κ) κ a b (mulCheckReps κ) sS sF)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r sS' sF' d e, HMulBeaverMasksPost (cap κ) κ a b d e sS' sF' →
      (hmulIdealM cap κ).RunsTo (sS', sF') (k r) R) :
    (hmulIdealM cap κ).RunsTo (sS, sF)
      (do
        let _ ← hmulOut (.openD 0)
        let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linD (cap κ) κ 0 0)⟩)
        let _ ← hmulOut (.openE 0)
        let r ← hmulSub0 (.hcom ⟨1, .deliverOpen (linE (cap κ) κ 0 1)⟩)
        k r)
      R := by
  have hc0 : 0 < cap κ := by omega
  have hbp := hmulIdealBase_props (cap κ) a b
  have hsf := hI.sf_eq
  have hallOk0 : allNat (fun j => sS.hyb.p0.sessOk 0 j == some true) (mulCheckReps κ) = true :=
    (allNat_eq_true_iff _ _).mpr fun j hj => by simp [hI.done_ok0 j hj]
  have hallC2 : allNat (fun j => sS.hyb.p1.check2Ok 0 j == some true) (mulCheckReps κ) = true :=
    (allNat_eq_true_iff _ _).mpr fun j hj => by simp [hI.done_c2 j hj]
  refine hmul_step_out_bind unifBool.eval
    (fun d => (.inr (.inl .ack),
      ({ sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            beaverD := Function.update sS.hyb.p0.beaverD 0 (some d) } }
          hcom := sS.hcom.setOpened 0 (linD (cap κ) κ 0 0) d }, sF))) rfl
    (by simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, decide_true,
      hI.fresh_beav.1, Option.isNone_none, hI.p0_ab, Bool.not_false, hallOk0, Bool.and_self,
      hI.p0_req, hI.p0_rBit, simEval_queryCommit, backdoor_queryCommit_beq_isSome, hsf,
      hbp.2.2.2.2.2.2.1, Option.isSome_some, simEval_sample_bind, simEval_pure, hmulSpec0])
    fun d _ => ?_
  refine Machine.RunsTo.bind
    (runs_deliverOpen_one 0 (linD (cap κ) κ 0 0) (hsf ▸ hbp.1) (linD_not_user ..)
      (by simp [HComAndState.setOpened, hI.abS0]))
    fun _ ⟨sS2, sF2⟩ ⟨hsF2, hh2, _, _, _, hpD⟩ => ?_
  subst sF2
  have hbk1_2 : sS2.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1 :=
    hpD.other.trans (by simp [HComAndState.setOpened])
  refine hmul_step_out_bind unifBool.eval
    (fun e => (.inr (.inl .ack),
      ({ sS2 with
          hyb := { sS2.hyb with p1 := { sS2.hyb.p1 with
            beaverE := Function.update sS2.hyb.p1.beaverE 0 (some e) } }
          hcom := sS2.hcom.setOpened 1 (linE (cap κ) κ 0 1) e }, sF))) rfl
    (by simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, decide_true, hh2,
      hI.fresh_beav.2.2.2.1, Option.isNone_none, hI.p1_ab, Bool.not_false, hallC2, Bool.and_self,
      hI.p1_req, simEval_queryCommit, backdoor_queryCommit_beq_isSome, hsf,
      hbp.2.2.2.2.2.2.2.2.1, Option.isSome_some, simEval_sample_bind, simEval_pure, hmulSpec0])
    fun e _ => ?_
  refine Machine.RunsTo.bind
    (runs_deliverOpen_one 1 (linE (cap κ) κ 0 1) (hsf ▸ hbp.1) (linE_not_user ..)
      (by simp [HComAndState.setOpened, hbk1_2, hI.abS1]))
    fun r ⟨sS4, sF4⟩ ⟨hsF4, hh4, _, _, _, hpE⟩ => hk r sS4 sF4 d e ?_
  have hbk0_4 : sS4.hcom.hcom.bank 0 = sS2.hcom.hcom.bank 0 :=
    hpE.other.trans (by simp [HComAndState.setOpened])
  exact ⟨hsF4.trans hsf, (congrArg HComState.aborted hbk0_4).trans hpD.aborted_false,
    hpE.aborted_false, by simp [hh4, hh2, hI.p0_req], by simp [hh4, hh2, hI.p0_rBit],
    by simp [hh4, hh2, hI.p1_req], by simp [hh4, hh2, hI.p0_ab], by simp [hh4, hh2, hI.p1_ab],
    by simp [hh4, hh2, hI.fresh_beav.2.1], by simp [hh4, hh2, hI.fresh_beav.2.2.1],
    by simp [hh4, hh2, hI.fresh_beav.2.2.2.2.1], by simp [hh4, hh2, hI.fresh_beav.2.2.2.2.2],
    by simp [hh4, hh2], by simp [hh4],
    (congrFun (congrArg HComState.opened hbk0_4) _).trans
      ((congrFun hpD.opened_eq _).trans (by simp [HComAndState.setOpened])),
    (congrFun (congrArg HComState.openDelivered hbk0_4) _).trans
      (hpD.deliv _ rfl (by simp [HComAndState.setOpened])),
    (congrFun hpE.opened_eq _).trans (by simp [HComAndState.setOpened]),
    hpE.deliv _ rfl (by simp [HComAndState.setOpened])⟩

/-- Ideal state after `computeMul 0` samples `u` and `commitMulOut 0 0` commits `(2, u)`. -/
private def hmulBeaverUState (c : ℕ) (a b u : Bool) : HComMulState :=
  ((hmulIdealBase c a b).setMul 0
    { req := fun _ => some hmulSpec0, shares := some (u, u ^^ (a && b)) }).commitOutF 0 0 2 u

/-- Ideal state after `commitMulOut 0 1` commits `(3, u ^^ (a && b))` on `hmulBeaverUState`. -/
private def hmulBeaverOutState (c : ℕ) (a b u : Bool) : HComMulState :=
  (hmulBeaverUState c a b u).commitOutF 0 1 3 (u ^^ (a && b))

/-- Postcondition after `commitU 0` and both `linCheckU` opening deliveries. -/
private structure HMulBeaverUPost (c κ : ℕ) (a b d e u : Bool)
    (sS : HComMulSimState) (sS4 : HComMulSimState) (sF4 : HComMulState) : Prop where
  sf_eq : sF4 = hmulBeaverUState c a b u
  hyb_eq : sS4.hyb = { sS.hyb with p0 := { sS.hyb.p0 with
    beaverU := Function.update sS.hyb.p0.beaverU 0 (some false) } }
  ab0 : (sS4.hcom.hcom.bank 0).aborted = false
  ab1 : (sS4.hcom.hcom.bank 1).aborted = false
  qOpenD : (sS4.hcom.stepInput 1 (.queryOpen (linD c κ 0 0))).1 =
    some (.openedLin (linD c κ 0 0) d)
  opU : (sS4.hcom.hcom.bank 0).opened (linCheckU c κ 0 2 e) = some (d && e)
  delU : (sS4.hcom.hcom.bank 0).openDelivered (linCheckU c κ 0 2 e) = true

/-- Steps `commitU 0` and delivers `linCheckU (cap κ) κ 0 2 false/true`. -/
private theorem runs_beaver_commitU {cap : ℕ → ℕ} {κ : ℕ} {β : Type} (hc : 4 ≤ cap κ)
    {a b d e : Bool} {sS : HComMulSimState} {sF : HComMulState}
    (hm : HMulBeaverMasksPost (cap κ) κ a b d e sS sF)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r sS3 sF3 u, HMulBeaverUPost (cap κ) κ a b d e u sS sS3 sF3 →
      (hmulIdealM cap κ).RunsTo (sS3, sF3) (k r) R) :
    (hmulIdealM cap κ).RunsTo (sS, sF)
      (do
        let _ ← hmulOut (.commitU 0)
        let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen (linCheckU (cap κ) κ 0 2 false)⟩)
        let r ← hmulSub0 (.hcom ⟨0, .deliverOpen (linCheckU (cap κ) κ 0 2 true)⟩)
        k r)
      R := by
  rcases hm with ⟨rfl, hab0, hab1, hq0, hr0, _, hp0ab, _, hbuN, _, _, _, hbd, _, hopD, hdelD,
    hopE, hdelE⟩
  have hc0 : 0 < cap κ := by omega
  have hbp := hmulIdealBase_props (cap κ) a b
  have hqOpenE : (sS.hcom.stepInput 0 (.queryOpen (linE (cap κ) κ 0 1))).1 =
      some (.openedLin (linE (cap κ) κ 0 1) e) := by
    simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hopE, hdelE]
  have hsl0 := hbp.2.2.2.2.2.2.2.2.2.2
  have hcomp := HComMulState.stepBackdoor_computeMul_honest (sp := hmulSpec0)
    (corruptShare := false) (hbp.1.symm ▸ hc0) (by simp only [hsl0])
    (by simp only [hsl0, HComMulState.canComputeMul_mk_aborted_false])
    (by simp only [hsl0]) (by simp only [hsl0]) hbp.2.2.2.2.2.2.1 hbp.2.2.2.2.2.2.2.2.1 hbp.2.1
  refine hmul_step_out_bind unifBool.eval
    (fun u => (.inr (.inl .ack),
      ({ sS with
          hyb := { sS.hyb with p0 := { sS.hyb.p0 with
            beaverU := Function.update sS.hyb.p0.beaverU 0 (some false) } }
          hcom := sS.hcom.setOpened 0 (linCheckU (cap κ) κ 0 2 e) (d && e) },
        hmulBeaverUState (cap κ) a b u))) rfl
    (by
      simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, decide_true, hbuN,
        Option.isNone_none, hp0ab, Bool.not_false, Bool.and_self, hq0, hr0, hbd,
        simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hbp.2.2.2.2.2.2.2.1,
        Option.isSome_none, hqOpenE, simEval_qIdealBack_bind, hcomp, hsl0, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, hmulSpec0]
      refine congrArg (PMF.bind unifBool.eval) (funext fun u => ?_)
      rw [stepBackdoor_commitMulOut_eq (sp := hmulSpec0) (u := u) (v := u ^^ (a && b))
          (by simpa [HComMulState.cap, HComMulState.setMul, hbp.2.2.1] using hc0)
          (by simp [HComMulState.setMul]) (by simp [HComMulState.setMul])
          (by simp [HComMulState.setMul, bne])
          (by simpa [HComMulState.setMul] using hbp.2.2.2.2.2.2.2.1),
        ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
      simp [hmulBeaverUState, bne]) fun u _ => ?_
  have hcapFu : (hmulBeaverUState (cap κ) a b u).cap = cap κ := (commitOutF_cap ..).trans hbp.1
  refine Machine.RunsTo.bind (runs_deliverOpen_one 0 (linCheckU (cap κ) κ 0 2 false) hcapFu
      (linCheckU_not_user ..) (by simp [HComAndState.setOpened, hab0]))
    fun _ ⟨sS2, sF2⟩ ⟨hsF2, hh2, _, _, _, hpU0⟩ =>
    Machine.RunsTo.bind (runs_deliverOpen_one 0 (linCheckU (cap κ) κ 0 2 true) (hsF2 ▸ hcapFu)
      (linCheckU_not_user ..) hpU0.aborted_false)
    fun r ⟨sS3, sF3⟩ ⟨hsF3, hh3, _, _, _, hpU1⟩ => hk r sS3 sF3 u ?_
  have hbk1_3 : sS3.hcom.hcom.bank 1 = sS.hcom.hcom.bank 1 :=
    hpU1.other.trans (hpU0.other.trans (by simp [HComAndState.setOpened]))
  have hopD3 : (sS3.hcom.hcom.bank 0).opened (linD (cap κ) κ 0 0) = some d :=
    (congrFun hpU1.opened_eq _).trans ((congrFun hpU0.opened_eq _).trans
      (by simp [HComAndState.setOpened, linD_ne_linCheckU (cap κ) κ 0 0 0 2 e, hopD]))
  have hdelD3 : (sS3.hcom.hcom.bank 0).openDelivered (linD (cap κ) κ 0 0) = true :=
    hpU1.mono _ (hpU0.mono _ (by simp [HComAndState.setOpened, hdelD]))
  have hdelU3 : (sS3.hcom.hcom.bank 0).openDelivered (linCheckU (cap κ) κ 0 2 e) = true := by
    cases e
    · exact hpU1.mono _ (hpU0.deliv _ rfl (by simp [HComAndState.setOpened]))
    · exact hpU1.deliv _ rfl (hpU0.opened_eq ▸ by simp [HComAndState.setOpened])
  exact ⟨hsF3.trans hsF2, hh3.trans hh2, hpU1.aborted_false, hbk1_3.symm ▸ hab1,
    by simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hopD3, hdelD3],
    (congrFun hpU1.opened_eq _).trans
      ((congrFun hpU0.opened_eq _).trans (by simp [HComAndState.setOpened])), hdelU3⟩

/-- Postcondition after `commitV 0` and both `linCheckV` opening deliveries. -/
private structure HMulBeaverVPost (c κ : ℕ) (a b d e u : Bool)
    (sS : HComMulSimState) (sS6 : HComMulSimState) (sF6 : HComMulState) : Prop where
  sf_eq : sF6 = hmulBeaverOutState c a b u
  hyb_eq : sS6.hyb =
    { p0 := { sS.hyb.p0 with beaverU := Function.update sS.hyb.p0.beaverU 0 (some false) }
      p1 := { sS.hyb.p1 with beaverV := Function.update sS.hyb.p1.beaverV 0 (some false) } }
  qV : (sS6.hcom.stepInput 0 (.queryOpen (linCheckV c κ 0 3 d))).1 =
    some (.openedLin (linCheckV c κ 0 3 d) false)
  qD : (sS6.hcom.stepInput 1 (.queryOpen (linD c κ 0 0))).1 =
    some (.openedLin (linD c κ 0 0) d)
  qU : (sS6.hcom.stepInput 1 (.queryOpen (linCheckU c κ 0 2 e))).1 =
    some (.openedLin (linCheckU c κ 0 2 e) (d && e))

/-- Steps `commitV 0` and delivers `linCheckV (cap κ) κ 0 3 false/true`. -/
private theorem runs_beaver_commitV {cap : ℕ → ℕ} {κ : ℕ} {β : Type} (hc : 4 ≤ cap κ)
    {a b d e u : Bool} {sS sS3 : HComMulSimState} {sF sF3 : HComMulState}
    (hm : HMulBeaverMasksPost (cap κ) κ a b d e sS sF)
    (hu : HMulBeaverUPost (cap κ) κ a b d e u sS sS3 sF3)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r sS6 sF6, HMulBeaverVPost (cap κ) κ a b d e u sS sS6 sF6 →
      (hmulIdealM cap κ).RunsTo (sS6, sF6) (k r) R) :
    (hmulIdealM cap κ).RunsTo (sS3, sF3)
      (do
        let _ ← hmulOut (.commitV 0)
        let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen (linCheckV (cap κ) κ 0 3 false)⟩)
        let r ← hmulSub0 (.hcom ⟨1, .deliverOpen (linCheckV (cap κ) κ 0 3 true)⟩)
        k r)
      R := by
  rcases hu with ⟨rfl, hhyb3, _, hab1_3, hqOpenD3, hopU3, hdelU3⟩
  have hc0 : 0 < cap κ := by omega
  have hbp := hmulIdealBase_props (cap κ) a b
  have hcapFu : (hmulBeaverUState (cap κ) a b u).cap = cap κ := (commitOutF_cap ..).trans hbp.1
  have hvNone : ((hmulBeaverUState (cap κ) a b u).hcomAnd.hcom.bank 1).bits 3 = none := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simpa [hmulBeaverUState, commitOutF_hcom, HComAndState.setBit, HComMulState.setMul, h10] using
      hbp.2.2.2.2.2.2.2.2.2.1
  let sS4 : HComMulSimState :=
    { sS3 with
      hyb := { sS3.hyb with p1 := { sS3.hyb.p1 with
        beaverV := Function.update sS3.hyb.p1.beaverV 0 (some false) } }
      hcom := sS3.hcom.setOpened 1 (linCheckV (cap κ) κ 0 3 d) false }
  refine hmul_step_out_eq (sS' := sS4) (sF' := hmulBeaverOutState (cap κ) a b u) (r := .ack) rfl
    (by
      have hshSome :
          ((hmulBeaverUState (cap κ) a b u).mulSlots 0).shares = some (u, u ^^ (a && b)) := by
        simp [hmulBeaverUState, commitOutF_shares, HComMulState.setMul]
      simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, decide_true, hhyb3,
        hm.bv_none, Option.isNone_none, hm.p1_ab, Bool.not_false, Bool.and_self, hm.p1_req,
        hm.be_eq, simEval_queryCommit, bne, backdoor_queryCommit_beq_isSome, hvNone,
        Option.isSome_none, hqOpenD3, simEval_qIdealBack_bind, hmulSpec0]
      have hcmNoop : (hmulBeaverUState (cap κ) a b u).stepBackdoor (.computeMul 0 false) =
          pure (.ack, hmulBeaverUState (cap κ) a b u) := by
        simp [HComMulState.stepBackdoor, hcapFu, hc0, hshSome]
      rw [hcmNoop, ProbComp.eval_pure, PMF.pure_bind]
      dsimp only
      rw [stepBackdoor_commitMulOut_eq (sp := hmulSpec0) (by simpa [hcapFu] using hc0)
          (by simp [hmulBeaverUState, (commitOutF_delivered_aborted ..).2, HComMulState.setMul])
          (by simp [hmulBeaverUState, commitOutF_req, HComMulState.setMul]) hshSome
          (by simpa using hvNone),
        ProbComp.eval_pure, PMF.pure_bind, simEval_pure]
      simp [sS4, hhyb3, hmulBeaverOutState]) ?_
  have hcapFuv : (hmulBeaverOutState (cap κ) a b u).cap = cap κ :=
    (commitOutF_cap ..).trans hcapFu
  refine Machine.RunsTo.bind
    (runs_deliverOpen_one 1 (linCheckV (cap κ) κ 0 3 false) hcapFuv (linCheckV_not_user ..)
      (by simp [sS4, HComAndState.setOpened, hab1_3]))
    fun _ ⟨sS5, sF5⟩ ⟨hsF5, hh5, _, _, _, hpV0⟩ =>
    Machine.RunsTo.bind
    (runs_deliverOpen_one 1 (linCheckV (cap κ) κ 0 3 true) (hsF5 ▸ hcapFuv)
      (linCheckV_not_user ..) hpV0.aborted_false)
    fun r ⟨sS6, sF6⟩ ⟨hsF6, hh6, _, _, _, hpV1⟩ => hk r sS6 sF6 ?_
  have hbk0_6 : sS6.hcom.hcom.bank 0 = sS3.hcom.hcom.bank 0 :=
    hpV1.other.trans (hpV0.other.trans (by simp [sS4, HComAndState.setOpened]))
  have hopV6 : (sS6.hcom.hcom.bank 1).opened (linCheckV (cap κ) κ 0 3 d) = some false :=
    (congrFun hpV1.opened_eq _).trans
      ((congrFun hpV0.opened_eq _).trans (by simp [sS4, HComAndState.setOpened]))
  have hdelV6 : (sS6.hcom.hcom.bank 1).openDelivered (linCheckV (cap κ) κ 0 3 d) = true := by
    cases d
    · exact hpV1.mono _ (hpV0.deliv _ rfl (by simp [sS4, HComAndState.setOpened]))
    · exact hpV1.deliv _ rfl (hpV0.opened_eq ▸ by simp [sS4, HComAndState.setOpened])
  exact ⟨hsF6.trans hsF5, by simp [hh6, hh5, sS4, hhyb3],
    by simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hopV6, hdelV6],
    by simpa [HComAndState.stepInput, HCom2State.stepInput, hbk0_6] using hqOpenD3,
    by simp [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      HComOutput.toAnd, hbk0_6, hopU3, hdelU3]⟩

/-- Ideal functionality postcondition after `finish0 0` and `finish1 0` deliver both output shares
on session `0`. -/
private def HMulSharesDelivered (c : ℕ) (a b u : Bool) (sF : HComMulState) : Prop :=
  sF = ((hmulBeaverOutState c a b u).deliverF 0 0).deliverF 0 1

/-- Steps `finish0 0` and `finish1 0` into `HMulSharesDelivered (cap κ) a b u`. -/
private theorem runs_beaver_deliver_shares {cap : ℕ → ℕ} {κ : ℕ} {β : Type} (hc : 4 ≤ cap κ)
    {a b d e u : Bool} {sS0 sS : HComMulSimState} {sF_m sF0 : HComMulState}
    (hm : HMulBeaverMasksPost (cap κ) κ a b d e sS0 sF_m)
    (hv : HMulBeaverVPost (cap κ) κ a b d e u sS0 sS sF0)
    {k : RoutedNetR HComMulOutput HComMulCompNetR → ProbOracleComp HComMulExecSpec β}
    {R : β × (HComMulSimState × HComMulState) → Prop}
    (hk : ∀ r sS' sF', HMulSharesDelivered (cap κ) a b u sF' →
      (hmulIdealM cap κ).RunsTo (sS', sF') (k r) R) :
    (hmulIdealM cap κ).RunsTo (sS, sF0)
      (do
        let _ ← hmulOut (.finish0 0)
        let r ← hmulOut (.finish1 0)
        k r)
      R := by
  rcases hv with ⟨rfl, hhyb, hqV, hqD, hqU⟩
  have hc0 : 0 < cap κ := by omega
  set sF := hmulBeaverOutState (cap κ) a b u
  have hbp := hmulIdealBase_props (cap κ) a b
  have hcapF : sF.cap = cap κ :=
    (commitOutF_cap ..).trans ((commitOutF_cap ..).trans hbp.1)
  have hbit2 : (sF.hcomAnd.hcom.bank 0).bits 2 = some u := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [sF, hmulBeaverOutState, hmulBeaverUState, commitOutF_hcom, HComAndState.setBit, h01]
  have hbit3 : (sF.hcomAnd.hcom.bank 1).bits 3 = some (u ^^ (a && b)) := by
    simp [sF, hmulBeaverOutState, commitOutF_hcom, HComAndState.setBit]
  have hoc0 : (sF.mulSlots 0).outCommitted 0 = true := by
    simp [sF, hmulBeaverOutState, hmulBeaverUState, commitOutF_outCommitted]
  have hoc1 : (sF.mulSlots 0).outCommitted 1 = true := by
    simp [sF, hmulBeaverOutState, commitOutF_outCommitted]
  have hshF : (sF.mulSlots 0).shares = some (u, u ^^ (a && b)) := by
    simp [sF, hmulBeaverOutState, hmulBeaverUState, commitOutF_shares, HComMulState.setMul]
  have hreqF0 : (sF.mulSlots 0).req 0 = some hmulSpec0 := by
    simp [sF, hmulBeaverOutState, hmulBeaverUState, commitOutF_req, HComMulState.setMul]
  have habF : ∀ i, (sF.mulSlots 0).aborted i = false := fun i => by
    simp [sF, hmulBeaverOutState, hmulBeaverUState, (commitOutF_delivered_aborted ..).2,
      HComMulState.setMul]
  let sSa : HComMulSimState := { sS with hyb := { sS.hyb with p0 := { sS.hyb.p0 with
    outShare := Function.update sS.hyb.p0.outShare 0 (some false) } } }
  refine hmul_step_out_eq (sS' := sSa) (sF' := sF.deliverF 0 0) (r := .ack) rfl
    (by
      simp only [hComMulSimNetP0, Finset.notMem_empty, ↓reduceIte, hc0, decide_true, hhyb,
        hm.os0_none, Option.isNone_none, hm.p0_ab, Bool.not_false, Bool.and_self, hm.p0_req,
        hm.bd_eq, Function.update_self, hqV, simEval_qIdealBack_bind, simEval_pure, sSa, hmulSpec0]
      rw [stepBackdoor_deliverMul_eq (hcapF ▸ hc0) (habF 0) hreqF0 hshF (Or.inr hoc0)
          (Or.inr hoc1) hbit2 hbit3, ProbComp.eval_pure, PMF.pure_bind]) ?_
  let sSb : HComMulSimState := { sSa with hyb := { sSa.hyb with p1 := { sSa.hyb.p1 with
    outShare := Function.update sSa.hyb.p1.outShare 0 (some false) } } }
  have ⟨_, hhcomD, hreqD, hshD, hocD, habD⟩ := deliverF_fields sF 0 0
  exact hmul_step_out_eq (sS' := sSb) (sF' := (sF.deliverF 0 0).deliverF 0 1) (r := .ack) rfl
    (by
      simp only [hComMulSimNetP1, Finset.notMem_empty, ↓reduceIte, hc0, decide_true, sSa, hhyb,
        hm.os1_none, Option.isNone_none, hm.p1_ab, Bool.not_false, Bool.and_self, hm.p1_req,
        hm.be_eq, Function.update_self, hqD, hqU, beq_self_eq_true, simEval_qIdealBack_bind,
        simEval_pure, sSb, hmulSpec0]
      rw [stepBackdoor_deliverMul_eq ((deliverF_cap sF 0 0).trans hcapF ▸ hc0)
          ((habD 0) ▸ habF 1) ((hreqD 0) ▸ hreqF0) ((hshD 0) ▸ hshF)
          (Or.inr ((hocD 0) ▸ hoc0)) (Or.inr ((hocD 0) ▸ hoc1)) (hhcomD ▸ hbit2) (hhcomD ▸ hbit3),
        ProbComp.eval_pure, PMF.pure_bind])
    (hk _ _ _ rfl)

private theorem stepInput_openLin_cap_eq (s : HComMulState) (i : Fin 2) (ids : List ℕ) :
    (s.stepInput i (.openLin ids)).2.cap = s.cap := by
  fin_cases i <;>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, HComMulState.cap] <;>
    split_ifs <;> simp

private theorem simSub0Pure_cap_eq (c : ℕ) (bq : HComAndBackdoor)
    (hS : HComAndState) (sF : HComMulState) :
    ({ sF with hcomAnd := (simSub0Pure c ∅ (.inr bq) hS sF.hcomAnd).2.2 } : HComMulState).cap =
      sF.cap := by
  cases bq with
  | hcom q =>
    rcases q with ⟨_, cmd⟩
    cases cmd <;> dsimp only [HComMulState.cap, simSub0Pure] <;>
      (try split_ifs) <;> simp [HComAndState.stepBackdoor_cap]
  | queryAnd _ _ => rfl
  | deliverAnd _ _ | abortAnd _ _ =>
    dsimp only [HComMulState.cap, simSub0Pure]
    split_ifs <;> simp [HComAndState.stepBackdoor_cap]

/-- Verifies that querying `queryMul 0` on both parties and opening output slots `[2]` and `[3]` to
the respective peers returns `(u' ^^ v') == (a && b)`, `some (.openedLin [2] u')`, and
`some (.openedLin [3] v')`. -/
private theorem runs_beaver_verify_outputs {cap : ℕ → ℕ} {κ : ℕ} (hc : 4 ≤ cap κ)
    (a b u : Bool) (sS : HComMulSimState) {sF8 : HComMulState}
    (hsf8 : HMulSharesDelivered (cap κ) a b u sF8) :
    (hmulIdealM cap κ).RunsTo (sS, sF8)
      (do
        let o0 ← hmulP 0 (.queryMul 0)
        let o1 ← hmulP 1 (.queryMul 0)
        let _ ← hmulP 0 (.openLin [2])
        let _ ← hmulP 1 (.openLin [3])
        let _ ← hmulSub0 (.hcom ⟨0, .deliverOpen [2]⟩)
        let _ ← hmulSub0 (.hcom ⟨1, .deliverOpen [3]⟩)
        let op2 ← hmulP 1 (.queryOpen [2])
        let op3 ← hmulP 0 (.queryOpen [3])
        match o0, o1 with
        | some (.mulShare 0 u'), some (.mulShare 0 v') =>
          pure ((u' ^^ v') == (a && b) && op2 == some (.openedLin [2] u') &&
            op3 == some (.openedLin [3] v'))
        | _, _ => pure false)
      fun y => y.1 = true := by
  dsimp only [HMulSharesDelivered] at hsf8
  subst hsf8
  have hc0 : 0 < cap κ := by omega
  have hc2 : 2 < cap κ := by omega
  have hc3 : 3 < cap κ := by omega
  let sFb := hmulBeaverOutState (cap κ) a b u
  let sFd := (sFb.deliverF 0 0).deliverF 0 1
  have hbp := hmulIdealBase_props (cap κ) a b
  have hcapFb : sFb.cap = cap κ := (commitOutF_cap ..).trans ((commitOutF_cap ..).trans hbp.1)
  have hcapFd : sFd.cap = cap κ :=
    (deliverF_cap ..).trans ((deliverF_cap ..).trans hcapFb)
  have hhcomFd : sFd.hcomAnd = sFb.hcomAnd :=
    (deliverF_fields (sFb.deliverF 0 0) 0 1).2.1.trans (deliverF_fields sFb 0 0).2.1
  have hshFb : (sFb.mulSlots 0).shares = some (u, u ^^ (a && b)) := by
    simp [sFb, hmulBeaverOutState, hmulBeaverUState, commitOutF_shares, HComMulState.setMul]
  have hshFd : (sFd.mulSlots 0).shares = some (u, u ^^ (a && b)) := by
    simp [sFd, deliverF_fields, hshFb]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ho0 : sFd.stepInput 0 (.queryMul 0) = (some (.mulShare 0 u), sFd) := by
    simp [sFd, HComMulState.stepInput, hcapFd, hc0, deliverF_delivered, deliverF_fields,
      h01, hshFb]
  have ho1 : sFd.stepInput 1 (.queryMul 0) = (some (.mulShare 0 (u ^^ (a && b))), sFd) := by
    simp [sFd, HComMulState.stepInput, hcapFd, hc0, deliverF_delivered, hshFd]
  refine hmul_step_P 0 (.queryMul 0) ?_
  rw [ho0]
  refine hmul_step_P 1 (.queryMul 0) ?_
  rw [ho1]
  refine hmul_step_P 0 (.openLin [2]) <| hmul_step_P 1 (.openLin [3]) ?_
  set sFo := ((sFd.stepInput 0 (.openLin [2])).2.stepInput 1 (.openLin [3])).2
  have hcapFo : sFo.cap = cap κ :=
    (stepInput_openLin_cap_eq ..).trans ((stepInput_openLin_cap_eq ..).trans hcapFd)
  refine hmul_step_sub0 (.hcom ⟨0, .deliverOpen [2]⟩) hcapFo fun _ => ?_
  refine hmul_step_sub0 (.hcom ⟨1, .deliverOpen [3]⟩)
    ((simSub0Pure_cap_eq (cap κ) (.hcom ⟨0, .deliverOpen [2]⟩) _ sFo).trans hcapFo) fun _ => ?_
  refine hmul_step_P 1 (.queryOpen [2]) <| hmul_step_P 0 (.queryOpen [3]) <| Machine.RunsTo.pure ?_
  have hcapBk0 : (sFb.hcomAnd.hcom.bank 0).cap = cap κ := hcapFb
  have hbit2 : (sFb.hcomAnd.hcom.bank 0).bits 2 = some u := by
    simp [sFb, hmulBeaverOutState, hmulBeaverUState, commitOutF_hcom, HComAndState.setBit, h01]
  have hbit3 : (sFb.hcomAnd.hcom.bank 1).bits 3 = some (u ^^ (a && b)) := by
    simp [sFb, hmulBeaverOutState, commitOutF_hcom, HComAndState.setBit]
  have habBk0 : (sFb.hcomAnd.hcom.bank 0).aborted = false := by
    simp [sFb, hmulBeaverOutState, hmulBeaverUState, commitOutF_hcom, HComAndState.setBit,
      HComMulState.setMul, hbp.2.2.2.2.1]
  have habBk1 : (sFb.hcomAnd.hcom.bank 1).aborted = false := by
    simp [sFb, hmulBeaverOutState, hmulBeaverUState, commitOutF_hcom, HComAndState.setBit,
      HComMulState.setMul, hbp.2.2.2.2.2.1]
  cases u <;> cases hab : (a && b) <;>
    simp [sFo, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, HComState.stepReceiver, HComState.allCommitted,
      HComMulState.cap, xorBits_singleton, simSub0Pure, HComAndState.stepBackdoor,
      HCom2State.stepBackdoor, HComState.stepBackdoor, hhcomFd, hcapBk0, hc2, hc3, hbit2, hbit3,
      habBk0, habBk1, h10, h01, HComOutput.toAnd, HComAndOutput.toMul, hab]

/-! ### Main completeness theorem -/

/-- **Honest-run completeness of `hComMulProtocol cap`.** At `C = ∅`, for every security parameter
`κ` with `4 ≤ cap κ`, input bits `(a, b)`, and auxiliary input `z`, executing `hComMulProtocol cap`
against `dummyAdversary` under `hComMulHonestEnv cap a b` outputs `true` with probability `1`. -/
theorem eval_exec_hComMulHonestEnv (cap : ℕ → ℕ) (κ : ℕ) (hcap : 4 ≤ cap κ)
    (a b : Bool) (z : List Bool) :
    (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) ∅
      (hComMulHonestEnv cap a b) κ z).eval = PMF.pure true := by
  rw [eval_exec_hComMul_bothHonest cap κ (Finset.notMem_empty 0) (Finset.notMem_empty 1), exec]
  refine Machine.RunsTo.eval_run_of_init_pure
    (s₀ := (HComMulSimState.init (cap κ) κ, HComMulState.init (cap κ) ∅)) rfl ?_
  dsimp only [hComMulHonestEnv]
  exact runs_hmul_init hcap a b fun _ sS0 sF0 h0 =>
    Machine.RunsTo.bind
      (Machine.RunsTo.forRange (hmulIdealM cap κ)
        (fun n s => HMulSetupInv (cap κ) κ a b n s.1 s.2)
        _ (mulCheckReps κ)
        (fun _ hj ⟨_, _⟩ hI =>
          runs_setup_ot_steps hcap hj hI fun _ _ _ ⟨hsS, hsF⟩ => by
            subst hsS
            subst hsF
            have hb := setup_ot_state_bank (by omega) hj hI
            exact runs_setup_deliver_aux hI hb fun _ _ _ hd =>
              runs_setup_check0Com hcap hj hI hb hd)
        (mulCheckReps κ) le_rfl (sS0, sF0) h0)
      fun _ ⟨sS1, sF1⟩ h1 =>
    Machine.RunsTo.bind
      (Machine.RunsTo.forRange (hmulIdealM cap κ)
        (fun n s => HMulChalInv (cap κ) κ a b n s.1 s.2)
        _ (mulCheckReps κ)
        (fun _ hj ⟨_, _⟩ hI =>
          runs_chal1_half hcap hj hI fun _ _ _ hc1 =>
          runs_chal2_send hcap hj hI hc1 fun _ _ _ _ _ _ hc2 =>
          runs_chal2_step_respond hcap hj hI hc1 hc2 fun _ _ _ hc3 =>
          runs_chal2_verify hcap hj hI hc1 hc2 hc3)
        (mulCheckReps κ) le_rfl (sS1, sF1) (hmulChalInv_of_setup h1))
      fun _ ⟨sS2, sF2⟩ h2 =>
    runs_beaver_masks hcap h2 fun _ _ _ _ _ hm =>
    runs_beaver_commitU hcap hm fun _ _ _ u hu =>
    runs_beaver_commitV hcap hm hu fun _ _ _ hv =>
    runs_beaver_deliver_shares hcap hm hv fun _ sS8 _ hsF8 =>
      runs_beaver_verify_outputs hcap a b u sS8 hsF8

end Cslib.Crypto.Protocols.UC
