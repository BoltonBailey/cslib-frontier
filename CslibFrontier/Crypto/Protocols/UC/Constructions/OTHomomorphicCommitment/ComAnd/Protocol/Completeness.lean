/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Hybrid

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.UpdateSimp

/-!
# Committed-AND Honest-Run Completeness

Defines the honest-delivery completeness environment `comAndHonestEnv` and proves that with no
corrupted parties (`C = ∅`), verifier `1 - sender` outputs `some (.andVerified sender idA idB idD)`
with probability `1` (`eval_exec_comAndHonestEnv`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.comAndHonestEnv`: explicit honest-delivery completeness environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_comAndHonestEnv`: honest-run completeness
  (`= PMF.pure true`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Honest-delivery completeness environment -/

private abbrev qExec := ProbOracleComp.query (spec := ComAndExecSpec)
private abbrev qBack (sender : Fin 2) (cmd : HComBackdoor) :=
  qExec (.inr (.inr (.inr (.inr ⟨sender, cmd⟩))))

private def deliverAuxComEnv (sender : Fin 2) (c κ idD : ℕ) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxComEnv sender c κ idD k
    let _ ← qBack sender (.deliverCommit (andRSlot c κ idD k))
    let _ ← qBack sender (.deliverCommit (andUSlot c κ idD k))
    pure ()

private def deliverAuxOpenEnv (sender : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxOpenEnv sender c κ idD idA idB es k
    let e := es.getD k false
    let l1 := andLin1 c κ idD idA k e
    let t := match ← qBack sender (.queryOpen l1) with
      | .inr (.inr (.inr (some (.openedLin _ v)))) => v
      | _ => false
    let _ ← qBack sender (.deliverOpen l1)
    let _ ← qBack sender (.deliverOpen (andLin2 c κ idD idB k e t))
    pure ()

/-- Explicit honest-delivery completeness environment exercising a complete committed-AND proof by
`sender` for `d = a && b` on distinct slots `(idA, idB, idD)`, returning `true` iff verifier
`1 - sender` outputs `some (.andVerified sender idA idB idD)`. -/
def comAndHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) (idA idB idD : ℕ) (a b : Bool) :
    Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun κ _ => do
    let _ ← qExec (.inl (sender, .commit idA a))
    let _ ← qExec (.inl (sender, .commit idB b))
    let _ ← qExec (.inl (sender, .commit idD (a && b)))
    let _ ← qExec (.inl (sender, .proveAnd idA idB idD))
    let _ ← qExec (.inr (.inr (.inl (.readProof sender idD))))
    let _ ← qBack sender (.deliverCommit idA)
    let _ ← qBack sender (.deliverCommit idB)
    let _ ← qBack sender (.deliverCommit idD)
    deliverAuxComEnv sender (cap κ) κ idD κ
    match ← qExec (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) with
    | .inr (.inl (.challenge (some es))) =>
      let _ ← qExec (.inr (.inr (.inl (.deliverChallenge sender idD es))))
      deliverAuxOpenEnv sender (cap κ) κ idD idA idB es κ
      let _ ← qExec (.inr (.inr (.inl (.finishVerify sender idD))))
      let out ← qExec (.inl (1 - sender, .queryAnd idA idB idD))
      return decide (out = some (.andVerified sender idA idB idD))
    | _ => return false

/-! ### Pure delivery mirrors and completeness helpers -/

private abbrev updBank (s : HCom2State) (sender : Fin 2) (f : HComState → HComState) : HCom2State :=
  { bank := Function.update s.bank sender (f (s.bank sender)) }

@[local simp]
private theorem hcom2Init_bank (c : ℕ) (sender : Fin 2) :
    (HCom2State.init c).bank sender = { cap := c } := rfl

private def commitBit (s : HCom2State) (sender : Fin 2) (id : ℕ) (v : Bool) : HCom2State :=
  updBank s sender fun bk => { bk with bits := Function.update bk.bits id (some v) }

@[local simp]
private theorem commitBit_cap (s : HCom2State) (sender : Fin 2) (id : ℕ) (v : Bool) :
    ((commitBit s sender id v).bank sender).cap = (s.bank sender).cap := by
  simp [commitBit]

@[local simp]
private theorem commitBit_bits (s : HCom2State) (sender : Fin 2) (id : ℕ) (v : Bool) :
    ((commitBit s sender id v).bank sender).bits =
      Function.update (s.bank sender).bits id (some v) := by
  simp [commitBit]

private def deliverComBit (s : HCom2State) (sender : Fin 2) (id : ℕ) : HCom2State :=
  updBank s sender fun bk => { bk with comDelivered := Function.update bk.comDelivered id true }

@[local simp]
private theorem deliverComBit_bits (s : HCom2State) (sender : Fin 2) (id : ℕ) :
    ((deliverComBit s sender id).bank sender).bits = (s.bank sender).bits := by
  simp [deliverComBit]

@[local simp]
private theorem deliverComBit_comDelivered (s : HCom2State) (sender : Fin 2) (id : ℕ) :
    ((deliverComBit s sender id).bank sender).comDelivered =
      Function.update (s.bank sender).comDelivered id true := by
  simp [deliverComBit]

@[local simp]
private theorem deliverComBit_aborted (s : HCom2State) (sender : Fin 2) (id : ℕ) :
    ((deliverComBit s sender id).bank sender).aborted = (s.bank sender).aborted := by
  simp [deliverComBit]

private def updFlag {α : Type} [DecidableEq α] (f : α → Bool) (a b : ℕ → α) : ℕ → α → Bool
  | 0 => f
  | k + 1 => Function.update (Function.update (updFlag f a b k) (a k) true) (b k) true

private theorem updFlag_iff {α : Type} [DecidableEq α] (f : α → Bool) (a b : ℕ → α) :
    ∀ k x, updFlag f a b k x = true ↔ f x = true ∨ ∃ r < k, x = a r ∨ x = b r
  | 0, _ => by simp [updFlag]
  | k + 1, x => by
    dsimp only [updFlag]
    rcases eq_or_ne x (b k) with rfl | hb
    · exact iff_of_true (by simp) (Or.inr ⟨k, Nat.lt_succ_self k, Or.inr rfl⟩)
    · rcases eq_or_ne x (a k) with rfl | ha
      · update_simp
        exact iff_of_true rfl (Or.inr ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩)
      · update_simp
        simp only [updFlag_iff f a b k, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
          exists_eq_left, ha, hb, or_false]

private theorem updFlag_of_base {α : Type} [DecidableEq α] {f : α → Bool} {a b : ℕ → α}
    {k : ℕ} {x : α} (h : f x = true) : updFlag f a b k x = true :=
  (updFlag_iff f a b k x).mpr (Or.inl h)

private theorem updFlag_left {α : Type} [DecidableEq α] {f : α → Bool} {a b : ℕ → α}
    {k r : ℕ} (hr : r < k) : updFlag f a b k (a r) = true :=
  (updFlag_iff f a b k (a r)).mpr (Or.inr ⟨r, hr, Or.inl rfl⟩)

private theorem updFlag_right {α : Type} [DecidableEq α] {f : α → Bool} {a b : ℕ → α}
    {k r : ℕ} (hr : r < k) : updFlag f a b k (b r) = true :=
  (updFlag_iff f a b k (b r)).mpr (Or.inr ⟨r, hr, Or.inr rfl⟩)

private theorem updFlag_eq_false {α : Type} [DecidableEq α] {f : α → Bool} {a b : ℕ → α}
    {k : ℕ} {x : α} (hf : f x = false) (hne : ∀ r < k, x ≠ a r ∧ x ≠ b r) :
    updFlag f a b k x = false :=
  Bool.eq_false_iff.mpr fun h => by
    rcases (updFlag_iff f a b k x).mp h with h1 | ⟨r, hr, rfl | rfl⟩
    · exact Bool.false_ne_true (hf.symm.trans h1)
    · exact (hne r hr).1 rfl
    · exact (hne r hr).2 rfl

private theorem evalCheckAuxCom_updFlag (bk : HComState) (c κ idD : ℕ) :
    evalCheckAuxCom { bk with comDelivered :=
        (updFlag bk.comDelivered (andRSlot c κ idD) (andUSlot c κ idD) κ) } c κ idD κ = true :=
  (evalCheckAuxCom_iff ..).mpr fun _ hr => ⟨updFlag_left hr, updFlag_right hr⟩

private theorem evalVerifyAux_updFlag {bk : HComState} {c κ idD idA idB : ℕ}
    {es tBits : List Bool}
    (hop : ∀ r < κ,
      bk.opened (andLin1 c κ idD idA r (es.getD r false)) = some (tBits.getD r false) ∧
      bk.opened (andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)) = some false) :
    evalVerifyAux { bk with openDelivered := (updFlag bk.openDelivered
        (fun r => andLin1 c κ idD idA r (es.getD r false))
        (fun r => andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)) κ) }
      c κ idD idA idB es κ = .accepted :=
  (evalVerifyAux_accepted_iff ..).mpr fun r hr =>
    ⟨tBits.getD r false, updFlag_left hr, (hop r hr).1, updFlag_right hr, (hop r hr).2⟩

private theorem recordAuxOpen_lookup {bank : HComState} {c κ idD idA idB : ℕ}
    {es tBits : List Bool} :
    ∀ k ≤ κ, ∀ r < k,
      (recordAuxOpen bank c κ idD idA idB es tBits k).opened
        (andLin1 c κ idD idA r (es.getD r false)) = some (tBits.getD r false) ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).opened
        (andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)) = some false
  | 0, _, _, hr => (Nat.not_lt_zero _ hr).elim
  | k + 1, hk, r, hr => by
    dsimp only [recordAuxOpen]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · have ih := recordAuxOpen_lookup (bank := bank) (c := c) (κ := κ) (idD := idD) (idA := idA)
        (idB := idB) (es := es) (tBits := tBits) k (Nat.le_of_succ_le hk) r hlt
      have hrκ : r < κ := Nat.lt_of_lt_of_le hr hk
      have hkκ : k < κ := Nat.lt_of_succ_le hk
      have hn11 : andLin1 c κ idD idA r (es.getD r false) ≠
          andLin1 c κ idD idA k (es.getD k false) := fun h => by
        cases h1 : es.getD r false <;> cases h2 : es.getD k false <;>
          simp only [andLin1, h1, h2, ↓reduceIte, Bool.false_eq_true, List.cons.injEq,
            reduceCtorEq, and_false] at h <;>
          exact Nat.ne_of_lt hlt (andRSlot_inj hrκ hkκ h.1).2
      have hn22 : andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) ≠
          andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false) := fun h => by
        simp only [andLin2, List.cons.injEq] at h
        exact Nat.ne_of_lt hlt (andUSlot_inj hrκ hkκ h.1).2
      update_simp [andLin1_ne_andLin2, Ne.symm (andLin1_ne_andLin2 c κ _ _ _ _ _ _ _ _ _)] using ih
    · update_simp [andLin1_ne_andLin2]
      exact ⟨rfl, rfl⟩

private noncomputable def realStep (cap : ℕ → ℕ) (κ : ℕ)
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (s : ComAndHybridState × HCom2State) :
    PMF (ComAndExecSpec q × (ComAndHybridState × HCom2State)) :=
  Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle q).run s)

private theorem runWith_qbind {α : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {sρ sρ' : ComAndHybridState} {sσ sσ' : HCom2State} {r : ComAndExecSpec q}
    {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec α}
    (h : realStep cap κ q (sρ, sσ) = PMF.pure (r, (sρ', sσ'))) :
    ProbOracleComp.runWith (realStep cap κ)
      (ProbOracleComp.query (spec := ComAndExecSpec) q >>= k) (sρ, sσ) =
      ProbOracleComp.runWith (realStep cap κ) (k r) (sρ', sσ') := by
  simp only [runWith_norm, h, PMF.pure_bind]

private theorem runWith_qstep {α : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    {m : PMF (ComAndExecSpec q × (ComAndHybridState × HCom2State))}
    {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec α}
    (h : realStep cap κ q (sρ, sσ) = m) :
    ProbOracleComp.runWith (realStep cap κ)
      (ProbOracleComp.query (spec := ComAndExecSpec) q >>= k) (sρ, sσ) =
      m.bind fun x => ProbOracleComp.runWith (realStep cap κ) (k x.1) x.2 := by
  simp only [runWith_norm, h]

private theorem runWith_pbind {α β : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {c : ProbOracleComp ComAndExecSpec α} {k : α → ProbOracleComp ComAndExecSpec β}
    {sρ sρ' : ComAndHybridState} {sσ sσ' : HCom2State} {a : α}
    (h : ProbOracleComp.runWith (realStep cap κ) c (sρ, sσ) = PMF.pure (a, (sρ', sσ'))) :
    ProbOracleComp.runWith (realStep cap κ) (c >>= k) (sρ, sσ) =
      ProbOracleComp.runWith (realStep cap κ) (k a) (sρ', sσ') := by
  simp only [runWith_norm, h, PMF.pure_bind]

private theorem realStep_hcomBackdoor {cap : ℕ → ℕ} {κ : ℕ}
    (b : HCom2Backdoor) (sρ : ComAndHybridState) (sσ : HCom2State) :
    realStep cap κ (.inr (.inr (.inr (.inr b)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr (sσ.stepBackdoor b).1)), (sρ, (sσ.stepBackdoor b).2)) :=
  (closeEval_comAndProtocol_subNet cap κ ∅ (.inr b) (sρ, sσ)).trans (by rw [routedPure_inr])

private theorem realStep_deliverCommit {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {id : ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hab : (sσ.bank sender).aborted = false) (hbi : ((sσ.bank sender).bits id).isSome = true) :
    realStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit id⟩)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr none)), (sρ, deliverComBit sσ sender id)) := by
  refine (realStep_hcomBackdoor ⟨sender, .deliverCommit id⟩ sρ sσ).trans ?_
  simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, deliverComBit, updBank, hab, hbi,
    Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem realStep_deliverOpen {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {l : List ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hab : (sσ.bank sender).aborted = false) (hop : ((sσ.bank sender).opened l).isSome = true) :
    realStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .deliverOpen l⟩)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr none)), (sρ, updBank sσ sender fun b =>
        { b with openDelivered := Function.update b.openDelivered l true })) := by
  refine (realStep_hcomBackdoor ⟨sender, .deliverOpen l⟩ sρ sσ).trans ?_
  simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, updBank, hab, hop,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem realStep_commit {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {id : ℕ} (v : Bool)
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hid : id < cap κ) (hρn : (sρ.proverBits sender id).isNone = true)
    (hlt : id < (sσ.bank sender).cap) (hσn : (sσ.bank sender).bits id = none) :
    realStep cap κ (.inl (sender, .commit id v)) (sρ, sσ) =
      PMF.pure (none, (sρ.setBit sender id v, commitBit sσ sender id v)) := by
  refine (closeEval_real_commit (cap := cap) (κ := κ) (Finset.notMem_empty sender) id v sρ sσ).trans
    ?_
  simp only [hid, hρn, decide_true, Bool.and_self, ↓reduceIte, HCom2State.stepInput,
    HComState.stepSender, hlt, hσn, Option.isNone_none, commitBit, updBank]
  rfl

private theorem runWith_deliverAuxComEnv_real (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (sρ : ComAndHybridState) (sσ : HCom2State) (hab : (sσ.bank sender).aborted = false) :
    ∀ k, (∀ r < k, ((sσ.bank sender).bits (andRSlot (cap κ) κ idD r)).isSome = true ∧
        ((sσ.bank sender).bits (andUSlot (cap κ) κ idD r)).isSome = true) →
      ProbOracleComp.runWith (realStep cap κ) (deliverAuxComEnv sender (cap κ) κ idD k) (sρ, sσ) =
        PMF.pure ((), (sρ, updBank sσ sender fun b =>
          { b with comDelivered :=
              updFlag b.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) k }))
  | 0, _ => by
    cases sσ
    simp [deliverAuxComEnv, updFlag, updBank, runWith_norm]
  | k + 1, hbits => by
    have ih := runWith_deliverAuxComEnv_real cap κ sender idD sρ sσ hab k fun r hr =>
      hbits r (Nat.lt_succ_of_lt hr)
    let s1 := updBank sσ sender fun b =>
      { b with comDelivered :=
          updFlag b.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) k }
    have hR := realStep_deliverCommit (cap := cap) (κ := κ) (sender := sender)
      (id := andRSlot (cap κ) κ idD k) (sρ := sρ) (sσ := s1)
      (by simp [s1, hab]) (by simp [s1, (hbits k (Nat.lt_succ_self k)).1])
    have hU := realStep_deliverCommit (cap := cap) (κ := κ) (sender := sender)
      (id := andUSlot (cap κ) κ idD k) (sρ := sρ)
      (sσ := deliverComBit s1 sender (andRSlot (cap κ) κ idD k))
      (by simp [s1, hab]) (by simp [s1, (hbits k (Nat.lt_succ_self k)).2])
    dsimp only [deliverAuxComEnv]
    rw [runWith_pbind ih, runWith_qbind hR, runWith_qbind hU]
    simp only [runWith_norm, deliverComBit, s1, updBank, Function.update_idem, Function.update_self,
      updFlag]

private theorem runWith_deliverAuxOpenEnv_real (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    {idD idA idB : ℕ} (es tBits : List Bool) (sρ : ComAndHybridState) (sσ : HCom2State)
    (hab : (sσ.bank sender).aborted = false) :
    ∀ k, (∀ r < k,
        (sσ.bank sender).opened (andLin1 (cap κ) κ idD idA r (es.getD r false)) =
          some (tBits.getD r false) ∧
        (sσ.bank sender).opened
          (andLin2 (cap κ) κ idD idB r (es.getD r false) (tBits.getD r false)) = some false) →
      ProbOracleComp.runWith (realStep cap κ)
        (deliverAuxOpenEnv sender (cap κ) κ idD idA idB es k) (sρ, sσ) =
        PMF.pure ((), (sρ, updBank sσ sender fun b =>
          { b with openDelivered := (updFlag b.openDelivered
              (fun r => andLin1 (cap κ) κ idD idA r (es.getD r false))
              (fun r => andLin2 (cap κ) κ idD idB r (es.getD r false) (tBits.getD r false)) k) }))
  | 0, _ => by
    cases sσ
    simp [deliverAuxOpenEnv, updFlag, updBank, runWith_norm]
  | k + 1, hop => by
    have ih := runWith_deliverAuxOpenEnv_real cap κ sender es tBits sρ sσ hab k fun r hr =>
      hop r (Nat.lt_succ_of_lt hr)
    let f1 r := andLin1 (cap κ) κ idD idA r (es.getD r false)
    let f2 r := andLin2 (cap κ) κ idD idB r (es.getD r false) (tBits.getD r false)
    let s1 := updBank sσ sender fun b => { b with openDelivered := updFlag b.openDelivered f1 f2 k }
    have hl1 : (s1.bank sender).opened (f1 k) = some (tBits.getD k false) := by
      simpa [s1, f1] using (hop k (Nat.lt_succ_self k)).1
    have hl2 : (s1.bank sender).opened (f2 k) = some false := by
      simpa [s1, f2] using (hop k (Nat.lt_succ_self k)).2
    have hq1 :
        realStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .queryOpen (f1 k)⟩)))) (sρ, s1) =
          PMF.pure (.inr (.inr (.inr (some (.openedLin (f1 k) (tBits.getD k false))))),
            (sρ, s1)) := by
      refine (realStep_hcomBackdoor ⟨sender, .queryOpen (f1 k)⟩ sρ s1).trans ?_
      simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, hl1, Function.update_eq_self]
    have hd1 := realStep_deliverOpen (cap := cap) (κ := κ) (sender := sender) (l := f1 k)
      (sρ := sρ) (sσ := s1) (by simp [s1, hab]) (by simp [hl1])
    have hd2 := realStep_deliverOpen (cap := cap) (κ := κ) (sender := sender) (l := f2 k)
      (sρ := sρ) (sσ := updBank s1 sender fun b =>
        { b with openDelivered := Function.update b.openDelivered (f1 k) true })
      (by simp [s1, hab]) (by simp [hl2])
    dsimp only [deliverAuxOpenEnv]
    rw [runWith_pbind ih, runWith_qbind hq1, runWith_qbind hd1, runWith_qbind hd2]
    simp only [runWith_norm, s1, updBank, Function.update_idem, Function.update_self, updFlag, f1,
      f2]

private theorem stepReceiver_queryCommit_of_false {bk : HComState} {id : ℕ}
    (hab : bk.aborted = false) (hcd : bk.comDelivered id = false) :
    (HComState.stepReceiver (.queryCommit id) bk).1 =
      if bk.aborted then some .aborted else none := by
  simp only [HComState.stepReceiver, hab, hcd, Bool.false_eq_true, ↓reduceIte]

/-- Honest-run completeness of `comAndProtocol cap`: under the explicit honest delivery schedule
`comAndHonestEnv cap sender idA idB idD a b` with no corrupted parties (`C = ∅`), for any valid
distinct slots `idA, idB, idD < cap κ` and any bits `a, b : Bool`, verifier `1 - sender` outputs
`some (.andVerified sender idA idB idD)` with probability `1` (`PMF.pure true`). -/
theorem eval_exec_comAndHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) {idA idB idD : ℕ}
    (a b : Bool) (κ : ℕ) (z : List Bool)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hAB : idA ≠ idB) (hAD : idA ≠ idD) (hBD : idB ≠ idD) :
    (exec (comAndProtocol cap) (dummyAdversary 2 _ _) ∅
      (comAndHonestEnv cap sender idA idB idD a b) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine ((congrArg (PMF.bind · _) (realMachine_init_eval cap κ ∅)).trans <|
    (PMF.pure_bind ..).trans (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom ..))).trans ?_
  change (ProbOracleComp.runWith (realStep cap κ) _ _).map Prod.fst = _
  have hExt : ∀ {id}, id < cap κ → id < extCap cap κ := fun h => by grind
  let sρ1 := ((({} : ComAndHybridState).setBit sender idA a).setBit sender idB b).setBit
    sender idD (a && b)
  let sσ1 := commitBit (commitBit (commitBit (HCom2State.init (extCap cap κ))
    sender idA a) sender idB b) sender idD (a && b)
  have hProve : realStep cap κ (.inl (sender, .proveAnd idA idB idD)) (sρ1, sσ1) =
      (PMF.uniformOfFintype (Fin κ → Bool)).map fun rVec =>
        (none, (sρ1.setProver sender idD (.committed idA idB (List.ofFn rVec)),
          updBank sσ1 sender (applyCommitAux · (cap κ) κ idD b (List.ofFn rVec) κ))) :=
    closeEval_real_proveAnd_go (a := a) (Finset.notMem_empty sender) (by simp [sρ1])
      (by simp [sρ1, hAB, hAD]) (by simp [sρ1, hBD]) (by simp [sρ1])
  rw [comAndHonestEnv, runWith_qbind (realStep_commit a hA rfl (hExt hA) rfl),
    runWith_qbind (realStep_commit b hB (by simp [hAB.symm]) (by simp [hExt hB])
      (by simp [hAB.symm])),
    runWith_qbind (realStep_commit (a && b) hD (by simp [hBD.symm, hAD.symm]) (by simp [hExt hD])
      (by simp [hAD.symm, hBD.symm])), runWith_qstep hProve]
  simp only [pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rVec _ => ?_
  let sρ2 := sρ1.setProver sender idD (.committed idA idB (List.ofFn rVec))
  let sσ2 := updBank sσ1 sender (applyCommitAux · (cap κ) κ idD b (List.ofFn rVec) κ)
  have hbit_hi : ∀ id, cap κ ≤ id → (sσ1.bank sender).bits id = none := fun id hid => by
    simp [sσ1, show id ≠ idA by omega, show id ≠ idB by omega, show id ≠ idD by omega]
  obtain ⟨_, h2cd, _, _, h2ab⟩ :=
    applyCommitAux_fields (sσ1.bank sender) (cap κ) κ idD b (List.ofFn rVec) κ
  obtain ⟨hbit_aux, hbit_other⟩ :=
    applyCommitAux_bits (sσ1.bank sender) (cap κ) κ idD b rVec (by simp [sσ1, extCap]) hD
      (fun r _ => ⟨hbit_hi _ (le_andRSlot ..), hbit_hi _ (le_andUSlot ..)⟩) κ le_rfl
  have hbit_lt : ∀ id < cap κ, (sσ2.bank sender).bits id = (sσ1.bank sender).bits id :=
    fun id hid => by simpa [sσ2] using hbit_other id fun r _ => ⟨by grind, by grind⟩
  have hab2 : (sσ2.bank sender).aborted = false := by simpa [sσ2, sσ1, commitBit] using h2ab
  let sσ3 := deliverComBit (deliverComBit (deliverComBit sσ2 sender idA) sender idB) sender idD
  let sσ4 := updBank sσ3 sender fun bk =>
    { bk with comDelivered :=
        updFlag bk.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) κ }
  have h4ab : (sσ4.bank sender).aborted = false := by simp [sσ4, sσ3, hab2]
  have hcd4Sent : (sσ4.bank sender).comDelivered (extCap cap κ) = false := by
    simpa only [sσ4, Function.update_self] using updFlag_eq_false (x := extCap cap κ) (by
      simpa [sσ3, sσ2, sσ1, commitBit, (hExt hD).ne', (hExt hB).ne', (hExt hA).ne'] using
        congrFun h2cd _) fun r hr => ⟨(andRSlot_lt hD hr).ne', (andUSlot_lt hD hr).ne'⟩
  rw [runWith_qbind (closeEval_real_readProof sender idD sρ2 sσ2),
    runWith_qbind (realStep_deliverCommit hab2 (by simp [hbit_lt idA hA, sσ1, hAB, hAD])),
    runWith_qbind (realStep_deliverCommit (by simp [hab2]) (by simp [hbit_lt idB hB, sσ1, hBD])),
    runWith_qbind (realStep_deliverCommit (by simp [hab2]) (by simp [hbit_lt idD hD, sσ1])),
    runWith_pbind (runWith_deliverAuxComEnv_real cap κ sender idD sρ2 sσ3 (by simp [sσ3, hab2]) κ
      fun r hr => by simp [sσ3, sσ2, (hbit_aux ⟨r, hr⟩ hr).1, (hbit_aux ⟨r, hr⟩ hr).2]),
    runWith_qstep (closeEval_real_sendChallenge (C := ∅) sender idA idB idD sρ2 sσ4
      (stepReceiver_queryCommit_of_false h4ab hcd4Sent))]
  simp only [Finset.notMem_empty, ↓reduceIte, hA, hB, hD, h4ab, decide_true, Bool.not_false,
    Bool.and_true, beq_self_eq_true, show sρ2.verifierProof sender idD = .idle by simp [sρ2, sρ1],
    show (sρ2.proverProof sender idD).ann? = some (idA, idB) by simp [sρ2, ProverProofState.ann?],
    show (sσ4.bank sender).comDelivered idA = true by simp [sσ4, updFlag_of_base, sσ3, hAD, hAB],
    show (sσ4.bank sender).comDelivered idB = true by simp [sσ4, updFlag_of_base, sσ3, hBD],
    show (sσ4.bank sender).comDelivered idD = true by simp [sσ4, updFlag_of_base, sσ3], pmf_norm,
    show evalCheckAuxCom (sσ4.bank sender) (cap κ) κ idD κ = true by
      simp [sσ4, evalCheckAuxCom_updFlag], eval_sampleBits]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun v _ => ?_
  let es := List.ofFn v
  let sρ3 := sρ2.setVerifier sender idD (.challenged idA idB es)
  let sρ4 := sρ3.setProver sender idD (.responded idA idB)
  let sσ5 := updBank sσ4 sender (applyOpenAux · (cap κ) κ idD idA idB a (List.ofFn rVec) es κ)
  let ts := List.ofFn fun r : Fin κ => rVec r ^^ (es.getD r.val false && a)
  obtain ⟨_, _, h5cd, _, h5ab, h5op⟩ :=
    applyOpenAux_spec (sσ4.bank sender) (sσ4.bank sender) (cap κ) κ idD idA idB a b rVec es
      (by simp [sσ4, sσ3, hbit_lt idA hA, sσ1, hAB, hAD])
      (by simp [sσ4, sσ3, hbit_lt idB hB, sσ1, hBD]) (by simp [sσ4, sσ3, hbit_lt idD hD, sσ1])
      (fun r => by simp [sσ4, sσ3, sσ2, (hbit_aux r r.isLt).1, (hbit_aux r r.isLt).2])
      (fun _ => by split_ifs <;> rfl) κ le_rfl
  let f1 r := andLin1 (cap κ) κ idD idA r (es.getD r false)
  let f2 r := andLin2 (cap κ) κ idD idB r (es.getD r false) (ts.getD r false)
  have h5op' : ∀ r < κ, (sσ5.bank sender).opened (f1 r) = some (ts.getD r false) ∧
      (sσ5.bank sender).opened (f2 r) = some false := fun r hr => by
    simpa only [sσ5, Function.update_self, h5op, f1, f2, andLin1_not_user, andLin2_not_user,
      Bool.false_eq_true, ↓reduceIte] using recordAuxOpen_lookup κ le_rfl r hr
  let sσ6 := updBank sσ5 sender fun bk =>
    { bk with openDelivered := updFlag bk.openDelivered f1 f2 κ }
  have h6ab : (sσ6.bank sender).aborted = false := by simp [sσ6, sσ5, h5ab, h4ab]
  rw [runWith_qstep (closeEval_real_deliverChallenge (C := ∅) sender idD es sρ3 sσ4)]
  simp only [Finset.notMem_empty, ↓reduceIte, es, List.length_ofFn, Option.getD_some, PMF.pure_bind,
    show sρ3.proverProof sender idD = .committed idA idB (List.ofFn rVec) by simp [sρ3, sρ2],
    show sρ3.proverBits sender idA = some a by simp [sρ3, sρ2, sρ1, hAB, hAD]]
  rw [runWith_pbind (runWith_deliverAuxOpenEnv_real cap κ sender es ts sρ4 sσ5
      (by simp [sσ5, h5ab, h4ab]) κ h5op'),
    runWith_qstep (closeEval_real_finishVerify (C := ∅) sender idD sρ4 sσ6
      (stepReceiver_queryCommit_of_false h6ab (by simp [sσ6, sσ5, h5cd, hcd4Sent])))]
  simp only [Finset.notMem_empty, ↓reduceIte, h6ab, Bool.false_eq_true, PMF.pure_bind,
    show sρ4.verifierProof sender idD = .challenged idA idB es by simp [sρ4, sρ3],
    show evalVerifyAux (sσ6.bank sender) (cap κ) κ idD idA idB es κ = .accepted by
      simp only [sσ6, Function.update_self, f1, f2, evalVerifyAux_updFlag h5op']]
  let sρ5 := sρ4.setVerifier sender idD (.verified idA idB)
  rw [runWith_qbind (r := some (.andVerified sender idA idB idD)) (sρ' := sρ5) (sσ' := sσ6) <|
    (closeEval_real_queryAnd (Finset.notMem_empty (1 - sender)) idA idB idD sρ5 sσ6).trans <| by
      simp only [sub_sub_cancel (1 : Fin 2) sender, decide_true, Bool.and_self, ↓reduceIte,
        show sρ5.verifierProof sender idD = .verified idA idB by simp [sρ5]]
      rfl]
  simp only [runWith_norm, pmf_norm, decide_true]

end Cslib.Crypto.Protocols.UC
