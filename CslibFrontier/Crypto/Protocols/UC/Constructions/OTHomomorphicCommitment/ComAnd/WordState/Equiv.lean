/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Exact UC Execution Equivalence for `comAndSimWord`

Proves exact execution equivalence between the word-state simulator `comAndSimWord cap` and
`comAndSim cap` against `(fHComAnd cap).toProtocol` (#1212).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_comAndSimWord_eq`: exact UC execution equivalence with
  `comAndSim` against `fHComAnd cap` for every static corruption set `C`, environment `Z`, security
  parameter `κ`, and auxiliary input `z`.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability ComAndWordInternal

/-! ### Reachable invariant and algebraic abstraction lemmas -/

private def ValidState (C : Finset (Fin 2)) (c : ℕ) (s : ComAndSimWordState) : Prop :=
  ∀ sender idD, s.prover sender idD ≠ .idle → sender ∉ C ∧ idD < c

private theorem valid_init (C : Finset (Fin 2)) (c capExt : ℕ) :
    ValidState C c (ComAndSimWordState.init capExt) := by
  intro sender idD h
  fin_cases sender <;> simp [ComAndSimWordState.init, ComAndSimWordState.prover,
    ComAndSimWordState.proverList] at h

private theorem proverList_setProverList (s : ComAndSimWordState) (sender i : Fin 2)
    (l : List (ℕ × SimProverState)) :
    (s.setProverList sender l).proverList i = if i = sender then l else s.proverList i := by
  fin_cases sender <;> fin_cases i <;> rfl

private theorem simHCom_setProverList (s : ComAndSimWordState) (sender : Fin 2)
    (l : List (ℕ × SimProverState)) : (s.setProverList sender l).simHCom = s.simHCom := by
  fin_cases sender <;> rfl

private theorem verifierList_setVerifierList (s : ComAndSimWordState) (sender i : Fin 2)
    (l : List (ℕ × VerifierProofState)) :
    (s.setVerifierList sender l).verifierList i = if i = sender then l else s.verifierList i := by
  fin_cases sender <;> fin_cases i <;> rfl

private theorem bank_setBank (s : ComAndSimWordState) (sender i : Fin 2) (b : HComWordState) :
    ((s.setBank sender b).simHCom.bank i) = if i = sender then b else s.simHCom.bank i := by
  fin_cases sender <;> fin_cases i <;> rfl

private theorem toBank_setProverList_of_ne (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {sender i : Fin 2} (hi : i ≠ sender)
    (l : List (ℕ × SimProverState)) :
    (s.setProverList sender l).toBank C c κ i = s.toBank C c κ i := by
  fin_cases sender <;> fin_cases i <;> first | contradiction | rfl

private theorem toBank_setBank_of_ne (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {sender i : Fin 2} (hi : i ≠ sender) (b : HComWordState) :
    (s.setBank sender b).toBank C c κ i = s.toBank C c κ i := by
  fin_cases sender <;> fin_cases i <;> first | contradiction | rfl

private theorem prover_setProver (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ)
    (st : SimProverState) :
    (s.setProver sender idD st).prover =
      Function.update s.prover sender (Function.update (s.prover sender) idD st) := by
  funext i k
  dsimp only [ComAndSimWordState.prover, ComAndSimWordState.setProver]
  rw [proverList_setProverList]
  by_cases hi : i = sender
  · subst hi
    simp only [↓reduceIte, Function.update_self]
    rw [congrFun (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate idD st (s.proverList i)) k]
    by_cases hk : k = idD <;> simp [Function.update, hk, ComAndSimWordState.prover]
  · simp [Function.update, hi, ComAndSimWordState.prover]

private theorem verifier_setVerifier (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) :
    (s.setVerifier sender idD st).verifier =
      Function.update s.verifier sender (Function.update (s.verifier sender) idD st) := by
  funext i k
  dsimp only [ComAndSimWordState.verifier, ComAndSimWordState.setVerifier]
  rw [verifierList_setVerifierList]
  by_cases hi : i = sender
  · subst hi
    simp only [↓reduceIte, Function.update_self]
    rw [congrFun (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate idD st (s.verifierList i)) k]
    by_cases hk : k = idD <;> simp [Function.update, hk, ComAndSimWordState.verifier]
  · simp [Function.update, hi, ComAndSimWordState.verifier]

private theorem prover_respondProver (s : ComAndSimWordState) (sender : Fin 2) (idD idA idB : ℕ)
    (es tBits : List Bool) (hcom : s.prover sender idD = .committed idA idB) :
    (s.respondProver sender idD es tBits).prover =
      Function.update s.prover sender
        (Function.update (s.prover sender) idD (.responded idA idB es tBits)) := by
  have hlook : (s.proverList sender).lookup idD = some (.committed idA idB) := by
    dsimp only [ComAndSimWordState.prover] at hcom
    cases hl : (s.proverList sender).lookup idD with
    | none => simp [hl] at hcom
    | some v =>
      simp only [hl, Option.getD_some] at hcom
      subst hcom
      rfl
  funext i k
  dsimp only [ComAndSimWordState.prover, ComAndSimWordState.respondProver]
  rw [proverList_setProverList]
  by_cases hi : i = sender
  · subst hi
    simp only [↓reduceIte, Function.update_self, lookup_updateFirst]
    by_cases hk : k = idD
    · subst hk
      simp [hlook, respondEntry, Function.update]
    · simp [hk, Function.update, ComAndSimWordState.prover]
  · simp [Function.update, hi, ComAndSimWordState.prover]

private theorem verifier_updateFirst (s : ComAndSimWordState) (sender : Fin 2) (idD idA idB : ℕ)
    (es : List Bool) (f : VerifierProofState → VerifierProofState)
    (hch : s.verifier sender idD = .challenged idA idB es) :
    (s.setVerifierList sender (updateFirst idD f (s.verifierList sender))).verifier =
      Function.update s.verifier sender
        (Function.update (s.verifier sender) idD (f (.challenged idA idB es))) := by
  have hlook : (s.verifierList sender).lookup idD = some (.challenged idA idB es) := by
    dsimp only [ComAndSimWordState.verifier] at hch
    cases hl : (s.verifierList sender).lookup idD with
    | none => simp [hl] at hch
    | some v =>
      simp only [hl, Option.getD_some] at hch
      subst hch
      rfl
  funext i k
  dsimp only [ComAndSimWordState.verifier]
  rw [verifierList_setVerifierList]
  by_cases hi : i = sender
  · subst hi
    simp only [↓reduceIte, Function.update_self, lookup_updateFirst]
    by_cases hk : k = idD
    · subst hk
      simp [hlook, Function.update]
    · simp [hk, Function.update, ComAndSimWordState.verifier]
  · simp [Function.update, hi, ComAndSimWordState.verifier]

private theorem toComAndSimState_init (C : Finset (Fin 2)) (c κ capExt : ℕ) :
    (ComAndSimWordState.init capExt).toComAndSimState C c κ =
      { simHCom := HCom2State.init capExt } := by
  have hB : (fun sender => (ComAndSimWordState.init capExt).toBank C c κ sender) =
      (HCom2State.init capExt).bank := by
    funext sender
    refine HComState.ext (by fin_cases sender <;> rfl) ?_ (by fin_cases sender <;> rfl) ?_
      (by fin_cases sender <;> rfl) (by fin_cases sender <;> rfl)
    · funext id
      fin_cases sender <;>
        simp [ComAndSimWordState.toBank, ComAndSimWordState.virtualBit, auxBit?,
          ComAndSimWordState.init, ComAndSimWordState.proverList, HCom2WordState.init,
          HCom2WordState.bank, HComWordState.init, HCom2State.init]
    · funext ids
      fin_cases sender <;> cases ids <;>
        simp [ComAndSimWordState.toBank, ComAndSimWordState.virtualOpened, auxOpened?,
          ComAndSimWordState.init, ComAndSimWordState.proverList, HCom2WordState.init,
          HCom2WordState.bank, HComWordState.init, HCom2State.init]
  have hP : (ComAndSimWordState.init capExt).prover = fun _ _ => .idle := by
    funext sender idD
    fin_cases sender <;> rfl
  have hV : (ComAndSimWordState.init capExt).verifier = fun _ _ => .idle := by
    funext sender idD
    fin_cases sender <;> rfl
  simp [ComAndSimWordState.toComAndSimState, hB, hP, hV]

private theorem toComAndSimState_setVerifier (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ) (st : VerifierProofState) :
    (s.setVerifier sender idD st).toComAndSimState C c κ =
      (s.toComAndSimState C c κ).setVerifier sender idD st := by
  have hB : (fun i => (s.setVerifier sender idD st).toBank C c κ i) =
      fun i => s.toBank C c κ i := by
    funext i
    fin_cases sender <;> fin_cases i <;> rfl
  have hP : (s.setVerifier sender idD st).prover = s.prover := by
    funext i k
    fin_cases sender <;> fin_cases i <;> rfl
  simp only [ComAndSimWordState.toComAndSimState, ComAndSimState.setVerifier, hB, hP,
    verifier_setVerifier]

private theorem toComAndSimState_verifyVerifier (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool)
    (hch : s.verifier sender idD = .challenged idA idB es) :
    (s.verifyVerifier sender idD).toComAndSimState C c κ =
      (s.toComAndSimState C c κ).setVerifier sender idD (.verified idA idB) := by
  have hB : (fun i => (s.verifyVerifier sender idD).toBank C c κ i) =
      fun i => s.toBank C c κ i := by
    funext i
    fin_cases sender <;> fin_cases i <;> rfl
  have hP : (s.verifyVerifier sender idD).prover = s.prover := by
    funext i k
    fin_cases sender <;> fin_cases i <;> rfl
  have hV : (s.verifyVerifier sender idD).verifier =
      Function.update s.verifier sender
        (Function.update (s.verifier sender) idD (.verified idA idB)) :=
    verifier_updateFirst s sender idD idA idB es verifyEntry hch
  simp only [ComAndSimWordState.toComAndSimState, ComAndSimState.setVerifier, hB, hP, hV]

private theorem toComAndSimState_abortVerifier (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool)
    (hch : s.verifier sender idD = .challenged idA idB es) :
    (s.abortVerifier sender idD).toComAndSimState C c κ =
      (s.toComAndSimState C c κ).setVerifier sender idD .aborted := by
  have hB : (fun i => (s.abortVerifier sender idD).toBank C c κ i) =
      fun i => s.toBank C c κ i := by
    funext i
    fin_cases sender <;> fin_cases i <;> rfl
  have hP : (s.abortVerifier sender idD).prover = s.prover := by
    funext i k
    fin_cases sender <;> fin_cases i <;> rfl
  have hV : (s.abortVerifier sender idD).verifier =
      Function.update s.verifier sender (Function.update (s.verifier sender) idD .aborted) :=
    verifier_updateFirst s sender idD idA idB es abortEntry hch
  simp only [ComAndSimWordState.toComAndSimState, ComAndSimState.setVerifier, hB, hP, hV]

private theorem markAuxCommitted_bits_eq (bank : HComState) (c κ idD : ℕ) :
    ∀ k id, (markAuxCommitted bank c κ idD k).bits id =
      if ∃ r < k, id = andRSlot c κ idD r ∨ id = andUSlot c κ idD r then some false
      else bank.bits id
  | 0, id => by simp [markAuxCommitted]
  | k + 1, id => by
    dsimp only [markAuxCommitted]
    by_cases hu : id = andUSlot c κ idD k
    · subst hu
      have hex : ∃ r < k + 1, andUSlot c κ idD k = andRSlot c κ idD r ∨
          andUSlot c κ idD k = andUSlot c κ idD r := ⟨k, Nat.lt_succ_self k, Or.inr rfl⟩
      simp only [hex, ↓reduceIte, Function.update_self]
    · by_cases hr : id = andRSlot c κ idD k
      · subst hr
        have hex : ∃ r < k + 1, andRSlot c κ idD k = andRSlot c κ idD r ∨
            andRSlot c κ idD k = andUSlot c κ idD r := ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩
        simp only [hex, ↓reduceIte, Function.update_of_ne hu, Function.update_self]
      · simp only [Function.update_of_ne hu, Function.update_of_ne hr,
          markAuxCommitted_bits_eq bank c κ idD k id]
        have hiff : (∃ r < k, id = andRSlot c κ idD r ∨ id = andUSlot c κ idD r) ↔
            (∃ r < k + 1, id = andRSlot c κ idD r ∨ id = andUSlot c κ idD r) :=
          ⟨fun ⟨r, hlt, h⟩ => ⟨r, Nat.lt_succ_of_lt hlt, h⟩, fun ⟨r, hlt, h⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h' => ⟨r, h', h⟩) fun e => by
              subst e
              rcases h with rfl | rfl <;> contradiction⟩
        simp [hiff]

private theorem toBank_fields_of_simHCom (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    {s s' : ComAndSimWordState} (h : s'.simHCom = s.simHCom) :
    (s'.toBank C c κ sender).cap = (s.toBank C c κ sender).cap ∧
      (s'.toBank C c κ sender).comDelivered = (s.toBank C c κ sender).comDelivered ∧
      (s'.toBank C c κ sender).openDelivered = (s.toBank C c κ sender).openDelivered ∧
      (s'.toBank C c κ sender).aborted = (s.toBank C c κ sender).aborted := by
  simp [ComAndSimWordState.toBank, h]

private theorem toBank_setProver_committed_eq (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {sender : Fin 2} {idD idA idB : ℕ}
    (hnotC : sender ∉ C) (hidle : s.prover sender idD = .idle) (hD : idD < c) :
    (s.setProver sender idD (.committed idA idB)).toBank C c κ sender =
      markAuxCommitted (s.toBank C c κ sender) c κ idD κ := by
  have hspec := markAuxCommitted_spec (s.toBank C c κ sender) c κ idD κ
  have hH : (s.setProver sender idD (.committed idA idB)).simHCom = s.simHCom :=
    simHCom_setProverList s sender _
  have hpl : (s.setProver sender idD (.committed idA idB)).proverList sender =
      (idD, .committed idA idB) :: s.proverList sender := by
    simp [ComAndSimWordState.setProver, proverList_setProverList]
  have hf := toBank_fields_of_simHCom C c κ sender hH
  refine HComState.ext (hf.1.trans hspec.1.symm) ?_ (hf.2.1.trans hspec.2.1.symm) ?_
    (hf.2.2.1.trans hspec.2.2.2.1.symm) (hf.2.2.2.trans hspec.2.2.2.2.1.symm)
  · funext id
    rw [markAuxCommitted_bits_eq]
    dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualBit]
    rw [hH, hpl]
    simp only [hnotC, ↓reduceIte]
    by_cases hex : ∃ r < κ, id = andRSlot c κ idD r ∨ id = andUSlot c κ idD r
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨r, hr, rfl | rfl⟩
      · have hdec := decode_andRSlot (c := c) (idD := idD) hr
        simp [auxBit?, Nat.zero_lt_of_lt hr, le_andRSlot, andRSlot_lt hD hr, hdec.1]
      · have hdec := decode_andUSlot (c := c) (idD := idD) hr
        simp [auxBit?, Nat.zero_lt_of_lt hr, le_andUSlot, andUSlot_lt hD hr, hdec.1]
    · simp only [hex, ↓reduceIte]
      congr 1
      dsimp only [auxBit?]
      by_cases hr : (0 < κ && c ≤ id && id < c + 2 * κ * c) = true
      · simp only [hr, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        have hne : ((id - c) / 2) / κ ≠ idD := fun heq => by
          obtain ⟨_, hlt, hs⟩ := decode_aux_slot hr.1.1 hr.1.2 hr.2
          exact hex ⟨_, hlt, heq ▸ hs.imp And.left And.left⟩
        simp [List.lookup_cons_eq_ite, hne]
      · simp [hr]
  · rw [hspec.2.2.1]
    funext ids
    dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualOpened]
    rw [hH, hpl]
    simp only [hnotC, ↓reduceIte]
    congr 1
    cases ids with
    | nil => rfl
    | cons hd tl =>
      dsimp only [auxOpened?]
      by_cases hr : (0 < κ && c ≤ hd && hd < c + 2 * κ * c) = true
      · simp only [hr, ↓reduceIte]
        by_cases heq : ((hd - c) / 2) / κ = idD
        · rw [heq]
          have hl : ((s.proverList sender).lookup idD).getD .idle = .idle := hidle
          simp [hl]
        · simp [List.lookup_cons_eq_ite, heq]
      · simp [hr]

private theorem toComAndSimState_setProver_committed (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {sender : Fin 2} {idD idA idB : ℕ}
    (hnotC : sender ∉ C) (hidle : s.prover sender idD = .idle) (hD : idD < c) :
    (s.setProver sender idD (.committed idA idB)).toComAndSimState C c κ =
      ((s.toComAndSimState C c κ).setBank sender
        (markAuxCommitted (s.toBank C c κ sender) c κ idD κ)).setProver
          sender idD (.committed idA idB) := by
  have hV : (s.setProver sender idD (.committed idA idB)).verifier = s.verifier := by
    funext i k
    fin_cases sender <;> fin_cases i <;> rfl
  have hB : (fun i => (s.setProver sender idD (.committed idA idB)).toBank C c κ i) =
      Function.update (fun i => s.toBank C c κ i) sender
        (markAuxCommitted (s.toBank C c κ sender) c κ idD κ) := by
    funext i
    by_cases hi : i = sender
    · subst hi
      simp only [Function.update_self]
      exact toBank_setProver_committed_eq C c κ s hnotC hidle hD
    · simp only [Function.update_of_ne hi]
      exact toBank_setProverList_of_ne C c κ s hi _
  simp only [ComAndSimWordState.toComAndSimState, ComAndSimState.setBank,
    ComAndSimState.setProver, hB, hV, prover_setProver]

private theorem recordAuxOpen_opened_eq (bank : HComState) (c κ idD idA idB : ℕ)
    (es tBits : List Bool) :
    ∀ k (_ : k ≤ κ) ids,
      (recordAuxOpen bank c κ idD idA idB es tBits k).opened ids =
        if ∃ r < k, ids = andLin1 c κ idD idA r (es.getD r false) then
          some (tBits.getD (((ids.headD 0 - c) / 2) % κ) false)
        else if ∃ r < k, ids = andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) then
          some false
        else bank.opened ids
  | 0, _, ids => by simp [recordAuxOpen]
  | k + 1, hk, ids => by
    have hlt : k < κ := Nat.lt_of_succ_le hk
    have ih := recordAuxOpen_opened_eq bank c κ idD idA idB es tBits k (Nat.le_of_succ_le hk) ids
    dsimp only [recordAuxOpen]
    by_cases h2 : ids = andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false)
    · subst h2
      have hne1 : ¬ ∃ r < k + 1,
          andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false) =
            andLin1 c κ idD idA r (es.getD r false) := fun ⟨r, _, h⟩ =>
        (andLin1_ne_andLin2 c κ idD idA r (es.getD r false) idD idB k
          (es.getD k false) (tBits.getD k false)) h.symm
      have hex2 : ∃ r < k + 1,
          andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false) =
            andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) :=
        ⟨k, Nat.lt_succ_self k, rfl⟩
      simp only [hne1, hex2, ↓reduceIte, Function.update_self]
    · by_cases h1 : ids = andLin1 c κ idD idA k (es.getD k false)
      · subst h1
        have hhd : (andLin1 c κ idD idA k (es.getD k false)).headD 0 = andRSlot c κ idD k := by
          cases es.getD k false <;> rfl
        have hdec := decode_andRSlot (c := c) (idD := idD) hlt
        have hex1 : ∃ r < k + 1,
            andLin1 c κ idD idA k (es.getD k false) = andLin1 c κ idD idA r (es.getD r false) :=
          ⟨k, Nat.lt_succ_self k, rfl⟩
        simp only [hex1, ↓reduceIte, Function.update_of_ne h2, Function.update_self, hhd, hdec.2.1]
      · simp only [Function.update_of_ne h2, Function.update_of_ne h1, ih]
        have hiff1 : (∃ r < k, ids = andLin1 c κ idD idA r (es.getD r false)) ↔
            (∃ r < k + 1, ids = andLin1 c κ idD idA r (es.getD r false)) :=
          ⟨fun ⟨r, hr, h⟩ => ⟨r, Nat.lt_succ_of_lt hr, h⟩, fun ⟨r, hr, h⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (fun hr' => ⟨r, hr', h⟩)
              (fun e => (h1 (e ▸ h)).elim)⟩
        have hiff2 : (∃ r < k, ids = andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)) ↔
            (∃ r < k + 1, ids = andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)) :=
          ⟨fun ⟨r, hr, h⟩ => ⟨r, Nat.lt_succ_of_lt hr, h⟩, fun ⟨r, hr, h⟩ =>
            (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (fun hr' => ⟨r, hr', h⟩)
              (fun e => (h2 (e ▸ h)).elim)⟩
        simp only [hiff1, hiff2]

private theorem auxOpened_respondProver_eq (c κ idD idA idB : ℕ) (es tBits : List Bool)
    (l : List (ℕ × SimProverState)) (hlook : l.lookup idD = some (.committed idA idB))
    (hD : idD < c) (ids : List ℕ) (base : Option Bool) :
    (auxOpened? c κ (updateFirst idD (respondEntry es tBits) l) ids).or base =
      if ∃ r < κ, ids = andLin1 c κ idD idA r (es.getD r false) then
        some (tBits.getD (((ids.headD 0 - c) / 2) % κ) false)
      else if ∃ r < κ, ids = andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) then
        some false
      else (auxOpened? c κ l ids).or base := by
  by_cases h1 : ∃ r < κ, ids = andLin1 c κ idD idA r (es.getD r false)
  · simp only [h1, ↓reduceIte]
    rcases h1 with ⟨r, hr, rfl⟩
    have hdec := decode_andRSlot (c := c) (idD := idD) hr
    have hmin : min r κ = r := Nat.min_eq_left hr.le
    cases he : es.getD r false
    · simp only [andLin1, Bool.false_eq_true, ↓reduceIte, auxOpened?, Nat.zero_lt_of_lt hr,
        le_andRSlot, andRSlot_lt hD hr, decide_true, Bool.and_self, hdec.1, hdec.2.1, hdec.2.2,
        hmin, lookup_updateFirst, hlook, Option.map_some, respondEntry, Option.getD_some, he,
        beq_self_eq_true, Option.some_or, List.headD_cons]
    · simp only [andLin1, ↓reduceIte, auxOpened?, Nat.zero_lt_of_lt hr, le_andRSlot,
        andRSlot_lt hD hr, decide_true, Bool.and_self, hdec.1, hdec.2.1, hdec.2.2, hmin,
        lookup_updateFirst, hlook, Option.map_some, respondEntry, Option.getD_some, he,
        beq_self_eq_true, Option.some_or, List.headD_cons]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ∃ r < κ, ids = andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)
    · simp only [h2, ↓reduceIte]
      rcases h2 with ⟨r, hr, rfl⟩
      have hdec := decode_andUSlot (c := c) (idD := idD) hr
      have hmin : min r κ = r := Nat.min_eq_left hr.le
      simp only [andLin2, auxOpened?, Nat.zero_lt_of_lt hr, le_andUSlot, andUSlot_lt hD hr,
        decide_true, Bool.and_self, ↓reduceIte, hdec.1, hdec.2.1, hdec.2.2, hmin,
        lookup_updateFirst, hlook, Option.map_some, respondEntry, Option.getD_some,
        show (1 : ℕ) ≠ 0 by decide, beq_self_eq_true, Option.some_or]
    · simp only [h2, ↓reduceIte]
      congr 1
      cases ids with
      | nil => rfl
      | cons hd tl =>
        dsimp only [auxOpened?]
        by_cases hr : (0 < κ && c ≤ hd && hd < c + 2 * κ * c) = true
        · simp only [hr, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          by_cases heq : ((hd - c) / 2) / κ = idD
          · have hlt : ((hd - c) / 2) % κ < κ := Nat.mod_lt _ hr.1.1
            simp only [lookup_updateFirst, heq, ↓reduceIte, hlook, Option.map_some, respondEntry,
              Option.getD_some, Nat.min_eq_left hlt.le]
            by_cases hpar : (hd - c) % 2 = 0
            · simp only [hpar, ↓reduceIte, beq_false_of_ne fun he => h1 ⟨_, hlt, he⟩,
                Bool.false_eq_true]
            · simp only [hpar, ↓reduceIte, beq_false_of_ne fun he => h2 ⟨_, hlt, he⟩,
                Bool.false_eq_true]
          · simp [lookup_updateFirst, heq]
        · simp [hr]

private theorem toComAndSimState_respondProver (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {sender : Fin 2} {idD idA idB : ℕ} (es tBits : List Bool)
    (hnotC : sender ∉ C) (hcom : s.prover sender idD = .committed idA idB) (hD : idD < c) :
    (s.respondProver sender idD es tBits).toComAndSimState C c κ =
      ((s.toComAndSimState C c κ).setBank sender
        (recordAuxOpen (s.toBank C c κ sender) c κ idD idA idB es tBits κ)).setProver
          sender idD (.responded idA idB es tBits) := by
  have hlook : (s.proverList sender).lookup idD = some (.committed idA idB) := by
    dsimp only [ComAndSimWordState.prover] at hcom
    cases hl : (s.proverList sender).lookup idD with
    | none => simp [hl] at hcom
    | some v =>
      simp only [hl, Option.getD_some] at hcom
      subst hcom
      rfl
  have hH : (s.respondProver sender idD es tBits).simHCom = s.simHCom :=
    simHCom_setProverList s sender _
  have hV : (s.respondProver sender idD es tBits).verifier = s.verifier := by
    funext i k
    fin_cases sender <;> fin_cases i <;> rfl
  have hB : (fun i => (s.respondProver sender idD es tBits).toBank C c κ i) =
      Function.update (fun i => s.toBank C c κ i) sender
        (recordAuxOpen (s.toBank C c κ sender) c κ idD idA idB es tBits κ) := by
    funext i
    by_cases hi : i = sender
    · subst hi
      simp only [Function.update_self]
      have hspec := recordAuxOpen_spec (s.toBank C c κ i) c κ idD idA idB es tBits κ
      have hpl : (s.respondProver i idD es tBits).proverList i =
          updateFirst idD (respondEntry es tBits) (s.proverList i) := by
        simp [ComAndSimWordState.respondProver, proverList_setProverList]
      have hf := toBank_fields_of_simHCom C c κ i hH
      refine HComState.ext (hf.1.trans hspec.1.symm) ?_ (hf.2.1.trans hspec.2.2.1.symm) ?_
        (hf.2.2.1.trans hspec.2.2.2.1.symm) (hf.2.2.2.trans hspec.2.2.2.2.1.symm)
      · rw [hspec.2.1]
        funext id
        dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualBit]
        rw [hH, hpl]
        simp only [hnotC, ↓reduceIte]
        congr 1
        dsimp only [auxBit?]
        split_ifs
        · by_cases heq : ((id - c) / 2) / κ = idD
          · simp [lookup_updateFirst, heq, hlook, respondEntry]
          · simp [lookup_updateFirst, heq]
        · rfl
      · funext ids
        rw [recordAuxOpen_opened_eq _ _ _ _ _ _ _ _ κ le_rfl ids]
        dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualOpened]
        rw [hH, hpl]
        simp only [hnotC, ↓reduceIte]
        exact auxOpened_respondProver_eq c κ idD idA idB es tBits (s.proverList i) hlook hD ids _
    · simp only [Function.update_of_ne hi]
      exact toBank_setProverList_of_ne C c κ s hi _
  simp only [ComAndSimWordState.toComAndSimState, ComAndSimState.setBank,
    ComAndSimState.setProver, hB, hV, prover_respondProver s sender idD idA idB es tBits hcom]

private theorem toBank_setBank_same (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (b : HComWordState) :
    (s.setBank sender b).toBank C c κ sender =
      { cap := b.cap
        bits := fun id =>
          if sender ∈ C then b.bits.lookup id
          else (auxBit? c κ (s.proverList sender) id).or (b.bits.lookup id)
        comDelivered := fun id => b.comDelivered.contains id
        opened := fun ids =>
          if sender ∈ C then b.opened.lookup ids
          else (auxOpened? c κ (s.proverList sender) ids).or (b.opened.lookup ids)
        openDelivered := fun ids => b.openDelivered.contains ids
        aborted := b.aborted } := by
  have hbk : (s.setBank sender b).simHCom.bank sender = b := by simp [bank_setBank]
  refine HComState.ext
    (by
      dsimp [ComAndSimWordState.toBank]
      rw [hbk])
    (by
      funext k
      dsimp [ComAndSimWordState.toBank, ComAndSimWordState.virtualBit]
      rw [hbk]
      rfl)
    (by
      funext k
      dsimp [ComAndSimWordState.toBank]
      rw [hbk])
    (by
      funext xs
      dsimp [ComAndSimWordState.toBank, ComAndSimWordState.virtualOpened]
      rw [hbk]
      rfl)
    (by
      funext xs
      dsimp [ComAndSimWordState.toBank]
      rw [hbk])
    (by
      dsimp [ComAndSimWordState.toBank]
      rw [hbk])

private theorem toComAndSimState_setBank_of_eq (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (b : HComWordState) (b' : HComState)
    (h : (s.setBank sender b).toBank C c κ sender = b') :
    (s.setBank sender b).toComAndSimState C c κ =
      { s.toComAndSimState C c κ with
        simHCom := { bank := Function.update (fun j => s.toBank C c κ j) sender b' } } := by
  have hB : (fun j => (s.setBank sender b).toBank C c κ j) =
      Function.update (fun j => s.toBank C c κ j) sender b' := by
    funext j
    by_cases hj : j = sender
    · subst hj
      simp only [Function.update_self, h]
    · simp only [Function.update_of_ne hj]
      exact toBank_setBank_of_ne C c κ s hj b
  simp only [ComAndSimWordState.toComAndSimState, hB]
  rfl

private theorem toComAndSimState_cons_userCommit (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {sender : Fin 2} {id : ℕ} (hnotC : sender ∉ C) (hlt : id < c) :
    (s.setBank sender { s.simHCom.bank sender with
        bits := (id, false) :: (s.simHCom.bank sender).bits }).toComAndSimState C c κ =
      (s.toComAndSimState C c κ).setBank sender
        { s.toBank C c κ sender with
          bits := Function.update (s.toBank C c κ sender).bits id (some false) } := by
  refine toComAndSimState_setBank_of_eq C c κ s sender _ _ ?_
  rw [toBank_setBank_same]
  refine HComState.ext rfl ?_ rfl rfl rfl rfl
  funext k
  dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualBit]
  simp only [hnotC, ↓reduceIte]
  rw [congrFun (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate id false _) k]
  by_cases hk : k = id
  · subst hk
    simp [auxBit?, Nat.not_le.mpr hlt, Function.update]
  · simp [Function.update, hk]

private theorem toComAndSimState_cons_userOpen (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {sender : Fin 2} {ids : List ℕ} (v : Bool) (hnotC : sender ∉ C)
    (hall : ids.all (· < c) = true) :
    (s.setBank sender { s.simHCom.bank sender with
        opened := (ids, v) :: (s.simHCom.bank sender).opened }).toComAndSimState C c κ =
      (s.toComAndSimState C c κ).setBank sender
        { s.toBank C c κ sender with
          opened := Function.update (s.toBank C c κ sender).opened ids (some v) } := by
  refine toComAndSimState_setBank_of_eq C c κ s sender _ _ ?_
  rw [toBank_setBank_same]
  refine HComState.ext rfl rfl rfl ?_ rfl rfl
  funext xs
  dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualOpened]
  simp only [hnotC, ↓reduceIte]
  rw [congrFun (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate ids v _) xs]
  by_cases hx : xs = ids
  · subst hx
    have haux : auxOpened? c κ (s.proverList sender) xs = none := by
      cases xs with
      | nil => rfl
      | cons hd tl =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        simp [auxOpened?, Nat.not_le.mpr hall.1]
    simp [haux, Function.update]
  · simp [Function.update, hx]

private theorem evalCheckAuxComWord_eq (C : Finset (Fin 2)) (c κ : ℕ) (s : ComAndSimWordState)
    (sender : Fin 2) (idD : ℕ) :
    ∀ k, evalCheckAuxComWord (s.simHCom.bank sender) c κ idD k =
      evalCheckAuxCom (s.toBank C c κ sender) c κ idD k
  | 0 => rfl
  | k + 1 => by
    dsimp only [evalCheckAuxComWord, evalCheckAuxCom]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := evalCheckAuxComWord_eq C c κ s sender idD k
    dsimp only [evalCheckAuxComWord] at ih
    rw [ih]
    rfl

private theorem evalVerifyAuxWord_eq (C : Finset (Fin 2)) (c κ : ℕ) (s : ComAndSimWordState)
    (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool) :
    ∀ k, evalVerifyAuxWord C c κ s sender idD idA idB es k =
      evalVerifyAux (s.toBank C c κ sender) c κ idD idA idB es k
  | 0 => rfl
  | k + 1 => by
    dsimp only [evalVerifyAuxWord, evalVerifyAux]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := evalVerifyAuxWord_eq C c κ s sender idD idA idB es k
    dsimp only [evalVerifyAuxWord] at ih
    rw [ih]
    rfl

private theorem stepInput_corrupt_toComAndSimState (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) {i : Fin 2} (hi : i ∈ C) (cmd : HComInput)
    (hsend : (∃ id b, cmd = .commit id b) ∨ (∃ ids, cmd = .openLin ids)) :
    let res := s.simHCom.stepInput i cmd
    (res.1, ({ s with simHCom := res.2 } : ComAndSimWordState).toComAndSimState C c κ) =
      let res' := (s.toComAndSimState C c κ).simHCom.stepInput i cmd
      (res'.1, { s.toComAndSimState C c κ with simHCom := res'.2 }) := by
  have hbank_eq : (s.simHCom.bank i).toHComState = s.toBank C c κ i := by
    refine HComState.ext rfl ?_ rfl ?_ rfl rfl
    · funext k
      simp [HComWordState.toHComState, ComAndSimWordState.toBank,
        ComAndSimWordState.virtualBit, hi]
    · funext xs
      simp [HComWordState.toHComState, ComAndSimWordState.toBank,
        ComAndSimWordState.virtualOpened, hi]
  have hmk : ∀ (b : HComWordState) (b' : HComState),
      ({ s with simHCom := s.simHCom.setBank i b } : ComAndSimWordState).toBank C c κ i = b' →
      ({ s with simHCom := s.simHCom.setBank i b } : ComAndSimWordState).toComAndSimState C c κ =
        { s.toComAndSimState C c κ with
          simHCom := { bank := Function.update (fun j => s.toBank C c κ j) i b' } } := by
    intro b b' h
    have hB : (fun j => ({ s with simHCom := s.simHCom.setBank i b } :
        ComAndSimWordState).toBank C c κ j) =
        Function.update (fun j => s.toBank C c κ j) i b' := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, h]
      · simp only [Function.update_of_ne hj]
        exact toBank_setBank_of_ne C c κ s hj b
    simp only [ComAndSimWordState.toComAndSimState, hB]
    rfl
  rcases hsend with ⟨id, b, rfl⟩ | ⟨ids, rfl⟩
  · dsimp only [HCom2WordState.stepInput, HCom2State.stepInput]
    have hstep := HComWordState.stepSender_toHComState (.commit id b) (s.simHCom.bank i)
    rw [hbank_eq] at hstep
    rcases Prod.ext_iff.mp hstep with ⟨h1, h2⟩
    let b' := ((s.simHCom.bank i).stepSender (.commit id b)).2
    refine Prod.ext h1 (hmk b' _ ?_)
    have hsb : (s.simHCom.setBank i b').bank i = b' := by fin_cases i <;> rfl
    have hto : ({ s with simHCom := s.simHCom.setBank i b' } :
        ComAndSimWordState).toBank C c κ i = b'.toHComState := by
      refine HComState.ext ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualBit,
          ComAndSimWordState.virtualOpened, HComWordState.toHComState]
        try funext _
        simp [hsb, hi]
    exact hto.trans h2
  · dsimp only [HCom2WordState.stepInput, HCom2State.stepInput]
    have hstep := HComWordState.stepSender_toHComState (.openLin ids) (s.simHCom.bank i)
    rw [hbank_eq] at hstep
    rcases Prod.ext_iff.mp hstep with ⟨h1, h2⟩
    let b' := ((s.simHCom.bank i).stepSender (.openLin ids)).2
    refine Prod.ext h1 (hmk b' _ ?_)
    have hsb : (s.simHCom.setBank i b').bank i = b' := by fin_cases i <;> rfl
    have hto : ({ s with simHCom := s.simHCom.setBank i b' } :
        ComAndSimWordState).toBank C c κ i = b'.toHComState := by
      refine HComState.ext ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        dsimp only [ComAndSimWordState.toBank, ComAndSimWordState.virtualBit,
          ComAndSimWordState.virtualOpened, HComWordState.toHComState]
        try funext _
        simp [hsb, hi]
    exact hto.trans h2

private theorem stepBackdoorWord_toComAndSimState (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (bq : HComBackdoor) :
    let res := s.stepBackdoorWord C c κ sender bq
    (res.1, res.2.toComAndSimState C c κ) =
      let res' := (s.toComAndSimState C c κ).simHCom.stepBackdoor ⟨sender, bq⟩
      (res'.1, { s.toComAndSimState C c κ with simHCom := res'.2 }) := by
  have hid : (⟨⟨Function.update (fun j => s.toBank C c κ j) sender (s.toBank C c κ sender)⟩,
      s.prover, s.verifier⟩ : ComAndSimState) = s.toComAndSimState C c κ := by
    simp [ComAndSimWordState.toComAndSimState]
  cases bq with
  | queryCommit id | queryOpen ids => exact Prod.ext rfl hid.symm
  | deliverCommit id =>
    dsimp only [ComAndSimWordState.stepBackdoorWord, HCom2State.stepBackdoor,
      HComState.stepBackdoor, ComAndSimWordState.toComAndSimState]
    have hc : (!(s.simHCom.bank sender).aborted && (s.virtualBit C c κ sender id).isSome) =
        (!(s.toBank C c κ sender).aborted && ((s.toBank C c κ sender).bits id).isSome) := rfl
    rw [← hc]
    split_ifs
    · refine Prod.ext rfl (toComAndSimState_setBank_of_eq C c κ s sender _ _ ?_)
      rw [toBank_setBank_same]
      exact HComState.ext rfl rfl (Cslib.ForMathlib.List.contains_cons_eq_functionUpdate id _)
        rfl rfl rfl
    · exact Prod.ext rfl hid.symm
  | deliverOpen ids =>
    dsimp only [ComAndSimWordState.stepBackdoorWord, HCom2State.stepBackdoor,
      HComState.stepBackdoor, ComAndSimWordState.toComAndSimState]
    have hc : (!(s.simHCom.bank sender).aborted && (s.virtualOpened C c κ sender ids).isSome) =
        (!(s.toBank C c κ sender).aborted && ((s.toBank C c κ sender).opened ids).isSome) := rfl
    rw [← hc]
    split_ifs
    · refine Prod.ext rfl (toComAndSimState_setBank_of_eq C c κ s sender _ _ ?_)
      rw [toBank_setBank_same]
      exact HComState.ext rfl rfl rfl rfl
        (Cslib.ForMathlib.List.contains_cons_eq_functionUpdate ids _) rfl
    · exact Prod.ext rfl hid.symm
  | abort =>
    dsimp only [ComAndSimWordState.stepBackdoorWord, HCom2State.stepBackdoor,
      HComState.stepBackdoor, ComAndSimWordState.toComAndSimState]
    refine Prod.ext rfl (toComAndSimState_setBank_of_eq C c κ s sender _ _ ?_)
    rw [toBank_setBank_same]
    exact HComState.ext rfl rfl rfl rfl rfl rfl

private theorem valid_setProver_committed {C : Finset (Fin 2)} {c : ℕ} {s : ComAndSimWordState}
    (hs : ValidState C c s) {sender : Fin 2} {idD idA idB : ℕ} (hnotC : sender ∉ C) (hD : idD < c) :
    ValidState C c (s.setProver sender idD (.committed idA idB)) := by
  intro i k hk
  rw [prover_setProver] at hk
  by_cases hi : i = sender
  · subst hi
    simp only [Function.update_self] at hk
    by_cases heq : k = idD
    · subst heq
      exact ⟨hnotC, hD⟩
    · simp only [Function.update_of_ne heq] at hk
      exact hs i k hk
  · simp only [Function.update_of_ne hi] at hk
    exact hs i k hk

private theorem valid_respondProver {C : Finset (Fin 2)} {c : ℕ} {s : ComAndSimWordState}
    (hs : ValidState C c s) {sender : Fin 2} {idD idA idB : ℕ} (es tBits : List Bool)
    (hcom : s.prover sender idD = .committed idA idB) :
    ValidState C c (s.respondProver sender idD es tBits) := by
  intro i k hk
  rw [prover_respondProver s sender idD idA idB es tBits hcom] at hk
  by_cases hi : i = sender
  · subst hi
    simp only [Function.update_self] at hk
    by_cases heq : k = idD
    · subst heq
      exact hs i k (by simp [hcom])
    · simp only [Function.update_of_ne heq] at hk
      exact hs i k hk
  · simp only [Function.update_of_ne hi] at hk
    exact hs i k hk

/-! ### Pure sync mirrors and closed-evaluation lemmas -/

private def syncUserCommitWordPure (sender : Fin 2) (id : ℕ) (sW : ComAndSimWordState)
    (sF : HComAndState) : ComAndSimWordState :=
  let b := sW.simHCom.bank sender
  if (b.bits.lookup id).isSome then sW
  else if ((sF.hcom.bank sender).bits id).isSome then
    sW.setBank sender { b with bits := (id, false) :: b.bits }
  else sW

private def syncUserOpenWordPure (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (ids : List ℕ)
    (sW : ComAndSimWordState) (sF : HComAndState) : ComAndSimWordState :=
  let b := sW.simHCom.bank sender
  if sender ∈ C || !ids.all (· < c) || (b.opened.lookup ids).isSome then sW
  else match (sF.hcom.bank sender).opened ids with
    | some v => sW.setBank sender { b with opened := (ids, v) :: b.opened }
    | none => sW

private def syncProofWordPure (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (idD : ℕ)
    (sW : ComAndSimWordState) (sF : HComAndState) : ComAndSimWordState :=
  if sender ∈ C || sW.prover sender idD ≠ .idle || !(idD < c) then sW
  else match sF.andSlots sender idD with
    | .pending idA idB | .verified idA idB => sW.setProver sender idD (.committed idA idB)
    | .idle | .aborted => sW

private def syncSlotWordPure (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (sW : ComAndSimWordState) (sF : HComAndState) : ComAndSimWordState :=
  if sender ∈ C then sW
  else if id < c then syncUserCommitWordPure sender id sW sF
  else if 0 < κ && id < c + 2 * κ * c then
    syncProofWordPure C c sender (((id - c) / 2) / κ) sW sF
  else sW

private theorem valid_syncProofWordPure {C : Finset (Fin 2)} {c : ℕ} {sW : ComAndSimWordState}
    (hs : ValidState C c sW) (sender : Fin 2) (idD : ℕ) (sF : HComAndState) :
    ValidState C c (syncProofWordPure C c sender idD sW sF) := by
  dsimp only [syncProofWordPure]
  split_ifs with hskip
  · exact hs
  · have hfalse : sender ∉ C ∧ idD < c := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        not_or, not_not] at hskip
      exact ⟨hskip.1.1, hskip.2⟩
    cases sF.andSlots sender idD <;>
      first | exact hs | exact valid_setProver_committed hs hfalse.1 hfalse.2

private theorem valid_syncSlotWordPure {C : Finset (Fin 2)} {c κ : ℕ} {sW : ComAndSimWordState}
    (hs : ValidState C c sW) (sender : Fin 2) (id : ℕ) (sF : HComAndState) :
    ValidState C c (syncSlotWordPure C c κ sender id sW sF) := by
  dsimp only [syncSlotWordPure, syncUserCommitWordPure]
  split_ifs <;> first | exact hs | exact valid_syncProofWordPure hs sender _ sF

private theorem valid_syncUserOpenWordPure {C : Finset (Fin 2)} {c : ℕ} {sW : ComAndSimWordState}
    (hs : ValidState C c sW) (sender : Fin 2) (ids : List ℕ) (sF : HComAndState) :
    ValidState C c (syncUserOpenWordPure C c sender ids sW sF) := by
  dsimp only [syncUserOpenWordPure]
  split_ifs
  · exact hs
  · cases (sF.hcom.bank sender).opened ids <;> exact hs

private theorem toComAndSimState_syncProofWordPure (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    (syncProofWordPure C c sender idD sW sF).toComAndSimState C c κ =
      syncProofPure C c κ sender idD (sW.toComAndSimState C c κ) sF := by
  dsimp only [syncProofWordPure, syncProofPure]
  have hcond : (decide (sender ∈ C) || decide (sW.prover sender idD ≠ .idle) || !decide (idD < c)) =
      (decide (sender ∈ C) || decide ((sW.toComAndSimState C c κ).simProver sender idD ≠ .idle) ||
        !decide (idD < c)) := rfl
  rw [← hcond]
  split_ifs with hskip
  · rfl
  · have hfalse : sender ∉ C ∧ sW.prover sender idD = .idle ∧ idD < c := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        not_or, not_not] at hskip
      exact ⟨hskip.1.1, hskip.1.2, hskip.2⟩
    cases sF.andSlots sender idD with
    | idle | aborted => rfl
    | pending idA idB | verified idA idB =>
      exact toComAndSimState_setProver_committed C c κ sW hfalse.1 hfalse.2.1 hfalse.2.2

private theorem toComAndSimState_syncUserOpenWordPure (C : Finset (Fin 2)) (c κ : ℕ)
    (sender : Fin 2) (ids : List ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    (syncUserOpenWordPure C c sender ids sW sF).toComAndSimState C c κ =
      syncUserOpenPure C c sender ids (sW.toComAndSimState C c κ) sF := by
  have hcond : (decide (sender ∈ C) || !ids.all (· < c) ||
        ((sW.simHCom.bank sender).opened.lookup ids).isSome) =
      (decide (sender ∈ C) || !ids.all (· < c) ||
        (((sW.toComAndSimState C c κ).simHCom.bank sender).opened ids).isSome) := by
    by_cases hC : sender ∈ C
    · simp [hC]
    · by_cases hall : ids.all (· < c) = true
      · have haux : auxOpened? c κ (sW.proverList sender) ids = none := by
          cases ids with
          | nil => rfl
          | cons hd tl =>
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
            simp [auxOpened?, Nat.not_le.mpr hall.1]
        simp [hC, hall, ComAndSimWordState.toComAndSimState, ComAndSimWordState.toBank,
          ComAndSimWordState.virtualOpened, haux]
      · simp [hC, hall]
  dsimp only [syncUserOpenWordPure, syncUserOpenPure]
  rw [hcond]
  by_cases hskip : (decide (sender ∈ C) || !ids.all (· < c) ||
      (((sW.toComAndSimState C c κ).simHCom.bank sender).opened ids).isSome) = true
  · simp [hskip]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hfalse : sender ∉ C ∧ ids.all (· < c) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hskip
      exact ⟨hskip.1.1, Bool.eq_true_of_not_eq_false hskip.1.2⟩
    cases (sF.hcom.bank sender).opened ids with
    | none => rfl
    | some v => exact toComAndSimState_cons_userOpen C c κ sW v hfalse.1 hfalse.2

private theorem toComAndSimState_syncSlotWordPure (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (id : ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    (syncSlotWordPure C c κ sender id sW sF).toComAndSimState C c κ =
      syncSlotPure C c κ sender id (sW.toComAndSimState C c κ) sF := by
  dsimp only [syncSlotWordPure, syncSlotPure]
  by_cases hC : sender ∈ C
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    by_cases hlt : id < c
    · simp only [hlt, ↓reduceIte, syncUserCommitWordPure, syncUserCommitPure]
      have haux : auxBit? c κ (sW.proverList sender) id = none := by
        simp [auxBit?, Nat.not_le.mpr hlt]
      have hbit : ((sW.simHCom.bank sender).bits.lookup id).isSome =
          (((sW.toComAndSimState C c κ).simHCom.bank sender).bits id).isSome := by
        simp [ComAndSimWordState.toComAndSimState, ComAndSimWordState.toBank,
          ComAndSimWordState.virtualBit, hC, haux]
      rw [hbit]
      split_ifs
      · rfl
      · exact toComAndSimState_cons_userCommit C c κ sW hC hlt
      · rfl
    · simp only [hlt, ↓reduceIte]
      split_ifs
      · exact toComAndSimState_syncProofWordPure C c κ sender _ sW sF
      · rfl

private theorem runFrom_fHComAnd_backdoor_bindW {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : HComAndBackdoor)
    (k : RoutedNetR HComAndOutput (Option HComAndOutput) → ProbOracleComp FComAndRoutedSpecW α)
    (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (queryNet (.inr q) >>= k)) sF =
      (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (k (.inr (sF.stepBackdoor q).1))) (sF.stepBackdoor q).2 :=
  runFrom_liftNet_bind_of_pure _ k (by
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_query]
    exact (Machine.runFrom_query
      (corruptRouter C ((fHComAnd cap).toProtocol κ C)) (.inr (.inr q)) sF).trans
      ((fHComAnd cap).corruptRouter_handle_inr_run_pure κ C
        (fun _ _ _ => rfl) (fun _ _ => rfl) (.inr q) sF))

private theorem runFrom_maybeQueryNetWord_bind {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (cond : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (k : Unit → ProbOracleComp FComAndRoutedSpecW α) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (maybeQueryNetWord cond q >>= k)) sF =
      (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom (liftNet (k ()))
        (if cond then (routedPure C HComAndState.stepInput HComAndState.stepBackdoor q sF).2
         else sF) := by
  cases cond with
  | false => rfl
  | true =>
    simp only [maybeQueryNetWord, ↓reduceIte]
    refine runFrom_liftNet_bind_of_pure _ k
      ((runFrom_liftNet_bind_of_pure _ (fun _ => pure ()) (x :=
        (routedPure C HComAndState.stepInput HComAndState.stepBackdoor q sF).1) ?_).trans rfl)
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_query]
    exact (Machine.runFrom_query
      (corruptRouter C ((fHComAnd cap).toProtocol κ C)) (.inr q) sF).trans
      ((fHComAnd cap).corruptRouter_handle_inr_run_pure κ C
        (fun _ _ _ => rfl) (fun _ _ => rfl) q sF)

private theorem runFrom_syncIfWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (skip : Bool) (q : HComAndBackdoor) (f : Option HComAndOutput → ComAndSimWordState)
    (sW : ComAndSimWordState) (sF : HComAndState) (hpres : (sF.stepBackdoor q).2 = sF) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (syncIfWord skip q f sW)) sF =
      pure (if skip then sW else f (sF.stepBackdoor q).1, sF) := by
  cases skip with
  | true => rfl
  | false =>
    simp only [syncIfWord, Bool.false_eq_true, ↓reduceIte]
    rw [runFrom_fHComAnd_backdoor_bindW cap κ C, hpres]
    rfl

private theorem runFrom_syncProofWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncProofWord C c sender idD sW)) sF =
      pure (syncProofWordPure C c sender idD sW sF, sF) := by
  refine (runFrom_syncIfWord cap κ C _ _ _ sW sF (by
    dsimp only [HComAndState.stepBackdoor]
    cases sF.andSlots sender idD <;> rfl)).trans ?_
  dsimp only [syncProofWordPure, HComAndState.stepBackdoor]
  cases (decide (sender ∈ C) || decide (sW.prover sender idD ≠ .idle) || !decide (idD < c)) <;>
    cases sF.andSlots sender idD <;> cases (sF.hcom.bank sender).aborted <;> rfl

private theorem runFrom_syncUserOpenWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (ids : List ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncUserOpenWord C c sender ids sW)) sF =
      pure (syncUserOpenWordPure C c sender ids sW sF, sF) := by
  refine (runFrom_syncIfWord cap κ C _ _ _ sW sF (by
    simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor])).trans ?_
  dsimp only [syncUserOpenWordPure, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
    HComState.stepBackdoor]
  cases (decide (sender ∈ C) || !ids.all (· < c) ||
      ((sW.simHCom.bank sender).opened.lookup ids).isSome) <;>
    cases (sF.hcom.bank sender).opened ids <;> cases (sF.hcom.bank sender).aborted <;> rfl

private theorem runFrom_syncSlotWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (c : ℕ) (sender : Fin 2) (id : ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simSyncSlotWord C c κ sender id sW)) sF =
      pure (syncSlotWordPure C c κ sender id sW sF, sF) := by
  dsimp only [simSyncSlotWord, syncSlotWordPure]
  split_ifs
  · rfl
  · refine (runFrom_syncIfWord cap κ C _ _ _ sW sF (by
      simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor])).trans ?_
    dsimp only [syncUserCommitWordPure, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
      HComState.stepBackdoor]
    cases ((sW.simHCom.bank sender).bits.lookup id).isSome <;>
      cases ((sF.hcom.bank sender).bits id).isSome <;> cases (sF.hcom.bank sender).aborted <;> rfl
  · exact runFrom_syncProofWord cap κ C c sender _ sW sF
  · rfl

private theorem runFrom_simBackdoorStepWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s1 : ComAndSimWordState) (sender : Fin 2) (bq : HComBackdoor) (fwd : Bool)
    (sF : HComAndState) :
    (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
        (liftNet (simBackdoorStepWord C (cap κ) κ s1 sender bq fwd)) sF =
      pure ((.inr (.inr (.inr (s1.stepBackdoorWord C (cap κ) κ sender bq).1)),
        (s1.stepBackdoorWord C (cap κ) κ sender bq).2),
        if fwd then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF) := by
  dsimp only [simBackdoorStepWord]
  rw [runFrom_maybeQueryNetWord_bind cap κ C, routedPure_inr]
  rfl

private theorem closeEval_word_inr_eq (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (sW : ComAndSimWordState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle (.inr q)).run
          (sW, sF)) =
      (Machine.closeEval
        ((corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
          (liftNet (comAndSimWordHandle cap κ C q sW)) sF)).map
        fun x => (x.1.1, (x.1.2, x.2)) :=
  (congrArg Machine.closeEval
    (execMachine_handle_inr (fHComAnd cap).toProtocol (comAndSimWord cap) κ C q (sW, sF))).trans
    (Machine.closeEval_map _ _)

private theorem pure_step_sim {α : Type} {C : Finset (Fin 2)} {c κ : ℕ}
    {r₁ r₂ : α} {s₁ : ComAndSimWordState} {s₂ : ComAndSimState} {sF₁ sF₂ : HComAndState}
    (hv : ValidState C c s₁) (hr : r₁ = r₂) (hs : s₁.toComAndSimState C c κ = s₂)
    (hF : sF₁ = sF₂) :
    (∀ a st', (a, st') ∈ (PMF.pure (r₁, (s₁, sF₁))).support → ValidState C c st'.1) ∧
      (PMF.pure (r₁, (s₁, sF₁))).map
          (fun (a, st') => (a, (st'.1.toComAndSimState C c κ, st'.2))) =
        PMF.pure (r₂, (s₂, sF₂)) := by
  refine ⟨fun _ _ h => ?_, by simp only [PMF.pure_map, hr, hs, hF]⟩
  rw [PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).2 ▸ hv

private theorem map_step_sim {α β : Type} {C : Finset (Fin 2)} {c κ : ℕ}
    {d : PMF β} {r₁ r₂ : β → α} {s₁ : β → ComAndSimWordState} {s₂ : β → ComAndSimState}
    {sF : HComAndState}
    (hv : ∀ b, ValidState C c (s₁ b)) (hr : ∀ b, r₁ b = r₂ b)
    (hs : ∀ b, (s₁ b).toComAndSimState C c κ = s₂ b) :
    (∀ a st', (a, st') ∈ (d.map fun b => (r₁ b, (s₁ b, sF))).support → ValidState C c st'.1) ∧
      (d.map fun b => (r₁ b, (s₁ b, sF))).map
          (fun (a, st') => (a, (st'.1.toComAndSimState C c κ, st'.2))) =
        d.map fun b => (r₂ b, (s₂ b, sF)) := by
  refine ⟨fun _ _ h => ?_, ?_⟩
  · rw [PMF.mem_support_map_iff] at h
    rcases h with ⟨b, -, heq⟩
    exact (Prod.mk.inj heq).2 ▸ hv b
  · rw [PMF.map_comp]
    refine congrArg (fun f => d.map f) (funext fun b => ?_)
    dsimp only [Function.comp_apply]
    rw [hr b, hs b]

private theorem closeEval_word_readProof (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    let s1 := syncProofWordPure C (cap κ) sender idD sW sF
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
          (.inr (.inr (.inl (.readProof sender idD))))).run (sW, sF)) =
      PMF.pure (.inr (.inl (.proofAnn (if sender ∈ C then none else (s1.prover sender idD).ann?))),
        (if sender ∈ C then sW else s1, sF)) := by
  refine (closeEval_word_inr_eq cap κ C _ sW sF).trans ?_
  dsimp only [comAndSimWordHandle]
  by_cases hm : sender ∈ C
  · uc_norm [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncProofWord cap κ C (cap κ) sender idD sW sF)]
    uc_norm

private theorem sim_readProof (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState)
    (hvalid : ValidState C (cap κ) sW) :
    let rep := ComAndSimWordState.toComAndSimState C (cap κ) κ
    let p := Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inr (.inl (.readProof sender idD))))).run (sW, sF))
    (∀ a st', (a, st') ∈ p.support → ValidState C (cap κ) st'.1) ∧
      p.map (fun (a, st') => (a, (rep st'.1, st'.2))) =
        Machine.closeEval
          (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
            (.inr (.inr (.inl (.readProof sender idD))))).run (rep sW, sF)) := by
  intro rep p
  rw [show p = _ from closeEval_word_readProof cap κ C sender idD sW sF, closeEval_ideal_readProof]
  by_cases hm : sender ∈ C
  · simp only [hm, ↓reduceIte]
    exact pure_step_sim hvalid rfl rfl rfl
  · simp only [hm, ↓reduceIte]
    have hsync := toComAndSimState_syncProofWordPure C (cap κ) κ sender idD sW sF
    exact pure_step_sim (valid_syncProofWordPure hvalid sender idD sF)
      (by
        rw [← hsync]
        rfl) hsync rfl

private theorem closeEval_word_sendChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idA idB idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    let s1 := syncProofWordPure C (cap κ) sender idD sW sF
    let b := s1.simHCom.bank sender
    let authOk := if sender ∈ C then true else (s1.prover sender idD).ann? == some (idA, idB)
    let cond := decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
      authOk && !b.aborted && b.comDelivered.contains idA && b.comDelivered.contains idB &&
      b.comDelivered.contains idD && evalCheckAuxComWord b (cap κ) κ idD κ
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
          (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sW, sF)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl (.challenge none)), (sW, sF))
      else match s1.verifier sender idD with
        | .challenged idA' idB' es =>
          if idA' = idA && idB' = idB then PMF.pure (.inr (.inl (.challenge (some es))), (s1, sF))
          else PMF.pure (.inr (.inl (.challenge none)), (s1, sF))
        | .idle =>
          if cond then
            (sampleBits κ).eval.map fun es =>
              (.inr (.inl (.challenge (some es))),
                (s1.setVerifier sender idD (.challenged idA idB es), sF))
          else PMF.pure (.inr (.inl (.challenge none)), (s1, sF))
        | .verified _ _ | .aborted => PMF.pure (.inr (.inl (.challenge none)), (s1, sF)) := by
  dsimp only
  refine (closeEval_word_inr_eq cap κ C _ sW sF).trans ?_
  dsimp only [comAndSimWordHandle]
  by_cases hv : (1 - sender) ∈ C
  · uc_norm [hv, ↓reduceIte]
  · simp only [hv, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncProofWord cap κ C (cap κ) sender idD sW sF)]
    generalize syncProofWordPure C (cap κ) sender idD sW sF = s1'
    cases s1'.verifier sender idD with
    | challenged _ _ _ =>
      dsimp only
      split_ifs <;> uc_norm
    | verified _ _ | aborted => uc_norm
    | idle =>
      dsimp only
      split_ifs <;> uc_norm [Machine.liftRightProgram_bind,
        Machine.liftRightProgram_sample, Machine.runFrom_sample_bind]

private theorem sim_sendChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idA idB idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState)
    (hvalid : ValidState C (cap κ) sW) :
    let rep := ComAndSimWordState.toComAndSimState C (cap κ) κ
    let p := Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sW, sF))
    (∀ a st', (a, st') ∈ p.support → ValidState C (cap κ) st'.1) ∧
      p.map (fun (a, st') => (a, (rep st'.1, st'.2))) =
        Machine.closeEval
          (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
            (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (rep sW, sF)) := by
  intro rep p
  set c := cap κ
  set s1 := syncProofWordPure C c sender idD sW sF
  have hs1v : ValidState C c s1 := valid_syncProofWordPure hvalid sender idD sF
  have hsync : rep s1 = syncProofPure C c κ sender idD (rep sW) sF :=
    toComAndSimState_syncProofWordPure C c κ sender idD sW sF
  rw [show p = _ from closeEval_word_sendChallenge cap κ C sender idA idB idD sW sF,
    closeEval_ideal_sendChallenge]
  dsimp only
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte]
    exact pure_step_sim hvalid rfl rfl rfl
  · simp only [hv, ↓reduceIte]
    rw [← hsync, show (rep s1).simVerifier sender idD = s1.verifier sender idD from rfl]
    cases s1.verifier sender idD with
    | challenged idA' idB' es =>
      dsimp only
      split_ifs <;> exact pure_step_sim hs1v rfl rfl rfl
    | verified _ _ | aborted => exact pure_step_sim hs1v rfl rfl rfl
    | idle =>
      dsimp only
      rw [evalCheckAuxComWord_eq C c κ s1 sender idD κ]
      have hcond : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
          (if sender ∈ C then true else (s1.prover sender idD).ann? == some (idA, idB)) &&
          !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered.contains idA &&
          (s1.simHCom.bank sender).comDelivered.contains idB &&
          (s1.simHCom.bank sender).comDelivered.contains idD &&
          evalCheckAuxCom (s1.toBank C c κ sender) c κ idD κ) =
          (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
          (if sender ∈ C then true else ((rep s1).simProver sender idD).ann? == some (idA, idB)) &&
          !((rep s1).simHCom.bank sender).aborted &&
          ((rep s1).simHCom.bank sender).comDelivered idA &&
          ((rep s1).simHCom.bank sender).comDelivered idB &&
          ((rep s1).simHCom.bank sender).comDelivered idD &&
          evalCheckAuxCom ((rep s1).simHCom.bank sender) (cap κ) κ idD κ) := rfl
      rw [← hcond]
      cases hct : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
          (if sender ∈ C then true else (s1.prover sender idD).ann? == some (idA, idB)) &&
          !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered.contains idA &&
          (s1.simHCom.bank sender).comDelivered.contains idB &&
          (s1.simHCom.bank sender).comDelivered.contains idD &&
          evalCheckAuxCom (s1.toBank C c κ sender) c κ idD κ)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact pure_step_sim hs1v rfl rfl rfl
      · simp only [↓reduceIte]
        exact map_step_sim (fun es i k hk => by
            have hp : (s1.setVerifier sender idD (.challenged idA idB es)).prover = s1.prover := by
              funext j m
              fin_cases sender <;> fin_cases j <;> rfl
            rw [hp] at hk
            exact hs1v i k hk)
          (fun _ => rfl)
          (fun es => toComAndSimState_setVerifier C c κ s1 sender idD (.challenged idA idB es))

private theorem closeEval_word_deliverChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (es : List Bool) (sW : ComAndSimWordState) (sF : HComAndState) :
    let s1 := syncProofWordPure C (cap κ) sender idD sW sF
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
          (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (sW, sF)) =
      if sender ∈ C then PMF.pure (.inr (.inl .ack), (sW, sF))
      else match s1.prover sender idD with
        | .committed _ _ =>
          if es.length = κ then
            (sampleBits κ).eval.map fun tBits =>
              (.inr (.inl .ack), (s1.respondProver sender idD es tBits, sF))
          else PMF.pure (.inr (.inl .ack), (s1, sF))
        | .idle | .responded _ _ _ _ => PMF.pure (.inr (.inl .ack), (s1, sF)) := by
  dsimp only
  refine (closeEval_word_inr_eq cap κ C _ sW sF).trans ?_
  dsimp only [comAndSimWordHandle]
  by_cases hm : sender ∈ C
  · uc_norm [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncProofWord cap κ C (cap κ) sender idD sW sF)]
    generalize syncProofWordPure C (cap κ) sender idD sW sF = s1'
    cases s1'.prover sender idD with
    | idle | responded _ _ _ _ => uc_norm
    | committed _ _ =>
      dsimp only
      split_ifs <;> uc_norm [Machine.liftRightProgram_bind,
        Machine.liftRightProgram_sample, Machine.runFrom_sample_bind]

private theorem sim_deliverChallenge (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (es : List Bool) (sW : ComAndSimWordState) (sF : HComAndState)
    (hvalid : ValidState C (cap κ) sW) :
    let rep := ComAndSimWordState.toComAndSimState C (cap κ) κ
    let p := Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (sW, sF))
    (∀ a st', (a, st') ∈ p.support → ValidState C (cap κ) st'.1) ∧
      p.map (fun (a, st') => (a, (rep st'.1, st'.2))) =
        Machine.closeEval
          (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
            (.inr (.inr (.inl (.deliverChallenge sender idD es))))).run (rep sW, sF)) := by
  intro rep p
  set c := cap κ
  set s1 := syncProofWordPure C c sender idD sW sF
  have hs1v : ValidState C c s1 := valid_syncProofWordPure hvalid sender idD sF
  have hsync : rep s1 = syncProofPure C c κ sender idD (rep sW) sF :=
    toComAndSimState_syncProofWordPure C c κ sender idD sW sF
  rw [show p = _ from closeEval_word_deliverChallenge cap κ C sender idD es sW sF,
    closeEval_ideal_deliverChallenge]
  dsimp only
  by_cases hm : sender ∈ C
  · simp only [hm, ↓reduceIte]
    exact pure_step_sim hvalid rfl rfl rfl
  · simp only [hm, ↓reduceIte]
    rw [← hsync]
    cases hp1 : s1.prover sender idD with
    | idle =>
      have hp2 : (rep s1).simProver sender idD = .idle := hp1
      rw [hp2]
      exact pure_step_sim hs1v rfl rfl rfl
    | responded a b e' t' =>
      have hp2 : (rep s1).simProver sender idD = .responded a b e' t' := hp1
      rw [hp2]
      exact pure_step_sim hs1v rfl rfl rfl
    | committed idA idB =>
      have hp2 : (rep s1).simProver sender idD = .committed idA idB := hp1
      have hD : idD < c := (hs1v sender idD (by simp [hp1])).2
      rw [hp2]
      dsimp only
      split_ifs
      · exact map_step_sim (fun tBits => valid_respondProver hs1v es tBits hp1)
          (fun _ => rfl)
          (fun tBits => toComAndSimState_respondProver C c κ s1 es tBits hm hp1 hD)
      · exact pure_step_sim hs1v rfl rfl rfl

private theorem closeEval_word_finishVerify (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
          (.inr (.inr (.inl (.finishVerify sender idD))))).run (sW, sF)) =
      if (1 - sender) ∈ C then PMF.pure (.inr (.inl .ack), (sW, sF))
      else match sW.verifier sender idD with
        | .challenged idA idB es =>
          if (sW.simHCom.bank sender).aborted then PMF.pure (.inr (.inl .ack), (sW, sF))
          else match evalVerifyAuxWord C (cap κ) κ sW sender idD idA idB es κ with
            | .accepted =>
              if sender ∈ C then
                PMF.pure (.inr (.inl .ack), (sW.verifyVerifier sender idD,
                  ((sF.stepInput sender (.proveAnd idA idB idD)).2.stepBackdoor
                    (.deliverAnd sender idD)).2))
              else
                PMF.pure (.inr (.inl .ack), (sW.verifyVerifier sender idD,
                  (sF.stepBackdoor (.deliverAnd sender idD)).2))
            | .rejected =>
              PMF.pure (.inr (.inl .ack), (sW.abortVerifier sender idD,
                (sF.stepBackdoor (.abortAnd sender idD)).2))
            | .waiting => PMF.pure (.inr (.inl .ack), (sW, sF))
        | .idle | .verified _ _ | .aborted => PMF.pure (.inr (.inl .ack), (sW, sF)) := by
  refine (closeEval_word_inr_eq cap κ C _ sW sF).trans ?_
  dsimp only [comAndSimWordHandle]
  by_cases hv : (1 - sender) ∈ C
  · uc_norm [hv, ↓reduceIte]
  · simp only [hv, ↓reduceIte]
    cases sW.verifier sender idD with
    | idle | verified _ _ | aborted => uc_norm
    | challenged idA idB es =>
      dsimp only
      cases (sW.simHCom.bank sender).aborted with
      | true => uc_norm [↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases evalVerifyAuxWord C (cap κ) κ sW sender idD idA idB es κ with
        | waiting => uc_norm
        | rejected => uc_norm [runFrom_fHComAnd_backdoor_bindW cap κ C]
        | accepted =>
          rw [runFrom_maybeQueryNetWord_bind cap κ C]
          by_cases hm : sender ∈ C
          · uc_norm [hm, decide_eq_true_eq, ↓reduceIte, routedPure_inl_of_mem _ _ hm,
              runFrom_fHComAnd_backdoor_bindW cap κ C]
          · uc_norm [hm, decide_eq_true_eq, ↓reduceIte,
              runFrom_fHComAnd_backdoor_bindW cap κ C]

private theorem sim_finishVerify (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sW : ComAndSimWordState) (sF : HComAndState)
    (hvalid : ValidState C (cap κ) sW) :
    let rep := ComAndSimWordState.toComAndSimState C (cap κ) κ
    let p := Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inr (.inl (.finishVerify sender idD))))).run (sW, sF))
    (∀ a st', (a, st') ∈ p.support → ValidState C (cap κ) st'.1) ∧
      p.map (fun (a, st') => (a, (rep st'.1, st'.2))) =
        Machine.closeEval
          (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
            (.inr (.inr (.inl (.finishVerify sender idD))))).run (rep sW, sF)) := by
  intro rep p
  set c := cap κ
  rw [show p = _ from closeEval_word_finishVerify cap κ C sender idD sW sF,
    closeEval_ideal_finishVerify]
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte]
    exact pure_step_sim hvalid rfl rfl rfl
  · simp only [hv, ↓reduceIte]
    cases hv1 : sW.verifier sender idD with
    | idle =>
      have hv2 : (rep sW).simVerifier sender idD = .idle := hv1
      rw [hv2]
      exact pure_step_sim hvalid rfl rfl rfl
    | verified a b =>
      have hv2 : (rep sW).simVerifier sender idD = .verified a b := hv1
      rw [hv2]
      exact pure_step_sim hvalid rfl rfl rfl
    | aborted =>
      have hv2 : (rep sW).simVerifier sender idD = .aborted := hv1
      rw [hv2]
      exact pure_step_sim hvalid rfl rfl rfl
    | challenged idA idB es =>
      have hv2 : (rep sW).simVerifier sender idD = .challenged idA idB es := hv1
      rw [hv2]
      dsimp only
      rw [evalVerifyAuxWord_eq C c κ sW sender idD idA idB es κ]
      have hab : (sW.simHCom.bank sender).aborted = ((rep sW).simHCom.bank sender).aborted := rfl
      rw [← hab]
      by_cases hba : (sW.simHCom.bank sender).aborted = true
      · simp only [hba, ↓reduceIte]
        exact pure_step_sim hvalid rfl rfl rfl
      · simp only [hba, Bool.false_eq_true, ↓reduceIte]
        have hvV : ValidState C c (sW.verifyVerifier sender idD) := fun i k hk => by
          have hp : (sW.verifyVerifier sender idD).prover = sW.prover := by
            funext j m
            fin_cases sender <;> fin_cases j <;> rfl
          rw [hp] at hk
          exact hvalid i k hk
        have hvA : ValidState C c (sW.abortVerifier sender idD) := fun i k hk => by
          have hp : (sW.abortVerifier sender idD).prover = sW.prover := by
            funext j m
            fin_cases sender <;> fin_cases j <;> rfl
          rw [hp] at hk
          exact hvalid i k hk
        have hve' : evalVerifyAux (sW.toBank C c κ sender) c κ idD idA idB es κ =
            evalVerifyAux ((rep sW).simHCom.bank sender) c κ idD idA idB es κ := rfl
        rw [hve']
        cases evalVerifyAux ((rep sW).simHCom.bank sender) c κ idD idA idB es κ with
        | waiting => exact pure_step_sim hvalid rfl rfl rfl
        | rejected =>
          exact pure_step_sim hvA rfl
            (toComAndSimState_abortVerifier C c κ sW sender idD idA idB es hv1) rfl
        | accepted =>
          split_ifs <;> exact pure_step_sim hvV rfl
            (toComAndSimState_verifyVerifier C c κ sW sender idD idA idB es hv1) rfl

private theorem closeEval_word_corruptHCom (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (cmd : HComInput) (sW : ComAndSimWordState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
          (.inr (.inr (.inr (.inl (i, cmd)))))).run (sW, sF)) =
      if i ∉ C then PMF.pure (.inr (.inr (.inl none)), (sW, sF))
      else match cmd with
        | .commit id b =>
          let res := sW.simHCom.stepInput i (.commit id b)
          PMF.pure (.inr (.inr (.inl res.1)), ({ sW with simHCom := res.2 },
            if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF))
        | .openLin ids =>
          let res := sW.simHCom.stepInput i (.openLin ids)
          PMF.pure (.inr (.inr (.inl res.1)), ({ sW with simHCom := res.2 },
            if ids.all (· < cap κ) then (sF.stepInput i (.openLin ids)).2 else sF))
        | .queryCommit id =>
          PMF.pure (.inr (.inr (.inl (sW.stepReceiverWord C (cap κ) κ (1 - i) (.queryCommit id)))),
            (sW, sF))
        | .queryOpen ids =>
          PMF.pure (.inr (.inr (.inl (sW.stepReceiverWord C (cap κ) κ (1 - i) (.queryOpen ids)))),
            (sW, sF)) := by
  refine (closeEval_word_inr_eq cap κ C _ sW sF).trans ?_
  dsimp only [comAndSimWordHandle]
  by_cases hi : i ∈ C
  · simp only [hi, not_true_eq_false, ↓reduceIte]
    cases cmd with
    | commit _ _ | openLin _ =>
      dsimp only
      rw [runFrom_maybeQueryNetWord_bind cap κ C]
      uc_norm [decide_eq_true_eq, routedPure_inl_of_mem _ _ hi]
    | queryCommit _ | queryOpen _ => uc_norm
  · uc_norm [hi, not_false_eq_true, ↓reduceIte]

private theorem sim_corruptHCom (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (cmd : HComInput) (sW : ComAndSimWordState) (sF : HComAndState)
    (hvalid : ValidState C (cap κ) sW) :
    let rep := ComAndSimWordState.toComAndSimState C (cap κ) κ
    let p := Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inr (.inr (.inl (i, cmd)))))).run (sW, sF))
    (∀ a st', (a, st') ∈ p.support → ValidState C (cap κ) st'.1) ∧
      p.map (fun (a, st') => (a, (rep st'.1, st'.2))) =
        Machine.closeEval
          (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
            (.inr (.inr (.inr (.inl (i, cmd)))))).run (rep sW, sF)) := by
  intro rep p
  rw [show p = _ from closeEval_word_corruptHCom cap κ C i cmd sW sF, closeEval_ideal_corruptHCom]
  by_cases hi : i ∉ C
  · simp only [hi]
    exact pure_step_sim hvalid rfl rfl rfl
  · simp only [hi, ↓reduceIte]
    have hmem : i ∈ C := not_not.mp hi
    cases cmd with
    | commit id b =>
      rcases Prod.ext_iff.mp (stepInput_corrupt_toComAndSimState C (cap κ) κ sW hmem (.commit id b)
        (Or.inl ⟨id, b, rfl⟩)) with ⟨h1, h2⟩
      exact pure_step_sim hvalid
        (congrArg (fun x : Option HComOutput =>
          (Sum.inr (Sum.inr (Sum.inl x)) : RoutedNetR HComAndOutput ComAndFullNetR)) h1) h2 rfl
    | openLin ids =>
      rcases Prod.ext_iff.mp (stepInput_corrupt_toComAndSimState C (cap κ) κ sW hmem (.openLin ids)
        (Or.inr ⟨ids, rfl⟩)) with ⟨h1, h2⟩
      exact pure_step_sim hvalid
        (congrArg (fun x : Option HComOutput =>
          (Sum.inr (Sum.inr (Sum.inl x)) : RoutedNetR HComAndOutput ComAndFullNetR)) h1) h2 rfl
    | queryCommit id => exact pure_step_sim hvalid rfl rfl rfl
    | queryOpen ids =>
      refine pure_step_sim hvalid ?_ rfl rfl
      dsimp only [ComAndSimWordState.stepReceiverWord, HCom2State.stepInput,
        HComState.stepReceiver, rep, ComAndSimWordState.toComAndSimState, ComAndSimWordState.toBank]
      split_ifs <;> cases sW.virtualOpened C (cap κ) κ (1 - i) ids <;> rfl

private theorem closeEval_word_hcomBackdoor (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (bq : HComBackdoor) (sW : ComAndSimWordState) (sF : HComAndState) :
    let c := cap κ
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
          (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sW, sF)) =
      match bq with
      | .queryCommit id =>
        let s1 := syncSlotWordPure C c κ sender id sW sF
        let res := s1.stepBackdoorWord C c κ sender (.queryCommit id)
        PMF.pure (.inr (.inr (.inr res.1)), (res.2, sF))
      | .queryOpen ids =>
        let s1 := syncUserOpenWordPure C c sender ids sW sF
        let res := s1.stepBackdoorWord C c κ sender (.queryOpen ids)
        PMF.pure (.inr (.inr (.inr res.1)), (res.2, sF))
      | .deliverCommit id =>
        let s1 := syncSlotWordPure C c κ sender id sW sF
        let res := s1.stepBackdoorWord C c κ sender (.deliverCommit id)
        PMF.pure (.inr (.inr (.inr res.1)),
          (res.2, if id < c then (sF.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).2 else sF))
      | .deliverOpen ids =>
        let s1 := syncUserOpenWordPure C c sender ids sW sF
        let res := s1.stepBackdoorWord C c κ sender (.deliverOpen ids)
        PMF.pure (.inr (.inr (.inr res.1)),
          (res.2, if ids.all (· < c) then (sF.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).2
            else sF))
      | .abort =>
        let res := sW.stepBackdoorWord C c κ sender .abort
        PMF.pure (.inr (.inr (.inr res.1)),
          (res.2, (sF.stepBackdoor (.hcom ⟨sender, .abort⟩)).2)) := by
  dsimp only
  refine (closeEval_word_inr_eq cap κ C _ sW sF).trans ?_
  dsimp only [comAndSimWordHandle]
  cases bq with
  | queryCommit id | deliverCommit id =>
    rw [runFrom_liftNet_bind_of_pure _ _ (runFrom_syncSlotWord cap κ C (cap κ) sender id sW sF),
      runFrom_simBackdoorStepWord]
    uc_norm [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  | queryOpen ids | deliverOpen ids =>
    rw [runFrom_liftNet_bind_of_pure _ _
        (runFrom_syncUserOpenWord cap κ C (cap κ) sender ids sW sF),
      runFrom_simBackdoorStepWord]
    uc_norm [Bool.false_eq_true, ↓reduceIte]
  | abort =>
    rw [runFrom_simBackdoorStepWord]
    uc_norm [↓reduceIte]

private theorem sim_hcomBackdoor (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (bq : HComBackdoor) (sW : ComAndSimWordState) (sF : HComAndState)
    (hvalid : ValidState C (cap κ) sW) :
    let rep := ComAndSimWordState.toComAndSimState C (cap κ) κ
    let p := Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sW, sF))
    (∀ a st', (a, st') ∈ p.support → ValidState C (cap κ) st'.1) ∧
      p.map (fun (a, st') => (a, (rep st'.1, st'.2))) =
        Machine.closeEval
          (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
            (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (rep sW, sF)) := by
  intro rep p
  set c := cap κ
  have hstep : ∀ s1 : ComAndSimWordState, ValidState C c s1 →
      ∀ (bq' : HComBackdoor) (sF' : HComAndState),
      let res := s1.stepBackdoorWord C c κ sender bq'
      let res' := (rep s1).simHCom.stepBackdoor ⟨sender, bq'⟩
      (∀ a st', (a, st') ∈ (PMF.pure
        ((Sum.inr (Sum.inr (Sum.inr res.1)) : RoutedNetR HComAndOutput ComAndFullNetR),
          (res.2, sF'))).support → ValidState C c st'.1) ∧
      (PMF.pure ((Sum.inr (Sum.inr (Sum.inr res.1)) : RoutedNetR HComAndOutput ComAndFullNetR),
        (res.2, sF'))).map (fun (a, st') => (a, (rep st'.1, st'.2))) =
        PMF.pure ((Sum.inr (Sum.inr (Sum.inr res'.1)) : RoutedNetR HComAndOutput ComAndFullNetR),
          ({ rep s1 with simHCom := res'.2 }, sF')) := by
    intro s1 hs1 bq' sF'
    rcases Prod.ext_iff.mp (stepBackdoorWord_toComAndSimState C c κ s1 sender bq') with ⟨h1, h2⟩
    have hv : ValidState C c (s1.stepBackdoorWord C c κ sender bq').2 := by
      cases bq' <;> dsimp only [ComAndSimWordState.stepBackdoorWord] <;>
        first | exact hs1 | (split_ifs <;> exact hs1)
    exact pure_step_sim hv
      (congrArg (fun x : Option HComOutput =>
        (Sum.inr (Sum.inr (Sum.inr x)) : RoutedNetR HComAndOutput ComAndFullNetR)) h1) h2 rfl
  rw [show p = _ from closeEval_word_hcomBackdoor cap κ C sender bq sW sF,
    closeEval_ideal_hcomBackdoor]
  cases bq with
  | queryCommit id =>
    have hsync : syncSlotPure C (cap κ) κ sender id (rep sW) sF =
        rep (syncSlotWordPure C (cap κ) κ sender id sW sF) :=
      (toComAndSimState_syncSlotWordPure C (cap κ) κ sender id sW sF).symm
    dsimp only
    rw [hsync]
    exact hstep _ (valid_syncSlotWordPure hvalid sender id sF) (.queryCommit id) sF
  | queryOpen ids =>
    have hsync : syncUserOpenPure C (cap κ) sender ids (rep sW) sF =
        rep (syncUserOpenWordPure C (cap κ) sender ids sW sF) :=
      (toComAndSimState_syncUserOpenWordPure C (cap κ) κ sender ids sW sF).symm
    dsimp only
    rw [hsync]
    exact hstep _ (valid_syncUserOpenWordPure hvalid sender ids sF) (.queryOpen ids) sF
  | deliverCommit id =>
    have hsync : syncSlotPure C (cap κ) κ sender id (rep sW) sF =
        rep (syncSlotWordPure C (cap κ) κ sender id sW sF) :=
      (toComAndSimState_syncSlotWordPure C (cap κ) κ sender id sW sF).symm
    dsimp only
    rw [hsync]
    exact hstep _ (valid_syncSlotWordPure hvalid sender id sF) (.deliverCommit id) _
  | deliverOpen ids =>
    have hsync : syncUserOpenPure C (cap κ) sender ids (rep sW) sF =
        rep (syncUserOpenWordPure C (cap κ) sender ids sW sF) :=
      (toComAndSimState_syncUserOpenWordPure C (cap κ) κ sender ids sW sF).symm
    dsimp only
    rw [hsync]
    exact hstep _ (valid_syncUserOpenWordPure hvalid sender ids sF) (.deliverOpen ids) _
  | abort => exact hstep sW hvalid .abort _

private theorem execMachine_comAndSimWord_step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (st : (execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).State)
    (hst : ValidState C (cap κ) st.1) :
    let repM : (execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).State →
        (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).State :=
      Prod.map (ComAndSimWordState.toComAndSimState C (cap κ) κ) id
    (∀ a st', (a, st') ∈ (Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle q).run st)).support
      → ValidState C (cap κ) st'.1) ∧
    (Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle q).run st)).map
        (fun (a, st') => (a, repM st')) =
      Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run (repM st)) := by
  intro repM
  rcases q with ⟨i, x⟩ | (qIn | (nq | (⟨i, cmd⟩ | ⟨sender, bq⟩)))
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi]
      refine ⟨fun _ _ h => ?_, by uc_norm [repM]⟩
      rw [StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at h
      exact (Prod.mk.inj h).2 ▸ hst
    · rw [execMachine_handle_inl_of_notMem _ _ _ _ hi,
        execMachine_handle_inl_of_notMem _ _ _ _ hi]
      refine ⟨fun _ st' h => ?_, by uc_norm [repM]⟩
      rw [Machine.closeEval_map, PMF.mem_support_map_iff] at h
      rcases h with ⟨_, _, heq⟩
      have hf : st'.1 = st.1 := (congrArg Prod.fst (Prod.mk.inj heq).2).symm
      rw [hf]
      exact hst
  · rcases st with ⟨sW, sF⟩
    change ComAndSimWordState at sW
    change HComAndState at sF
    have h1 : Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
          (.inr (.inl qIn))).run (sW, sF)) =
        PMF.pure (.inl none, (sW, sF)) :=
      (closeEval_word_inr_eq cap κ C _ sW sF).trans (by uc_norm [comAndSimWordHandle])
    have h2 : Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inl qIn))).run (sW.toComAndSimState C (cap κ) κ, sF)) =
        PMF.pure (.inl none, (sW.toComAndSimState C (cap κ) κ, sF)) :=
      closeEval_ideal_inr_of_pure cap κ C (.inl qIn) (sW.toComAndSimState C (cap κ) κ)
        (sW.toComAndSimState C (cap κ) κ) sF sF (.inl none) (by
          rw [comAndSim_handle_inl]
          rfl)
    change (∀ a st', (a, st') ∈ (Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inl qIn))).run (sW, sF))).support → ValidState C (cap κ) st'.1) ∧
      (Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle
        (.inr (.inl qIn))).run (sW, sF))).map
        (fun (a, st') => (a, (st'.1.toComAndSimState C (cap κ) κ, st'.2))) =
        Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inl qIn))).run (sW.toComAndSimState C (cap κ) κ, sF))
    rw [h1, h2]
    exact pure_step_sim hst rfl rfl rfl
  · rcases st with ⟨sW, sF⟩
    change ComAndSimWordState at sW
    change HComAndState at sF
    cases nq with
    | readProof sender idD => exact sim_readProof cap κ C sender idD sW sF hst
    | sendChallenge sender idA idB idD =>
      exact sim_sendChallenge cap κ C sender idA idB idD sW sF hst
    | deliverChallenge sender idD es =>
      exact sim_deliverChallenge cap κ C sender idD es sW sF hst
    | finishVerify sender idD => exact sim_finishVerify cap κ C sender idD sW sF hst
  · rcases st with ⟨sW, sF⟩
    change ComAndSimWordState at sW
    change HComAndState at sF
    exact sim_corruptHCom cap κ C i cmd sW sF hst
  · rcases st with ⟨sW, sF⟩
    change ComAndSimWordState at sW
    change HComAndState at sF
    exact sim_hcomBackdoor cap κ C sender bq sW sF hst

/-- Exact UC execution equivalence between `comAndSimWord cap` and `comAndSim cap` against
`fHComAnd cap`, for every static corruption set `C`, environment `Z`, security parameter `κ`, and
auxiliary input `z`. -/
theorem eval_exec_comAndSimWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComAnd cap).toProtocol (comAndSimWord cap) C Z κ z).eval =
      (exec (fHComAnd cap).toProtocol (comAndSim cap) C Z κ z).eval := by
  let repM : (execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).State →
      (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).State :=
    Prod.map (ComAndSimWordState.toComAndSimState C (cap κ) κ) id
  let init₁ : (execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).State :=
    (ComAndSimWordState.init (extCap cap κ), HComAndState.init (cap κ))
  let init₂ : (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).State :=
    ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ))
  have hinit₁ : (execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).init.eval =
      PMF.pure init₁ := by
    simp only [init₁, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      comAndSimWord, fHComAnd, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  have hinit₂ : (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).init.eval =
      PMF.pure init₂ := by
    simp only [init₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      comAndSim, fHComAnd, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hinit₁, hinit₂, PMF.pure_bind, PMF.pure_bind, Machine.closeEval_runFrom,
    Machine.closeEval_runFrom]
  have hrun := ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSimWord cap) κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run st))
    repM (fun st => ValidState C (cap κ) st.1)
    (fun q st h => (execMachine_comAndSimWord_step cap κ C q st h).1)
    (fun q st h => (execMachine_comAndSimWord_step cap κ C q st h).2)
    (Z κ z) init₁ (valid_init C (cap κ) (extCap cap κ))
  exact hrun.trans (by
    have heq : repM init₁ = init₂ := by
      dsimp only [repM, init₁, init₂, Prod.map]
      rw [toComAndSimState_init]
      rfl
    rw [heq])

end Cslib.Crypto.Protocols.UC

end
