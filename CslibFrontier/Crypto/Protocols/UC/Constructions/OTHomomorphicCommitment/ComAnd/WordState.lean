/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Equiv
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Certificate for `comAndSimWord`

Certifies uniform strict PPT (`comAndSimWord_isPPT`) for the word-state straight-line simulator
`comAndSimWord cap` (defined in `ComAnd.WordState.Core`; exact execution equivalence with
`comAndSim cap` is `eval_exec_comAndSimWord_eq` in `ComAnd.WordState.Equiv`, #1212) over
`comAndIdealNetPort` and `comAndRealNetPort`.

The per-activation oracle-PPT certificate is
`ComAndWordInternal.isOraclePPTOn_comAndSimWord_wordHandle` (`ComAnd.WordState.PolyTime`); this file
proves the polynomial encoded-state growth bound and assembles `comAndSimWord_isPPT`.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndSimWord_isPPT`: uniform strict-PPT certificate for
  `comAndSimWord` over `comAndIdealNetPort` and `comAndRealNetPort`.

## Scope and guarantees

For any `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`,
`comAndSimWord_isPPT` certifies `Adversary.IsPPT` over `comAndIdealNetPort` and
`comAndRealNetPort`: every handler activation is uniform strict oracle PPT on the encoded state and
query, and the encoded word state grows by at most a polynomial in the query length, `κ`, and the
reply bound. All definitions operate inside the two-party static-corruption pull-based word-port UC
model (`WordInterface.lean` and `PPT.lean`); no equivalence with [Canetti2020] interactive Turing
machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability ComAndWordInternal

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp FComAndRoutedSpecW α) :
    FunctionOracleComp Unit α := ProbOracleComp.lowerWith (WordInterface.net comAndIdealNetPort) b p

private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

/-! ### Encoded-state growth bounds and `comAndSimWord_isPPT` -/

private abbrev slen (s : ComAndSimWordState) : ℕ := (encComAndSimWordState s).length

private theorem length_encComAndSimWordState (s : ComAndSimWordState) :
    slen s = 2 * (encHCom2WordState s.simHCom).length +
      2 * (encList (encProd encNat encSimProverState) s.prover0).length +
      2 * (encList (encProd encNat encSimProverState) s.prover1).length +
      2 * (encList (encProd encNat encVerifierProofState) s.verifier0).length +
      (encList (encProd encNat encVerifierProofState) s.verifier1).length + 4 := by
  enc_len [slen, encComAndSimWordState_apply, encComAndSimWordStateFields]

private theorem length_encList_updateFirst_le {α : Type} (enc : α ↪ List Bool)
    {k d : ℕ} {f : α → α} (hf : ∀ v, (enc (f v)).length ≤ (enc v).length + d)
    (l : List (ℕ × α)) :
    (encList (encProd encNat enc) (updateFirst k f l)).length ≤
      (encList (encProd encNat enc) l).length + 2 * d := by
  induction l with
  | nil => simp [updateFirst]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    dsimp only [updateFirst]
    split_ifs
    · have hv := hf v
      enc_len [encList_cons] at hv ⊢
    · enc_len [encList_cons] at ih ⊢

private theorem len_encSimProverState (st : SimProverState) :
    (encSimProverState st).length = match st with
      | .idle => 1
      | .committed idA idB => 4 * (encNat idA).length + 2 * (encNat idB).length + 5
      | .responded idA idB es tBits =>
        4 * (encNat idA).length + 2 * (encNat idB).length + 2 * es.length + tBits.length + 6 := by
  cases st with
  | idle => rfl
  | committed idA idB =>
    change (true :: encProd (encProd encNat encNat)
      (encSum encUnit (encProd encBits encBits)) ((idA, idB), .inl ())).length = _
    have hu : (encUnit ()).length = 0 := rfl
    enc_len [hu]
  | responded idA idB es tBits =>
    change (true :: encProd (encProd encNat encNat)
      (encSum encUnit (encProd encBits encBits)) ((idA, idB), .inr (es, tBits))).length = _
    enc_len

private theorem len_encVerifierProofState (st : VerifierProofState) :
    (encVerifierProofState st).length = match st with
      | .idle => 1
      | .aborted => 2
      | .verified idA idB => 4 * (encNat idA).length + 2 * (encNat idB).length + 5
      | .challenged idA idB es =>
        4 * (encNat idA).length + 2 * (encNat idB).length + es.length + 6 := by
  cases st with
  | idle => rfl
  | aborted => rfl
  | verified idA idB =>
    change (true :: true :: encProd (encProd encNat encNat)
      (encSilentOption encBits) ((idA, idB), none)).length = _
    have hnone : (encSilentOption encBits none).length = 0 := rfl
    enc_len [hnone]
  | challenged idA idB es =>
    change (true :: true :: encProd (encProd encNat encNat)
      (encSilentOption encBits) ((idA, idB), some es)).length = _
    have hsome : (encSilentOption encBits (some es)).length = es.length + 1 := by
      simp [encSilentOption]
    enc_len [hsome]

private theorem slen_setProverList_le (s : ComAndSimWordState) (sender : Fin 2)
    (l : List (ℕ × SimProverState)) {d : ℕ}
    (h : (encList (encProd encNat encSimProverState) l).length ≤
      (encList (encProd encNat encSimProverState) (s.proverList sender)).length + d) :
    slen (s.setProverList sender l) ≤ slen s + 2 * d := by
  fin_cases sender
  · change (encList (encProd encNat encSimProverState) l).length ≤
      (encList (encProd encNat encSimProverState) s.prover0).length + d at h
    change slen { s with prover0 := l } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    omega
  · change (encList (encProd encNat encSimProverState) l).length ≤
      (encList (encProd encNat encSimProverState) s.prover1).length + d at h
    change slen { s with prover1 := l } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    omega

private theorem slen_setVerifierList_le (s : ComAndSimWordState) (sender : Fin 2)
    (l : List (ℕ × VerifierProofState)) {d : ℕ}
    (h : (encList (encProd encNat encVerifierProofState) l).length ≤
      (encList (encProd encNat encVerifierProofState) (s.verifierList sender)).length + d) :
    slen (s.setVerifierList sender l) ≤ slen s + 2 * d := by
  fin_cases sender
  · change (encList (encProd encNat encVerifierProofState) l).length ≤
      (encList (encProd encNat encVerifierProofState) s.verifier0).length + d at h
    change slen { s with verifier0 := l } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    omega
  · change (encList (encProd encNat encVerifierProofState) l).length ≤
      (encList (encProd encNat encVerifierProofState) s.verifier1).length + d at h
    change slen { s with verifier1 := l } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    omega

private theorem length_respondProver_le (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ)
    (es tBits : List Bool) :
    slen (s.respondProver sender idD es tBits) ≤
      slen s + 8 * es.length + 4 * tBits.length + 4 := by
  have hf : ∀ v : SimProverState, (encSimProverState (respondEntry es tBits v)).length ≤
      (encSimProverState v).length + (2 * es.length + tBits.length + 1) := by
    intro v
    cases v <;> simp only [respondEntry, len_encSimProverState] <;> omega
  exact (slen_setProverList_le s sender _
    (length_encList_updateFirst_le encSimProverState (k := idD) hf _)).trans (by omega)

private theorem length_verifyOrAbort_le (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ) :
    slen (s.verifyVerifier sender idD) ≤ slen s ∧ slen (s.abortVerifier sender idD) ≤ slen s := by
  have hv : ∀ v : VerifierProofState, (encVerifierProofState (verifyEntry v)).length ≤
      (encVerifierProofState v).length + 0 := by
    intro v
    cases v <;> simp only [verifyEntry, len_encVerifierProofState] <;> omega
  have ha : ∀ v : VerifierProofState, (encVerifierProofState (abortEntry v)).length ≤
      (encVerifierProofState v).length + 0 := by
    intro v
    cases v <;> simp only [abortEntry, len_encVerifierProofState] <;> omega
  exact ⟨(slen_setVerifierList_le s sender _
      (length_encList_updateFirst_le encVerifierProofState (k := idD) hv _)).trans (by omega),
    (slen_setVerifierList_le s sender _
      (length_encList_updateFirst_le encVerifierProofState (k := idD) ha _)).trans (by omega)⟩

private theorem length_setProver_committed_le (s : ComAndSimWordState) (sender : Fin 2)
    (idD idA idB : ℕ) :
    slen (s.setProver sender idD (.committed idA idB)) ≤
      slen s + 8 * (encNat idD).length + 16 * (encNat idA).length + 8 * (encNat idB).length +
        28 := by
  have hc := len_encSimProverState (.committed idA idB)
  fin_cases sender
  · change slen { s with prover0 := (idD, .committed idA idB) :: s.prover0 } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    enc_len [encList_cons, hc]
  · change slen { s with prover1 := (idD, .committed idA idB) :: s.prover1 } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    enc_len [encList_cons, hc]

private theorem length_setVerifier_challenged_le (s : ComAndSimWordState) (sender : Fin 2)
    (idD idA idB : ℕ) (es : List Bool) :
    slen (s.setVerifier sender idD (.challenged idA idB es)) ≤
      slen s + 8 * (encNat idD).length + 16 * (encNat idA).length +
        8 * (encNat idB).length + 4 * es.length + 30 := by
  have hc := len_encVerifierProofState (.challenged idA idB es)
  fin_cases sender
  · change slen { s with verifier0 := (idD, .challenged idA idB es) :: s.verifier0 } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    enc_len [encList_cons, hc]
  · change slen { s with verifier1 := (idD, .challenged idA idB es) :: s.verifier1 } ≤ _
    rw [length_encComAndSimWordState, length_encComAndSimWordState]
    dsimp only
    enc_len [encList_cons, hc]

private theorem length_setBank_le (s : ComAndSimWordState) (sender : Fin 2)
    {b : HComWordState} {d : ℕ}
    (hb : (encHComWordState b).length ≤ (encHComWordState (s.simHCom.bank sender)).length + d) :
    slen (s.setBank sender b) ≤ slen s + 4 * d := by
  have h2 : ∀ h : HCom2WordState, (encHCom2WordState h).length =
      2 * (encHComWordState h.bank0).length + (encHComWordState h.bank1).length + 1 := fun h => by
    enc_len [encHCom2WordState_apply, encHCom2WordStateFields]
  fin_cases sender
  · change slen { s with simHCom := { s.simHCom with bank0 := b } } ≤ _
    change (encHComWordState b).length ≤ (encHComWordState s.simHCom.bank0).length + d at hb
    rw [length_encComAndSimWordState, length_encComAndSimWordState, h2, h2]
    dsimp only
    omega
  · change slen { s with simHCom := { s.simHCom with bank1 := b } } ≤ _
    change (encHComWordState b).length ≤ (encHComWordState s.simHCom.bank1).length + d at hb
    rw [length_encComAndSimWordState, length_encComAndSimWordState, h2, h2]
    dsimp only
    omega

private theorem length_sampleBits_of_mem_eval_support {k : ℕ} {bs : List Bool}
    (h : bs ∈ (ProbComp.eval (sampleBits k)).support) : bs.length = k := by
  rw [eval_sampleBits, PMF.mem_support_map_iff] at h
  rcases h with ⟨f, -, rfl⟩
  simp

private theorem reply_len_le_of_lowerWith_queryNet {lim : ℕ}
    {q : RoutedNetQ 2 HComAndInput HComAndBackdoor}
    {r : RoutedNetR HComAndOutput (Option HComAndOutput)}
    (h : r ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net comAndIdealNetPort) lim
      (queryNet (NetR := RoutedNetR HComAndOutput (Option HComAndOutput)) q))) :
    ∃ u : List Bool, u.length ≤ lim ∧ comAndIdealNetPort.replyDecoder.decode u = r := by
  supp_cases h [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery]
  exact ⟨_, List.length_take_le lim _, rfl⟩

private theorem length_andVerified_le_reply (s : Fin 2) (idA idB idD : ℕ) :
    (encNat idA).length + (encNat idB).length ≤
      (comAndIdealNetPort.reply (.inr (some (.andVerified s idA idB idD)))).length := by
  have h1 : (encNat idA).length + (encNat idB).length ≤
      (encHComAndOutput (.andVerified s idA idB idD)).length := by
    rw [encHComAndOutput_apply]
    enc_len [encHComAndOutput_toSum]
  change _ ≤ (encSum _ (encSilentOption encHComAndOutput) (.inr (some _))).length
  enc_len [h1]

private theorem eq_of_mem_low_pure {α : Type} {lim : ℕ} {a b : α}
    (h : b ∈ OracleComp.support (low lim (pure a))) : b = a := by
  dsimp only [low] at h
  rw [ProbOracleComp.lowerWith_pure] at h
  exact OracleComp.eq_of_mem_supportWith_pure h

private theorem mem_low_bind_iff {α β : Type} {lim : ℕ} {p : ProbOracleComp FComAndRoutedSpecW α}
    {k : α → ProbOracleComp FComAndRoutedSpecW β} {b : β} :
    b ∈ OracleComp.support (low lim (p >>= k)) ↔
      ∃ a ∈ OracleComp.support (low lim p), b ∈ OracleComp.support (low lim (k a)) := by
  dsimp only [low]
  rw [ProbOracleComp.lowerWith_bind]
  exact OracleComp.mem_supportWith_bind_iff

private theorem mem_low_sample_iff {α : Type} {lim : ℕ} {p : ProbComp α} {a : α} :
    a ∈ OracleComp.support (low lim (ProbOracleComp.sample p)) ↔ a ∈ (ProbComp.eval p).support := by
  dsimp only [low]
  rw [ProbOracleComp.lowerWith_sample]
  exact Iff.of_eq (congrArg (a ∈ ·) (ProbOracleComp.support_sample
    (spec := fun _ : (WordInterface.net comAndIdealNetPort).Channel × List Bool => List Bool) p))

private theorem length_setBank_bits_le (s : ComAndSimWordState) (sender : Fin 2) (id : ℕ)
    (v : Bool) :
    slen (s.setBank sender { s.simHCom.bank sender with
        bits := (id, v) :: (s.simHCom.bank sender).bits }) ≤
      slen s + 32 * (encNat id).length + 40 := by
  have h1 : (encHComWordState { s.simHCom.bank sender with
      bits := (id, v) :: (s.simHCom.bank sender).bits }).length ≤
      (encHComWordState (s.simHCom.bank sender)).length + (8 * (encNat id).length + 10) := by
    have hv : (encBool v).length = 1 := by cases v <;> rfl
    enc_len [encHComWordState_apply, encHComWordStateFields, encList_cons, hv]
  exact (length_setBank_le s sender h1).trans (by omega)

private theorem length_setBank_opened_le (s : ComAndSimWordState) (sender : Fin 2)
    (ids : List ℕ) (v : Bool) :
    slen (s.setBank sender { s.simHCom.bank sender with
        opened := (ids, v) :: (s.simHCom.bank sender).opened }) ≤
      slen s + 32 * (encList encNat ids).length + 40 := by
  have h1 : (encHComWordState { s.simHCom.bank sender with
      opened := (ids, v) :: (s.simHCom.bank sender).opened }).length ≤
      (encHComWordState (s.simHCom.bank sender)).length +
        (8 * (encList encNat ids).length + 10) := by
    have hv : (encBool v).length = 1 := by cases v <;> rfl
    enc_len [encHComWordState_apply, encHComWordStateFields, encList_cons, hv]
  exact (length_setBank_le s sender h1).trans (by omega)

private theorem growth_syncProofWord (C : Finset (Fin 2)) (c lim : ℕ) (sender : Fin 2) (idD : ℕ)
    (s : ComAndSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {s1 : ComAndSimWordState}
    (hs1 : s1 ∈ OracleComp.support (low lim (simSyncProofWord C c sender idD s))) :
    slen s1 ≤ slen s + 8 * (Nat.log2 c + 1) + 16 * R + 28 := by
  dsimp only [simSyncProofWord, syncIfWord] at hs1
  by_cases hskip : (decide (sender ∈ C) || decide (s.prover sender idD ≠ .idle) ||
      !decide (idD < c)) = true
  · simp only [hskip, ↓reduceIte] at hs1
    rw [eq_of_mem_low_pure hs1]
    omega
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hs1
    have hD : idD < c := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        not_or, not_not] at hskip
      exact hskip.2
    obtain ⟨r, hr, hret⟩ := mem_low_bind_iff.mp hs1
    rw [eq_of_mem_low_pure hret]
    rcases r with _ | (_ | (_ | _ | ⟨sd, idA, idB, idD'⟩ | _))
    all_goals
      dsimp only
      try omega
    obtain ⟨u, hu, hdec⟩ := reply_len_le_of_lowerWith_queryNet hr
    have hRu := hR u hu
    rw [hdec] at hRu
    have hlog := length_encNat_le_log2 hD.le
    have hab := (length_andVerified_le_reply sd idA idB idD').trans hRu
    have hset := length_setProver_committed_le s sender idD idA idB
    omega

private theorem growth_stepBackdoorWord (C : Finset (Fin 2)) (c κ : ℕ) (s : ComAndSimWordState)
    (sender : Fin 2) (bq : HComBackdoor) :
    slen (s.stepBackdoorWord C c κ sender bq).2 ≤
      slen s + 16 * (hcom2BackPort.query ⟨sender, bq⟩).length + 32 := by
  have hq : (hcomBackPort.query bq).length ≤ (hcom2BackPort.query ⟨sender, bq⟩).length := by
    change (encHComBackdoor bq).length ≤ (encHCom2Backdoor ⟨sender, bq⟩).length
    rw [encHCom2Backdoor_apply]
    enc_len [encHCom2BackdoorFields]
  cases bq with
  | queryCommit _ | queryOpen _ =>
    dsimp [ComAndSimWordState.stepBackdoorWord]
    omega
  | abort =>
    dsimp only [ComAndSimWordState.stepBackdoorWord]
    exact (length_setBank_le s sender (d := 0) (by
      enc_len [encHComWordState_apply, encHComWordStateFields])).trans (by omega)
  | deliverCommit id =>
    dsimp only [ComAndSimWordState.stepBackdoorWord]
    split_ifs
    · have hid := (length_encNat_deliverCommit_le_hcomBackPort id).trans hq
      exact (length_setBank_le s sender (d := 4 * (encNat id).length + 2) (by
        enc_len [encHComWordState_apply, encHComWordStateFields, encList_cons])).trans (by omega)
    · dsimp only
      omega
  | deliverOpen ids =>
    dsimp only [ComAndSimWordState.stepBackdoorWord]
    split_ifs
    · have hids := (length_encList_deliverOpen_le_hcomBackPort ids).trans hq
      exact (length_setBank_le s sender (d := 4 * (encList encNat ids).length + 2) (by
        enc_len [encHComWordState_apply, encHComWordStateFields, encList_cons])).trans (by omega)
    · dsimp only
      omega

private theorem growth_syncSlot_and_open (C : Finset (Fin 2)) (c κ lim : ℕ) (sender : Fin 2)
    (s : ComAndSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R) :
    (∀ id s1, s1 ∈ OracleComp.support (low lim (simSyncSlotWord C c κ sender id s)) →
      slen s1 ≤ slen s + 32 * (encNat id).length + 8 * (Nat.log2 c + 1) + 16 * R + 40) ∧
    (∀ ids s1, s1 ∈ OracleComp.support (low lim (simSyncUserOpenWord C c sender ids s)) →
      slen s1 ≤ slen s + 32 * (encList encNat ids).length + 40) := by
  refine ⟨fun id s1 hs1 => ?_, fun ids s1 hs1 => ?_⟩
  · dsimp only [simSyncSlotWord] at hs1
    by_cases hC : sender ∈ C
    · simp only [hC, ↓reduceIte] at hs1
      rw [eq_of_mem_low_pure hs1]
      omega
    · simp only [hC, ↓reduceIte] at hs1
      by_cases hlt : id < c
      · simp only [hlt, ↓reduceIte, syncIfWord] at hs1
        by_cases hsk : ((s.simHCom.bank sender).bits.lookup id).isSome = true
        · simp only [hsk, ↓reduceIte] at hs1
          rw [eq_of_mem_low_pure hs1]
          omega
        · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨r, -, hret⟩ := mem_low_bind_iff.mp hs1
          rw [eq_of_mem_low_pure hret]
          rcases r with _ | (_ | (_ | _ | _ | _))
          all_goals
            dsimp only
            try omega
          exact (length_setBank_bits_le s sender id false).trans (by omega)
      · simp only [hlt, ↓reduceIte] at hs1
        by_cases haux : (0 < κ && id < c + 2 * κ * c) = true
        · simp only [haux, ↓reduceIte] at hs1
          exact (growth_syncProofWord C c lim sender _ s hR hs1).trans (by omega)
        · simp only [haux, Bool.false_eq_true, ↓reduceIte] at hs1
          rw [eq_of_mem_low_pure hs1]
          omega
  · dsimp only [simSyncUserOpenWord, syncIfWord] at hs1
    by_cases hsk : (decide (sender ∈ C) || !ids.all (· < c) ||
        ((s.simHCom.bank sender).opened.lookup ids).isSome) = true
    · simp only [hsk, ↓reduceIte] at hs1
      rw [eq_of_mem_low_pure hs1]
      omega
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨r, -, hret⟩ := mem_low_bind_iff.mp hs1
      rw [eq_of_mem_low_pure hret]
      rcases r with _ | (_ | (_ | ⟨_, v⟩ | _ | _))
      all_goals
        dsimp only
        try omega
      exact (length_setBank_opened_le s sender ids v).trans (by omega)

private theorem slen_le_of_mem_low_pure {α : Type} {lim : ℕ} {a : α} {s' : ComAndSimWordState}
    {y : α × ComAndSimWordState} {B : ℕ}
    (hy : y ∈ OracleComp.support (low lim (pure (a, s')))) (h : slen s' ≤ B) : slen y.2 ≤ B := by
  rw [eq_of_mem_low_pure hy]
  exact h

private theorem growth_handle_sendChallenge (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) {R : ℕ} (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState} (sender : Fin 2)
    (idA idB idD : ℕ)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.sendChallenge sender idA idB idD))) s))) :
    slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query
      (.inr (.inl (.sendChallenge sender idA idB idD)))).length +
      8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 96 := by
  dsimp only [comAndSimWordHandle] at hy
  by_cases hv : (1 - sender) ∈ p.corrupted
  · simp only [hv, ↓reduceIte] at hy
    exact slen_le_of_mem_low_pure hy (by omega)
  · simp only [hv, ↓reduceIte] at hy
    obtain ⟨s1, hs1, hcont⟩ := mem_low_bind_iff.mp hy
    have hs1L :=
      growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s hR hs1
    cases hvf : s1.verifier sender idD with
    | challenged idA' idB' es' =>
      simp only [hvf] at hcont
      split_ifs at hcont <;> exact slen_le_of_mem_low_pure hcont (by omega)
    | verified _ _ | aborted =>
      simp only [hvf] at hcont
      exact slen_le_of_mem_low_pure hcont (by omega)
    | idle =>
      simp only [hvf] at hcont
      by_cases hcond : (decide (idA < cap p.secParam) && decide (idB < cap p.secParam) &&
          decide (idD < cap p.secParam) &&
          (if sender ∈ p.corrupted then true else (s1.prover sender idD).ann? == some (idA, idB))
          && !(s1.simHCom.bank sender).aborted &&
          (s1.simHCom.bank sender).comDelivered.contains idA &&
          (s1.simHCom.bank sender).comDelivered.contains idB &&
          (s1.simHCom.bank sender).comDelivered.contains idD &&
          evalCheckAuxComWord (s1.simHCom.bank sender) (cap p.secParam) p.secParam idD
            p.secParam) = true
      · simp only [hcond, ↓reduceIte] at hcont
        obtain ⟨es, hes, hret⟩ := mem_low_bind_iff.mp hcont
        have hlen := length_sampleBits_of_mem_eval_support (mem_low_sample_iff.mp hes)
        have hq : (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
            (comAndRealNetPort.query (.inr (.inl (.sendChallenge sender idA idB idD)))).length := by
          change _ ≤ (encSum _ (encSum encComAndNetQ _) _).length
          enc_len [encComAndNetQ_apply, encComAndNetQ_toSum]
        have hset := length_setVerifier_challenged_le s1 sender idD idA idB es
        exact slen_le_of_mem_low_pure hret (by omega)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcont
        exact slen_le_of_mem_low_pure hcont (by omega)

private theorem growth_handle_deliverChallenge (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) {R : ℕ} (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState} (sender : Fin 2)
    (idD : ℕ) (es : List Bool)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.deliverChallenge sender idD es))) s))) :
    slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query
      (.inr (.inl (.deliverChallenge sender idD es)))).length +
      8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 96 := by
  dsimp only [comAndSimWordHandle] at hy
  by_cases hC : sender ∈ p.corrupted
  · simp only [hC, ↓reduceIte] at hy
    exact slen_le_of_mem_low_pure hy (by omega)
  · simp only [hC, ↓reduceIte] at hy
    obtain ⟨s1, hs1, hcont⟩ := mem_low_bind_iff.mp hy
    have hs1L :=
      growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s hR hs1
    cases hpr : s1.prover sender idD with
    | idle | responded _ _ _ _ =>
      simp only [hpr] at hcont
      exact slen_le_of_mem_low_pure hcont (by omega)
    | committed _ _ =>
      simp only [hpr] at hcont
      by_cases hlen : es.length = p.secParam
      · simp only [hlen, ↓reduceIte] at hcont
        obtain ⟨tb, htb, hret⟩ := mem_low_bind_iff.mp hcont
        have htbl := length_sampleBits_of_mem_eval_support (mem_low_sample_iff.mp htb)
        have hrp := length_respondProver_le s1 sender idD es tb
        exact slen_le_of_mem_low_pure hret (by omega)
      · simp only [hlen, ↓reduceIte] at hcont
        exact slen_le_of_mem_low_pure hcont (by omega)

private theorem growth_handle_finishVerify (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (sender : Fin 2) (idD : ℕ)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.finishVerify sender idD))) s))) :
    slen y.2 ≤ slen s := by
  dsimp only [comAndSimWordHandle] at hy
  by_cases hv : (1 - sender) ∈ p.corrupted
  · simp only [hv, ↓reduceIte] at hy
    exact slen_le_of_mem_low_pure hy le_rfl
  · simp only [hv, ↓reduceIte] at hy
    cases hvf : s.verifier sender idD with
    | idle | verified _ _ | aborted =>
      simp only [hvf] at hy
      exact slen_le_of_mem_low_pure hy le_rfl
    | challenged idA idB es =>
      simp only [hvf] at hy
      by_cases hab : (s.simHCom.bank sender).aborted = true
      · simp only [hab, ↓reduceIte] at hy
        exact slen_le_of_mem_low_pure hy le_rfl
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hy
        have hvo := length_verifyOrAbort_le s sender idD
        cases hev : evalVerifyAuxWord p.corrupted (cap p.secParam) p.secParam s sender idD idA
            idB es p.secParam with
        | waiting =>
          simp only [hev] at hy
          exact slen_le_of_mem_low_pure hy le_rfl
        | rejected =>
          simp only [hev] at hy
          obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp hy
          exact slen_le_of_mem_low_pure hret hvo.2
        | accepted =>
          simp only [hev] at hy
          obtain ⟨-, -, hy2⟩ := mem_low_bind_iff.mp hy
          obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp hy2
          exact slen_le_of_mem_low_pure hret hvo.1

private theorem growth_handle_net (cap : ℕ → ℕ) (p : PPTParam 2) (nq : ComAndNetQ)
    (s : ComAndSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted (.inr (.inl nq)) s))) :
    slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query (.inr (.inl nq))).length +
      8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 96 := by
  cases nq with
  | sendChallenge sender idA idB idD =>
    exact growth_handle_sendChallenge cap p s hR sender idA idB idD hy
  | deliverChallenge sender idD es =>
    exact growth_handle_deliverChallenge cap p s hR sender idD es hy
  | finishVerify sender idD =>
    exact (growth_handle_finishVerify cap p s sender idD hy).trans (by omega)
  | readProof sender idD =>
    dsimp only [comAndSimWordHandle] at hy
    by_cases hC : sender ∈ p.corrupted
    · simp only [hC, ↓reduceIte] at hy
      exact slen_le_of_mem_low_pure hy (by omega)
    · simp only [hC, ↓reduceIte] at hy
      obtain ⟨s1, hs1, hret⟩ := mem_low_bind_iff.mp hy
      exact slen_le_of_mem_low_pure hret ((growth_syncProofWord p.corrupted (cap p.secParam)
        p.replyBound sender idD s hR hs1).trans (by omega))

private theorem length_encNat_le_hcom2BackPort_query (sender : Fin 2) (id : ℕ) :
    (encNat id).length ≤ (hcom2BackPort.query ⟨sender, .queryCommit id⟩).length ∧
      (encNat id).length ≤ (hcom2BackPort.query ⟨sender, .deliverCommit id⟩).length := by
  refine ⟨?_, ?_⟩
  all_goals
    change _ ≤ (encHCom2Backdoor ⟨sender, _⟩).length
    rw [encHCom2Backdoor_apply]
    enc_len [encHCom2BackdoorFields, encHComBackdoor_apply, encHComBackdoor_toSum]

private theorem length_encList_le_hcom2BackPort_query (sender : Fin 2) (ids : List ℕ) :
    (encList encNat ids).length ≤ (hcom2BackPort.query ⟨sender, .queryOpen ids⟩).length ∧
      (encList encNat ids).length ≤ (hcom2BackPort.query ⟨sender, .deliverOpen ids⟩).length := by
  refine ⟨?_, ?_⟩
  all_goals
    change _ ≤ (encHCom2Backdoor ⟨sender, _⟩).length
    rw [encHCom2Backdoor_apply]
    enc_len [encHCom2BackdoorFields, encHComBackdoor_apply, encHComBackdoor_toSum]

private theorem growth_handle_backdoor (cap : ℕ → ℕ) (p : PPTParam 2) (sender : Fin 2)
    (bq : HComBackdoor) (s : ComAndSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted (.inr (.inr (.inr ⟨sender, bq⟩))) s))) :
    slen y.2 ≤ slen s + 48 * (hcom2BackPort.query ⟨sender, bq⟩).length +
      8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 80 := by
  have hbd : ∀ s1 bq' fwd, y ∈ OracleComp.support
      (low p.replyBound (simBackdoorStepWord p.corrupted (cap p.secParam) p.secParam
        s1 sender bq' fwd)) →
      slen y.2 ≤ slen s1 + 16 * (hcom2BackPort.query ⟨sender, bq'⟩).length + 32 := by
    intro s1 bq' fwd h1
    dsimp only [simBackdoorStepWord] at h1
    obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp h1
    exact slen_le_of_mem_low_pure hret
      (growth_stepBackdoorWord p.corrupted (cap p.secParam) p.secParam s1 sender bq')
  have hsync := growth_syncSlot_and_open p.corrupted (cap p.secParam) p.secParam p.replyBound
    sender s hR
  dsimp only [comAndSimWordHandle] at hy
  cases bq with
  | abort => exact (hbd s .abort true hy).trans (by omega)
  | queryCommit id | deliverCommit id =>
    obtain ⟨s1, hs1, h2⟩ := mem_low_bind_iff.mp hy
    have h1 := hsync.1 id s1 hs1
    have h3 := hbd s1 _ _ h2
    have hid := length_encNat_le_hcom2BackPort_query sender id
    omega
  | queryOpen ids | deliverOpen ids =>
    obtain ⟨s1, hs1, h2⟩ := mem_low_bind_iff.mp hy
    have h1 := hsync.2 ids s1 hs1
    have h3 := hbd s1 _ _ h2
    have hids := length_encList_le_hcom2BackPort_query sender ids
    omega

private theorem growth_handle_all (cap : ℕ → ℕ) (p : PPTParam 2)
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (s : ComAndSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted q s))) :
    slen y.2 ≤ slen s + 48 * (comAndRealNetPort.query q).length +
      8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 128 := by
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
  · dsimp only [comAndSimWordHandle] at hy
    exact slen_le_of_mem_low_pure hy (by omega)
  · exact (growth_handle_net cap p nq s hR hy).trans (by omega)
  · dsimp only [comAndSimWordHandle] at hy
    by_cases hi : i ∉ p.corrupted
    · simp only [hi] at hy
      exact slen_le_of_mem_low_pure hy (by omega)
    · simp only [hi, ↓reduceIte] at hy
      have hq : (hcomPartyPort.query (i, cmd)).length ≤
          (comAndRealNetPort.query (.inr (.inr (.inl (i, cmd))))).length := by
        change _ ≤ (encSum _ (encSum _ (encSum hcomPartyPort.query _)) _).length
        enc_len
      have hstep := length_encHCom2WordState_stepInput_le (i, cmd) s.simHCom
      dsimp only at hstep
      cases cmd with
      | queryCommit _ | queryOpen _ => exact slen_le_of_mem_low_pure hy (by omega)
      | commit _ _ | openLin _ =>
        obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp hy
        refine slen_le_of_mem_low_pure hret ?_
        rw [length_encComAndSimWordState, length_encComAndSimWordState]
        dsimp only
        omega
  · have hq : (hcom2BackPort.query ⟨sender, bq⟩).length ≤
        (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length := by
      change _ ≤ (encSum _ (encSum _ (encSum _ hcom2BackPort.query)) _).length
      enc_len
    exact (growth_handle_backdoor cap p sender bq s hR hy).trans (by omega)

/-- Uniform strict-PPT certificate for `comAndSimWord cap` over `comAndIdealNetPort` and
`comAndRealNetPort`, for any capacity function `cap` computable in polynomial time from unary `κ`
to binary `encNat`. -/
theorem comAndSimWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (comAndSimWord cap).IsPPT comAndIdealNetPort comAndRealNetPort := by
  obtain ⟨gR, hgR_poly, hgR⟩ :=
    comAndIdealNetPort.replyDecoder.computableInPolyTime.polyBounded_length
  obtain ⟨cR, dR, hcR⟩ := polynomiallyBounded_iff_le.mp hgR_poly
  let R (lim : ℕ) : ℕ := cR * (lim + 1) ^ dR
  have hR : ∀ lim (u : List Bool), u.length ≤ lim →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R lim :=
    fun lim u hu => (hgR u).trans ((hcR u.length).trans
      (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR)))
  have hinit : ComputableInPolyTime
      (fun p : PPTParam 2 => ComAndSimWordState.init (extCap cap p.secParam))
      encP encComAndSimWordState := by
    have hκb : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [encP])
    unfold encP
    realize_ppt [ComAndSimWordState.init, HCom2WordState.init, HComWordState.init,
      extCap]
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    48 * (comAndRealNetPort.query (comAndRealNetPort.queryDecoder.decode w)).length +
      8 * ((encNat (cap p.secParam)).length + 1) + 16 * R p.replyBound + 12 * p.secParam + 128
  have hg_poly : PolyBounded (fun pair : PPTParam 2 × List Bool =>
      (encProd encP encBits pair).length) (fun pair => g pair.1 pair.2) := by
    have hq := comAndRealNetPort.queryDecoder.computableInPolyTime
    have hc := (hcap.comp (by realize_ppt [encP] : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd encP encBits) encUnary)).polyBounded_length
    dsimp only [g, R]
    growth_poly [encP, hq, hc]
  refine ⟨⟨fun _ _ => WordCodec.ofDecoder comAndSimWordStateDecoder,
    (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [comAndSimWord]
      simp only [map_pure]
      rfl,
    isOraclePPTOn_comAndSimWord_wordHandle hcap,
    WordCodec.computable_normalize_ofDecoder comAndSimWordStateDecoder,
    g, hg_poly, fun p req s _ hr => ?_⟩⟩
  simp only [wordHandle] at hr
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  change ComAndSimWordState at s
  change y ∈ OracleComp.support (low p.replyBound
    (comAndSimWordHandle cap p.secParam p.corrupted
      (comAndRealNetPort.queryDecoder.decode req.2)
      (comAndSimWordStateDecoder.decode (encComAndSimWordState s)))) at hy
  rw [comAndSimWordStateDecoder.decode_enc] at hy
  have hlog : Nat.log2 (cap p.secParam) ≤ (encNat (cap p.secParam)).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    rcases Nat.eq_zero_or_pos (cap p.secParam) with h0 | hpos
    · simp [h0]
    · exact Nat.le_trans (Nat.log2_le_size _) le_rfl
  have hg := growth_handle_all cap p (comAndRealNetPort.queryDecoder.decode req.2) s
    (hR p.replyBound) hy
  dsimp only [g, slen] at hg ⊢
  omega

-- Non-vacuity: the identity capacity meets the hypothesis of `comAndSimWord_isPPT`, and `ComAnd`
-- real-network queries and simulator word states round-trip through their total decoders.
private example (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (s : ComAndSimWordState) :
    (comAndSimWord fun κ => κ).IsPPT comAndIdealNetPort comAndRealNetPort ∧
      comAndRealNetPort.queryDecoder.decode (comAndRealNetPort.query q) = q ∧
      comAndSimWordStateDecoder.decode (encComAndSimWordState s) = s :=
  ⟨comAndSimWord_isPPT ComputableInPolyTime.unary_to_binary,
    comAndRealNetPort.queryDecoder.decode_enc q, comAndSimWordStateDecoder.decode_enc s⟩

end Cslib.Crypto.Protocols.UC

end
