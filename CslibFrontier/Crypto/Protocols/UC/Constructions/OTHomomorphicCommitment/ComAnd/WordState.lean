/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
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
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_comAndSimWord`: uniform strict-PPT closure of
  `compSim (comAndSimWord cap) A` for every `SteadyAdversaryAdmissible` adversary `A`.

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

private theorem bounds_of_mem_low_pure {lim B G : ℕ} {r : RoutedNetR HComAndOutput ComAndFullNetR}
    {s' : ComAndSimWordState} {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low lim (pure (r, s'))))
    (hr : (comAndRealNetPort.reply r).length ≤ slen s' + B) (hs : slen s' ≤ G) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + B ∧ slen y.2 ≤ G := by
  rw [eq_of_mem_low_pure hy]
  exact ⟨hr, hs⟩

private theorem length_reply_ann_challenge_le (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) :
    (comAndRealNetPort.reply (.inr (.inl (.proofAnn (s.prover sender idD).ann?)))).length ≤
        slen s + 16 ∧
      ∀ {idA idB : ℕ} {es : List Bool}, s.verifier sender idD = .challenged idA idB es →
        (comAndRealNetPort.reply (.inr (.inl (.challenge (some es))))).length ≤ slen s + 16 := by
  have hget {α : Type} (enc : α ↪ List Bool) (l : List (ℕ × α)) (d : α) :
      (enc ((l.lookup idD).getD d)).length ≤
        (encList (encProd encNat enc) l).length + (enc d).length := by
    cases h : l.lookup idD with
    | none => simp
    | some v =>
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
      have h1 : (encProd encNat enc (idD, v)).length ≤
          ((l₁ ++ (idD, v) :: l₂).map fun a => (encProd encNat enc a).length).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, by simp, rfl⟩)
      have h3 : (enc v).length ≤ (encProd encNat enc (idD, v)).length := by enc_len
      exact (h3.trans (h1.trans (sum_length_le_length_encList _ _))).trans (Nat.le_add_right _ _)
  have hls : (encList (encProd encNat encSimProverState) (s.proverList sender)).length +
      (encList (encProd encNat encVerifierProofState) (s.verifierList sender)).length ≤ slen s := by
    have hl := length_encComAndSimWordState s
    fin_cases sender
    · change (encList _ s.prover0).length + (encList _ s.verifier0).length ≤ slen s
      omega
    · change (encList _ s.prover1).length + (encList _ s.verifier1).length ≤ slen s
      omega
  have hp : (encSimProverState (s.prover sender idD)).length ≤ slen s + 1 :=
    (hget encSimProverState (s.proverList sender) .idle).trans (by
      have : (encSimProverState .idle).length = 1 := rfl
      omega)
  have hv : (encVerifierProofState (s.verifier sender idD)).length ≤ slen s + 1 :=
    (hget encVerifierProofState (s.verifierList sender) .idle).trans (by
      have : (encVerifierProofState .idle).length = 1 := rfl
      omega)
  refine ⟨?_, fun {idA idB es} h => ?_⟩
  · have hnone : (comAndRealNetPort.reply (.inr (.inl (.proofAnn none)))).length ≤ 16 := by decide
    have hsome (a b : ℕ) :
        (comAndRealNetPort.reply (.inr (.inl (.proofAnn (some (a, b)))))).length =
          2 * (encNat a).length + (encNat b).length + 5 := by
      change (encSum _ (encSum encComAndNetR _) _).length = _
      enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some]
    have hlv := len_encSimProverState (s.prover sender idD)
    generalize s.prover sender idD = st at hp hlv ⊢
    cases st <;> simp only [SimProverState.ann?, hsome] <;> dsimp only at hlv <;> omega
  · have hrep : (comAndRealNetPort.reply (.inr (.inl (.challenge (some es))))).length =
        es.length + 5 := by
      change (encSum _ (encSum encComAndNetR _) _).length = _
      enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some]
    have hlv := len_encVerifierProofState (.challenged idA idB es)
    rw [h] at hv
    dsimp only at hlv
    omega

private theorem growth_handle_sendChallenge (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) {R : ℕ} (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState} (sender : Fin 2)
    (idA idB idD : ℕ)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.sendChallenge sender idA idB idD))) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧
      slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query
        (.inr (.inl (.sendChallenge sender idA idB idD)))).length +
        8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 96 := by
  have hnone : (comAndRealNetPort.reply (.inr (.inl (.challenge none)))).length ≤ 16 := by decide
  dsimp only [comAndSimWordHandle] at hy
  by_cases hv : (1 - sender) ∈ p.corrupted <;> simp only [hv, ↓reduceIte] at hy
  · exact bounds_of_mem_low_pure hy (by omega) (by omega)
  obtain ⟨s1, hs1, hcont⟩ := mem_low_bind_iff.mp hy
  have hs1L :=
    growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s hR hs1
  cases hvf : s1.verifier sender idD with
  | challenged idA' idB' es' =>
    simp only [hvf] at hcont
    have hc := (length_reply_ann_challenge_le s1 sender idD).2 hvf
    split_ifs at hcont <;> exact bounds_of_mem_low_pure hcont (by omega) (by omega)
  | verified _ _ | aborted =>
    simp only [hvf] at hcont
    exact bounds_of_mem_low_pure hcont (by omega) (by omega)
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
      have hver : (s1.setVerifier sender idD (.challenged idA idB es)).verifier sender idD =
          .challenged idA idB es := by
        fin_cases sender <;> simp [ComAndSimWordState.verifier, ComAndSimWordState.setVerifier,
          ComAndSimWordState.verifierList, ComAndSimWordState.setVerifierList]
      have hc := (length_reply_ann_challenge_le _ sender idD).2 hver
      exact bounds_of_mem_low_pure hret (by omega) (by omega)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcont
      exact bounds_of_mem_low_pure hcont (by omega) (by omega)

private theorem growth_handle_deliverChallenge (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) {R : ℕ} (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState} (sender : Fin 2)
    (idD : ℕ) (es : List Bool)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.deliverChallenge sender idD es))) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧
      slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query
        (.inr (.inl (.deliverChallenge sender idD es)))).length +
        8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 96 := by
  have hAck : (comAndRealNetPort.reply (.inr (.inl .ack))).length ≤ 16 := by decide
  dsimp only [comAndSimWordHandle] at hy
  by_cases hC : sender ∈ p.corrupted <;> simp only [hC, ↓reduceIte] at hy
  · exact bounds_of_mem_low_pure hy (by omega) (by omega)
  obtain ⟨s1, hs1, hcont⟩ := mem_low_bind_iff.mp hy
  have hs1L :=
    growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s hR hs1
  cases hpr : s1.prover sender idD <;> simp only [hpr] at hcont
  · exact bounds_of_mem_low_pure hcont (by omega) (by omega)
  · split_ifs at hcont with hlen
    · obtain ⟨tb, htb, hret⟩ := mem_low_bind_iff.mp hcont
      have htbl := length_sampleBits_of_mem_eval_support (mem_low_sample_iff.mp htb)
      have hrp := length_respondProver_le s1 sender idD es tb
      exact bounds_of_mem_low_pure hret (by omega) (by omega)
    · exact bounds_of_mem_low_pure hcont (by omega) (by omega)
  · exact bounds_of_mem_low_pure hcont (by omega) (by omega)

private theorem growth_handle_finishVerify (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (sender : Fin 2) (idD : ℕ)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.finishVerify sender idD))) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧ slen y.2 ≤ slen s := by
  have hAck : (comAndRealNetPort.reply (.inr (.inl .ack))).length ≤ 16 := by decide
  have hvo := length_verifyOrAbort_le s sender idD
  dsimp only [comAndSimWordHandle] at hy
  by_cases hv : (1 - sender) ∈ p.corrupted <;> simp only [hv, ↓reduceIte] at hy
  · exact bounds_of_mem_low_pure hy (by omega) le_rfl
  cases hvf : s.verifier sender idD <;> simp only [hvf] at hy
  case challenged idA idB es =>
    split_ifs at hy
    · exact bounds_of_mem_low_pure hy (by omega) le_rfl
    cases hev : evalVerifyAuxWord p.corrupted (cap p.secParam) p.secParam s sender idD idA idB
        es p.secParam with
    | accepted =>
      simp only [hev] at hy
      obtain ⟨-, -, h2⟩ := mem_low_bind_iff.mp hy
      obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp h2
      exact bounds_of_mem_low_pure hret (by omega) hvo.1
    | rejected =>
      simp only [hev] at hy
      obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp hy
      exact bounds_of_mem_low_pure hret (by omega) hvo.2
    | waiting =>
      simp only [hev] at hy
      exact bounds_of_mem_low_pure hy (by omega) le_rfl
  all_goals exact bounds_of_mem_low_pure hy (by omega) le_rfl

private theorem growth_handle_net (cap : ℕ → ℕ) (p : PPTParam 2) (nq : ComAndNetQ)
    (s : ComAndSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted (.inr (.inl nq)) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧
      slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query (.inr (.inl nq))).length +
        8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 96 := by
  cases nq with
  | sendChallenge sender idA idB idD =>
    exact growth_handle_sendChallenge cap p s hR sender idA idB idD hy
  | deliverChallenge sender idD es =>
    exact growth_handle_deliverChallenge cap p s hR sender idD es hy
  | finishVerify sender idD =>
    exact (growth_handle_finishVerify cap p s sender idD hy).imp_right (·.trans (by omega))
  | readProof sender idD =>
    have hnone : (comAndRealNetPort.reply (.inr (.inl (.proofAnn none)))).length ≤ 16 := by decide
    dsimp only [comAndSimWordHandle] at hy
    by_cases hC : sender ∈ p.corrupted <;> simp only [hC, ↓reduceIte] at hy
    · exact bounds_of_mem_low_pure hy (by omega) (by omega)
    obtain ⟨s1, hs1, hret⟩ := mem_low_bind_iff.mp hy
    exact bounds_of_mem_low_pure hret (length_reply_ann_challenge_le s1 sender idD).1
      ((growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s hR
        hs1).trans (by omega))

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

private theorem length_partyQuery_le_real (i : Fin 2) (cmd : HComInput) :
    (hcomPartyPort.query (i, cmd)).length ≤
      (comAndRealNetPort.query (.inr (.inr (.inl (i, cmd))))).length := by
  change _ ≤ (encSum _ (encSum _ (encSum hcomPartyPort.query _)) _).length
  enc_len

private theorem length_backQuery_le_real (sender : Fin 2) (bq : HComBackdoor) :
    (hcom2BackPort.query ⟨sender, bq⟩).length ≤
      (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length := by
  change _ ≤ (encSum _ (encSum _ (encSum _ hcom2BackPort.query)) _).length
  enc_len

private theorem length_encHComOutput_opt_le (o : Option HComOutput) :
    (encSilentOption encHComOutput o).length ≤ match o with
      | none | some .aborted => 4
      | some (.committed id) => (encNat id).length + 4
      | some (.openedLin ids _) => 2 * (encList encNat ids).length + 6 := by
  rcases o with _ | (_ | ⟨ids, v⟩ | _)
  · decide
  · simp only [encSilentOption_some, List.length_cons]
    enc_len [encHComOutput_apply, encHComOutput_toSum]
  · have hv : (encBool v).length = 1 := by cases v <;> rfl
    simp only [encSilentOption_some, List.length_cons]
    enc_len [encHComOutput_apply, encHComOutput_toSum, hv]
  · have hu : (encUnit ()).length = 0 := rfl
    simp only [encSilentOption_some, List.length_cons]
    enc_len [encHComOutput_apply, encHComOutput_toSum, hu]

private theorem length_hcomQuery_payload_le (i : Fin 2) (id : ℕ) (ids : List ℕ) :
    (encNat id).length ≤ (hcomPartyPort.query (i, .queryCommit id)).length ∧
      (encList encNat ids).length ≤ (hcomPartyPort.query (i, .queryOpen ids)).length := by
  refine ⟨?_, ?_⟩
  all_goals
    change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput _).length
    enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_encHComOutput_query_le {o : Option HComOutput} {k : ℕ}
    (ho : o = none ∨ o = some .aborted ∨ (∃ id, o = some (.committed id) ∧ (encNat id).length ≤ k) ∨
      (∃ ids v, o = some (.openedLin ids v) ∧ (encList encNat ids).length ≤ k)) :
    (encSilentOption encHComOutput o).length ≤ 2 * k + 6 := by
  have h := length_encHComOutput_opt_le o
  rcases ho with rfl | rfl | ⟨id, rfl, hk⟩ | ⟨ids, v, rfl, hk⟩ <;> dsimp only at h <;> omega

private theorem length_reply_hcomStep_le (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (s : ComAndSimWordState) :
    (∀ i cmd, (comAndRealNetPort.reply
        (.inr (.inr (.inl (s.stepReceiverWord C c κ sender cmd))))).length ≤
      2 * (comAndRealNetPort.query (.inr (.inr (.inl (i, cmd))))).length + 16) ∧
    ∀ bq, (comAndRealNetPort.reply
        (.inr (.inr (.inr (s.stepBackdoorWord C c κ sender bq).1)))).length ≤
      2 * (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length + 16 := by
  have hr (o : Option HComOutput) :
      (comAndRealNetPort.reply (.inr (.inr (.inl o)))).length =
          (encSilentOption encHComOutput o).length + 3 ∧
        (comAndRealNetPort.reply (.inr (.inr (.inr o)))).length =
          (encSilentOption encHComOutput o).length + 3 := by
    constructor
    · change (encSum _ (encSum _ (encSum (encSilentOption encHComOutput) _)) _).length = _
      enc_len
    · change (encSum _ (encSum _ (encSum _ (encSilentOption encHComOutput))) _).length = _
      enc_len
  refine ⟨fun i cmd => ?_, fun bq => ?_⟩
  · have hq := length_partyQuery_le_real i cmd
    have hopt : (encSilentOption encHComOutput (s.stepReceiverWord C c κ sender cmd)).length ≤
        2 * (hcomPartyPort.query (i, cmd)).length + 6 := by
      refine length_encHComOutput_query_le ?_
      cases cmd with
      | queryCommit id =>
        dsimp only [ComAndSimWordState.stepReceiverWord]
        split_ifs
        · exact .inr (.inr (.inl ⟨id, rfl, (length_hcomQuery_payload_le i id []).1⟩))
        · exact .inr (.inl rfl)
        · exact .inl rfl
      | queryOpen ids =>
        dsimp only [ComAndSimWordState.stepReceiverWord]
        split_ifs
        · rcases s.virtualOpened C c κ sender ids with _ | v
          · exact .inl rfl
          · exact .inr (.inr (.inr ⟨ids, v, rfl, (length_hcomQuery_payload_le i 0 ids).2⟩))
        · exact .inr (.inl rfl)
        · exact .inl rfl
      | commit _ _ | openLin _ => exact .inl rfl
    rw [(hr _).1]
    omega
  · have hq := length_backQuery_le_real sender bq
    have hopt : (encSilentOption encHComOutput (s.stepBackdoorWord C c κ sender bq).1).length ≤
        2 * (hcom2BackPort.query ⟨sender, bq⟩).length + 6 := by
      refine length_encHComOutput_query_le ?_
      cases bq with
      | queryCommit id =>
        dsimp only [ComAndSimWordState.stepBackdoorWord]
        split_ifs
        · exact .inr (.inr (.inl ⟨id, rfl, (length_encNat_le_hcom2BackPort_query sender id).1⟩))
        · exact .inr (.inl rfl)
        · exact .inl rfl
      | queryOpen ids =>
        dsimp only [ComAndSimWordState.stepBackdoorWord]
        rcases s.virtualOpened C c κ sender ids with _ | v
        · dsimp only
          split_ifs
          · exact .inr (.inl rfl)
          · exact .inl rfl
        · exact .inr (.inr (.inr ⟨ids, v, rfl,
            (length_encList_le_hcom2BackPort_query sender ids).1⟩))
      | deliverCommit _ | deliverOpen _ =>
        dsimp only [ComAndSimWordState.stepBackdoorWord]
        split_ifs <;> exact .inl rfl
      | abort => exact .inl rfl
    rw [(hr _).2]
    omega

private theorem growth_handle_backdoor (cap : ℕ → ℕ) (p : PPTParam 2) (sender : Fin 2)
    (bq : HComBackdoor) (s : ComAndSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted (.inr (.inr (.inr ⟨sender, bq⟩))) s))) :
    (comAndRealNetPort.reply y.1).length ≤
        slen y.2 + (2 * (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length + 16) ∧
      slen y.2 ≤ slen s + 48 * (hcom2BackPort.query ⟨sender, bq⟩).length +
        8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 80 := by
  have hbd : ∀ s1 bq' fwd, y ∈ OracleComp.support
      (low p.replyBound (simBackdoorStepWord p.corrupted (cap p.secParam) p.secParam
        s1 sender bq' fwd)) →
      (comAndRealNetPort.reply y.1).length ≤ slen y.2 +
          (2 * (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq'⟩)))).length + 16) ∧
        slen y.2 ≤ slen s1 + 16 * (hcom2BackPort.query ⟨sender, bq'⟩).length + 32 := by
    intro s1 bq' fwd h1
    dsimp only [simBackdoorStepWord] at h1
    obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp h1
    exact bounds_of_mem_low_pure hret ((length_reply_hcomStep_le p.corrupted (cap p.secParam)
        p.secParam sender s1).2 bq' |>.trans (Nat.le_add_left _ _))
      (growth_stepBackdoorWord p.corrupted (cap p.secParam) p.secParam s1 sender bq')
  have hsync := growth_syncSlot_and_open p.corrupted (cap p.secParam) p.secParam p.replyBound
    sender s hR
  dsimp only [comAndSimWordHandle] at hy
  cases bq with
  | abort => exact (hbd s .abort true hy).imp_right (·.trans (by omega))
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
    (comAndRealNetPort.reply y.1).length ≤
        slen y.2 + (2 * (comAndRealNetPort.query q).length + 16) ∧
      slen y.2 ≤ slen s + 48 * (comAndRealNetPort.query q).length +
        8 * (Nat.log2 (cap p.secParam) + 1) + 16 * R + 12 * p.secParam + 128 := by
  have hinl : (comAndRealNetPort.reply (.inl none)).length ≤ 16 := by decide
  have hnone : (comAndRealNetPort.reply (.inr (.inr (.inl none)))).length ≤ 16 := by decide
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
  · dsimp only [comAndSimWordHandle] at hy
    exact bounds_of_mem_low_pure hy (by omega) (by omega)
  · exact (growth_handle_net cap p nq s hR hy).imp (·.trans (by omega)) (·.trans (by omega))
  · dsimp only [comAndSimWordHandle] at hy
    by_cases hi : i ∉ p.corrupted
    · simp only [hi] at hy
      exact bounds_of_mem_low_pure hy (by omega) (by omega)
    · simp only [hi, ↓reduceIte] at hy
      have hq := length_partyQuery_le_real i cmd
      have hstep := length_encHCom2WordState_stepInput_le (i, cmd) s.simHCom
      have hr := (length_reply_hcomStep_le p.corrupted (cap p.secParam) p.secParam (1 - i) s).1 i
        cmd
      dsimp only at hstep
      cases cmd with
      | queryCommit _ | queryOpen _ => exact bounds_of_mem_low_pure hy (by omega) (by omega)
      | commit _ _ | openLin _ =>
        obtain ⟨-, -, hret⟩ := mem_low_bind_iff.mp hy
        refine bounds_of_mem_low_pure hret ?_ ?_
        · dsimp only [HCom2WordState.stepInput, HComWordState.stepSender]
          split_ifs <;> exact hnone.trans (by omega)
        rw [length_encComAndSimWordState, length_encComAndSimWordState]
        dsimp only
        omega
  · have hq := length_backQuery_le_real sender bq
    exact (growth_handle_backdoor cap p sender bq s hR hy).imp_right (·.trans (by omega))

private theorem exists_idealReplyBound :
    ∃ cR dR : ℕ, ∀ (lim : ℕ) (u : List Bool), u.length ≤ lim →
      (comAndIdealNetPort.reply (comAndIdealNetPort.replyDecoder.decode u)).length ≤
        cR * (lim + 1) ^ dR := by
  obtain ⟨gR, hgR_poly, hgR⟩ :=
    comAndIdealNetPort.replyDecoder.computableInPolyTime.polyBounded_length
  obtain ⟨cR, dR, hcR⟩ := polynomiallyBounded_iff_le.mp hgR_poly
  exact ⟨cR, dR, fun lim u hu => (hgR u).trans ((hcR u.length).trans
    (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR)))⟩

private theorem log2_le_length_encNat (n : ℕ) : Nat.log2 n ≤ (encNat n).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos n with h0 | _
  · simp [h0]
  · exact Nat.log2_le_size _

private noncomputable def comAndSimWordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (comAndSimWord cap)
      (WordInterface.net comAndIdealNetPort) (WordInterface.net comAndRealNetPort) :=
  let cR := Classical.choose exists_idealReplyBound
  let dR := Classical.choose (Classical.choose_spec exists_idealReplyBound)
  let rb (lim : ℕ) : ℕ := cR * (lim + 1) ^ dR
  have hinit : ComputableInPolyTime
      (fun p : PPTParam 2 => ComAndSimWordState.init (extCap cap p.secParam))
      encP encComAndSimWordState := by
    have hκb : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [encP])
    unfold encP
    realize_ppt [ComAndSimWordState.init, HCom2WordState.init, HComWordState.init, extCap]
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    48 * (comAndRealNetPort.query (comAndRealNetPort.queryDecoder.decode w)).length +
      8 * ((encNat (cap p.secParam)).length + 1) + 16 * rb p.replyBound + 12 * p.secParam + 128
  have hg_poly : PolyBounded (fun pair : PPTParam 2 × List Bool =>
      (encProd encP encBits pair).length) (fun pair => g pair.1 pair.2) := by
    have hq := comAndRealNetPort.queryDecoder.computableInPolyTime
    have hc := (hcap.comp (by realize_ppt [encP] : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd encP encBits) encUnary)).polyBounded_length
    dsimp only [g, rb]
    growth_poly [encP, hq, hc]
  { codec _ _ := WordCodec.ofDecoder comAndSimWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [comAndSimWord]
      simp only [map_pure]
      rfl
    handle := isOraclePPTOn_comAndSimWord_wordHandle hcap
    normalize := WordCodec.computable_normalize_ofDecoder comAndSimWordStateDecoder
    growth := g
    growth_poly := hg_poly
    preserve p req s _ hr := by
      simp only [wordHandle] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      change ComAndSimWordState at s
      change y ∈ OracleComp.support (low p.replyBound
        (comAndSimWordHandle cap p.secParam p.corrupted
          (comAndRealNetPort.queryDecoder.decode req.2)
          (comAndSimWordStateDecoder.decode (encComAndSimWordState s)))) at hy
      rw [comAndSimWordStateDecoder.decode_enc] at hy
      have hlog := log2_le_length_encNat (cap p.secParam)
      have hR := Classical.choose_spec (Classical.choose_spec exists_idealReplyBound) p.replyBound
      have hg := (growth_handle_all cap p (comAndRealNetPort.queryDecoder.decode req.2) s hR hy).2
      dsimp only [g, rb, cR, dR, slen] at hg ⊢
      omega }

/-- Uniform strict-PPT certificate for `comAndSimWord cap` over `comAndIdealNetPort` and
`comAndRealNetPort`, for any capacity function `cap` computable in polynomial time from unary `κ`
to binary `encNat`. -/
theorem comAndSimWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (comAndSimWord cap).IsPPT comAndIdealNetPort comAndRealNetPort :=
  ⟨comAndSimWordCertificate hcap⟩

/-- Composing `comAndSimWord cap` with any `SteadyAdversaryAdmissible` real-world adversary `A`
yields a uniform strict-PPT ideal-world adversary `compSim (comAndSimWord cap) A` over
`comAndIdealNetPort` and `control` via `PPTCertificate.isPPT_comp_of_steady`. -/
theorem isPPT_compSim_comAndSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : SteadyAdversaryAdmissible comAndRealNetPort control A) :
    (compSim (comAndSimWord cap) A).IsPPT comAndIdealNetPort control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  obtain ⟨cR, dR, hR⟩ := exists_idealReplyBound
  obtain ⟨gC, hgC_poly, hgC⟩ := hcap.polyBounded_length
  obtain ⟨cC, dC, hcC⟩ := polynomiallyBounded_iff_le.mp hgC_poly
  let K (p : PPTParam 2) : ℕ :=
    8 * (cC * (p.secParam + 1) ^ dC + 1) + 16 * (cR * (p.replyBound + 1) ^ dR) +
      12 * p.secParam + 144
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by
    unfold K
    realize_ppt
  refine a.isPPT_comp_of_steady (comAndSimWordCertificate hcap) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) K hK fun p q s y hy => ?_
  have hlog := log2_le_length_encNat (cap p.secParam)
  have hcapL : (encNat (cap p.secParam)).length ≤ cC * (p.secParam + 1) ^ dC := by
    simpa only [encUnary_apply, List.length_replicate] using
      (hgC p.secParam).trans (hcC (encUnary p.secParam).length)
  obtain ⟨hr, hg⟩ := growth_handle_all cap p q s (hR p.replyBound) hy
  have hmul : 50 * (comAndRealNetPort.query q).length ≤
      K p * (comAndRealNetPort.query q).length := by
    refine Nat.mul_le_mul_right _ ?_
    dsimp only [K]
    omega
  change (comAndRealNetPort.reply y.1).length ≤
      slen s + K p * ((comAndRealNetPort.query q).length + 1) ∧
    slen y.2 ≤ slen s + K p * ((comAndRealNetPort.query q).length + 1)
  rw [Nat.mul_add, Nat.mul_one]
  dsimp only [K] at hmul ⊢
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
