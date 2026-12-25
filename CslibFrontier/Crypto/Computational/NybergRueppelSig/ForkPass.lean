/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NybergRueppelSig.Scheme
public import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# One native pass of the Nyberg–Rueppel forking reduction

This module provides the strict-PPT native pass of the two-pass forking reduction for
Nyberg–Rueppel signatures with message recovery (`Scheme.lean`), together with its exact
equivalence to the typed simulated forking program `nrForkProgram`.

Unlike standard Fiat–Shamir signatures where the hash input commits to the message `(msg, t)`,
Nyberg–Rueppel hashes only the group point `K = s • g + r • pk`. Consequently a winning forgery on
a fresh message `msg ∉ log` can hit a point previously programmed by a signing call (`tag = 0`), in
which case the first pass already captures `(progR, progS)` and extracts the discrete logarithm
without a second pass (`case1 = true`); all other winning forgeries name a valid own hash query
position `index = j + 1` for the Bellare–Neven forking pass.

## Main definitions

* `NRForkEntry`, `NRForkState`, `NRForkBanks`, `NRForkPassInput`, `NRForkOut`: native structures
  encoded via `enc_structure`.
* `nrSimulatedSample`: strict-PPT simulated `(cWord, sWord)` sampler.
* `nrForkStep`, `nrForkRun`, `nrForkFinish`, `nrForkPass`: one native pass of the reduction.
* `NRTypedEntry`, `NRTypedState`, `nrForkHandler`, `nrForkFinishTyped`, `nrForkProgram`: the typed
  counterpart over `BitString width`.

## Main results

* `isPPTOn_nrSimulatedSample`, `isPPTOn_nrForkRun`, `isPPTOn_nrForkPass`: strict-PPT certificates.
* `eval_nrForkPass`: exact equality between `ProbComp.eval (nrForkPass ...)` and
  `nrForkRunWords` of `OracleComp.forkingAlgorithm` on `nrForkProgram`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### Native simulator sample and state structures -/

variable (F : PrimeOrderGroupFamily)

/-- Strict-PPT simulated sample `(cWord, sWord)` for one Nyberg–Rueppel signing query: a fresh
`width`-bit challenge `cWord` and an approximate uniform scalar `sWord = (s % F.order d).bits`. -/
noncomputable def nrSimulatedSample (n : ℕ) (d : F.Desc) (width : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let c ← BitString.sampleList width
  let s ← F.sampleExp n d
  return (c, (s % F.order d).bits)

/-- **The simulated signing sample is strict PPT** in `(n, d, width)`. -/
theorem isPPTOn_nrSimulatedSample :
    IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) (encProd encBits encBits)
      (fun p => F.nrSimulatedSample p.1 p.2.1 p.2.2) := by
  ppt [PrimeOrderGroupFamily.nrSimulatedSample]

/-- Output distribution of `nrSimulatedSample`: independent uniform `BitString width` challenge and
sampled scalar mapped modulo `F.order d`. -/
theorem eval_nrSimulatedSample (n : ℕ) (d : F.Desc) (width : ℕ) :
    ProbComp.eval (F.nrSimulatedSample n d width) =
      (PMF.uniformOfFintype (BitString width)).bind fun c =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun s =>
          (List.ofFn c, F.encScalar d s) := by
  simp only [nrSimulatedSample, ProbComp.eval_bind, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_pure, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1 with c : 1
  rw [← PMF.bind_pure_comp]
  congr 1 with s : 1
  simp only [Function.comp_apply, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ZMod.val_natCast]

/-- An entry of the oracle table of a native Nyberg–Rueppel forking pass. -/
structure NRForkEntry where
  /-- The hash point `encode (s • g + r • pk)`. -/
  point : List Bool
  /-- The challenge word at the point. -/
  challenge : List Bool
  /-- `0` if programmed by signing, `i + 1` for the pass's own hash query number `i`. -/
  tag : ℕ
  /-- The `r` word produced by a programmed signing call (`[]` for hash queries). -/
  rWord : List Bool
  /-- The `s` word produced by a programmed signing call (`[]` for hash queries). -/
  sWord : List Bool

/-- The encoding of an `NRForkEntry`. -/
enc_structure encNRForkEntry : NRForkEntry where
  point : encBits, challenge : encBits, tag : encUnary, rWord : encBits, sWord : encBits

/-- The state of a native Nyberg–Rueppel forking pass. -/
structure NRForkState where
  /-- The oracle table, newest entry first. -/
  table : List NRForkEntry
  /-- The signed messages, newest first. -/
  log : List (List Bool)
  /-- The number of the pass's own hash queries. -/
  count : ℕ
  /-- The number of handled calls, matching consumed transcripts. -/
  used : ℕ

/-- The encoding of an `NRForkState`. -/
enc_structure encNRForkState : NRForkState where
  table : (encList encNRForkEntry), log : (encList encBits), count : encUnary,
  used : encUnary

/-- The presampled values of one pass. -/
structure NRForkBanks where
  /-- Simulated pairs `(cWord, sWord)`, one consumed per call. -/
  transcripts : List (List Bool × List Bool)
  /-- Challenge answers, one consumed per own hash query. -/
  answers : List (List Bool)

/-- The encoding of `NRForkBanks`. -/
enc_structure encNRForkBanks : NRForkBanks where
  transcripts : (encList (encProd encBits encBits)), answers : (encList encBits)

/-- The input of one native Nyberg–Rueppel forking pass. -/
structure NRForkPassInput where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The admissible message bit width. -/
  msgWidth : ℕ
  /-- The public-key word given to the forger. -/
  publicKey : List Bool
  /-- The forger's saved coin tape. -/
  tape : List Bool
  /-- The presampled transcripts and answers. -/
  banks : NRForkBanks

/-- The encoding of `NRForkPassInput`. -/
enc_structure encNRForkPassInput : NRForkPassInput where
  secParam : encUnary, msgWidth : encUnary, publicKey : encBits,
  tape : encBits, banks : encNRForkBanks

/-- The output of one native Nyberg–Rueppel forking pass. -/
structure NRForkOut where
  /-- Fork query index `j + 1` when winning via an own hash query, else `0`. -/
  index : ℕ
  /-- Challenge word at the candidate's point. -/
  challenge : List Bool
  /-- Candidate `r` word. -/
  rWord : List Bool
  /-- Candidate `s` word. -/
  sWord : List Bool
  /-- `true` iff the candidate won by hitting a programmed signing entry (`tag = 0`). -/
  case1 : Bool
  /-- In `case1`, the programmed signing entry's `r` word. -/
  progR : List Bool
  /-- In `case1`, the programmed signing entry's `s` word. -/
  progS : List Bool

/-- The encoding of `NRForkOut`. -/
enc_structure encNRForkOut : NRForkOut where
  index : encUnary, challenge : encBits, rWord : encBits, sWord : encBits,
  case1 : encBool, progR : encBits, progS : encBits

/-! ### One native step and its polynomial-time certificate -/

/-- One call of the native Nyberg–Rueppel forking pass. -/
@[expose] def nrForkStep (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) (banks : NRForkBanks)
    (request : Bool × List Bool) (state : NRForkState) : List Bool × NRForkState :=
  let (hash, word) := request
  if hash then
    match state.table.find? (fun entry => entry.point == word) with
    | some entry => (entry.challenge, { state with used := state.used + 1 })
    | none =>
      match banks.answers[state.count]? with
      | some challenge =>
        (challenge, ⟨⟨word, challenge, state.count + 1, [], []⟩ :: state.table, state.log,
          state.count + 1, state.used + 1⟩)
      | none => ([], { state with used := state.used + 1 })
  else
    if word.length == msgWidth then
      let (cWord, sWord) := banks.transcripts.getD state.used ([], [])
      let rWord := ((ofBits word + ofBits cWord) % F.order d).bits
      let point := F.nrRecoverCommitBits (d, pk, rWord, sWord)
      (encProd encBits encBits (rWord, sWord),
        ⟨⟨point, cWord, 0, rWord, sWord⟩ :: state.table, word :: state.log,
          state.count, state.used + 1⟩)
    else
      (encProd encBits encBits ([], []),
        ⟨state.table, word :: state.log, state.count, state.used + 1⟩)

/-- Input tuple to the Nyberg–Rueppel native forking step transition. -/
abbrev NRStepInput :=
  (F.Desc × ℕ × List Bool × NRForkBanks) × (Bool × List Bool) × NRForkState

/-- Canonical prefix-free bit-string encoding of `NRStepInput`. -/
abbrev encNRStepInput : NRStepInput F ↪ List Bool :=
  encProd (encProd F.encDesc (encProd encUnary (encProd encBits encNRForkBanks)))
    (encProd (encProd encBool encBits) encNRForkState)

/-- The native Nyberg–Rueppel forking step is computable in polynomial time. -/
theorem computableInPolyTime_nrForkStep :
    ComputableInPolyTime
      (fun (x : (F.Desc × ℕ × List Bool × NRForkBanks) × (Bool × List Bool) × NRForkState) =>
        F.nrForkStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
      (encNRStepInput F) (encProd encBits encNRForkState) := by
  have hanswer := ComputableInPolyTime.getElem? (encA := encBits)
    (show ComputableInPolyTime (fun x : NRStepInput F => x.1.2.2.2.answers) (encNRStepInput F)
      (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun x : NRStepInput F => x.2.2.count) (encNRStepInput F)
      encUnary by fun_prop)
  unfold nrForkStep
  realize_ppt

/-! ### The native replay run and its strict-PPT certificate -/

/-- Run the guarded saved-coin replay against `nrForkStep` from the empty table. -/
noncomputable def nrForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (d : F.Desc) (input : NRForkPassInput) : ProbComp ((List Bool × List Bool) × NRForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun request state => pure (F.nrForkStep d input.msgWidth input.publicKey input.banks
        request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], 0, 0⟩

/-- Additive encoded-size bound for the programmed table entry pushed by a valid signing call. -/
private def mkNRProgEntry (x : (F.Desc × List Bool × List Bool) × (List Bool × List Bool)) :
    NRForkEntry :=
  let (d, pk, msg) := x.1
  let (cWord, sWord) := x.2
  let rWord := ((ofBits msg + ofBits cWord) % F.order d).bits
  ⟨F.nrRecoverCommitBits (d, pk, rWord, sWord), cWord, 0, rWord, sWord⟩

private theorem computableInPolyTime_mkNRProgEntry :
    ComputableInPolyTime (mkNRProgEntry F)
      (encProd (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits))
      encNRForkEntry := by
  unfold mkNRProgEntry
  realize_ppt

private theorem nrForkStep_sign_growth {eC eD : ℕ}
    (he : ∀ a, (encNRForkEntry (mkNRProgEntry F a)).length ≤
      eC * ((encProd (encProd F.encDesc (encProd encBits encBits))
        (encProd encBits encBits) a).length + 1) ^ eD)
    (d : F.Desc) (input : NRForkPassInput) (word : List Bool) (state : NRForkState) :
    (encNRForkState (F.nrForkStep d input.msgWidth input.publicKey input.banks
      (false, word) state).2).length ≤
      (encNRForkState state).length + (4 * eC * 7 ^ eD + 70) *
        ((encProd F.encDesc encNRForkPassInput (d, input)).length + word.length + 1) ^
          max eD 1 := by
  obtain ⟨table, log, count, used⟩ := state
  set N := (encProd F.encDesc encNRForkPassInput (d, input)).length + word.length + 1
  have hNpos : 1 ≤ N := by dsimp [N]; omega
  have hpowN : N ≤ N ^ max eD 1 := Nat.le_self_pow (by omega) N
  have hbase : (encNRForkBanks input.banks).length + (F.encDesc d).length +
      input.publicKey.length ≤ N := by dsimp [N]; enc_len [encNRForkPassInput_apply]
  have htrs : (encList (encProd encBits encBits) input.banks.transcripts).length ≤
      (encNRForkBanks input.banks).length := by enc_len [encNRForkBanks_apply]
  have hw : word.length ≤ N := by dsimp [N]; omega
  have h1 : 1 ≤ N ^ max eD 1 := le_trans hNpos hpowN
  by_cases hlen : word.length == input.msgWidth
  · have hmem : (encProd encBits encBits (input.banks.transcripts.getD used ([], []))).length ≤
        (encList (encProd encBits encBits) input.banks.transcripts).length + 2 := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : input.banks.transcripts[used]? with
      | none => simp
      | some tr =>
        have := length_le_encList_of_mem (encProd encBits encBits) (List.mem_of_getElem? hget)
        simp only [Option.getD_some]; omega
    have hlenIn : (encProd (encProd F.encDesc (encProd encBits encBits)) (encProd encBits encBits)
        ((d, input.publicKey, word), input.banks.transcripts.getD used ([], []))).length + 1 ≤
        7 * N := by dsimp [N] at hmem htrs hbase ⊢; enc_len at hmem htrs hbase ⊢
    have hent' : (encNRForkEntry (mkNRProgEntry F ((d, input.publicKey, word),
        input.banks.transcripts.getD used ([], [])))).length ≤ eC * (7 ^ eD * N ^ max eD 1) :=
      (he _).trans <| by
        calc _ ≤ eC * (7 * N) ^ eD := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlenIn eD)
          _ = eC * (7 ^ eD * N ^ eD) := by rw [Nat.mul_pow]
          _ ≤ eC * (7 ^ eD * N ^ max eD 1) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right hNpos (le_max_left _ _)))
    have hstep : (encNRForkState (F.nrForkStep d input.msgWidth input.publicKey input.banks
        (false, word) ⟨table, log, count, used⟩).2).length ≤
        (encNRForkState ⟨table, log, count, used⟩).length +
          4 * (encNRForkEntry (mkNRProgEntry F ((d, input.publicKey, word),
            input.banks.transcripts.getD used ([], [])))).length + 4 * word.length + 7 := by
      simp only [nrForkStep, Bool.false_eq_true, ite_false, hlen, ite_true]
      dsimp only [mkNRProgEntry]; enc_len [encNRForkState_apply]
    have hmul : 4 * (eC * (7 ^ eD * N ^ max eD 1)) + (4 * word.length + 7) ≤
        (4 * eC * 7 ^ eD + 70) * N ^ max eD 1 := by
      have hlin : 4 * word.length + 7 ≤ 70 * N ^ max eD 1 := by
        have := hw.trans hpowN; omega
      have ha : 4 * (eC * (7 ^ eD * N ^ max eD 1)) = (4 * eC * 7 ^ eD) * N ^ max eD 1 := by ring
      rw [ha, Nat.add_mul]; exact Nat.add_le_add_left hlin _
    simp only [nrForkStep, Bool.false_eq_true, ite_false, hlen, ite_true] at hstep ⊢
    dsimp only [mkNRProgEntry] at hent' hstep; omega
  · have hstep : (encNRForkState (F.nrForkStep d input.msgWidth input.publicKey input.banks
        (false, word) ⟨table, log, count, used⟩).2).length ≤
        (encNRForkState ⟨table, log, count, used⟩).length + 4 * word.length + 4 := by
      simp only [nrForkStep, Bool.false_eq_true, ite_false, hlen]; enc_len [encNRForkState_apply]
    have hlin : 4 * word.length + 4 ≤ (4 * eC * 7 ^ eD + 70) * N ^ max eD 1 := by
      have h40 : 4 * word.length + 4 ≤ 70 * N ^ max eD 1 := by have := hw.trans hpowN; omega
      exact h40.trans (by rw [Nat.add_mul]; exact Nat.le_add_left _ _)
    simp only [nrForkStep, Bool.false_eq_true, ite_false, hlen] at hstep ⊢; omega

private theorem nrForkStep_ro_growth
    (d : F.Desc) (input : NRForkPassInput) (word : List Bool) (state : NRForkState) :
    (encNRForkState (F.nrForkStep d input.msgWidth input.publicKey input.banks
      (true, word) state).2).length ≤
      (encNRForkState state).length + 70 *
        ((encProd F.encDesc encNRForkPassInput (d, input)).length + word.length + 1) := by
  obtain ⟨table, log, count, used⟩ := state
  set N := (encProd F.encDesc encNRForkPassInput (d, input)).length + word.length + 1
  have hNpos : 1 ≤ N := by dsimp [N]; omega
  simp only [nrForkStep, ite_true]
  cases hfind : table.find? (fun entry => entry.point == word) with
  | some _ =>
    dsimp only
    have hstep : (encNRForkState ⟨table, log, count, used + 1⟩).length ≤
        (encNRForkState ⟨table, log, count, used⟩).length + 2 := by
      enc_len [encNRForkState_apply]
    omega
  | none =>
    cases hget : input.banks.answers[count]? with
    | none =>
      dsimp only
      have hstep : (encNRForkState ⟨table, log, count, used + 1⟩).length ≤
          (encNRForkState ⟨table, log, count, used⟩).length + 2 := by
        enc_len [encNRForkState_apply]
      omega
    | some ch =>
      dsimp only
      have hch := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hch
      have hcount : count < input.banks.answers.length := (List.getElem?_eq_some_iff.mp hget).1
      have hlenAns := length_le_length_encList encBits input.banks.answers
      have hansN : (encList encBits input.banks.answers).length ≤ N := by
        dsimp [N]; enc_len [encNRForkPassInput_apply, encNRForkBanks_apply]
      have hstep : (encNRForkState ⟨⟨word, ch, count + 1, [], []⟩ :: table, log,
          count + 1, used + 1⟩).length ≤
          (encNRForkState ⟨table, log, count, used⟩).length +
            8 * word.length + 8 * ch.length + 10 * (count + 1) + 32 := by
        enc_len [encNRForkState_apply, encNRForkEntry_apply]
      have hbound : word.length + ch.length + (count + 1) ≤ 3 * N := by
        dsimp [N] at hansN ⊢; omega
      omega

/-- Polynomial additive growth of `NRForkState` under one step of `nrForkStep`. -/
theorem nrForkStep_state_growth :
    ∃ (C D : ℕ), ∀ (d : F.Desc) (input : NRForkPassInput) (request : Bool × List Bool)
      (state : NRForkState),
      (encNRForkState (F.nrForkStep d input.msgWidth input.publicKey input.banks
        request state).2).length ≤
        (encNRForkState state).length +
          C * ((encProd F.encDesc encNRForkPassInput (d, input)).length +
            request.2.length + 1) ^ D := by
  obtain ⟨eC, eD, he⟩ := (computableInPolyTime_mkNRProgEntry F).polyBounded_length.exists_le
  refine ⟨4 * eC * 7 ^ eD + 70, max eD 1, fun d input ⟨hash, word⟩ state => ?_⟩
  cases hash with
  | false => exact nrForkStep_sign_growth F he d input word state
  | true =>
    refine (nrForkStep_ro_growth F d input word state).trans (Nat.add_le_add_left ?_ _)
    set N := (encProd F.encDesc encNRForkPassInput (d, input)).length + word.length + 1
    have hpowN : N ≤ N ^ max eD 1 := Nat.le_self_pow (by omega) N
    calc 70 * N ≤ 70 * N ^ max eD 1 := Nat.mul_le_mul_left 70 hpowN
      _ ≤ (4 * eC * 7 ^ eD + 70) * N ^ max eD 1 := by
          rw [Nat.add_mul]; exact Nat.le_add_left _ _

/-- **The native forking run is strict PPT** in `(d, input)`. -/
theorem isPPTOn_nrForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encNRForkPassInput)
      (encProd (encProd encBits encBits) encNRForkState)
      (fun (d, input) => F.nrForkRun machine c e keyC keyD d input) := by
  obtain ⟨gC, gD, hgrowthStep⟩ := nrForkStep_state_growth F
  have hhandler : IsPPTOn
      (encHandlerCall (encProd F.encDesc encNRForkPassInput) encBool encNRForkState)
      (encProd encBits encNRForkState)
      (fun p : (F.Desc × NRForkPassInput) × (Bool × List Bool) × NRForkState =>
        (pure (F.nrForkStep p.1.1 p.1.2.msgWidth p.1.2.publicKey p.1.2.banks p.2.1 p.2.2) :
          ProbComp (List Bool × NRForkState))) :=
    ((computableInPolyTime_nrForkStep F).comp
      (show ComputableInPolyTime
        (fun x : (F.Desc × NRForkPassInput) × (Bool × List Bool) × NRForkState =>
          ((x.1.1, x.1.2.msgWidth, x.1.2.publicKey, x.1.2.banks), x.2.1, x.2.2))
        (encHandlerCall (encProd F.encDesc encNRForkPassInput) encBool encNRForkState)
        (encNRStepInput F) by fun_prop)).isPPTOn
  refine (isOraclePPTOn_savedWordReplay machine c e keyC
    keyD).run_interpret_preprocess_of_bounded_growth
    (input := encProd F.encDesc encNRForkPassInput) (operationEncoding := encBool)
    (stateEncoding := encNRForkState)
    (handler := fun caller req state =>
      pure (F.nrForkStep caller.1 caller.2.msgWidth caller.2.publicKey caller.2.banks req state))
    (prepare := fun caller : F.Desc × NRForkPassInput =>
      (caller.2.secParam, caller.2.publicKey, caller.2.tape))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : NRForkState))
    (growth := fun caller word =>
      gC * ((encProd F.encDesc encNRForkPassInput caller).length + word.length + 1) ^ gD)
    (by fun_prop) hhandler (ComputableInPolyTime.const _) (fun _ _ => True) (fun _ => trivial)
    (⟨fun n => gC * (n + 1) ^ gD, by fun_prop, fun ⟨caller, word⟩ =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) gD)⟩)
    ?_
  rintro ⟨d, input⟩ req state _ result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  exact ⟨trivial, hgrowthStep d input req state⟩

/-! ### The final check and complete native pass -/

/-- The final check of a native Nyberg–Rueppel forking pass. -/
@[expose] def nrForkFinish (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    (answers : List (List Bool)) (out : (List Bool × List Bool) × NRForkState) : NRForkOut :=
  let ((msg, sig), state) := out
  let rs := nrDecodeSigPair sig
  let okSig := F.isScalarWord d rs.1 && F.isScalarWord d rs.2
  let point := F.nrRecoverCommitBits (d, pk, rs.1, rs.2)
  match state.table.find? (fun entry => entry.point == point) with
  | some entry =>
    let won := okSig && F.nrSigVerifyBits (d, msgWidth, msg, rs.1, entry.challenge) &&
      !state.log.contains msg
    if entry.tag == 0 then
      ⟨0, entry.challenge, rs.1, rs.2, won,
        if won then entry.rWord else [], if won then entry.sWord else []⟩
    else
      let idx := if won && 0 < entry.tag && entry.tag ≤ answers.length &&
        entry.tag ≤ state.count then entry.tag else 0
      ⟨idx, entry.challenge, rs.1, rs.2, false, [], []⟩
  | none =>
    let challenge := answers.getD state.count []
    let tag := state.count + 1
    let won := okSig && F.nrSigVerifyBits (d, msgWidth, msg, rs.1, challenge) &&
      !state.log.contains msg
    let idx := if won && tag ≤ answers.length then tag else 0
    ⟨idx, challenge, rs.1, rs.2, false, [], []⟩

/-- Input tuple to the Nyberg–Rueppel native forking finalization helper. -/
abbrev NRFinishInput (F : PrimeOrderGroupFamily) :=
  (F.Desc × ℕ × List Bool × List (List Bool)) × ((List Bool × List Bool) × NRForkState)

/-- Canonical prefix-free bit-string encoding of `NRFinishInput`. -/
abbrev encNRFinishInput : NRFinishInput F ↪ List Bool :=
  encProd (encProd F.encDesc (encProd encUnary (encProd encBits (encList encBits))))
    (encProd (encProd encBits encBits) encNRForkState)

/-- The final check of a native Nyberg–Rueppel pass is computable in polynomial time. -/
theorem computableInPolyTime_nrForkFinish :
    ComputableInPolyTime (fun x : NRFinishInput F =>
        F.nrForkFinish x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
      (encNRFinishInput F) encNRForkOut := by
  unfold nrForkFinish
  realize_ppt

/-- **One native pass of the Nyberg–Rueppel forking reduction**. -/
noncomputable def nrForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (d : F.Desc) (input : NRForkPassInput) : ProbComp NRForkOut :=
  F.nrForkFinish d input.msgWidth input.publicKey input.banks.answers <$>
    F.nrForkRun machine c e keyC keyD d input

/-- **One native pass is strict PPT** in `(d, input)`. -/
theorem isPPTOn_nrForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encNRForkPassInput) encNRForkOut
      (fun (d, input) => F.nrForkPass machine c e keyC keyD d input) := by
  have hprep : ComputableInPolyTime
      (fun p : (F.Desc × NRForkPassInput) × ((List Bool × List Bool) × NRForkState) =>
        ((p.1.1, p.1.2.msgWidth, p.1.2.publicKey, p.1.2.banks.answers), p.2))
      (encProd (encProd F.encDesc encNRForkPassInput)
        (encProd (encProd encBits encBits) encNRForkState))
      (encNRFinishInput F) := by fun_prop
  exact ((F.isPPTOn_nrForkRun machine c e keyC keyD).map_with
    ((computableInPolyTime_nrForkFinish F).comp hprep)).congr fun _ => rfl

/-! ### Typed forking program and exact agreement -/

/-- A typed entry of the simulated Nyberg–Rueppel oracle table. -/
structure NRTypedEntry (width : ℕ) where
  /-- The hash point. -/
  point : List Bool
  /-- The `width`-bit challenge. -/
  challenge : BitString width
  /-- `none` if programmed by signing; `some j` for own hash query `j`. -/
  pos : Option ℕ
  /-- The `r` word produced by a programmed signing call (`[]` for hash queries). -/
  rWord : List Bool
  /-- The `s` word produced by a programmed signing call (`[]` for hash queries). -/
  sWord : List Bool

/-- The typed state of the simulated Nyberg–Rueppel reduction. -/
structure NRTypedState (width : ℕ) where
  /-- The oracle table, newest entry first. -/
  table : List (NRTypedEntry width)
  /-- The signed messages, newest first. -/
  log : List (List Bool)
  /-- The number of own hash queries made so far. -/
  count : ℕ
  /-- Remaining presampled `(challenge, sWord)` pairs. -/
  samples : List (BitString width × List Bool)

/-- The typed outcome of the final check of `nrForkProgram`. -/
structure NRTypedOutcome (width : ℕ) where
  /-- Whether the forgery accepted and its message was never signed. -/
  won : Bool
  /-- The forged message. -/
  msg : List Bool
  /-- The candidate `r` word. -/
  rWord : List Bool
  /-- The candidate `s` word. -/
  sWord : List Bool
  /-- The challenge at the candidate's point. -/
  challenge : BitString width
  /-- `true` iff the candidate won by hitting a programmed signing entry (`pos = none`). -/
  case1 : Bool
  /-- In `case1`, the programmed signing entry's `r` word. -/
  progR : List Bool
  /-- In `case1`, the programmed signing entry's `s` word. -/
  progS : List Bool

/-- Simulated signing/hashing handler for the typed Nyberg–Rueppel reduction. -/
@[expose] def nrForkHandler (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (fallback : BitString width × List Bool) :
    (q : List Bool ⊕ List Bool) →
      StateT (NRTypedState width) (OracleComp (fun _ : List Bool => BitString width))
        (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString width) q)
  | .inl msg => fun st =>
    if msg.length == msgWidth then
      let (c, sWord) := st.samples.headD fallback
      let rWord := ((ofBits msg + ofBits (List.ofFn c)) % F.order d).bits
      let point := F.nrRecoverCommitBits (d, pk, rWord, sWord)
      pure ((rWord, sWord),
        ⟨⟨point, c, none, rWord, sWord⟩ :: st.table, msg :: st.log, st.count, st.samples.tail⟩)
    else
      pure (([], []), ⟨st.table, msg :: st.log, st.count, st.samples.tail⟩)
  | .inr word => fun st =>
    match st.table.find? (fun entry => entry.point == word) with
    | some entry => pure (entry.challenge, { st with samples := st.samples.tail })
    | none => (fun c => (c, ⟨⟨word, c, some st.count, [], []⟩ :: st.table, st.log,
        st.count + 1, st.samples.tail⟩)) <$> OracleComp.query word

/-- Typed final check for Nyberg–Rueppel: returns `(position, outcome)` where `position = some j`
only when winning via an own hash query `j`, and `outcome.case1 = true` when winning via a
programmed signing entry. -/
@[expose] def nrForkFinishTyped (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (cand : (List Bool × (List Bool × List Bool)) × NRTypedState width) :
    OracleComp (fun _ : List Bool => BitString width) (Option ℕ × NRTypedOutcome width) :=
  let ((msg, rs), st) := cand
  let okSig := F.isScalarWord d rs.1 && F.isScalarWord d rs.2
  let point := F.nrRecoverCommitBits (d, pk, rs.1, rs.2)
  match st.table.find? (fun entry => entry.point == point) with
  | some entry =>
    let won := okSig && F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn entry.challenge) &&
      !st.log.contains msg
    match entry.pos with
    | none => pure (none, ⟨won, msg, rs.1, rs.2, entry.challenge, won,
        if won then entry.rWord else [], if won then entry.sWord else []⟩)
    | some j => pure (if won then some j else none,
        ⟨won, msg, rs.1, rs.2, entry.challenge, false, [], []⟩)
  | none =>
    (fun c =>
      let won := okSig && F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) &&
        !st.log.contains msg
      (if won then some st.count else none, ⟨won, msg, rs.1, rs.2, c, false, [], []⟩)) <$>
      OracleComp.query point

/-- The typed simulated forking program for Nyberg–Rueppel. -/
@[expose] def nrForkProgram (d : F.Desc) (msgWidth : ℕ) {width : ℕ}
    (fallback : BitString width × List Bool)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width)) :
    F.Carrier d × A.Coins × List (BitString width × List Bool) →
    OracleComp (fun _ : List Bool => BitString width) (Option ℕ × NRTypedOutcome width)
  | (pk, coins, roTape) =>
    (interpret (F.nrForkHandler d msgWidth (F.encode d pk) fallback)
      (A.forge pk coins)).run ⟨[], [], 0, roTape⟩ >>=
      F.nrForkFinishTyped d msgWidth (F.encode d pk)

/-- `nrForkProgram` asks at most one hash query per hash call of `A`, plus at most one in
`nrForkFinishTyped`. -/
theorem isQueryBounded_nrForkProgram (d : F.Desc) (msgWidth : ℕ) {width : ℕ}
    (fallback : BitString width × List Bool)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (s : F.Carrier d × A.Coins × List (BitString width × List Bool)) :
    (F.nrForkProgram d msgWidth fallback A s).IsQueryBounded (Qro + 1) := by
  rcases s with ⟨pk, coins, roTape⟩
  have hstep : ∀ (q : List Bool ⊕ List Bool) (st : NRTypedState width),
      IsQueryBounded ((F.nrForkHandler d msgWidth (F.encode d pk) fallback q).run st)
        (hashCost q)
    | .inl msg, st => by
      dsimp only [nrForkHandler, StateT.run]
      split_ifs <;> exact .pure _ _
    | .inr word, st => by
      dsimp only [nrForkHandler, StateT.run]
      cases st.table.find? (fun entry => entry.point == word) <;>
        [exact .liftBind _ _ 0 fun _ => .pure _ 0; exact .pure _ _]
  refine ((hA pk coins).2.run_interpret hstep ⟨[], [], 0, roTape⟩).bind fun ⟨⟨msg, rs⟩, st⟩ => ?_
  cases hl : st.table.find? (fun entry =>
      entry.point == F.nrRecoverCommitBits (d, F.encode d pk, rs.1, rs.2)) with
  | some entry =>
    simp only [nrForkFinishTyped, hl]
    cases entry.pos <;> exact .pure _ _
  | none =>
    simp only [nrForkFinishTyped, hl]
    exact .liftBind _ _ 0 fun _ => .pure _ 0

/-- Native fork output extracted from a run of `OracleComp.forkingAlgorithm` on `nrForkProgram`. -/
@[expose] def nrForkRunWords {q width : ℕ} :
    Option (Fin q) × ((Option ℕ × NRTypedOutcome width) × List (List Bool)) → NRForkOut
  | (index, (_, out), _) =>
    ⟨index.elim 0 (·.val + 1), List.ofFn out.challenge, out.rWord, out.sWord, out.case1,
      out.progR, out.progS⟩

private def nrNativeEntry {width : ℕ} : NRTypedEntry width → NRForkEntry
  | ⟨pt, c, pos, rW, sW⟩ => ⟨pt, List.ofFn c, forkPositionTag pos, rW, sW⟩

private def nrNativeState {width : ℕ} (st : NRTypedState width) (used : ℕ) : NRForkState :=
  ⟨st.table.map nrNativeEntry, st.log, st.count, used⟩

/-- Erase a typed `BitString width × List Bool` presample entry to raw word lists. -/
@[expose] def nrTypedSampleWords {width : ℕ} (p : BitString width × List Bool) :
    List Bool × List Bool :=
  (List.ofFn p.1, p.2)

/-- Raw-word step wrapping `nrForkHandler` with signature bit-decoding and challenge encoding. -/
@[expose] noncomputable def nrTypedRawStep (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    {width : ℕ} (fallback : BitString width × List Bool) (request : Bool × List Bool) :
    StateT (NRTypedState width) (OracleComp (fun _ : List Bool => BitString width))
      (List Bool) :=
  interpret (F.nrForkHandler d msgWidth pk fallback)
    (interpret (sumHandler
      (fun msg => encProd encBits encBits <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool × List Bool) (BitString width)) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool × List Bool) (BitString width)) (Sum.inr word)))
      (wordQuery (encBitString width) request.1 request.2))

private theorem nrFind?_nativeTable {width : ℕ} (table : List (NRTypedEntry width))
    (word : List Bool) :
    (table.map nrNativeEntry).find? (fun entry => entry.point == word) =
      (table.find? (fun entry => entry.point == word)).map nrNativeEntry := by
  induction table with
  | nil => rfl
  | cons e t ih =>
    by_cases he : e.point == word
    · simp [nrNativeEntry, he]
    · simp [nrNativeEntry, he, ih]

private theorem nrForkStep_nativeState (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (fallback : BitString width × List Bool) (trs : List (BitString width × List Bool))
    (answers : List (BitString width)) (default : BitString width)
    (st : NRTypedState width) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let run := runWithAnswers default
      ((nrTypedRawStep F d msgWidth pk fallback request).run st) (answers.drop st.count)
    F.nrForkStep d msgWidth pk ⟨trs.map nrTypedSampleWords, answers.map List.ofFn⟩ request
        (nrNativeState st used) =
      (run.1.1, nrNativeState run.1.2 (used + 1)) ∧ run.1.2.samples = trs.drop (used + 1) ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  have htr : trs[used]? = some trs[used] := List.getElem?_eq_getElem hused
  have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
  obtain ⟨op, word⟩ := request
  cases op with
  | false =>
    have hraw : nrTypedRawStep F d msgWidth pk fallback (false, word) =
        wordTypedRawStep (F.nrForkHandler d msgWidth pk fallback)
          (encProd encBits encBits) (false, word) := rfl
    rw [hraw, wordTypedRawStep_false, StateT.run_map, OracleComp.runWithAnswers_map]
    by_cases hm : word.length == msgWidth
    · simp only [nrForkHandler, hm, ite_true, StateT.run, runWithAnswers_pure, hsamples,
        List.headD_eq_head?_getD, List.head?_drop, htr, Option.getD_some, List.tail_drop,
        nrForkStep, Bool.false_eq_true, ite_false, nrNativeState, List.getD_eq_getElem?_getD,
        List.getElem?_map, Option.map_some, nrTypedSampleWords, List.map_cons, nrNativeEntry,
        forkPositionTag, List.length_nil, Nat.add_zero, Nat.zero_le, and_self]
    · simp only [nrForkHandler, hm, Bool.false_eq_true, ite_false, StateT.run,
        runWithAnswers_pure, htail, nrForkStep, nrNativeState, List.length_nil, Nat.add_zero,
        Nat.zero_le, and_self]
  | true =>
    have hraw : nrTypedRawStep F d msgWidth pk fallback (true, word) =
        wordTypedRawStep (F.nrForkHandler d msgWidth pk fallback)
          (encProd encBits encBits) (true, word) := rfl
    rw [hraw, wordTypedRawStep_true, StateT.run_map, OracleComp.runWithAnswers_map]
    cases hlookup : st.table.find? (fun entry => entry.point == word) with
    | some entry =>
      simp only [nrForkHandler, StateT.run, hlookup, runWithAnswers_pure, nrForkStep, ite_true,
        nrNativeState, nrFind?_nativeTable, Option.map_some, nrNativeEntry, htail, List.length_nil,
        Nat.add_zero, Nat.zero_le, and_self]
    | none =>
      simp only [nrForkHandler, StateT.run, hlookup, runWithAnswers_map_query,
        List.headD_eq_head?_getD, List.head?_drop, nrForkStep, ite_true, nrNativeState,
        nrFind?_nativeTable, Option.map_none, List.getElem?_map,
        List.getElem?_eq_getElem hcount, Option.map_some, Option.getD_some, List.map_cons,
        nrNativeEntry, forkPositionTag, htail, List.length_singleton, le_refl, and_self]

/-- Native pure step handler lifting `nrForkStep` into `StateT NRForkState ProbComp`. -/
abbrev nrNativeHandler (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    (banks : NRForkBanks) (request : Bool × List Bool) :
    StateT NRForkState ProbComp (List Bool) :=
  fun state => pure (F.nrForkStep d msgWidth pk banks request state)

private theorem nrForkFinish_nativeState (d : F.Desc) (msgWidth : ℕ) {width : ℕ}
    (y : F.Carrier d) (answers : List (BitString width)) (default : BitString width)
    (msg sig : List Bool) (st : NRTypedState width) (used : ℕ) (queries : List (List Bool))
    (hcount : st.count = queries.length) (hlt : st.count < answers.length) :
    let fin := OracleComp.runWithAnswers default
      (F.nrForkFinishTyped d msgWidth (F.encode d y)
        ((msg, nrDecodeSigPair sig), st))
      (answers.drop queries.length)
    F.nrForkFinish d msgWidth (F.encode d y) (answers.map List.ofFn)
        ((msg, sig), nrNativeState st used) =
      nrForkRunWords (OracleComp.validIndex answers.length (queries ++ fin.2).length fin.1.1,
        fin) := by
  have hidx (q count j : ℕ) (won : Bool) :
      (OracleComp.validIndex q count (if won = true then some j else none)).elim 0 (·.val + 1) =
        if (won && 0 < j + 1 && j + 1 ≤ q && j + 1 ≤ count) = true then j + 1 else 0 := by
    have h := forkIndexCode_validIndex q count j won
    cases hvi : OracleComp.validIndex q count (if won = true then some j else none) <;>
      simpa only [hvi, forkIndexCode, Option.elim_none, Option.elim_some] using h
  generalize hrs : nrDecodeSigPair sig = rs
  have hfind := nrFind?_nativeTable st.table (F.nrRecoverCommitBits (d, F.encode d y, rs.1, rs.2))
  simp only [nrForkFinish, hrs, nrNativeState]
  cases hlookup : st.table.find? (fun entry =>
      entry.point == F.nrRecoverCommitBits (d, F.encode d y, rs.1, rs.2)) with
  | some entry =>
    rw [hlookup] at hfind
    obtain ⟨pt, ch, pos, rW, sW⟩ := entry
    simp only [hfind, Option.map_some, nrForkFinishTyped, hlookup]
    cases pos with
    | none =>
      simp [forkPositionTag, nrNativeEntry, nrForkRunWords, OracleComp.validIndex,
        OracleComp.runWithAnswers_pure]
    | some j =>
      simp only [nrNativeEntry, forkPositionTag, OracleComp.runWithAnswers_pure,
        List.append_nil, nrForkRunWords, List.length_map, ← hcount, hidx]
      rfl
  | none =>
    rw [hlookup] at hfind
    have hanswer : answers[st.count]? = some answers[st.count] := List.getElem?_eq_getElem hlt
    simp only [hfind, Option.map_none, List.getD_eq_getElem?_getD, List.getElem?_map, hanswer,
      Option.map_some, Option.getD_some, nrForkFinishTyped, hlookup,
      OracleComp.runWithAnswers_map_query, List.headD_eq_head?_getD, List.head?_drop,
      ← hcount, nrForkRunWords, List.length_map, List.length_append, List.length_singleton, hidx]
    simp

/-- **One native pass of an arbitrary raw-word Nyberg–Rueppel program agrees with
`forkingAlgorithm`**. -/
theorem eval_nrForkPass_of_raw (d : F.Desc) (msgWidth : ℕ) {width Q : ℕ}
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (y : F.Carrier d) (coins : A.Coins)
    (trs : List (BitString width × List Bool)) (htrs : Q ≤ trs.length)
    (answers : Fin (Q + 1) → BitString width)
    (default : BitString width) (fallback : BitString width × List Bool)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : rawProg.IsQueryBounded Q)
    (hforge : ∀ st,
      (interpret (F.nrForkHandler d msgWidth (F.encode d y) fallback) (A.forge y coins)).run st =
        Prod.map (Prod.map id nrDecodeSigPair) id <$>
          (interpret (nrTypedRawStep F d msgWidth (F.encode d y) fallback) rawProg).run st) :
    ProbComp.eval (F.nrForkFinish d msgWidth (F.encode d y) ((List.ofFn answers).map List.ofFn) <$>
        (OracleComp.interpret
          (nrNativeHandler F d msgWidth (F.encode d y)
            ⟨trs.map nrTypedSampleWords, (List.ofFn answers).map List.ofFn⟩)
          rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (nrForkRunWords (OracleComp.forkingAlgorithm default (Q + 1)
        (F.nrForkProgram d msgWidth fallback A) (y, coins, trs) answers)) := by
  simpa only [OracleComp.forkingAlgorithm, nrForkProgram, OracleComp.forkNamedPosition,
    OracleComp.runWithAnswersOutput, nrNativeHandler, forkStateHandler] using
    eval_forkPass_gen nrNativeState NRTypedState.samples NRTypedState.count
      trs ⟨[], [], 0, trs⟩ ⟨[], [], 0, 0⟩ rfl rfl rfl htrs
      ((interpret (F.nrForkHandler d msgWidth (F.encode d y) fallback) (A.forge y coins)).run
        ⟨[], [], 0, trs⟩)
      (F.nrForkFinishTyped d msgWidth (F.encode d y))
      (Prod.map id nrDecodeSigPair)
      (F.nrForkStep d msgWidth (F.encode d y)
        ⟨trs.map nrTypedSampleWords, (List.ofFn answers).map List.ofFn⟩)
      (nrTypedRawStep F d msgWidth (F.encode d y) fallback)
      (F.nrForkFinish d msgWidth (F.encode d y) ((List.ofFn answers).map List.ofFn))
      (fun r => nrForkRunWords (OracleComp.validIndex (Q + 1) r.2.length r.1.1, r))
      (List.ofFn answers) (List.length_ofFn.symm ▸ Nat.le_succ Q) default rawProg hR
      (nrForkStep_nativeState F d msgWidth (F.encode d y) fallback trs (List.ofFn answers) default)
      (hforge ⟨[], [], 0, trs⟩)
      fun ⟨msg, sig⟩ st used queries hcount hlen => by
        have hfin := nrForkFinish_nativeState F d msgWidth y (List.ofFn answers) default msg sig st
          used queries hcount (List.length_ofFn.symm ▸ Nat.lt_succ_of_le (hcount ▸ hlen))
        rw [List.length_ofFn] at hfin
        simpa only [nrForkRunWords, Prod.map, id] using hfin

/-- **One native Nyberg–Rueppel pass agrees exactly with `forkingAlgorithm` on `nrForkProgram`**. -/
theorem eval_nrForkPass {width k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n msgWidth : ℕ)
    (d : F.Desc) (y : F.Carrier d) (coins : List Bool)
    (trs : List (BitString width × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString width)
    (default : BitString width) (fallback : BitString width × List Bool) :
    ProbComp.eval (F.nrForkPass machine c e keyC keyD d
        ⟨n, msgWidth, F.encode d y, coins,
          ⟨trs.map nrTypedSampleWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (nrForkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (F.nrForkProgram d msgWidth fallback
          (F.nrDecodedForger d
            (savedCoinForger machine (encBitString width) c e keyC keyD n)))
        (y, coins, trs) answers)) := by
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n (F.encode d y) coins
  simpa only [nrForkPass, nrForkRun, interpret_sumHandler_savedWordReplay] using
    eval_nrForkPass_of_raw F d msgWidth
      (F.nrDecodedForger d (savedCoinForger machine (encBitString width) c e keyC keyD n))
      y coins trs htrs answers default fallback
      (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, F.encode d y, coins))
      hR (run_interpret_wordTypedRawStep_savedWordReplay
        (F.nrForkHandler d msgWidth (F.encode d y) fallback) (encProd encBits encBits)
        nrDecodeSigPair machine c e keyC keyD n (F.encode d y) coins)

end Cslib.Crypto.PrimeOrderGroupFamily
