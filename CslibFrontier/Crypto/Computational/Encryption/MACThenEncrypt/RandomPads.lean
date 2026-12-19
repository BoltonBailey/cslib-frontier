/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt
public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.Init
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# MAC-then-encrypt over the one-block PRF cipher: random pads

Step (9.13) of [BonehShoup2023] (§9.4.4, Theorem 9.3, printed pp. 373–377) for `macThenEncrypt`
over one-block `prfCipher` on `n`-bit messages: `eval_ciGame_macThenEncrypt_prfCipher_le_freshPads`
bounds CI winning probability by the PRF advantage of `mteCIToPrfDistinguisher`, plus
`(Q n).choose 2 / 2 ^ ptLen n`, plus Game 1 winning probability (fresh random pads). Remaining
steps (9.14)–(9.17) and multi-block / variable-length counter mode are open (#640); no security
statement follows from this module alone.

## Main definitions

* `mtePlaintextValid`: the check `macThenEncrypt` applies to a decrypted plaintext.
* `mteCIToPrfDistinguisher`: the PRF distinguisher `B_prf`.
* `MteRec`, `MteRec.ct`, `MteState`: query record, induced ciphertext, and Game 1 state.
* `mteForgetfulOracle`, `mteIdealFinal`: Game 1 encryption oracle and winning condition.

## Main results

* `eval_ciGame_macThenEncrypt_prfCipher_le_freshPads`: step (9.13), CI game to Game 1 (#640).
* `isOraclePPT_mteCIToPrfDistinguisher`: `B_prf` is `IsOraclePPT` when the adversary is.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability ProbComp OracleComp BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local enc_simps] undelimit_encProd_encBits dropDelimited_encProd_encBits

/-! ## The plaintext check of `macThenEncrypt` -/

/-- The check `macThenEncrypt` applies to a decrypted plaintext `p`, as a Boolean: `p` is the
canonical encoding of a pair, its message has `M.msgLen n` bits, and its tag verifies under `km`. -/
@[expose] def mtePlaintextValid (M : MACScheme) (n : ℕ) (km p : List Bool) : Bool :=
  (encProd encBits encBits (undelimit p, dropDelimited p) == p) &&
    ((undelimit p).length == M.msgLen n) && M.verify km (undelimit p) (dropDelimited p)

/-! ## The PRF distinguisher -/

/-- The encryption handler of `mteCIToPrfDistinguisher`: tag with `km`, draw the IV `r`, ask the
PRF oracle for the pad, and log the ciphertext. -/
private noncomputable def mteCIToPrfHandler (M : MACScheme) (n m : ℕ) (km : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) (FunctionOracleComp Unit)
    (List Bool) :=
  fun log =>
    if request.2.length == n then do
      let tag ← ProbOracleComp.sample (M.sign km request.2)
      let r ← ProbOracleComp.sample (BitString.sampleList m)
      let pad ← List.take m <$> ProbOracleComp.query ((), r)
      let ct := r ++ List.zipWith xor pad (encProd encBits encBits (request.2, tag))
      pure (ct, ct :: log)
    else
      pure ([], log)

/-- PRF distinguisher `B_prf` for step (9.13) of [BonehShoup2023], Theorem 9.3 (#640):
recovers `n` from `m = ptLen n`, runs `adversary n []` via `mteCIToPrfHandler`, and checks
freshness, length `2 * m`, and `mtePlaintextValid` with one extra oracle call. -/
noncomputable def mteCIToPrfDistinguisher (M : MACScheme) (ptLen : ℕ → ℕ)
    (adversary : CIAdversary) : OracleDistinguisher :=
  fun m _ =>
    let n := GeneratorReindex.parameter ptLen m
    if ptLen n == m then do
      let km ← ProbOracleComp.sample (M.keyGen n)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun u => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin u)))
          (mteCIToPrfHandler M n m km)) (adversary n [])).run []
      if !out.2.contains out.1 && out.1.length == 2 * m then do
        let pad ← List.take m <$> ProbOracleComp.query ((), out.1.take m)
        pure (mtePlaintextValid M n km (List.zipWith xor pad (out.1.drop m)))
      else pure false
    else pure false

/-! ## The ideal games -/

/-- A record of one answered encryption query in the ideal games of step (9.13). -/
structure MteRec where
  /-- The initialization vector drawn for the query. -/
  iv : List Bool
  /-- The pad masking the framed `(msg, tag)` pair. -/
  pad : List Bool
  /-- The queried `n`-bit plaintext message. -/
  msg : List Bool
  /-- The MAC tag sampled for `msg`. -/
  tag : List Bool

/-- Ciphertext represented by `e`: `e.iv ++ (e.pad.take m ⊕ (e.msg ‖ e.tag))`. -/
@[expose] def MteRec.ct (m : ℕ) (e : MteRec) : List Bool :=
  e.iv ++ List.zipWith xor (e.pad.take m) (encProd encBits encBits (e.msg, e.tag))

/-- State of the ideal games of step (9.13): `(IV, pad)` cache and query history, newest first. -/
structure MteState where
  /-- Lazily sampled or programmed `(IV, pad)` pairs, newest first. -/
  cache : List (List Bool × List Bool) := []
  /-- Answered encryption queries, newest first. -/
  history : List MteRec := []

section MteIdealOracles

variable (M : MACScheme) (n m : ℕ) (km : List Bool)

private noncomputable def mteFaithfulOracle (request : Unit × List Bool) :
    StateT MteState PMF (List Bool) :=
  fun st =>
    if request.2.length == n then
      (ProbComp.eval (M.sign km request.2)).bind fun tag =>
        (BitString.uniformList m).bind fun r =>
          (memoize (fun _ => BitString.uniformList m) r st.cache).map fun res =>
            (r ++ List.zipWith xor (res.1.take m) (encProd encBits encBits (request.2, tag)),
              ⟨res.2, ⟨r, res.1, request.2, tag⟩ :: st.history⟩)
    else PMF.pure ([], st)

/-- Game 1 encryption oracle for step (9.13) of [BonehShoup2023], Theorem 9.3 (p. 375, #640):
draws a fresh IV and fresh pad on every `n`-bit query and prepends `(IV, pad)` to the cache. -/
@[expose] noncomputable def mteForgetfulOracle (request : Unit × List Bool) :
    StateT MteState PMF (List Bool) :=
  fun st =>
    if request.2.length == n then
      (ProbComp.eval (M.sign km request.2)).bind fun tag =>
        (BitString.uniformList m).bind fun r =>
          (BitString.uniformList m).map fun pad =>
            (r ++ List.zipWith xor (pad.take m) (encProd encBits encBits (request.2, tag)),
              ⟨(r, pad) :: st.cache, ⟨r, pad, request.2, tag⟩ :: st.history⟩)
    else PMF.pure ([], st)

/-- Game 1 winning condition for step (9.13) of [BonehShoup2023], Theorem 9.3 (p. 375, #640):
checks ciphertext freshness, length `2 * m`, and `mtePlaintextValid` under the cached/fresh pad. -/
@[expose] noncomputable def mteIdealFinal (out : List Bool × MteState) : PMF Bool :=
  if !(out.2.history.map (MteRec.ct m)).contains out.1 && out.1.length == 2 * m then
    (memoize (fun _ => BitString.uniformList m) (out.1.take m) out.2.cache).map fun res =>
      mtePlaintextValid M n km (List.zipWith xor (res.1.take m) (out.1.drop m))
  else PMF.pure false

/-! ## The random-function step -/

private noncomputable def mteCoins (request : Unit × List Bool) : PMF (List Bool × List Bool) :=
  (ProbComp.eval (M.sign km request.2)).bind fun tag =>
    (BitString.uniformList m).map fun r => (tag, r)

private def mteFinish (request : Unit × List Bool) (coins : List Bool × List Bool)
    (pad : List Bool) (history : List MteRec) : List Bool × List MteRec :=
  (coins.2 ++ List.zipWith xor (pad.take m) (encProd encBits encBits (request.2, coins.1)),
    ⟨coins.2, pad, request.2, coins.1⟩ :: history)

private theorem mteFaithfulOracle_step_lazyProgramHandler (request : Unit × List Bool)
    (s : List (List Bool × List Bool) × List MteRec) :
    (RandomOracle.lazyProgramHandler (Reply := fun _ : Unit × List Bool => List Bool)
      (Coins := fun _ : Unit × List Bool => List Bool × List Bool) (BitString.uniformList m)
      (fun req => req.2.length == n) (fun _ _ history => PMF.pure ([], history))
      (mteCoins M m km) (fun _ coins => coins.2) (mteFinish m) (.inl request) s).map
        (fun (a, s') => (a, (⟨s'.1, s'.2⟩ : MteState))) =
      mteFaithfulOracle M n m km request ⟨s.1, s.2⟩ := by
  rcases s with ⟨cache, history⟩
  cases hlen : request.2.length == n <;>
    simp [mteFaithfulOracle, RandomOracle.lazyProgramHandler, hlen, mteCoins, mteFinish,
      pmf_norm, PMF.map, Function.comp_def]

private theorem mteForgetfulOracle_step_overwriteProgramHandler (request : Unit × List Bool)
    (s : List (List Bool × List Bool) × List MteRec) :
    (RandomOracle.overwriteProgramHandler (Reply := fun _ : Unit × List Bool => List Bool)
      (Coins := fun _ : Unit × List Bool => List Bool × List Bool) (BitString.uniformList m)
      (fun req => req.2.length == n) (fun _ _ history => PMF.pure ([], history))
      (mteCoins M m km) (fun _ coins => coins.2) (mteFinish m) (.inl request) s).map
        (fun (a, s') => (a, (⟨s'.1, s'.2⟩ : MteState))) =
      mteForgetfulOracle M n m km request ⟨s.1, s.2⟩ := by
  rcases s with ⟨cache, history⟩
  cases hlen : request.2.length == n <;>
    simp [mteForgetfulOracle, RandomOracle.overwriteProgramHandler, hlen, mteCoins, mteFinish,
      pmf_norm, PMF.map, Function.comp_def]

private theorem mteFaithful_bind_apply_le
    {program : FunctionOracleComp Unit (List Bool)} {Q : ℕ} (hq : program.IsQueryBounded Q)
    (next : List Bool × MteState → PMF Bool) :
    ((ProbOracleComp.runWith (mteFaithfulOracle M n m km) program {}).bind next) true ≤
      ((ProbOracleComp.runWith (mteForgetfulOracle M n m km) program {}).bind next)
          true + (Q.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ m) := by
  let embed (q : Unit × List Bool) :
      ProbOracleComp (OracleSpec.sum (fun _ : Unit × List Bool => List Bool)
        (fun _ : List Bool => List Bool)) (List Bool) :=
    ProbOracleComp.query (Sum.inl q)
  have hmin : ∀ req : Unit × List Bool, (req.2.length == n) = true → ∀ r,
      ((mteCoins M m km req).map fun coins => coins.2) r ≤ (1 : ℝ≥0∞) / 2 ^ m := fun req _ r => by
    simp only [mteCoins, pmf_norm, Function.comp_def, PMF.map_id', PMF.bind_const]
    exact BitString.uniformList_apply_le m r
  have hqS : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (ProbOracleComp.simulate embed program) Q :=
    ProbOracleComp.isCostBounded_simulate (cost := fun _ => 1)
      (cost' := Sum.elim (fun _ => 1) (fun _ => 0))
      (fun q => ProbOracleComp.isCostBounded_query _ (Sum.inl q)) hq
  have hqH : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
      (ProbOracleComp.simulate embed program) 0 :=
    ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0)
      (cost' := Sum.elim (fun _ => 0) (fun _ => 1))
      (fun q => ProbOracleComp.isCostBounded_query _ (Sum.inl q))
      (IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) program)
  have hrun (oracle : (q : (Unit × List Bool) ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List MteRec) PMF
      ((OracleSpec.sum (fun _ : Unit × List Bool => List Bool) (fun _ : List Bool => List Bool))
        q)) :
      ProbOracleComp.runWith oracle (ProbOracleComp.simulate embed program) ([], []) =
        ProbOracleComp.runWith (fun q => oracle (.inl q)) program ([], []) := by
    rw [ProbOracleComp.runWith_simulate]
    exact congrArg (ProbOracleComp.runWith · program ([], []))
      (funext fun q => funext fun s => ProbOracleComp.runWith_query oracle (.inl q) s)
  rw [← ProbOracleComp.runWith_map_state _ _ (fun s => (⟨s.1, s.2⟩ : MteState))
      (mteFaithfulOracle_step_lazyProgramHandler M n m km) program ([], []),
    ← ProbOracleComp.runWith_map_state _ _ (fun s => (⟨s.1, s.2⟩ : MteState))
      (mteForgetfulOracle_step_overwriteProgramHandler M n m km) program ([], []),
    ← hrun, ← hrun, PMF.bind_map, PMF.bind_map]
  ro_reprogram using [hmin, hqS, hqH]

end MteIdealOracles

/-! ## The PRF step -/

private theorem eval_prfIdealGame_mteCIToPrfDistinguisher (M : MACScheme) (ptLen : ℕ → ℕ)
    (hmono : StrictMono ptLen) (adversary : CIAdversary) (n : ℕ) :
    ProbComp.eval (prfIdealGame id id (mteCIToPrfDistinguisher M ptLen adversary) (ptLen n)) =
      (ProbComp.eval (M.keyGen n)).bind fun km =>
        (ProbOracleComp.runWith (mteFaithfulOracle M n (ptLen n) km) (adversary n [])
          {}).bind (mteIdealFinal M n (ptLen n) km) := by
  rw [prfIdealGame_eq_cached]
  simp only [mteCIToPrfDistinguisher, GeneratorReindex.parameter_apply_of_strictMono hmono n,
    beq_self_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun km _ => ?_
  have hsim := ProbOracleComp.runWith_map_state (mteFaithfulOracle M n (ptLen n) km)
    (fun (q : Unit × List Bool) (state : List (List Bool) × List (List Bool × List Bool)) =>
      PMF.map (fun x => (x.1.1, x.1.2, x.2)) (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) s =>
          ProbComp.eval (cachedRandomFunctionOracle (·.length == ptLen n) (ptLen n) q.2 s))
        ((mteCIToPrfHandler M n (ptLen n) km q).run state.1) state.2))
    (fun st : MteState => (st.history.map (MteRec.ct (ptLen n)), st.cache)) (by
      rintro ⟨⟨⟩, msg⟩ ⟨cache, hist⟩
      unfold mteFaithfulOracle mteCIToPrfHandler
      dsimp only [StateT.run]
      by_cases hmsg : (msg.length == n) = true
      · simp only [hmsg, ↓reduceIte, runWith_norm, pmf_norm, BitString.eval_sampleList]
        refine PMF.bind_congr_on_support _ _ _ fun tag _ =>
          PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        simp only [cachedRandomFunctionOracle, cachedSamplerOracle,
          BitString.length_of_mem_support_uniformList hr, beq_self_eq_true, ↓reduceIte,
          ProbComp.eval_memoize, BitString.eval_sampleList]
        rfl
      · simp [hmsg, runWith_norm, pmf_norm]) (adversary n []) {}
  dsimp only [List.map] at hsim
  rw [← hsim, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ct, cache, hist⟩ _ => ?_
  unfold mteIdealFinal
  dsimp only [Function.comp_apply]
  by_cases hcond :
      (!(hist.map (MteRec.ct (ptLen n))).contains ct && ct.length == 2 * ptLen n) = true
  · have htakeLen : (ct.take (ptLen n)).length = ptLen n := by
      rw [List.length_take, beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).2]
      omega
    simp only [hcond, ↓reduceIte, runWith_norm, pmf_norm, cachedRandomFunctionOracle,
      cachedSamplerOracle, htakeLen, beq_self_eq_true, ProbComp.eval_memoize,
      BitString.eval_sampleList]
    rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

section PrfStep

variable (family : List Bool → List Bool → List Bool)
  (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
    (encProd encBits encBits) encBits)
  (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
  (M : MACScheme) (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
  (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
  (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
    ∀ msg, msg.length = n →
    ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
      (encProd encBits encBits (msg, tag)).length = ptLen n)
include hmono

private theorem eval_prfRealGame_mteCIToPrfDistinguisher (adversary : CIAdversary) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (mteCIToPrfDistinguisher M ptLen adversary) (ptLen n)) =
      ProbComp.eval ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen
        hpairLen).ciGame adversary n) := by
  simp only [prfRealGame, id_eq, ProbOracleComp.run, SymmetricCipher.ciGame,
    mteCIToPrfDistinguisher, macThenEncrypt, prfCipher,
    GeneratorReindex.parameter_apply_of_strictMono hmono n, beq_self_eq_true, ↓reduceIte,
    BitString.eval_sampleList, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ke hke =>
    PMF.bind_congr_on_support _ _ _ fun km _ => ?_
  have hkeLen := BitString.length_of_mem_support_uniformList hke
  have horacle :
      (fun (q : Unit × List Bool) (state : List (List Bool)) =>
        evalWith (sumHandler unifOracle fun q : Unit × List Bool =>
            PMF.pure (prfOracle family (ptLen n) ke q.2))
          ((mteCIToPrfHandler M n (ptLen n) km q).run state)) =
      (fun q state => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen
          hpairLen).ciEncryptionOracle n (encProd encBits encBits (ke, km)) q state)) := by
    funext ⟨⟨⟩, msg⟩ log
    unfold mteCIToPrfHandler SymmetricCipher.ciEncryptionOracle
    dsimp only [macThenEncrypt, prfCipher, StateT.run]
    by_cases hmsg : (msg.length == n) = true
    · simp only [hmsg, ↓reduceIte, runWith_norm, pmf_norm, enc_simps, BitString.eval_sampleList]
      refine PMF.bind_congr_on_support _ _ _ fun tag _ =>
        PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hrLen := BitString.length_of_mem_support_uniformList hr
      have hpadLen := (hlen ke r (hrLen.trans hkeLen.symm)).trans hkeLen
      simp [prfOracle, hrLen, List.take_of_length_le hpadLen.le]
    · simp [hmsg, runWith_norm, pmf_norm]
  rw [horacle]
  refine PMF.bind_congr_on_support _ _ _ fun out _ => ?_
  simp only [enc_simps]
  by_cases hcond : (!out.2.contains out.1 && out.1.length == 2 * ptLen n) = true
  · obtain ⟨hfresh, hlenCt⟩ := Bool.and_eq_true_iff.mp hcond
    have htakeLen : (out.1.take (ptLen n)).length = ptLen n := by
      rw [List.length_take, beq_iff_eq.mp hlenCt]
      omega
    have hpadLen := (hlen _ _ (htakeLen.trans hkeLen.symm)).trans hkeLen
    simp only [runWith_norm, pmf_norm, prfOracle, htakeLen, ↓reduceIte,
      List.take_of_length_le hpadLen.le, hfresh, hlenCt, Bool.true_and, Option.elim,
      mtePlaintextValid, hmsgLen]
    congr 1
    split_ifs with h
    exacts [h, Bool.eq_false_iff.mpr h]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    rcases Bool.and_eq_false_iff.mp (Bool.eq_false_iff.mpr hcond) with hfresh | hlenCt
    · simp only [hfresh, Bool.false_and]
    · simp [hlenCt, Option.elim]

/-- Step (9.13) of [BonehShoup2023], Theorem 9.3 (§9.4.4, p. 375, #640): bounds the CI winning
probability of `macThenEncrypt (prfCipher ...) M ptLen` by the PRF advantage of
`mteCIToPrfDistinguisher`, `(Q n).choose 2 / 2 ^ ptLen n`, and Game 1 (`mteForgetfulOracle`,
`mteIdealFinal`). -/
theorem eval_ciGame_macThenEncrypt_prfCipher_le_freshPads
    (adversary : CIAdversary) (Q : ℕ → ℕ) (n : ℕ)
    (hq : (adversary n []).IsQueryBounded (Q n)) :
    (ProbComp.eval ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen
        hpairLen).ciGame adversary n)) true ≤
      ((Game.advantage
          (ProbComp.eval
            (prfRealGame id family (mteCIToPrfDistinguisher M ptLen adversary) (ptLen n)))
          (ProbComp.eval
            (prfIdealGame id id (mteCIToPrfDistinguisher M ptLen adversary) (ptLen n))) : ℝ≥0) :
          ℝ≥0∞) +
        ((Q n).choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ ptLen n) +
        ((ProbComp.eval (M.keyGen n)).bind fun km =>
          (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adversary n [])
            {}).bind (mteIdealFinal M n (ptLen n) km)) true := by
  rw [← eval_prfRealGame_mteCIToPrfDistinguisher family hpoly hlen M ptLen hptLenPoly hmono
    hmsgLen hpairLen adversary n]
  have hideal : (ProbComp.eval (prfIdealGame id id (mteCIToPrfDistinguisher M ptLen adversary)
      (ptLen n))) true ≤
      ((ProbComp.eval (M.keyGen n)).bind fun km =>
          (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adversary n [])
            {}).bind (mteIdealFinal M n (ptLen n) km)) true +
        ((Q n).choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ ptLen n) := by
    rw [eval_prfIdealGame_mteCIToPrfDistinguisher M ptLen hmono adversary n]
    exact PMF.bind_apply_le_add_const_on_support _ true fun km _ =>
      mteFaithful_bind_apply_le M n (ptLen n) km hq (mteIdealFinal M n (ptLen n) km)
  exact ((Game.apply_true_le_of_advantage_le le_rfl).1.trans
    (add_le_add hideal le_rfl)).trans_eq (by ring)

end PrfStep

/-! ## Efficiency of `B_prf` -/

/-- An efficiency certificate for the reduction of step (9.13) of the proof of [BonehShoup2023],
Theorem 9.3 (one PRF block, messages of exactly `n` bits; #640), not a security statement:
`mteCIToPrfDistinguisher` is `IsOraclePPT` when the ciphertext-integrity adversary is. -/
theorem isOraclePPT_mteCIToPrfDistinguisher (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    {adversary : CIAdversary} (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT encBool (mteCIToPrfDistinguisher M ptLen adversary) := by
  have hparam := GeneratorReindex.isPolyTime_parameter hptLenPoly .id'
  have hrun : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) encBits) (encProd encBits (encList encBits))
      (fun p : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun u => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin u)))
            (mteCIToPrfHandler M (GeneratorReindex.parameter ptLen p.1.1) p.1.1 p.2))
          (adversary (GeneratorReindex.parameter ptLen p.1.1) [])).run []) := by
    apply hadversary.run_interpret_preprocess_open
      (input := encProd (encProd encUnary encBits) encBits)
      (operationEncoding := encFinEnum Unit)
      (handler := fun p => mteCIToPrfHandler M (GeneratorReindex.parameter ptLen p.1.1) p.1.1 p.2)
      (prepare := fun p => (GeneratorReindex.parameter ptLen p.1.1, []))
      (initial := fun _ => []) (resources := fun p _ => 4 * p.1.1 + 2) (by realize_ppt)
      (by realize_ppt [mteCIToPrfHandler]) (.const [])
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt)
    intro p request log _ result hresult
    supp_cases hresult [mteCIToPrfHandler] with
      ⟨_, _, _, r, hr, _, ⟨rawPad, _, rfl⟩, rfl⟩ | ⟨_, rfl⟩
    · have hrLen : r.length = p.1.1 := BitString.length_of_mem_support_uniformList <| by
        rwa [← BitString.eval_sampleList, ← ProbOracleComp.support_sample]
      refine ⟨trivial, ?_, ?_⟩
      · simp only [List.length_append, List.length_zipWith, List.length_take, hrLen]
        omega
      · enc_len [List.length_zipWith, List.length_take, hrLen]
    · exact ⟨trivial, by simp, Nat.le_add_right _ _⟩
  have hprod : ComputableInPolyTime (fun p : List Bool × List Bool => encProd encBits encBits p)
      (encProd encBits encBits) encBits := ComputableInPolyTime.id'.encoding_comp
  realize_ppt [mteCIToPrfDistinguisher, mtePlaintextValid]

/-- **`mteCIToPrfDistinguisher` shifts query budgets by at most `1` (`q → q + 1`):** each oracle
query inside `adv` triggers at most one PRF query via `mteCIToPrfHandler`, plus at most one
additional PRF query at the end to check the candidate forgery ciphertext. -/
theorem isQueryBounded_mteCIToPrfDistinguisher (M : MACScheme) (ptLen : ℕ → ℕ)
    (adv : CIAdversary) (q m : ℕ) (x : List Bool)
    (hq : ptLen (GeneratorReindex.parameter ptLen m) = m →
      ProbOracleComp.IsQueryBounded (adv (GeneratorReindex.parameter ptLen m) []) q) :
    ProbOracleComp.IsQueryBounded (mteCIToPrfDistinguisher M ptLen adv m x) (q + 1) := by
  unfold mteCIToPrfDistinguisher
  dsimp only
  split_ifs with hmatch
  · let k := GeneratorReindex.parameter ptLen m
    refine ProbOracleComp.isCostBounded_sample_bind fun km =>
      (ProbOracleComp.IsCostBounded.run_interpret (fun req log => ?_)
        (hq (beq_iff_eq.mp hmatch)) []).bind fun out => ?_
    · unfold mteCIToPrfHandler
      dsimp only [StateT.run]
      split_ifs
      · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0
      · exact .pure _ 1
    · split_ifs
      · exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0
      · exact .pure _ 1
  · exact .pure _ (q + 1)

end Cslib.Crypto
