/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncForge
public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.RealizePPT

/-!
# Plaintext integrity of MAC-then-Encrypt

Exercise 9.15 of [BonehShoup2023] (printed p. 395) defines plaintext integrity: "The PI game is
identical to the CI game except that the winning condition is relaxed to: D(k, c) ≠ reject, and
D(k, c) ∉ {m₁, m₂, …}". The library's notion `SymmetricCipher.EncForge` is this game. Part (a)
asks to "Show that MAC-then-Encrypt is both CPA and PI secure." `indcpa_macThenEncrypt` gives the
CPA half; this module gives the PI half: `encForge_macThenEncrypt` proves `EncForge` for
`macThenEncrypt E M …` from `M.EUFCMA` alone, with no hypothesis on the cipher `E`. This is the
argument of part (a) from the library's `MACScheme.EUFCMA`, fresh-message unforgeability with
tagging queries in the message space, which Definition 6.2 implies (`MACScheme.SUFCMA.eufCma`).

The reduction `mteToMACForger` samples the encryption key itself, answers each encryption query by
asking the MAC signing oracle for a tag and encrypting the encoded pair, and decrypts the
adversary's ciphertext to read off its candidate forgery. A plaintext that `macThenEncrypt` accepts
and that the adversary never queried carries a valid tag on a message never signed.

## Main definitions

* `mteToMACForger`: the MAC forger built from a plaintext-integrity adversary.

## Main results

* `isOraclePPT_mteToMACForger`: the reduction is `IsOraclePPT`.
* `succProbability_encForgeGame_macThenEncrypt_le`: the success probability of an adversary in
  `encForgeGame` against `macThenEncrypt E M …` is at most that of `mteToMACForger` in the MAC
  game `eufCmaGame`.
* `encForge_macThenEncrypt`: `M.EUFCMA` implies `(macThenEncrypt E M …).EncForge`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- Oracle handler for `mteToMACForger`: given a plaintext query `((), msg)`, if `msg.length == n`,
queries the MAC signing oracle on `msg`, truncates the tag to `tagBound` bits, and encrypts
`encProd encBits encBits (msg, tag)` under `ke` at parameter `ptLen`. -/
private noncomputable def mteToMACHandler (E : SymmetricCipher) (n ptLen tagBound : ℕ)
    (ke : List Bool) (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit)
    (List Bool) :=
  fun _ =>
    if request.2.length == n then do
      let tag ← List.take tagBound <$> ProbOracleComp.query ((), request.2)
      let ct ← ProbOracleComp.sample (E.encrypt ptLen ke (encProd encBits encBits (request.2, tag)))
      return (ct, ())
    else
      return ([], ())

/-- Reduction from `encForgeGame` on `macThenEncrypt E M ptLen …` to `M.eufCmaGame`: samples
`ke ← E.keyGen (ptLen n)`, answers encryption queries by signing through the MAC oracle and
encrypting under `ke`, and decrypts the adversary's candidate ciphertext under `ke` to extract a
candidate `(msg, tag)` MAC forgery. -/
noncomputable def mteToMACForger (E : SymmetricCipher) (M : MACScheme) (ptLen tagBound : ℕ → ℕ)
    (adversary : CIAdversary) : Forger :=
  fun n _ => do
    let ke ← ProbOracleComp.sample (E.keyGen (ptLen n))
    (fun out : List Bool × Unit =>
      let dec := E.decrypt (ptLen n) ke out.1
      let pt := dec.getD []
      let msg := undelimit pt
      let tag := dropDelimited pt
      if dec.isSome && (encProd encBits encBits (msg, tag) == pt) &&
          (msg.length == M.msgLen n) then
        (msg, tag)
      else
        (if M.msgLen n == 0 then [false] else [], [])) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (mteToMACHandler E n (ptLen n) (tagBound n) ke))
        (adversary n [])).run ()

/-- `mteToMACForger` is oracle PPT when the adversary is and `ptLen` and `tagBound` are
polynomial-time computable. -/
theorem isOraclePPT_mteToMACForger (E : SymmetricCipher) (M : MACScheme)
    {ptLen tagBound : ℕ → ℕ}
    (hptLen : ComputableInPolyTime ptLen encUnary encUnary)
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    {adversary : CIAdversary} (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT (encProd encBits encBits) (mteToMACForger E M ptLen tagBound adversary) := by
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd (encProd encUnary encBits) encBits) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit)
    (handler := fun caller : (ℕ × List Bool) × List Bool =>
      mteToMACHandler E caller.1.1 (ptLen caller.1.1) (tagBound caller.1.1) caller.2)
    (prepare := fun caller : (ℕ × List Bool) × List Bool => (caller.1.1, ([] : List Bool)))
    (initial := fun _ => ()) (by realize_ppt) (by realize_ppt [mteToMACHandler]) (.const ())
  have : ComputableInPolyTime (fun p : List Bool × List Bool => encProd encBits encBits p)
      (encProd encBits encBits) encBits := .of_eq fun _ => rfl
  realize_ppt [mteToMACForger]

private theorem eval_run_mteToMACHandler_signingOracle_eq (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (n : ℕ) (tagBound : ℕ → ℕ) (ke km : List Bool)
    (hkm : km ∈ (ProbComp.eval (M.keyGen n)).support)
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (prog : FunctionOracleComp Unit (List Bool)) :
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (M.signingOracle n km q s))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (mteToMACHandler E n (ptLen n) (tagBound n) ke))
        prog).run ()) []).map (fun ((a, _), s') => (a, s')) =
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).encForgeOracle n
          (encProd encBits encBits (ke, km)) q s))
      prog [] := by
  exact ProbOracleComp.runWith_run_interpret_map_state
    (mteToMACHandler E n (ptLen n) (tagBound n) ke)
    (fun q s => ProbComp.eval (M.signingOracle n km q s))
    (fun q s => ProbComp.eval
      ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).encForgeOracle n
        (encProd encBits encBits (ke, km)) q s))
    (fun (_ : Unit) (s : List (List Bool)) => s)
    (fun ⟨⟨⟩, msg⟩ () queried => by
      dsimp only [SymmetricCipher.encForgeOracle, mteToMACHandler, StateT.run]
      by_cases hlenEq : (msg.length == n) = true
      · have hmsgM : msg.length = M.msgLen n := (beq_iff_eq.mp hlenEq).trans (hmsgLen n).symm
        simp only [hlenEq, ↓reduceIte, macThenEncrypt, undelimit_encProd_encBits,
          dropDelimited_encProd_encBits, MACScheme.signingOracle, SignatureScheme.signingOracleOn,
          beq_iff_eq.mpr hmsgM, runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
        rw [List.take_of_length_le (htagBound km hkm msg hmsgM tag htag)]
      · simp only [hlenEq, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm])
    prog () []

/-- If `tagBound n` bounds every tag on an `n`-bit message, the success probability of `adversary`
in `encForgeGame` against `macThenEncrypt E M ptLen …` is at most that of
`mteToMACForger E M ptLen tagBound adversary` in `M.eufCmaGame`. -/
theorem succProbability_encForgeGame_macThenEncrypt_le (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (tagBound : ℕ → ℕ) (adversary : CIAdversary) (n : ℕ)
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n) :
    Game.succProbability (ProbComp.eval
      ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).encForgeGame adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (M.eufCmaGame (mteToMACForger E M ptLen tagBound adversary) n)) := by
  simp only [Game.succProbability, SymmetricCipher.encForgeGame, MACScheme.eufCmaGame,
    mteToMACForger, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map, pmf_norm]
  rw [show ProbComp.eval ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).keyGen n) =
      (ProbComp.eval (E.keyGen (ptLen n))).bind fun ke =>
        (ProbComp.eval (M.keyGen n)).bind fun km =>
          PMF.pure (encProd encBits encBits (ke, km)) by
    simp only [macThenEncrypt, pmf_norm]]
  simp only [pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval (M.keyGen n))]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ true)
    (PMF.bind_apply_mono_on_support _ true fun ke _ =>
      PMF.bind_apply_mono_on_support _ true fun km hkm => ?_)
  rw [← eval_run_mteToMACHandler_signingOracle_eq E M ptLen hptLenPoly hmsgLen hpairLen n tagBound
      ke km hkm htagBound (adversary n []),
    PMF.bind_map]
  refine Probability.PMF.map_true_mono _ fun ⟨⟨ct, _⟩, qs⟩ _ hwin => ?_
  dsimp only [Function.comp_def, macThenEncrypt] at hwin ⊢
  rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits] at hwin
  cases hdec : E.decrypt (ptLen n) ke ct with
  | none => simp [hdec] at hwin
  | some pt =>
    simp only [hdec, Option.elim_some] at hwin ⊢
    split_ifs at hwin <;> simp_all

/-- **Plaintext integrity of MAC-then-Encrypt.** If `M` satisfies the library's `MACScheme.EUFCMA`,
then `macThenEncrypt E M …` has plaintext integrity (`EncForge`), for every cipher `E`. This is the
argument of [BonehShoup2023], Exercise 9.15(a) (p. 395). `MACScheme.EUFCMA` keeps tagging queries
in the message space, as Definition 6.2 does, and only asks for a forgery on a new message, so a
MAC secure in the sense of Definition 6.2 satisfies it (`MACScheme.SUFCMA.eufCma`). The reduction
asks for tags on `n`-bit messages only. -/
theorem encForge_macThenEncrypt (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (heuf : M.EUFCMA) :
    (macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).EncForge := by
  obtain ⟨tagBound, htagBoundPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  refine SymmetricCipher.EncForge.of_negligible fun adversary hadversary =>
    negligible_of_le
      (heuf.negligible (mteToMACForger E M ptLen tagBound adversary)
        (isOraclePPT_mteToMACForger E M hptLenPoly htagBoundPoly hadversary))
      fun n => succProbability_encForgeGame_macThenEncrypt_le E M ptLen hptLenPoly hmsgLen hpairLen
        tagBound adversary n (htagBound n)

/-- **`mteToMACForger` preserves query budgets (`q → q`):** each encryption query triggers at most
one MAC signing query inside `mteToMACHandler`. -/
theorem isQueryBounded_mteToMACForger (E : SymmetricCipher) (M : MACScheme)
    (ptLen tagBound : ℕ → ℕ) (adv : CIAdversary) (q n : ℕ) (x : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (adv n []) q) :
    ProbOracleComp.IsQueryBounded (mteToMACForger E M ptLen tagBound adv n x) q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun ke =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret (fun req _ => ?_) hq ())
  dsimp only [mteToMACHandler, StateT.run]
  split_ifs
  · exact ProbOracleComp.isCostBounded_query_map_bind (n := 0) fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun ct => .pure (ct, ()) 0
  · exact .pure _ 1

end Cslib.Crypto
