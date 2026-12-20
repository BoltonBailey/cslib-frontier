/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncForge
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Real/Ideal Authenticated Encryption

For encryption queries on `n`-bit messages, real/ideal authenticated encryption is equivalent to
adaptive left-or-right CCA security together with fresh-plaintext unforgeability. This is a
fixed-length variant of [Katz and Lindell, Theorem 5.5][KatzLindell2020].

A uniform strict oracle-PPT adversary has encryption and decryption channels. A real encryption
query returns a fresh encryption of the message. The real decryption channel rejects ciphertexts
returned by earlier encryptions and otherwise returns the encoded result of `E.decrypt`. The ideal
encryption channel encrypts the all-zero message, and ideal decryption always rejects.

## Main definitions

* `Cslib.Crypto.SymmetricCipher.aeRealOracle`, `Cslib.Crypto.SymmetricCipher.aeIdealOracle`: the
  real and ideal two-channel oracles.
* `Cslib.Crypto.SymmetricCipher.aeRealGame`, `Cslib.Crypto.SymmetricCipher.aeIdealGame`: run an
  adversary against them under a fresh key.
* `Cslib.Crypto.SymmetricCipher.RealIdealAE`: real/ideal authenticated encryption.
* `Cslib.Crypto.SymmetricCipher.cpaToAEAdversary`, `Cslib.Crypto.SymmetricCipher.ciToAEAdversary`,
  `Cslib.Crypto.SymmetricCipher.aeToCCAAdversary`: the reductions used in the two directions.

## Main results

* `Cslib.Crypto.SymmetricCipher.advantage_cpaGame_le_aeRealGame_aeIdealGame`: the CPA advantage is
  at most the sum of two real/ideal advantages.
* `Cslib.Crypto.SymmetricCipher.succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame`: the
  ciphertext-integrity winning probability equals a real/ideal advantage.
* `Cslib.Crypto.SymmetricCipher.advantage_aeRealGame_aeIdealGame_le`: the real/ideal advantage is
  at most a CCA advantage plus a polynomial multiple of a ciphertext-integrity winning probability.
* `Cslib.Crypto.SymmetricCipher.isEncryptionQueryBounded_cpaToAEAdversary` and its
  encryption/decryption analogues for `ciToAEAdversary` and `aeToCCAAdversary`: query counts of
  the three reductions.
* `Cslib.Crypto.SymmetricCipher.realIdealAE_iff_indcca_and_encForge`: real/ideal security is
  equivalent to `INDCCA` together with unforgeability for a fresh plaintext (`EncForge`).
* `Cslib.Crypto.SymmetricCipher.realIdealAE_iff_indcca_and_ciphertextIntegrity` and
  `Cslib.Crypto.SymmetricCipher.realIdealAE_iff_authenticatedEncryption` characterize real/ideal
  security using ciphertext integrity.

## Relation to Katz and Lindell

* Definition 3.7 permits a fixed plaintext length `ℓ(n)`. Here `ℓ(n) = n`, and encryption queries
  of other lengths return `[]` in both worlds.
* The experiment in Definition 5.4 forbids decrypting earlier encryption replies. Both
  worlds answer such a replay with the public rejection `[]`. The source bounds the probability
  of guessing a uniform hidden world bit by `1/2` plus a negligible function. The two-world
  advantage is twice the absolute deviation of that probability from `1/2`
  (`Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq`). Complementing an adversary's
  guess exchanges the signs of the deviation.
* Definition 5.3 combines CCA security with Definition 5.2's unforgeability. A winning ciphertext
  decrypts to a plaintext never queried for encryption. Here this condition is `EncForge`.
  Definition 5.1 gives one equal-length challenge pair and ordinary encryption and decryption
  oracles, with decryption of the challenge ciphertext forbidden. Here `INDCCA` allows adaptive
  left-or-right queries under a common bit and rejects decryption of every returned ciphertext.
  The book remarks after Definition 5.1 that CCA security also protects multiple encryptions.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Definition 3.7 (p. 52), Definition 5.1 (pp. 149–150), and §5.2.1, Definitions 5.2–5.4 and
  Theorem 5.5 (pp. 151–153).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace SymmetricCipher

/-! ### The real and ideal worlds -/

/-- Real-world oracle of the authenticated-encryption experiment
([Katz and Lindell, Definition 5.4][KatzLindell2020]). Its state is the list of ciphertexts
returned so far.
* On an encryption query `(false, msg)` with `msg.length = n`, encrypt `msg` under `k`, record the
  ciphertext and return it; on other lengths return `[]`.
* On a decryption query `(true, ct)`, return `[]` if `ct` was returned by an earlier encryption
  query, and `encSilentOption encBits (E.decrypt n k ct)` otherwise. -/
@[expose]
noncomputable def aeRealOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (request : Bool × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      if queriedCiphertexts.contains request.2 then
        return ([], queriedCiphertexts)
      else
        return (encSilentOption encBits (E.decrypt n k request.2), queriedCiphertexts)
    else
      if request.2.length == n then do
        let ct ← E.encrypt n k request.2
        return (ct, ct :: queriedCiphertexts)
      else
        return ([], queriedCiphertexts)

/-- Ideal-world oracle of the authenticated-encryption experiment
([Katz and Lindell, Definition 5.4][KatzLindell2020]): an encryption query `(false, msg)` with
`msg.length = n` returns an encryption of the all-zero message `List.replicate n false`, other
encryption queries return `[]`, and every decryption query `(true, _)` returns `[]`, the encoding of
rejection. -/
@[expose]
noncomputable def aeIdealOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (request : Bool × List Bool) : StateT Unit ProbComp (List Bool) :=
  fun _ =>
    if request.1 then
      return ([], ())
    else
      if request.2.length == n then do
        let ct ← E.encrypt n k (List.replicate n false)
        return (ct, ())
      else
        return ([], ())

/-- The real-world authenticated-encryption experiment: sample `k ← E.keyGen n` and run
`adversary n []` against `E.aeRealOracle n k`, starting with no recorded ciphertexts. -/
@[expose]
noncomputable def aeRealGame (E : SymmetricCipher) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.aeRealOracle n k)) (adversary n [])).run []
  return out.1

/-- The ideal-world authenticated-encryption experiment: sample `k ← E.keyGen n` and run
`adversary n []` against `E.aeIdealOracle n k`. -/
@[expose]
noncomputable def aeIdealGame (E : SymmetricCipher) (adversary : CCAAdversary) (n : ℕ) :
    ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.aeIdealOracle n k)) (adversary n [])).run ()
  return out.1

/-- Real/ideal authenticated encryption for `n`-bit encryption queries, following [Katz and
Lindell, §5.2.1, Definition 5.4, pp. 152–153][KatzLindell2020]. Every uniform strict oracle-PPT
adversary has negligible two-world advantage. Both worlds reject decryption of earlier encryption
replies, which the source forbids querying, and the advantage is twice the absolute deviation of
the source's hidden-bit guessing probability from `1/2`. -/
@[expose]
def RealIdealAE (E : SymmetricCipher) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
    (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
    (IsOraclePPT encBool)

/-! ### Real/ideal security implies CPA security -/

/-- Stateful handler for `cpaToAEAdversary`: a left-or-right request `req` whose two messages
`undelimit req` and `dropDelimited req` both have length `n` is sent to the encryption channel as
`(false, if bit then dropDelimited req else undelimit req)`, with the reply truncated to `ctBound`;
other requests return `[]`. -/
@[expose]
noncomputable def cpaToAEHandler (n ctBound : ℕ) (bit : Bool) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Bool) (List Bool) :=
  fun _ =>
    if ((undelimit request.2).length == n) && ((dropDelimited request.2).length == n) then
      (fun ct => (ct, ())) <$> (List.take ctBound <$>
        ProbOracleComp.query (false, if bit then dropDelimited request.2 else undelimit request.2))
    else
      pure ([], ())

/-- Reduction from `cpaGame` to the real/ideal experiment: run the CPA distinguisher against
`cpaToAEHandler n (ctBound n) bit`, which answers each left-or-right request by encrypting the
message chosen by the fixed `bit`. -/
@[expose]
noncomputable def cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    (adversary : OracleDistinguisher) : CCAAdversary :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (cpaToAEHandler n (ctBound n) bit))
      (adversary n [])).run ()
    return out.1

/-- Running a stateless `Unit`-state handler against a `Bool`-channel oracle preserves uniform
strict oracle-PPT admissibility when the inner adversary and handler are PPT. -/
private theorem isOraclePPTOn_run_unitHandler {Op α : Type} [DecidableEq Op]
    {encOp : Op ↪ List Bool} {encOut : α ↪ List Bool}
    {adv : ℕ → List Bool → FunctionOracleComp Op α} (hadv : IsOraclePPT encOut adv)
    (handler : ℕ → Op × List Bool → StateT Unit (FunctionOracleComp Bool) (List Bool))
    (hhandler : IsOraclePPTOn (encHandlerCall (encProd encUnary encBits) encOp (encFinEnum Unit))
      (encProd encBits (encFinEnum Unit))
      fun ⟨caller, req, s⟩ => handler caller.1 req s) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encOut (encFinEnum Unit))
      fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (handler caller.1))
          (adv caller.1 [])).run () :=
  hadv.run_interpret_preprocess_open_of_finite (operationEncoding := encOp)
    (stateEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ()) (by realize_ppt) hhandler (.const ())

/-- `cpaToAEAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_cpaToAEAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary) (bit : Bool)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cpaToAEAdversary ctBound bit adversary) := by
  have := isOraclePPTOn_run_unitHandler (encOp := encFinEnum Unit) hadversary
    (fun n => cpaToAEHandler n (ctBound n) bit) (by realize_ppt [cpaToAEHandler])
  realize_ppt [cpaToAEAdversary]

/-- `cpaToAEAdversary` answers each CPA request with at most one encryption request, so a cost
`c` per channel is bounded by `c false` per CPA query. -/
private theorem isCostBounded_cpaToAEAdversary (c : Bool → ℕ) (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Q : ℕ} (aux : List Bool)
    (hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ : Unit × List Bool => c false)
      (adversary n []) Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => c req.1)
      (cpaToAEAdversary ctBound bit adversary n aux) Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => c false) (fun req _ => ?_)
    hq ()).bind_pure
  dsimp only [cpaToAEHandler, StateT.run]
  by_cases hlen : ((undelimit req.2).length == n && (dropDelimited req.2).length == n) = true
  · simp only [hlen, ↓reduceIte, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.isCostBounded_query (fun req : Bool × List Bool => c req.1) _
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ _

/-- `cpaToAEAdversary` makes at most `Qe` encryption queries when `adversary` makes at most
`Qe` CPA queries. -/
theorem isEncryptionQueryBounded_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Qe : ℕ} (aux : List Bool)
    (hq : (adversary n []).IsQueryBounded Qe) :
    IsEncryptionQueryBounded
      (cpaToAEAdversary ctBound bit adversary n aux) Qe :=
  isCostBounded_cpaToAEAdversary (fun b => if b then 0 else 1) ctBound bit aux hq

/-- `cpaToAEAdversary` issues `0` decryption queries. -/
theorem isDecryptionQueryBounded_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    (adversary : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    IsDecryptionQueryBounded
      (cpaToAEAdversary ctBound bit adversary n aux) 0 :=
  isCostBounded_cpaToAEAdversary (fun b => if b then 1 else 0) ctBound bit aux
    (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _)

/-- One step of `cpaToAEHandler` against the real oracle, after forgetting all state, is one step
of the left-or-right CPA encryption oracle. -/
private theorem map_runWith_cpaToAEHandler (E : SymmetricCipher) (ctBound : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (k : List Bool)
    (hctBound : ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length ≤ ctBound n)
    (request : Unit × List Bool) (state : Unit × List (List Bool)) :
    ((ProbOracleComp.runWith (fun q s => ProbComp.eval (E.aeRealOracle n k q s))
        ((cpaToAEHandler n (ctBound n) bit request).run state.1) state.2).map
      (fun result => (result.1.1, result.1.2, result.2))).map Prod.fst =
      ProbComp.eval (symmetricCPAReplyOn (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n))
        E.encrypt n k bit request) := by
  simp only [StateT.run, cpaToAEHandler, symmetricCPAReplyOn]
  by_cases hlenEq : ((undelimit request.2).length == n && (dropDelimited request.2).length == n) =
      true
  · have hmbLen : (if bit then dropDelimited request.2 else undelimit request.2).length = n := by
      cases bit <;> simp_all
    simp only [hlenEq, ↓reduceIte, Functor.map_map, aeRealOracle, Bool.false_eq_true,
      hmbLen, beq_self_eq_true, Prod.map_apply, id_eq, runWith_norm, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun ct hct => ?_).trans (PMF.bind_pure _)
    rw [List.take_of_length_le (hctBound _ hmbLen ct hct)]
  · simp only [hlenEq, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- When `ctBound n` bounds the ciphertext lengths of `n`-bit messages, running
`cpaToAEAdversary ctBound bit adversary` in the real world has the same output distribution as
running `adversary` in `cpaGame` with challenge bit `bit`. -/
theorem eval_aeRealGame_cpaToAEAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.aeRealGame (cpaToAEAdversary ctBound bit adversary) n) =
      ProbComp.eval (E.cpaGame adversary bit n) := by
  simp only [aeRealGame, cpaGame, symmetricCPAGameOn, cpaToAEAdversary, runWith_norm, pmf_norm]
  peel_binds k
  exact (PMF.bind_pure_comp Prod.fst _).trans <|
    ProbOracleComp.runWith_map_fst_of_reply _ _
      (map_runWith_cpaToAEHandler E ctBound bit n k (hctBound k k_mem)) (adversary n []) ((), [])

/-- In the ideal world the fixed bit of `cpaToAEAdversary` makes no difference. -/
private theorem eval_aeIdealGame_cpaToAEAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (E.aeIdealGame (cpaToAEAdversary ctBound true adversary) n) =
      ProbComp.eval (E.aeIdealGame (cpaToAEAdversary ctBound false adversary) n) := by
  have hstep (k : List Bool) (request : Unit × List Bool) (u v : Unit) :
      ProbOracleComp.runWith (fun q s => ProbComp.eval (E.aeIdealOracle n k q s))
          ((cpaToAEHandler n (ctBound n) true request).run u) v =
        ProbOracleComp.runWith (fun q s => ProbComp.eval (E.aeIdealOracle n k q s))
          ((cpaToAEHandler n (ctBound n) false request).run u) v := by
    simp only [StateT.run, cpaToAEHandler]
    by_cases hlen : ((undelimit request.2).length == n && (dropDelimited request.2).length == n) =
        true
    · simp only [hlen, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      simp only [aeIdealOracle, Bool.false_eq_true, ↓reduceIte, hlen.1, hlen.2, beq_self_eq_true,
        runWith_norm]
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
  simp only [aeIdealGame, cpaToAEAdversary, runWith_norm, pmf_norm, hstep]

/-- The CPA advantage of `adversary` is at most the sum of the real/ideal advantages of
`cpaToAEAdversary ctBound false adversary` and `cpaToAEAdversary ctBound true adversary`, when
`ctBound n` bounds the ciphertext lengths of `n`-bit messages. -/
theorem advantage_cpaGame_le_aeRealGame_aeIdealGame (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    Game.advantage (ProbComp.eval (E.cpaGame adversary false n))
        (ProbComp.eval (E.cpaGame adversary true n)) ≤
      Game.advantage (ProbComp.eval (E.aeRealGame (cpaToAEAdversary ctBound false adversary) n))
          (ProbComp.eval (E.aeIdealGame (cpaToAEAdversary ctBound false adversary) n)) +
        Game.advantage (ProbComp.eval (E.aeRealGame (cpaToAEAdversary ctBound true adversary) n))
          (ProbComp.eval (E.aeIdealGame (cpaToAEAdversary ctBound true adversary) n)) := by
  game_trans using [eval_aeRealGame_cpaToAEAdversary E ctBound adversary false n hctBound,
    le_rfl,
    (eval_aeIdealGame_cpaToAEAdversary E ctBound adversary n).symm,
    le_rfl,
    eval_aeRealGame_cpaToAEAdversary E ctBound adversary true n hctBound]

/-- Real/ideal authenticated encryption implies adaptive CPA security (`INDCPA`). -/
theorem RealIdealAE.indcpa {E : SymmetricCipher} (h : E.RealIdealAE) : E.INDCPA := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hfalse := h _ (isOraclePPT_cpaToAEAdversary hctBoundPoly false hadversary)
  have htrue := h _ (isOraclePPT_cpaToAEAdversary hctBoundPoly true hadversary)
  negligible using fun n =>
    advantage_cpaGame_le_aeRealGame_aeIdealGame E ctBound adversary n (hctBound n)

/-! ### Real/ideal security implies ciphertext integrity -/

/-- Stateful handler for `ciToAEAdversary`: send each encryption request of the CI adversary to
the encryption channel, truncating the reply to `ctBound`. -/
@[expose]
noncomputable def ciToAEHandler (ctBound : ℕ) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Bool) (List Bool) :=
  fun _ => (fun ct => (ct, ())) <$> (List.take ctBound <$> ProbOracleComp.query (false, request.2))

/-- Reduction from `ciGame` to the real/ideal experiment: run the CI adversary with its encryption
requests sent to the encryption channel, submit its candidate ciphertext to the decryption channel,
and output `true` exactly when the reply encodes an accepted decryption. -/
@[expose]
noncomputable def ciToAEAdversary (ctBound : ℕ → ℕ) (adversary : CIAdversary) : CCAAdversary :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ciToAEHandler (ctBound n)))
      (adversary n [])).run ()
    let reply ← List.take 1 <$> ProbOracleComp.query (true, out.1)
    return reply == [true]

/-- `ciToAEAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ciToAEAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : CIAdversary} (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT encBool (ciToAEAdversary ctBound adversary) := by
  have := isOraclePPTOn_run_unitHandler (encOp := encFinEnum Unit) hadversary
    (fun n => ciToAEHandler (ctBound n)) (by realize_ppt [ciToAEHandler])
  realize_ppt [ciToAEAdversary]

/-- `ciToAEAdversary` forwards each CI encryption request as one encryption request and then makes
one decryption request, so a cost `c` per channel is at most `Q + c true` when the CI adversary
costs at most `Q` at `c false` per query. -/
private theorem isCostBounded_ciToAEAdversary (c : Bool → ℕ) (ctBound : ℕ → ℕ)
    {adversary : CIAdversary} {n Q : ℕ} (aux : List Bool)
    (hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ : Unit × List Bool => c false)
      (adversary n []) Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => c req.1)
      (ciToAEAdversary ctBound adversary n aux) (Q + c true) := by
  refine OracleComp.IsCostBounded.bind (n := Q) (m := c true)
    (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => c false) (fun _ _ => by
      simp only [ciToAEHandler, StateT.run, OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.isCostBounded_query (fun req : Bool × List Bool => c req.1) _) hq ())
    fun _ => ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (fun req : Bool × List Bool => c req.1) _)).bind_pure

/-- `ciToAEAdversary` makes at most `Qe` encryption queries when `adversary` makes at most `Qe`
CI encryption queries. -/
theorem isEncryptionQueryBounded_ciToAEAdversary (ctBound : ℕ → ℕ)
    {adversary : CIAdversary} {n Qe : ℕ} (aux : List Bool)
    (hq : (adversary n []).IsQueryBounded Qe) :
    IsEncryptionQueryBounded (ciToAEAdversary ctBound adversary n aux) Qe :=
  (isCostBounded_ciToAEAdversary (fun b => if b then 0 else 1) ctBound aux hq).mono (by simp)

/-- `ciToAEAdversary` issues at most `1` decryption query. -/
theorem isDecryptionQueryBounded_ciToAEAdversary (ctBound : ℕ → ℕ)
    (adversary : CIAdversary) (n : ℕ) (aux : List Bool) :
    IsDecryptionQueryBounded (ciToAEAdversary ctBound adversary n aux) 1 :=
  (isCostBounded_ciToAEAdversary (fun b => if b then 1 else 0) ctBound aux
    (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _)).mono
    (by simp)

/-- One step of the CI encryption oracle, with its ciphertext log paired with the handler's unit
state, is one step of `ciToAEHandler` against the real oracle. -/
private theorem map_ciEncryptionOracle_eq_runWith_ciToAEHandler (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (n : ℕ) (k : List Bool)
    (hctBound : ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length ≤ ctBound n)
    (request : Unit × List Bool) (queried : List (List Bool)) :
    (ProbComp.eval (E.ciEncryptionOracle n k request queried)).map (fun x => (x.1, (), x.2)) =
      (ProbOracleComp.runWith (fun q s => ProbComp.eval (E.aeRealOracle n k q s))
          ((ciToAEHandler (ctBound n) request).run ()) queried).map
        (fun result => (result.1.1, result.1.2, result.2)) := by
  simp only [ciEncryptionOracle, StateT.run, ciToAEHandler, Functor.map_map, aeRealOracle,
    Bool.false_eq_true, ↓reduceIte, runWith_norm]
  by_cases hlen : (request.2.length == n) = true
  · simp only [hlen, ↓reduceIte, Prod.map_apply, id_eq, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    rw [List.take_of_length_le (hctBound _ (beq_iff_eq.mp hlen) ct hct)]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, pmf_norm, List.take_nil, Prod.map_apply, id_eq]

/-- When `ctBound n` bounds the ciphertext lengths of `n`-bit messages,
`ciToAEAdversary ctBound adversary` outputs `true` in the real world exactly as often as `adversary`
wins `ciGame`. -/
theorem eval_aeRealGame_ciToAEAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CIAdversary) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.aeRealGame (ciToAEAdversary ctBound adversary) n) =
      ProbComp.eval (E.ciGame adversary n) := by
  simp only [aeRealGame, ciGame, ciToAEAdversary, runWith_norm, pmf_norm]
  peel_binds k
  rw [← ProbOracleComp.runWith_map_state _ _ (fun queried => ((), queried))
    (map_ciEncryptionOracle_eq_runWith_ciToAEHandler E ctBound n k (hctBound k k_mem))
    (adversary n []) []]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, queried⟩ _ => ?_
  simp only [aeRealOracle, ↓reduceIte, pmf_norm]
  cases queried.contains out <;> cases E.decrypt n k out <;> simp

/-- In the ideal world, `ciToAEAdversary ctBound adversary` always outputs `false`. -/
theorem eval_aeIdealGame_ciToAEAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CIAdversary) (n : ℕ) :
    ProbComp.eval (E.aeIdealGame (ciToAEAdversary ctBound adversary) n) = PMF.pure false := by
  simp only [aeIdealGame, ciToAEAdversary, runWith_norm, pmf_norm]
  simp [aeIdealOracle, StateT.run, PMF.bind_const]

/-- The CI winning probability of `adversary` equals the real/ideal advantage of
`ciToAEAdversary ctBound adversary`, when `ctBound n` bounds the ciphertext lengths of `n`-bit
messages. -/
theorem succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (adversary : CIAdversary) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    Game.succProbability (ProbComp.eval (E.ciGame adversary n)) =
      Game.advantage (ProbComp.eval (E.aeRealGame (ciToAEAdversary ctBound adversary) n))
        (ProbComp.eval (E.aeIdealGame (ciToAEAdversary ctBound adversary) n)) := by
  rw [eval_aeIdealGame_ciToAEAdversary, Game.advantage_pure_false,
    eval_aeRealGame_ciToAEAdversary E ctBound adversary n hctBound]

/-- Real/ideal authenticated encryption implies ciphertext integrity (`CiphertextIntegrity`). -/
theorem RealIdealAE.ciphertextIntegrity {E : SymmetricCipher} (h : E.RealIdealAE) :
    E.CiphertextIntegrity := by
  refine CiphertextIntegrity.of_negligible fun adversary hadversary => ?_
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hae := h _ (isOraclePPT_ciToAEAdversary hctBoundPoly hadversary)
  negligible using fun n =>
    (succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame E ctBound adversary n
      (hctBound n)).le

/-! ### CCA security and ciphertext integrity imply real/ideal security -/

/-- Stateful handler for `aeToCCAAdversary`. A decryption request `(true, ct)` is sent to the CCA
decryption channel, with the reply truncated to `decBound n ct`. An encryption request
`(false, msg)` is sent to the CCA encryption channel as the left-or-right request
`delimit msg ++ List.replicate n false`, whose left message is `msg` and whose right message is the
all-zero message, with the reply truncated to `ctBound`. -/
@[expose]
noncomputable def aeToCCAHandler (n ctBound : ℕ) (decBound : ℕ → List Bool → ℕ)
    (request : Bool × List Bool) : StateT Unit (FunctionOracleComp Bool) (List Bool) :=
  fun _ =>
    if request.1 then
      (fun reply => (reply, ())) <$>
        (List.take (decBound n request.2) <$> ProbOracleComp.query (true, request.2))
    else
      (fun ct => (ct, ())) <$>
        (List.take ctBound <$>
          ProbOracleComp.query (false, delimit request.2 ++ List.replicate n false))

/-- Reduction from the real/ideal experiment to `ccaGame`: run the real/ideal adversary against
`aeToCCAHandler`, which turns each encryption request into a left-or-right request between the
message and the all-zero message. With challenge bit `false` the adversary sees the real world;
with challenge bit `true` and every decryption rejected (`ccaRejectGame`) it sees the ideal
world. -/
@[expose]
noncomputable def aeToCCAAdversary (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (adversary : CCAAdversary) : CCAAdversary :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (aeToCCAHandler n (ctBound n) decBound))
      (adversary n [])).run ()
    return out.1

/-- `aeToCCAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_aeToCCAAdversary {ctBound : ℕ → ℕ} {decBound : ℕ → List Bool → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : CCAAdversary} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (aeToCCAAdversary ctBound decBound adversary) := by
  have := isOraclePPTOn_run_unitHandler (encOp := encBool) hadversary
    (fun n => aeToCCAHandler n (ctBound n) decBound) (by realize_ppt [aeToCCAHandler])
  realize_ppt [aeToCCAAdversary]

/-- `aeToCCAAdversary` forwards encryption and decryption requests channel by channel, so it
preserves every cost that depends only on the channel. -/
private theorem isCostBounded_aeToCCAAdversary (c : Bool → ℕ) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Q : ℕ} (aux : List Bool)
    (hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => c req.1)
      (adversary n []) Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => c req.1)
      (aeToCCAAdversary ctBound decBound adversary n aux) Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret
    (cost' := fun req : Bool × List Bool => c req.1)
    (cost := fun req : Bool × List Bool => c req.1) (fun req _ => by
      dsimp only [aeToCCAHandler, StateT.run]
      split_ifs with hdec
      all_goals
        simp only [OracleComp.isCostBounded_map_iff]
        simpa [hdec] using
          ProbOracleComp.isCostBounded_query (fun req : Bool × List Bool => c req.1) _)
    hq ()).bind_pure

/-- `aeToCCAAdversary` preserves encryption-query budgets. -/
theorem isEncryptionQueryBounded_aeToCCAAdversary (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Qe : ℕ} (aux : List Bool)
    (hq : IsEncryptionQueryBounded (adversary n []) Qe) :
    IsEncryptionQueryBounded
      (aeToCCAAdversary ctBound decBound adversary n aux) Qe :=
  isCostBounded_aeToCCAAdversary (fun b => if b then 0 else 1) ctBound decBound aux hq

/-- `aeToCCAAdversary` preserves decryption-query budgets. -/
theorem isDecryptionQueryBounded_aeToCCAAdversary (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {adversary : CCAAdversary} {n Qd : ℕ} (aux : List Bool)
    (hq : IsDecryptionQueryBounded (adversary n []) Qd) :
    IsDecryptionQueryBounded
      (aeToCCAAdversary ctBound decBound adversary n aux) Qd :=
  isCostBounded_aeToCCAAdversary (fun b => if b then 1 else 0) ctBound decBound aux hq

/-- One step of the real oracle, with its record paired with the handler's unit state, is one step
of `aeToCCAHandler` against the CCA oracle with challenge bit `false`. -/
private theorem map_aeRealOracle_eq_runWith_aeToCCAHandler (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (n : ℕ) (k : List Bool)
    (hctBound : ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length ≤ ctBound n)
    (hdecBound : ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct)
    (request : Bool × List Bool) (queried : List (List Bool)) :
    (ProbComp.eval (E.aeRealOracle n k request queried)).map (fun x => (x.1, (), x.2)) =
      (ProbOracleComp.runWith (fun q s => ProbComp.eval (E.ccaOracle n k false q s))
          ((aeToCCAHandler n (ctBound n) decBound request).run ()) queried).map
        (fun result => (result.1.1, result.1.2, result.2)) := by
  cases hreq : request.1
  · simp only [aeRealOracle, aeToCCAHandler, StateT.run, hreq, Bool.false_eq_true, ↓reduceIte,
      Functor.map_map, ccaOracle, undelimit_delimit_append, dropDelimited_delimit_append,
      List.length_replicate, beq_self_eq_true, Bool.and_true, runWith_norm]
    by_cases hlen : (request.2.length == n) = true
    · simp only [hlen, ↓reduceIte, Prod.map_apply, id_eq, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
      rw [List.take_of_length_le (hctBound _ (beq_iff_eq.mp hlen) ct hct)]
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte, pmf_norm, List.take_nil, Prod.map_apply,
        id_eq]
  · simp only [aeRealOracle, aeToCCAHandler, StateT.run, hreq, ↓reduceIte, Functor.map_map,
      ccaOracle, runWith_norm]
    split_ifs <;>
      simp only [pmf_norm, List.take_nil, Prod.map_apply, id_eq,
        List.take_of_length_le (hdecBound request.2)]

/-- When `ctBound n` and `decBound n` bound the ciphertext and decryption-reply lengths, running
`aeToCCAAdversary ctBound decBound adversary` in `ccaGame` with challenge bit `false` has the same
output distribution as running `adversary` in the real world. -/
theorem eval_ccaGame_aeToCCAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    ProbComp.eval (E.ccaGame (aeToCCAAdversary ctBound decBound adversary) false n) =
      ProbComp.eval (E.aeRealGame adversary n) := by
  simp only [ccaGame, aeRealGame, aeToCCAAdversary, runWith_norm, pmf_norm]
  peel_binds k
  rw [← ProbOracleComp.runWith_map_state _ _ (fun queried : List (List Bool) => ((), queried))
    (map_aeRealOracle_eq_runWith_aeToCCAHandler E ctBound decBound n k (hctBound k k_mem)
      (hdecBound k k_mem)) (adversary n []) []]
  simp only [pmf_norm]

/-- One step of `aeToCCAHandler` against the all-reject CCA oracle with challenge bit `true`, after
forgetting all state, is one step of the ideal oracle. -/
private theorem map_runWith_aeToCCAHandler_eq_aeIdealOracle (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (n : ℕ) (k : List Bool)
    (hctBound : ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length ≤ ctBound n)
    (request : Bool × List Bool) (state : Unit × List (List Bool)) :
    ((ProbOracleComp.runWith (fun q s => ProbComp.eval (E.ccaRejectOracle n k true q s))
        ((aeToCCAHandler n (ctBound n) decBound request).run state.1) state.2).map
      (fun result => (result.1.1, result.1.2, result.2))).map (fun x => (x.1, ())) =
      ProbComp.eval (E.aeIdealOracle n k request ()) := by
  cases hreq : request.1
  · simp only [aeIdealOracle, aeToCCAHandler, StateT.run, hreq, Bool.false_eq_true, ↓reduceIte,
      Functor.map_map, ccaRejectOracle, undelimit_delimit_append, dropDelimited_delimit_append,
      List.length_replicate, beq_self_eq_true, Bool.and_true, runWith_norm]
    by_cases hlen : (request.2.length == n) = true
    · simp only [hlen, ↓reduceIte, Prod.map_apply, id_eq, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
      rw [List.take_of_length_le (hctBound _ (by simp) ct hct)]
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte, pmf_norm, List.take_nil, Prod.map_apply,
        id_eq]
  · simp only [aeIdealOracle, aeToCCAHandler, StateT.run, hreq, ↓reduceIte, Functor.map_map,
      ccaRejectOracle, runWith_norm, pmf_norm, List.take_nil, Prod.map_apply, id_eq]

/-- When `ctBound n` bounds the ciphertext lengths of `n`-bit messages, running
`aeToCCAAdversary ctBound decBound adversary` in `ccaRejectGame` with challenge bit `true` has the
same output distribution as running `adversary` in the ideal world. -/
theorem eval_ccaRejectGame_aeToCCAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.ccaRejectGame (aeToCCAAdversary ctBound decBound adversary) true n) =
      ProbComp.eval (E.aeIdealGame adversary n) := by
  simp only [ccaRejectGame, aeIdealGame, aeToCCAAdversary, runWith_norm, pmf_norm]
  peel_binds k
  rw [← ProbOracleComp.runWith_map_state _ _ (fun _ : Unit × List (List Bool) => ())
    (map_runWith_aeToCCAHandler_eq_aeIdealOracle E ctBound decBound n k (hctBound k k_mem))
    (adversary n []) ((), [])]
  simp only [pmf_norm]

/-- **Real/ideal advantage bound.** If `aeToCCAAdversary ctBound decBound adversary` makes at most
`Qd n` decryption queries, and `ctBound n` and `decBound n` bound the ciphertext and
decryption-reply lengths, then the real/ideal advantage of `adversary` is at most the CCA advantage
of that reduction plus `dyadicSize (Qd n - 1)` times the CI winning probability of
`ccaToCIAdversary` built from it. -/
theorem advantage_aeRealGame_aeIdealGame_le (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (n : ℕ)
    (hq : IsDecryptionQueryBounded (aeToCCAAdversary ctBound decBound adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    (Game.advantage (ProbComp.eval (E.aeRealGame adversary n))
        (ProbComp.eval (E.aeIdealGame adversary n)) : ℝ) ≤
      (Game.advantage
          (ProbComp.eval (E.ccaGame (aeToCCAAdversary ctBound decBound adversary) false n))
          (ProbComp.eval (E.ccaGame (aeToCCAAdversary ctBound decBound adversary) true n)) : ℝ) +
        (dyadicSize (Qd n - 1) : ℝ) *
          (Game.succProbability (ProbComp.eval (E.ciGame
            (ccaToCIAdversary ctBound Qd true (aeToCCAAdversary ctBound decBound adversary)) n)) :
            ℝ) := by
  have hhop := (advantage_ccaGame_ccaRejectGame_le_sum E ctBound Qd
    (aeToCCAAdversary ctBound decBound adversary) true n hq hctBound).trans
    (sum_succProbability_ccaToCIAtIndexAdversary_le E ctBound Qd true
      (aeToCCAAdversary ctBound decBound adversary) n)
  game_trans using [eval_ccaGame_aeToCCAAdversary E ctBound decBound adversary n hctBound hdecBound,
    le_rfl,
    hhop,
    eval_ccaRejectGame_aeToCCAAdversary E ctBound decBound adversary n hctBound]

/-- CCA security and ciphertext integrity imply real/ideal security. -/
theorem realIdealAE_of_indcca_of_ciphertextIntegrity {E : SymmetricCipher} (hcca : E.INDCCA)
    (hci : E.CiphertextIntegrity) : E.RealIdealAE := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecBoundPoly, hdecBound⟩ := E.exists_decryption_length_bound
  have hred := isOraclePPT_aeToCCAAdversary hctBoundPoly hdecBoundPoly hadversary
  obtain ⟨Q, hQPoly, -, hqbounds⟩ := hred.exists_computable_queryBound
  have hq (n : ℕ) : IsDecryptionQueryBounded (aeToCCAAdversary ctBound decBound adversary n [])
      (Q n) :=
    isDecryptionQueryBounded_of_isQueryBounded <| by
      simpa only [List.length_nil, Nat.add_zero] using (hqbounds n []).1
  have hccaNeg := hcca _ hred
  have hciNeg := hci.negligible
    (ccaToCIAdversary ctBound Q true (aeToCCAAdversary ctBound decBound adversary))
    (isOraclePPT_ccaToCIAdversary hctBoundPoly hQPoly true hred)
  negligible using fun n =>
    advantage_aeRealGame_aeIdealGame_le E ctBound Q decBound adversary n (hq n) (hctBound n)
      (hdecBound n)

/-! ### The equivalences -/

/-- Real/ideal security implies the library's `AuthenticatedEncryption`
(`INDCPA ∧ CiphertextIntegrity`). -/
theorem RealIdealAE.authenticatedEncryption {E : SymmetricCipher} (h : E.RealIdealAE) :
    E.AuthenticatedEncryption :=
  ⟨h.indcpa, h.ciphertextIntegrity⟩

/-- Real/ideal security implies adaptive left-or-right CCA security. -/
theorem RealIdealAE.indcca {E : SymmetricCipher} (h : E.RealIdealAE) : E.INDCCA :=
  h.authenticatedEncryption.indcca

/-- The library's `AuthenticatedEncryption` implies real/ideal security. -/
theorem AuthenticatedEncryption.realIdealAE {E : SymmetricCipher}
    (hAE : E.AuthenticatedEncryption) : E.RealIdealAE :=
  realIdealAE_of_indcca_of_ciphertextIntegrity hAE.indcca hAE.2

/-- Real/ideal security is equivalent to CCA security and integrity against fresh ciphertexts. -/
theorem realIdealAE_iff_indcca_and_ciphertextIntegrity (E : SymmetricCipher) :
    E.RealIdealAE ↔ E.INDCCA ∧ E.CiphertextIntegrity :=
  ⟨fun h => ⟨h.indcca, h.ciphertextIntegrity⟩,
    fun h => realIdealAE_of_indcca_of_ciphertextIntegrity h.1 h.2⟩

/-- Fixed-length variant of [Katz and Lindell, §5.2.1, Theorem 5.5, p. 153][KatzLindell2020].
Real/ideal security on `n`-bit encryption queries is equivalent to adaptive left-or-right CCA
security and unforgeability for a fresh plaintext. Definition 5.1 uses a single challenge pair
with ordinary encryption and decryption oracles. -/
theorem realIdealAE_iff_indcca_and_encForge (E : SymmetricCipher) :
    E.RealIdealAE ↔ E.INDCCA ∧ E.EncForge :=
  E.realIdealAE_iff_indcca_and_ciphertextIntegrity.trans <|
    and_congr_right fun hcca => ⟨CiphertextIntegrity.encForge, hcca.ciphertextIntegrity⟩

/-- Real/ideal security is equivalent to the library's `AuthenticatedEncryption`. -/
theorem realIdealAE_iff_authenticatedEncryption (E : SymmetricCipher) :
    E.RealIdealAE ↔ E.AuthenticatedEncryption :=
  ⟨RealIdealAE.authenticatedEncryption, AuthenticatedEncryption.realIdealAE⟩

end SymmetricCipher

end Cslib.Crypto
