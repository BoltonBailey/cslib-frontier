/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Fresh-Message Encryption Unforgeability

This module defines fresh-message encryption unforgeability (`EncForge`) for symmetric ciphers,
following [Katz and Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
Section 5.2, Definition 5.2 (printed p. 151). In `encForgeGame`, an adaptive `CIAdversary` queries
an encryption oracle on `n`-bit plaintexts (logging the queried plaintexts `queriedMsgs`) and wins
by outputting a candidate ciphertext `ct` that decrypts to `some m` for a fresh plaintext
`!queriedMsgs.contains m`.

Ciphertext integrity (`ciGame`, [BonehShoup2023], Definition 9.1) implies `EncForge`
(`succProbability_encForgeGame_le_ciGame`, `CiphertextIntegrity.encForge`). For
`encryptThenMAC E M hctLen`, ordinary fresh-message MAC unforgeability (`M.EUFCMA`, without
`M.SUFCMA`) already suffices for `(encryptThenMAC E M hctLen).EncForge`
(`succProbability_encForgeGame_encryptThenMAC_le`, `encForge_encryptThenMAC`, [KatzLindell2020],
Exercise 5.5, printed p. 165).

The generic composition separations stated in terms of `EncForge` are in
`CslibFrontier/Crypto/Computational/Encryption/CompositionCounterexamples.lean`.

## Main definitions

* `Cslib.Crypto.SymmetricCipher.encForgeOracle`, `encForgeGame`, `EncForge`: fresh-message
  encryption unforgeability experiment and security predicate ([KatzLindell2020], Definition 5.2).
* `Cslib.Crypto.SymmetricCipher.ciPairOracle`: encryption oracle logging `(msg, ct)` pairs, whose
  two projections recover `encForgeOracle` and `ciEncryptionOracle`.

## Main results

* `Cslib.Crypto.SymmetricCipher.isPPTOn_encForgeGame`, `isPPT_encForgeGame`: the experiment is
  uniformly strict PPT.
* `Cslib.Crypto.SymmetricCipher.succProbability_encForgeGame_le_ciGame`,
  `Cslib.Crypto.SymmetricCipher.CiphertextIntegrity.encForge`: ciphertext integrity implies
  fresh-message encryption unforgeability.
* `Cslib.Crypto.succProbability_encForgeGame_encryptThenMAC_le`,
  `Cslib.Crypto.encForge_encryptThenMAC`: Encrypt-then-MAC with an `EUFCMA`-secure MAC satisfies
  `EncForge` ([KatzLindell2020], Exercise 5.5).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 5.2 (Definition 5.2, p. 151) and Exercise 5.5 (p. 165).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.1 (pp. 358-360) and Section 9.4.1 (pp. 367-369).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace SymmetricCipher

/-! ### Fresh-Message Encryption Unforgeability (`encForgeGame`, `EncForge`, KL Definition 5.2) -/

/-- Stateful encryption oracle for the fresh-message encryption unforgeability game
([KatzLindell2020], Section 5.2, Definition 5.2, printed p. 151): if `request.2.length == n`,
encrypt `request.2` under `k`, prepend `request.2` to `queriedMsgs`, and return the ciphertext;
otherwise return `[]` without modifying `queriedMsgs`. -/
noncomputable def encForgeOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedMsgs =>
    if request.2.length == n then do
      let ct ← E.encrypt n k request.2
      return (ct, request.2 :: queriedMsgs)
    else
      return ([], queriedMsgs)

/-- Pair-logging encryption oracle recording `(msg, ct)` pairs for each valid `n`-bit query.
Projecting `Prod.fst` yields `encForgeOracle` and projecting `Prod.snd` yields
`ciEncryptionOracle`. -/
noncomputable def ciPairOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun queriedPairs =>
    if request.2.length == n then do
      let ct ← E.encrypt n k request.2
      return (ct, (request.2, ct) :: queriedPairs)
    else
      return ([], queriedPairs)

/-- The fresh-message encryption unforgeability experiment `Enc-Forge`
([KatzLindell2020], Section 5.2, Definition 5.2, printed p. 151): sample `k ← E.keyGen n`, run
`adversary n []` against `E.encForgeOracle n k`, and accept when `E.decrypt n k out.1` succeeds
with a plaintext `m` that was never queried (`!out.2.contains m`). -/
noncomputable def encForgeGame (E : SymmetricCipher) (adversary : CIAdversary) (n : ℕ) :
    ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.encForgeOracle n k)) (adversary n [])).run []
  return (E.decrypt n k out.1).isSome && !out.2.contains ((E.decrypt n k out.1).getD [])

/-- Running an oracle-PPT adversary against `encForgeOracle` is uniformly strict PPT in `(n, k)`. -/
@[program_certificate]
theorem isPPTOn_run_encForgeOracle (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (E.encForgeOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  E.isPPTOn_run_loggingEncryptionOracle (allow := fun _ => true) (by fun_prop)
    (logEntry := fun m _ => m) (by fun_prop) hadversary

/-- The fresh-message encryption unforgeability experiment is uniformly strict PPT in the unary
security parameter. -/
@[program_certificate, fun_prop]
theorem isPPTOn_encForgeGame (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPTOn encUnary encBool (E.encForgeGame adversary) := by
  have _ := E.isPPTOn_run_encForgeOracle hadversary
  realize_ppt [encForgeGame]

/-- The fresh-message encryption unforgeability experiment is uniformly strict PPT, independently of
unused auxiliary input. -/
@[program_certificate]
theorem isPPT_encForgeGame (E : SymmetricCipher) {adversary : CIAdversary}
    (hadversary : IsOraclePPT encBits adversary) :
    IsPPT encBool (fun n _ => E.encForgeGame adversary n) :=
  ((E.isPPTOn_encForgeGame hadversary).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- Fresh-message encryption unforgeability (`EncForge`, [KatzLindell2020]): every uniform strict
`IsOraclePPT encBits` adversary has negligible probability of outputting a ciphertext that decrypts
to an unqueried plaintext. This is plaintext integrity, [BonehShoup2023], Exercise 9.15 (p. 395):
the ciphertext integrity game, Attack Game 9.1 (pp. 358–359), won when the output decrypts to a
message that was never queried. Encryption queries on words other than `n`-bit messages are
answered with `[]`. -/
def EncForge (E : SymmetricCipher) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBits)

/-- `EncForge` gives negligible winning probability in `encForgeGame` for every oracle-PPT
adversary. -/
theorem EncForge.negligible {E : SymmetricCipher} (h : E.EncForge)
    (adversary : CIAdversary) (hadversary : IsOraclePPT encBits adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (E.encForgeGame adversary n))) := by
  simpa only [Game.advantage_pure_false] using h adversary hadversary

/-- Establish `EncForge` by bounding every oracle-PPT adversary's winning probability. -/
theorem EncForge.of_negligible {E : SymmetricCipher}
    (h : ∀ adversary, IsOraclePPT encBits adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (E.encForgeGame adversary n)))) :
    E.EncForge := by
  intro adversary hadversary
  simpa only [Game.advantage_pure_false] using h adversary hadversary

/-- Running an adaptive program against `encForgeOracle` produces the exact same distribution as
running it against `ciPairOracle` and projecting the pair log via `Prod.fst`. -/
theorem eval_run_encForgeOracle_eq_map_fst_ciPairOracle (E : SymmetricCipher)
    (n : ℕ) (k : List Bool) (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.encForgeOracle n k)) prog).run []) =
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.ciPairOracle n k)) prog).run [])).map
      (fun (a, s') => (a, s'.map Prod.fst)) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.eval_run_interpret]
  exact (ProbOracleComp.run_interpret_map_state _ _ (List.map Prod.fst) (fun ⟨⟨⟩, _⟩ _ => by
    unfold ciPairOracle encForgeOracle
    split_ifs <;> simp [pmf_norm]) prog []).symm

/-- Running an adaptive program against `ciEncryptionOracle` produces the exact same distribution as
running it against `ciPairOracle` and projecting the pair log via `Prod.snd`. -/
theorem eval_run_ciEncryptionOracle_eq_map_snd_ciPairOracle (E : SymmetricCipher)
    (n : ℕ) (k : List Bool) (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.ciEncryptionOracle n k)) prog).run []) =
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.ciPairOracle n k)) prog).run [])).map
      (fun (a, s') => (a, s'.map Prod.snd)) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.eval_run_interpret]
  exact (ProbOracleComp.run_interpret_map_state _ _ (List.map Prod.snd) (fun ⟨⟨⟩, _⟩ _ => by
    unfold ciPairOracle ciEncryptionOracle
    split_ifs <;> simp [pmf_norm]) prog []).symm

private theorem not_contains_snd_of_fresh_decrypt (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support)
    (ct : List Bool) (queriedPairs : List (List Bool × List Bool))
    (hinv : ∀ pair ∈ queriedPairs,
      pair.1.length = n ∧ pair.2 ∈ (ProbComp.eval (E.encrypt n k pair.1)).support)
    (hfresh : (queriedPairs.map Prod.fst).contains ((E.decrypt n k ct).getD []) = false) :
    (queriedPairs.map Prod.snd).contains ct = false := by
  rw [Bool.eq_false_iff]
  intro hmemCt
  obtain ⟨pair, hpairMem, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmemCt)
  obtain ⟨hmsgLen, hctSupport⟩ := hinv pair hpairMem
  have hmemMsg : ((E.decrypt n k pair.2).getD []) ∈ queriedPairs.map Prod.fst := by
    rw [E.decrypt_encrypt n k hk pair.1 hmsgLen pair.2 hctSupport, Option.getD_some]
    exact List.mem_map_of_mem hpairMem
  exact Bool.false_ne_true (hfresh.symm.trans (List.contains_iff_mem.mpr hmemMsg))

private theorem mem_support_of_logsEncryptions (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (oracle : Unit × List Bool → StateT (List (List Bool × List Bool)) ProbComp (List Bool))
    (hstep : ∀ msg s a s', (a, s') ∈ (ProbComp.eval (oracle ((), msg) s)).support →
      s' = s ∨ msg.length = n ∧
        ∃ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, s' = (msg, ct) :: s)
    (prog : FunctionOracleComp Unit (List Bool))
    (result : List Bool) (queriedPairs : List (List Bool × List Bool))
    (hmem : (result, queriedPairs) ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
        prog).run [])).support) :
    ∀ pair ∈ queriedPairs,
      pair.1.length = n ∧ pair.2 ∈ (ProbComp.eval (E.encrypt n k pair.1)).support := by
  rw [ProbOracleComp.eval_run_interpret] at hmem
  refine ProbOracleComp.run_interpret_invariant
    (fun q s => ProbComp.eval (oracle q s))
    (fun s => ∀ pair ∈ s,
      pair.1.length = n ∧ pair.2 ∈ (ProbComp.eval (E.encrypt n k pair.1)).support)
    ?_ prog [] (by simp) result queriedPairs hmem
  intro ⟨⟨⟩, msg⟩ s hs a s' hmemStep pair hpair
  rcases hstep msg s a s' hmemStep with rfl | ⟨hlen, ct, hct, rfl⟩
  · exact hs pair hpair
  · rcases List.mem_cons.mp hpair with rfl | htail
    · exact ⟨hlen, hct⟩
    · exact hs pair htail

private theorem mem_support_ciPairOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (prog : FunctionOracleComp Unit (List Bool))
    (result : List Bool) (queriedPairs : List (List Bool × List Bool))
    (hmem : (result, queriedPairs) ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.ciPairOracle n k)) prog).run [])).support) :
    ∀ pair ∈ queriedPairs,
      pair.1.length = n ∧ pair.2 ∈ (ProbComp.eval (E.encrypt n k pair.1)).support := by
  refine mem_support_of_logsEncryptions E n k (E.ciPairOracle n k) (fun msg s a s' hstep => ?_)
    prog result queriedPairs hmem
  unfold ciPairOracle at hstep
  split_ifs at hstep with hlen
  · supp_cases hstep with ⟨ct, hct, rfl, rfl⟩
    exact Or.inr ⟨beq_iff_eq.mp hlen, _, hct, rfl⟩
  · supp_cases hstep
    exact Or.inl rfl

/-- **Quantitative `EncForge` vs. `CiphertextIntegrity` bound**: for every `SymmetricCipher`,
adaptive adversary, and security parameter `n`, the fresh-message forgery probability in
`encForgeGame` is at most the fresh-ciphertext forgery probability in `ciGame`. -/
theorem succProbability_encForgeGame_le_ciGame (E : SymmetricCipher)
    (adversary : CIAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (E.encForgeGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (E.ciGame adversary n)) := by
  simp only [Game.succProbability, encForgeGame, ciGame, pmf_norm]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ true)
    (PMF.bind_apply_mono_on_support _ true fun k hk => ?_)
  rw [E.eval_run_encForgeOracle_eq_map_fst_ciPairOracle n k (adversary n []),
    E.eval_run_ciEncryptionOracle_eq_map_snd_ciPairOracle n k (adversary n []),
    PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.map_true_mono _ fun out hout hwin => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwin ⊢
  exact ⟨E.not_contains_snd_of_fresh_decrypt n k hk out.1 out.2
    (E.mem_support_ciPairOracle n k (adversary n []) out.1 out.2 hout) hwin.2, hwin.1⟩

/-- Ciphertext integrity (`CiphertextIntegrity`) implies fresh-message encryption unforgeability
(`EncForge`). -/
theorem CiphertextIntegrity.encForge {E : SymmetricCipher} (h : E.CiphertextIntegrity) :
    E.EncForge :=
  h.of_succProbability_le fun adversary _ =>
    E.succProbability_encForgeGame_le_ciGame adversary

end SymmetricCipher

/-! ### KL Exercise 5.5: Encrypt-then-MAC with an `EUFCMA` MAC Satisfies `EncForge` -/

/-- Joint encryption oracle for `encryptThenMAC E M hctLen` recording `(msg, c)` pairs for each
valid `n`-bit plaintext query `msg` and its inner ciphertext `c ← E.encrypt n ke msg`. Projecting
`Prod.fst` recovers `(encryptThenMAC E M hctLen).encForgeOracle`, while projecting `Prod.snd`
recovers the inner ciphertext log of `M.signingOracle n km` in `etmToMACForger`. -/
private noncomputable def etmForgeJointOracle (E : SymmetricCipher) (M : MACScheme) (n : ℕ)
    (ke km : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun queriedPairs =>
    if request.2.length == n then do
      let c ← E.encrypt n ke request.2
      let tag ← M.sign km c
      return (encProd encBits encBits (c, tag), (request.2, c) :: queriedPairs)
    else
      return ([], queriedPairs)

private theorem eval_run_encForgeOracle_encryptThenMAC_eq (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (n : ℕ) (ke km : List Bool) (prog : FunctionOracleComp Unit (List Bool)) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        ((encryptThenMAC E M hctLen).encForgeOracle n (encProd encBits encBits (ke, km)) q s))
      prog [] =
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (etmForgeJointOracle E M n ke km q s)) prog []).map
      (fun (a, s') => (a, s'.map Prod.fst)) := by
  exact (ProbOracleComp.runWith_map_state _ _ (List.map Prod.fst) (fun ⟨⟨⟩, _⟩ _ => by
    unfold etmForgeJointOracle SymmetricCipher.encForgeOracle
    dsimp only [encryptThenMAC]
    rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
    split_ifs <;> simp [pmf_norm]) prog []).symm

private theorem eval_run_etmToMACHandler_signingOracle_eq (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (n : ℕ) (tagBound : ℕ → ℕ) (ke km : List Bool)
    (hke : ke ∈ (ProbComp.eval (E.keyGen n)).support)
    (hkm : km ∈ (ProbComp.eval (M.keyGen n)).support)
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval (M.signingOracle n km q s))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (etmToMACHandler E n (tagBound n) ke))
        prog).run ()) [] =
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (etmForgeJointOracle E M n ke km q s)) prog []).map
      (fun (a, s') => ((a, ()), s'.map Prod.snd)) :=
  ProbOracleComp.runWith_run_interpret_map
    (etmToMACHandler E n (tagBound n) ke)
    (fun q s => ProbComp.eval (M.signingOracle n km q s))
    (fun q s => ProbComp.eval (etmForgeJointOracle E M n ke km q s))
    (fun _ => ()) (List.map Prod.snd)
    (fun ⟨⟨⟩, msg⟩ queriedPairs => by
      dsimp only [etmForgeJointOracle, etmToMACHandler, StateT.run]
      by_cases hlenEq : (msg.length == n) = true
      · simp only [hlenEq, ↓reduceIte, runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
        have hcLen := hctLen n ke hke msg (beq_iff_eq.mp hlenEq) c hc
        simp only [MACScheme.signingOracle, SignatureScheme.signingOracleOn, hcLen,
          beq_self_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
        rw [List.take_of_length_le (htagBound km hkm c hcLen tag htag)]
        rfl
      · simp only [hlenEq, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm])
    prog []

private theorem mem_support_etmForgeJointOracle (E : SymmetricCipher) (M : MACScheme)
    (n : ℕ) (ke km : List Bool) (prog : FunctionOracleComp Unit (List Bool))
    (result : List Bool) (queriedPairs : List (List Bool × List Bool))
    (hmem : (result, queriedPairs) ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (etmForgeJointOracle E M n ke km q s)) prog []).support) :
    ∀ pair ∈ queriedPairs,
      pair.1.length = n ∧ pair.2 ∈ (ProbComp.eval (E.encrypt n ke pair.1)).support := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ← ProbOracleComp.eval_run_interpret] at hmem
  refine SymmetricCipher.mem_support_of_logsEncryptions E n ke (etmForgeJointOracle E M n ke km)
    (fun msg s a s' hstep => ?_) prog result queriedPairs hmem
  unfold etmForgeJointOracle at hstep
  split_ifs at hstep with hlen
  · supp_cases hstep with ⟨c, hc, tag, _, rfl, rfl⟩
    exact Or.inr ⟨beq_iff_eq.mp hlen, _, hc, rfl⟩
  · supp_cases hstep
    exact Or.inl rfl

/-- **Quantitative `EncForge` to `EUFCMA` bound for Encrypt-then-MAC**
([KatzLindell2020], Exercise 5.5, printed p. 165): when `tagBound n` bounds all MAC tag lengths on
`M.msgLen n`-bit ciphertexts under supported keys at security parameter `n`, the `encForgeGame`
winning probability of `adversary` against `encryptThenMAC E M hctLen` is at most the `eufCmaGame`
winning probability of `etmToMACForger E M tagBound adversary` against `M`. -/
theorem succProbability_encForgeGame_encryptThenMAC_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (tagBound : ℕ → ℕ) (adversary : CIAdversary) (n : ℕ)
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n) :
    Game.succProbability (ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (M.eufCmaGame (etmToMACForger E M tagBound adversary) n)) := by
  simp only [Game.succProbability, SymmetricCipher.encForgeGame, MACScheme.eufCmaGame,
    etmToMACForger, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map, pmf_norm]
  rw [show ProbComp.eval ((encryptThenMAC E M hctLen).keyGen n) =
      (ProbComp.eval (E.keyGen n)).bind fun ke =>
        (ProbComp.eval (M.keyGen n)).bind fun km =>
          PMF.pure (encProd encBits encBits (ke, km)) by
    simp only [encryptThenMAC, pmf_norm]]
  simp only [pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval (M.keyGen n))]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ true)
    (PMF.bind_apply_mono_on_support _ true fun ke hke =>
      PMF.bind_apply_mono_on_support _ true fun km hkm => ?_)
  rw [eval_run_encForgeOracle_encryptThenMAC_eq E M hctLen n ke km (adversary n []),
    eval_run_etmToMACHandler_signingOracle_eq E M hctLen n tagBound ke km hke hkm htagBound
      (adversary n []),
    PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.map_true_mono _ fun out hout hwin => ?_
  have hinv := mem_support_etmForgeJointOracle E M n ke km (adversary n []) out.1 out.2 hout
  dsimp only [Function.comp_def, encryptThenMAC, Prod.map, id_eq] at hwin ⊢
  rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits] at hwin
  split_ifs at hwin with hcond
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwin hcond
    have hpairCond : ((encProd encBits encBits (undelimit out.1, dropDelimited out.1) ==
        out.1) && (E.decrypt n ke (undelimit out.1)).isSome) = true :=
      (Bool.and_eq_true _ _).mpr ⟨hcond.1.1, hwin.1⟩
    simp only [hpairCond, ↓reduceIte, hcond.1.2, hcond.2, Bool.true_and, Bool.and_true,
      Bool.not_eq_true']
    exact E.not_contains_snd_of_fresh_decrypt n ke hke (undelimit out.1) out.2 hinv hwin.2
  · simp at hwin

/-- **Encrypt-then-MAC `EncForge` security under `EUFCMA`**
([KatzLindell2020], Exercise 5.5, printed p. 165): if `M` satisfies ordinary fresh-message
existential unforgeability (`M.EUFCMA`), then `encryptThenMAC E M hctLen` satisfies fresh-message
encryption unforgeability (`EncForge`), without requiring `M.SUFCMA` or `E.INDCPA`. -/
theorem encForge_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (heuf : M.EUFCMA) :
    (encryptThenMAC E M hctLen).EncForge := by
  obtain ⟨tagBound, htagBoundPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  apply SymmetricCipher.EncForge.of_negligible
  intro adversary hadversary
  refine negligible_of_le
    (heuf.negligible (etmToMACForger E M tagBound adversary)
      (isOraclePPT_etmToMACForger E M htagBoundPoly hadversary)) fun n => ?_
  exact succProbability_encForgeGame_encryptThenMAC_le E M hctLen tagBound adversary n (htagBound n)

end Cslib.Crypto
