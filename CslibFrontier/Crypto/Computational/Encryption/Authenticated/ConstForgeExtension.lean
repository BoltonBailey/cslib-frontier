/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Generic `constForgeExtension` Separation (`IND-CCA ⇏ CI`)

This module defines `SymmetricCipher.constForgeExtension`, an original/folklore generic
ciphertext-extension transformer illustrating the remark after Theorem 9.1 of [BonehShoup2023]
(Section 9.2.3, p. 363) that chosen-ciphertext security does not imply ciphertext integrity.
Wrapping every honest ciphertext of any symmetric cipher `E` as `false :: ct` while letting the
distinguished dummy word `[true]` decrypt to `some (0^n)` under every key breaks
`OneTimeCiphertextIntegrity` with probability `1` (even at `n = 0`), while `simConstForgeCCA`
simulates both `ccaGame` and `ccaOneTimeGame` with zero distinguishing loss and without increasing
encryption or decryption queries.

By contrast, `CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP/CCA.lean`
(`Cslib.Crypto.PseudorandomFunction.exists_indcca_not_integrity`) formalizes [BonehShoup2023],
Section 9.13, Exercise 9.12(a) (p. 394), building a scheme from any pseudorandom function that lacks
both ciphertext integrity and plaintext integrity. Here `constForgeExtension` instead applies
black-box to any existing `INDCCA` (or `OneTimeINDCCA`) cipher `E` with zero CCA loss, while adding
only a fixed plaintext-independent forgery `[true]` (`0^n`).

## Main definitions

* `Cslib.Crypto.SymmetricCipher.constForgeExtension`: generic ciphertext-extension transformer
  wrapping honest ciphertexts as `false :: ct` and accepting `[true]` as `some (0^n)` (with
  `@[simp]` lemmas for `keyGen`, `encrypt`, `decrypt`, and `ctSpace`).
* `Cslib.Crypto.SymmetricCipher.simConstForgeCCA`: zero-loss query- and oracle-PPT-preserving CCA
  (`oneTime = false`) and one-time CCA (`oneTime = true`) simulator mapping `constForgeExtension E`
  queries to `E` queries.

## Main results

* `Cslib.Crypto.SymmetricCipher.eval_ciGame_constForgeExtension_eq_pure_true`,
  `Cslib.Crypto.SymmetricCipher.eval_ciOneTimeGame_constForgeExtension_eq_pure_true`,
  `Cslib.Crypto.SymmetricCipher.not_oneTimeCiphertextIntegrity_constForgeExtension`: the zero-query
  constant forger `fun _ _ => pure [true]` wins against `constForgeExtension E` with probability
  `1` for every cipher `E`.
* `Cslib.Crypto.SymmetricCipher.eval_ccaGame_constForgeExtension`,
  `Cslib.Crypto.SymmetricCipher.eval_ccaOneTimeGame_constForgeExtension`: exact output-distribution
  equalities between `constForgeExtension E` and `E` under `simConstForgeCCA`.
* `Cslib.Crypto.SymmetricCipher.isEncryptionQueryBounded_simConstForgeCCA`,
  `Cslib.Crypto.SymmetricCipher.isDecryptionQueryBounded_simConstForgeCCA`,
  `Cslib.Crypto.SymmetricCipher.isQueryBounded_simConstForgeCCA`,
  `Cslib.Crypto.SymmetricCipher.isOraclePPT_simConstForgeCCA`: query-budget and strict oracle-PPT
  preservation for `simConstForgeCCA`.
* `Cslib.Crypto.SymmetricCipher.INDCCA.constForgeExtension`,
  `Cslib.Crypto.SymmetricCipher.OneTimeINDCCA.constForgeExtension`: asymptotic `INDCCA` and
  `OneTimeINDCCA` preservation for `constForgeExtension E`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.2.3, remark after Theorem 9.1 (p. 363).
-/

public section

namespace Cslib.Crypto.SymmetricCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Generic `constForgeExtension` Transformer (`IND-CCA ⇏ CI`) -/

private def constForgeDecrypt (E : SymmetricCipher) (n : ℕ) (k ct : List Bool) :
    Option (List Bool) :=
  match ct with
  | [true] => some (List.replicate n false)
  | false :: ct' => E.decrypt n k ct'
  | _ => none

/-- Original/folklore generic ciphertext-extension transformer illustrating the remark after
Theorem 9.1 of [BonehShoup2023] (Section 9.2.3, p. 363): wraps every ciphertext of `E` as
`false :: ct` while adding the public dummy ciphertext `[true]`, which decrypts to `some (0^n)`
under every key. Preserves `INDCCA` and `OneTimeINDCCA` with zero loss while failing
`OneTimeCiphertextIntegrity` with probability `1`. -/
def constForgeExtension (E : SymmetricCipher) : SymmetricCipher where
  keyGen := E.keyGen
  encrypt n k msg := (false :: ·) <$> E.encrypt n k msg
  decrypt := constForgeDecrypt E
  ctSpace n ct := match ct with
    | [true] => true
    | false :: ct' => E.ctSpace n ct'
    | _ => false
  keyGen_ppt := E.keyGen_ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by
    have heq : (fun p : ℕ × List Bool × List Bool => constForgeDecrypt E p.1 p.2.1 p.2.2) =
        fun p => if p.2.2 == [true] then some (List.replicate p.1 false)
          else if p.2.2.take 1 == [false] then E.decrypt p.1 p.2.1 (p.2.2.drop 1)
          else none := funext fun ⟨_, _, ct⟩ => by
            rcases ct with _ | ⟨_ | _, _ | _⟩ <;> rfl
    rw [heq]
    polytime
  decrypt_encrypt n k hk msg hmsg ct hct := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hct
    obtain ⟨ct₀, hct₀, rfl⟩ := hct
    exact E.decrypt_encrypt n k hk msg hmsg ct₀ hct₀
  decrypt_eq_none_of_ctSpace_eq_false n k ct hct := by
    rcases ct with _ | ⟨b, ct'⟩
    · rfl
    · cases b
      · exact E.decrypt_eq_none_of_ctSpace_eq_false n k ct' hct
      · cases ct' <;> simp_all [constForgeDecrypt]

/-- `constForgeExtension E` reuses the key generator of `E`. -/
@[simp] theorem constForgeExtension_keyGen (E : SymmetricCipher) :
    (constForgeExtension E).keyGen = E.keyGen := by rfl

/-- `constForgeExtension E` encrypts by tagging `E.encrypt` outputs with a leading `false`. -/
@[simp] theorem constForgeExtension_encrypt (E : SymmetricCipher) (n : ℕ) (k msg : List Bool) :
    (constForgeExtension E).encrypt n k msg = (false :: ·) <$> E.encrypt n k msg := by rfl

/-- `constForgeExtension E` rejects the empty ciphertext. -/
@[simp] theorem constForgeExtension_decrypt_nil (E : SymmetricCipher) (n : ℕ) (k : List Bool) :
    (constForgeExtension E).decrypt n k [] = none := by rfl

/-- `constForgeExtension E` decrypts the dummy ciphertext `[true]` to `some (0^n)`. -/
@[simp] theorem constForgeExtension_decrypt_singleton_true (E : SymmetricCipher) (n : ℕ)
    (k : List Bool) :
    (constForgeExtension E).decrypt n k [true] = some (List.replicate n false) := by rfl

/-- `constForgeExtension E` delegates `false`-tagged ciphertexts to `E.decrypt`. -/
@[simp] theorem constForgeExtension_decrypt_cons_false (E : SymmetricCipher) (n : ℕ)
    (k ct : List Bool) :
    (constForgeExtension E).decrypt n k (false :: ct) = E.decrypt n k ct := by rfl

/-- `constForgeExtension E` rejects `true`-tagged ciphertexts of length at least `2`. -/
@[simp] theorem constForgeExtension_decrypt_cons_true_cons (E : SymmetricCipher) (n : ℕ)
    (k : List Bool) (b : Bool) (ct : List Bool) :
    (constForgeExtension E).decrypt n k (true :: b :: ct) = none := by rfl

/-- `constForgeExtension E` excludes the empty ciphertext from `ctSpace`. -/
@[simp] theorem constForgeExtension_ctSpace_nil (E : SymmetricCipher) (n : ℕ) :
    (constForgeExtension E).ctSpace n [] = false := by rfl

/-- `constForgeExtension E` includes the dummy ciphertext `[true]` in `ctSpace`. -/
@[simp] theorem constForgeExtension_ctSpace_singleton_true (E : SymmetricCipher) (n : ℕ) :
    (constForgeExtension E).ctSpace n [true] = true := by rfl

/-- `constForgeExtension E` delegates `false`-tagged `ctSpace` membership to `E.ctSpace`. -/
@[simp] theorem constForgeExtension_ctSpace_cons_false (E : SymmetricCipher) (n : ℕ)
    (ct : List Bool) :
    (constForgeExtension E).ctSpace n (false :: ct) = E.ctSpace n ct := by rfl

/-- `constForgeExtension E` excludes `true`-tagged ciphertexts of length at least `2` from
`ctSpace`. -/
@[simp] theorem constForgeExtension_ctSpace_cons_true_cons (E : SymmetricCipher) (n : ℕ)
    (b : Bool) (ct : List Bool) :
    (constForgeExtension E).ctSpace n (true :: b :: ct) = false := by rfl

/-- The zero-query constant forger `fun _ _ => pure [true]` wins `(constForgeExtension E).ciGame`
with probability `1` at every security parameter `n`. -/
theorem eval_ciGame_constForgeExtension_eq_pure_true (E : SymmetricCipher) (n : ℕ) :
    ProbComp.eval ((constForgeExtension E).ciGame (fun _ _ => pure [true]) n) = PMF.pure true := by
  simp [ciGame, constForgeExtension_keyGen, constForgeExtension_decrypt_singleton_true,
    runWith_norm, pmf_norm, PMF.map, PMF.bind_const]

/-- The zero-query constant forger `fun _ _ => pure [true]` wins
`(constForgeExtension E).ciOneTimeGame` with probability `1` at every security parameter `n`. -/
theorem eval_ciOneTimeGame_constForgeExtension_eq_pure_true (E : SymmetricCipher) (n : ℕ) :
    ProbComp.eval ((constForgeExtension E).ciOneTimeGame (fun _ _ => pure [true]) n) =
      PMF.pure true := by
  simp [ciOneTimeGame, constForgeExtension_keyGen, constForgeExtension_decrypt_singleton_true,
    runWith_norm, pmf_norm, PMF.map, PMF.bind_const]

/-- `constForgeExtension E` fails `OneTimeCiphertextIntegrity` for every symmetric cipher `E`. -/
theorem not_oneTimeCiphertextIntegrity_constForgeExtension (E : SymmetricCipher) :
    ¬ (constForgeExtension E).OneTimeCiphertextIntegrity := fun hci =>
  not_negligible_const one_ne_zero <| by
    simpa [Game.succProbability_eq_one_iff.mpr
      (eval_ciOneTimeGame_constForgeExtension_eq_pure_true E _)] using
      hci.negligible (fun _ _ => pure [true]) (by ppt)

private noncomputable def simConstForgeHandler (oneTime : Bool) (n ctBound : ℕ)
    (decBound : ℕ → List Bool → ℕ) (req : Bool × List Bool) :
    StateT Bool (FunctionOracleComp Bool) (List Bool) :=
  fun already =>
    if req.1 then
      if req.2 == [true] then
        pure (encSilentOption encBits (some (List.replicate n false)), already)
      else if req.2.take 1 == [false] then
        (·, already) <$>
          (List.take (decBound n (req.2.drop 1)) <$> ProbOracleComp.query (true, req.2.drop 1))
      else pure ([], already)
    else
      if (!oneTime || !already) &&
          ((undelimit req.2).length == n) && ((dropDelimited req.2).length == n) then
        (fun ct => (false :: ct, oneTime)) <$>
          (List.take ctBound <$> ProbOracleComp.query (false, req.2))
      else pure ([], already)

/-- Zero-loss CCA (`oneTime = false`) and one-time CCA (`oneTime = true`) simulator translating
`constForgeExtension E` oracle queries into `E` oracle queries. -/
noncomputable def simConstForgeCCA (oneTime : Bool) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) : CCAAdversary :=
  fun n aux => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (simConstForgeHandler oneTime n (ctBound n) decBound))
      (adversary n aux)).run false
    return out.1

private noncomputable def ccaOracleWith (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (n : ℕ) (k : List Bool) (bit : Bool) (request : Bool × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queried =>
    if request.1 then
      if queried.contains request.2 then
        return ([], queried)
      else
        return (encSilentOption encBits (E.decrypt n k request.2), queried)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if allow queried && (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, ct :: queried)
      else
        return ([], queried)

private theorem ccaOracleWith_eq (E : SymmetricCipher) :
    ccaOracleWith E (fun _ => true) = E.ccaOracle ∧
      ccaOracleWith E List.isEmpty = E.oneTimeCCAOracle := by
  refine ⟨?_, ?_⟩ <;> funext n k bit req q
  · cases req.1 <;> rfl
  · cases q <;> rfl

private theorem simConstForge_joint_preserve {E : SymmetricCipher} {oneTime : Bool}
    {allow : List (List Bool) → Bool} {ctBound : ℕ → ℕ} {decBound : ℕ → List Bool → ℕ}
    {n : ℕ} {k : List Bool} {bit : Bool} {q : Bool × List Bool} {s₁ : Bool} {s₂ : List (List Bool)}
    (hs : s₁ = (oneTime && !s₂.isEmpty)) (ha : (!oneTime || !s₁) = allow s₂)
    {a : List Bool} {s₁' : Bool} {s₂' : List (List Bool)}
    (hsupp : ((a, s₁'), s₂') ∈ (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (ccaOracleWith E allow n k bit q s))
        ((simConstForgeHandler oneTime n (ctBound n) decBound q).run s₁) s₂).support) :
    s₁' = (oneTime && !s₂'.isEmpty) := by
  rcases q with ⟨_ | _, word⟩ <;> simp only [simConstForgeHandler, StateT.run, ha,
    Bool.false_eq_true, ↓reduceIte] at hsupp <;> split_ifs at hsupp <;>
    simp_all [ccaOracleWith, apply_ite ProbComp.eval, runWith_norm, pmf_norm] <;>
    rcases hsupp with ⟨_, hmem, ⟨_, rfl⟩, rfl⟩ <;> split_ifs at hmem <;> simp_all

private theorem simConstForge_joint_step {E : SymmetricCipher} {oneTime : Bool}
    {allow : List (List Bool) → Bool} {ctBound : ℕ → ℕ} {decBound : ℕ → List Bool → ℕ}
    {n : ℕ} {k : List Bool} (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) {bit : Bool}
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct)
    {q : Bool × List Bool} {s₁ : Bool} {s₂ : List (List Bool)}
    (ha : (!oneTime || !s₁) = allow s₂) (hallowE : allow (s₂.map (false :: ·)) = allow s₂) :
    (ProbOracleComp.runWith (fun q s => ProbComp.eval (ccaOracleWith E allow n k bit q s))
          ((simConstForgeHandler oneTime n (ctBound n) decBound q).run s₁) s₂).map
        (fun x => (x.1.1, x.2.map (false :: ·))) =
      ProbComp.eval (ccaOracleWith (constForgeExtension E) allow n k bit q
        (s₂.map (false :: ·))) := by
  rcases q with ⟨_ | _, word⟩ <;> simp only [simConstForgeHandler, StateT.run, ccaOracleWith, ha,
    hallowE, Bool.false_eq_true, ↓reduceIte]
  · by_cases hcond : (allow s₂ && ((undelimit word).length == n) &&
        ((dropDelimited word).length == n)) = true
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, constForgeExtension_encrypt,
        runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
      simp [List.take_of_length_le (hctBound k hk _ (by cases bit <;> grind) ct hct)]
    · simp [hcond, runWith_norm, pmf_norm]
  · rcases word with _ | ⟨_ | _, ct'⟩
    · simp [encSilentOption, runWith_norm, pmf_norm]
    · simp only [runWith_norm, pmf_norm, constForgeExtension_decrypt_cons_false]
      split_ifs <;> simp_all [List.take_of_length_le (hdecBound _), pmf_norm]
    · cases ct' <;> simp [encSilentOption, runWith_norm, pmf_norm]

private theorem eval_ccaGame_constForgeExtension_with (E : SymmetricCipher) (oneTime : Bool)
    (allow : List (List Bool) → Bool)
    (hallowE : ∀ s₁ (l : List (List Bool)),
      s₁ = (oneTime && !l.isEmpty) → (!oneTime || !s₁) = allow l)
    (hmap : ∀ l : List (List Bool), allow (l.map (false :: ·)) = allow l)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    (ProbComp.eval do
        let k ← E.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ccaOracleWith (constForgeExtension E) allow n k bit)) (adversary n [])).run []
        return out.1) =
      (ProbComp.eval do
        let k ← E.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ccaOracleWith E allow n k bit))
          (simConstForgeCCA oneTime ctBound decBound adversary n [])).run []
        return out.1) := by
  simp only [simConstForgeCCA, ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  simpa only [ProbOracleComp.runWith_bind, List.map_nil, runWith_norm, ← PMF.bind_pure_comp,
    pmf_norm, Function.comp_def] using
    (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_run_interpret_map_state_of_invariant
      (simConstForgeHandler oneTime n (ctBound n) decBound)
      (fun q s => ProbComp.eval (ccaOracleWith E allow n k bit q s))
      (fun q s => ProbComp.eval (ccaOracleWith (constForgeExtension E) allow n k bit q s))
      (fun (_ : Bool) l => l.map (false :: ·)) (fun s₁ s₂ => s₁ = (oneTime && !s₂.isEmpty))
      (fun _ _ _ hs _ _ _ => simConstForge_joint_preserve hs (hallowE _ _ hs))
      (fun _ _ _ hs => simConstForge_joint_step hk hctBound (hdecBound k hk) (hallowE _ _ hs)
        (hmap _))
      (adversary n []) false [] (by simp))).symm

/-- Exact zero-loss `PMF` equality between `(constForgeExtension E).ccaGame` and `E.ccaGame`
simulated via `simConstForgeCCA false`. -/
theorem eval_ccaGame_constForgeExtension (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    ProbComp.eval ((constForgeExtension E).ccaGame adversary bit n) =
      ProbComp.eval (E.ccaGame (simConstForgeCCA false ctBound decBound adversary) bit n) := by
  simp only [ccaGame, constForgeExtension_keyGen, ← (ccaOracleWith_eq _).1]
  exact eval_ccaGame_constForgeExtension_with E false (fun _ => true)
    (fun _ _ _ => rfl) (fun _ => rfl) ctBound decBound adversary bit n hctBound hdecBound

/-- Exact zero-loss `PMF` equality between `(constForgeExtension E).ccaOneTimeGame` and
`E.ccaOneTimeGame` simulated via `simConstForgeCCA true`. -/
theorem eval_ccaOneTimeGame_constForgeExtension (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    ProbComp.eval ((constForgeExtension E).ccaOneTimeGame adversary bit n) =
      ProbComp.eval
        (E.ccaOneTimeGame (simConstForgeCCA true ctBound decBound adversary) bit n) := by
  simp only [ccaOneTimeGame, constForgeExtension_keyGen, ← (ccaOracleWith_eq _).2]
  exact eval_ccaGame_constForgeExtension_with E true List.isEmpty
    (fun s₁ l hs => by cases l <;> simp_all) (fun l => by cases l <;> rfl)
    ctBound decBound adversary bit n hctBound hdecBound

private theorem isCostBounded_simConstForgeCCA {oneTime : Bool} {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ} (cost : Bool × List Bool → ℕ)
    (hdec : ∀ word, cost (true, word.drop 1) ≤ cost (true, word))
    {n Q : ℕ} {adversary : CCAAdversary} {aux : List Bool}
    (hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (adversary n aux) Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (simConstForgeCCA oneTime ctBound decBound adversary n aux) Q := by
  simpa only [simConstForgeCCA, bind_pure_comp] using
    ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun ⟨isDec, word⟩ _ => by
      cases isDec <;>
        simp only [simConstForgeHandler, StateT.run, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;>
        simp only [OracleComp.isCostBounded_map_iff, ProbOracleComp.query,
          OracleComp.IsCostBounded.pure]
      · exact OracleComp.IsCostBounded.query (Sum.inr (false, word))
      · exact (OracleComp.IsCostBounded.query (Sum.inr (true, word.drop 1))).mono (hdec word))
      hq false

/-- `simConstForgeCCA` preserves `IsEncryptionQueryBounded` without increasing encryption
queries. -/
theorem isEncryptionQueryBounded_simConstForgeCCA {oneTime : Bool} {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ} {n Qe : ℕ} {adversary : CCAAdversary} {aux : List Bool}
    (h : IsEncryptionQueryBounded (adversary n aux) Qe) :
    IsEncryptionQueryBounded (simConstForgeCCA oneTime ctBound decBound adversary n aux) Qe :=
  isCostBounded_simConstForgeCCA _ (fun _ => le_rfl) h

/-- `simConstForgeCCA` preserves `IsDecryptionQueryBounded` without increasing decryption
queries. -/
theorem isDecryptionQueryBounded_simConstForgeCCA {oneTime : Bool} {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ} {n Qd : ℕ} {adversary : CCAAdversary} {aux : List Bool}
    (h : IsDecryptionQueryBounded (adversary n aux) Qd) :
    IsDecryptionQueryBounded (simConstForgeCCA oneTime ctBound decBound adversary n aux) Qd :=
  isCostBounded_simConstForgeCCA _ (fun _ => le_rfl) h

/-- `simConstForgeCCA` preserves `IsQueryBounded` without increasing total oracle queries. -/
theorem isQueryBounded_simConstForgeCCA {oneTime : Bool} {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ} {n Q : ℕ} {adversary : CCAAdversary} {aux : List Bool}
    (h : (adversary n aux).IsQueryBounded Q) :
    (simConstForgeCCA oneTime ctBound decBound adversary n aux).IsQueryBounded Q :=
  isCostBounded_simConstForgeCCA _ (fun _ => le_rfl) h

/-- `simConstForgeCCA` preserves `IsOraclePPT` when `ctBound` and `decBound` are polynomial-time. -/
theorem isOraclePPT_simConstForgeCCA (oneTime : Bool) {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : CCAAdversary} (h : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (simConstForgeCCA oneTime ctBound decBound adversary) := by
  have := h.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encBool) (stateEncoding := encBool)
    (handler := fun caller => simConstForgeHandler oneTime caller.1 (ctBound caller.1) decBound)
    (prepare := id) (initial := fun _ => false)
    (by fun_prop) (by cases oneTime <;> ppt [simConstForgeHandler]) (.const false)
  ppt [simConstForgeCCA]

private theorem preserve_cca_constForgeExtension (E : SymmetricCipher) (oneTime : Bool)
    (game : SymmetricCipher → CCAAdversary → Bool → ℕ → ProbComp Bool)
    (heval : ∀ ctBound decBound adversary bit n,
      E.CiphertextLengthLE n (ctBound n) →
      (∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
        ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) →
      ProbComp.eval (game (constForgeExtension E) adversary bit n) =
        ProbComp.eval (game E (simConstForgeCCA oneTime ctBound decBound adversary) bit n))
    (h : ∀ adversary, IsOraclePPT encBool adversary →
      Negligible fun n => Game.advantage
        (ProbComp.eval (game E adversary false n)) (ProbComp.eval (game E adversary true n)))
    {adversary : CCAAdversary} (hadv : IsOraclePPT encBool adversary) :
    Negligible fun n => Game.advantage
      (ProbComp.eval (game (constForgeExtension E) adversary false n))
      (ProbComp.eval (game (constForgeExtension E) adversary true n)) := by
  obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecPoly, hdec⟩ := E.exists_decryption_length_bound
  refine (h _ (isOraclePPT_simConstForgeCCA oneTime hctPoly hdecPoly hadv)).congr fun n => ?_
  rw [heval ctBound decBound adversary false n (hct n) (hdec n),
    heval ctBound decBound adversary true n (hct n) (hdec n)]

/-- Asymptotic `INDCCA` preservation: if `E` satisfies `INDCCA`, then so does
`constForgeExtension E` (together with `not_oneTimeCiphertextIntegrity_constForgeExtension`,
illustrating the remark after Theorem 9.1 of [BonehShoup2023], Section 9.2.3, p. 363). -/
theorem INDCCA.constForgeExtension {E : SymmetricCipher} (h : E.INDCCA) :
    (constForgeExtension E).INDCCA := fun _ hadv =>
  preserve_cca_constForgeExtension E false SymmetricCipher.ccaGame
    E.eval_ccaGame_constForgeExtension h hadv

/-- Asymptotic `OneTimeINDCCA` preservation: if `E` satisfies `OneTimeINDCCA`, then so does
`constForgeExtension E`. -/
theorem OneTimeINDCCA.constForgeExtension {E : SymmetricCipher} (h : E.OneTimeINDCCA) :
    (constForgeExtension E).OneTimeINDCCA := fun _ hadv =>
  preserve_cca_constForgeExtension E true SymmetricCipher.ccaOneTimeGame
    E.eval_ccaOneTimeGame_constForgeExtension h hadv

end Cslib.Crypto.SymmetricCipher
