/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CCA
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# CCA security of encrypted-key encapsulation

The encrypted-key KEM of [BonehShoup2023], Exercise 12.5(f), has the advantage of an explicit
adversary in the equal-length PKE CCA experiment restricted to the ciphertext space `ctSpace`. The
reduction samples two independent keys, retains the first, and forwards the KEM adversary's
adaptive decapsulation queries unchanged. Both experiments reject the exact challenge word and any
word outside `ctSpace` with `[]` (`encOption encBits none`), and preserve `Option` replies inside
`ctSpace`, including the distinction between `none` (`[]`) and `some []` (`[true]`).

Only postchallenge KEM queries are claimed. The source PKE notion permits queries in both
phases; this reduction uses zero queries in its first phase. Correctness and honest algorithm
efficiency are separate from indistinguishability. The security parameter remains `n`, while
the sampled keys have length `keyLen n`, including length zero.

The security theorem is a step toward Exercise 12.5(f), printed p. 514, not the exercise itself:
its premise `WordINDCCA2` admits every pair of equal-length bit strings as a challenge, where the
exercise's scheme `E_a` is defined over `(K, C_a)` and encrypts only KEM keys (#5293). Decryption
queries outside `ctSpace` (`C_a = C_kem`) are answered with rejection `[]` without invoking
`decrypt`, matching Attack Game 12.1 and Exercise 12.5 on an efficiently recognizable `ctSpace`.

## Main definitions

* `Cslib.Crypto.Encryption.kemToCCAAdversary`: the exact-loss reduction.

## Main results

* `Cslib.Crypto.Encryption.isPPTOn_kemCCAGames_encryptKeyEncaps`: native closed games.
* `Cslib.Crypto.Encryption.decrypt_encryptKeyEncaps_some`: supported-output correctness.
* `Cslib.Crypto.Encryption.isPPT_kemToCCAAdversary`: native oracle runtime certificate.
* `Cslib.Crypto.Encryption.advantage_encryptKeyEncaps_cca_eq`: exact advantage preservation.
* `Cslib.Crypto.Encryption.WordINDCCA2.indistinguishable_encryptKeyEncaps`:
  CCA-secure PKE gives a KEM secure against adaptive decapsulation queries (a step toward
  Exercise 12.5(f)).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 12.5(f), p. 514.
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- The CPA reduction's chosen-message sampler, followed by the oracle distinguisher with all
its decapsulation queries forwarded unchanged. The first stage makes no external query. -/
noncomputable def kemToCCAAdversary (keyLen : ℕ → ℕ)
    (distinguisher : OracleDistinguisher) : CCA2AdversaryOf (List Bool) where
  choose n pk := ProbOracleComp.sample (kemToPKEChoose keyLen n pk)
  guess n state ct := distinguisher n
    (encPair encBits (encPair encBits encBits) (undelimit state, (dropDelimited state, ct)))

/-- The source PKE experiment's prechallenge oracle is unused by this reduction. -/
theorem kemToCCAAdversary_choose_isQueryBounded (keyLen : ℕ → ℕ)
    (distinguisher : OracleDistinguisher) (n : ℕ) (pk : List Bool) :
    ((kemToCCAAdversary keyLen distinguisher).choose n pk).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample _

/-- Native uniform strict oracle PPT for the reduction. The key-length computation is charged
in unary; the reduction does not execute key generation, encryption or decryption. -/
theorem isPPT_kemToCCAAdversary {keyLen : ℕ → ℕ} {distinguisher : OracleDistinguisher}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hdist : IsOraclePPT encBool distinguisher) :
    (kemToCCAAdversary keyLen distinguisher).IsPPT encBits :=
  ⟨(isPPTOn_kemToPKEChoose hkeyLen).isOraclePPTOn.isOraclePPT, by ppt [kemToCCAAdversary]⟩

private theorem eval_cca2GameOn_kemToCCAAdversary (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (bit : Bool) (n : ℕ) :
    ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyGen encrypt
      (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none)
      (kemToCCAAdversary keyLen distinguisher) bit n) =
      (do
        let keys ← ProbComp.eval (keyGen n)
        let k₀ ← BitString.uniformList (keyLen n)
        let k₁ ← BitString.uniformList (keyLen n)
        let ct ← ProbComp.eval (encrypt n keys.1 (if bit then k₁ else k₀))
        ProbComp.eval
          (kemCCAContinuation ctSpace decrypt distinguisher n keys.2 keys.1 k₀ ct)) := by
  simp only [pmf_norm, cca2GameOn, kemToCCAAdversary, kemToPKEChoose, kemCCAContinuation,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample,
    BitString.eval_sampleList, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, encPair_apply,
    encBits_apply, apply_ite ProbComp.eval]
  congr 1 with keys : 1
  refine PMF.bind_congr_on_support _ _ _ fun k₀ hk₀ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
  simp [BitString.length_of_mem_support_uniformList hk₀,
    BitString.length_of_mem_support_uniformList hk₁]

/-- The first chosen-message CCA experiment is the real KEM experiment, including all adaptive
decapsulation replies. -/
theorem eval_cca2GameOn_kemToCCAAdversary_false (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyGen encrypt
      (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none)
      (kemToCCAAdversary keyLen distinguisher) false n) =
      ProbComp.eval (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt)
        decrypt distinguisher n) := by
  rw [eval_cca2GameOn_kemToCCAAdversary]
  simp [kemCCARealGame, kemRealGameWith, encryptKeyEncaps, ProbComp.eval_bind,
    BitString.eval_sampleList, PMF.bind_const]

/-- The second chosen-message CCA experiment is the ideal KEM experiment. The same secret key,
`ctSpace` guard, and ciphertext determine the oracle while the retained key is independent of the
encrypted key. -/
theorem eval_cca2GameOn_kemToCCAAdversary_true (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyGen encrypt
      (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none)
      (kemToCCAAdversary keyLen distinguisher) true n) =
      ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt)
        decrypt distinguisher n) := by
  rw [eval_cca2GameOn_kemToCCAAdversary]
  simp only [pmf_norm, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
    BitString.eval_sampleList, ↓reduceIte]
  congr 1 with keys : 1
  rw [PMF.bind_comm]
  congr 1 with k : 1
  rw [PMF.bind_comm]

/-- Loss one in the adaptive CCA experiment restricted to `ctSpace`. There is no correctness premise
and no error term: the reduction preserves both output distributions. -/
theorem advantage_encryptKeyEncaps_cca_eq (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt)
        decrypt distinguisher n))
      (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt)
        decrypt distinguisher n)) =
    Encryption.advantage (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyGen
      encrypt (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none)
      (kemToCCAAdversary keyLen distinguisher)) n := by
  rw [advantage, eval_cca2GameOn_kemToCCAAdversary_false, eval_cca2GameOn_kemToCCAAdversary_true]

/-- CCA-secure word PKE on ciphertext space `ctSpace` gives its encrypted-key KEM security against
adaptive decapsulation queries on `ctSpace`: a step toward [BonehShoup2023], Exercise 12.5(f), not
the cited result, because the premise `WordINDCCA2` covers every pair of equal-length messages,
where the exercise assumes 1CCA security of a scheme over `(K, C_a)` (#5293).

The exercise's scheme `E_a` is defined over `(K, C_a)` (Exercise 11.9(e), printed p. 461), so its
messages are only the KEM keys, and in Attack Game 12.1 (printed pp. 467–468) its decryption
queries lie in `C_a`. Both the premise and the conclusion restrict decryption/decapsulation queries
to `ctSpace` (`C_a = C_kem`), answering words outside `ctSpace` with rejection `[]` without
invoking `decrypt`. However, `WordINDCCA2` still admits every equal-length pair of bit strings as a
challenge (#5293): a scheme that is 1CCA secure on `K` but leaks on messages of another length
meets the exercise's premise and not this one. The reduction `kemToCCAAdversary` challenges only
with `keyLen n`-bit keys, and it forwards the KEM adversary's decapsulation queries unchanged.

The KEM adversary receives one challenge and may query adaptively afterwards. The conclusion's KEM
games give it `pk` alongside the challenge, which only strengthens the conclusion (and matches the
KEM premise of `hybrid_indcca2On`). The security assertion uses the existing indistinguishability
and native oracle PPT predicates. -/
theorem WordINDCCA2.indistinguishable_encryptKeyEncaps
    {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hsecure : WordINDCCA2 keyGen encrypt
      (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none))
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen encrypt) decrypt D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen encrypt) decrypt D n)) (IsOraclePPT encBool) := by
  intro distinguisher hdist
  simpa only [advantage_encryptKeyEncaps_cca_eq] using
    hsecure (kemToCCAAdversary keyLen distinguisher)
      (isPPT_kemToCCAAdversary hkeyLen hdist)

/-- Both closed KEM experiments have native strict-PPT realizations when `ctSpace`, the honest
algorithms, and the adversary do. The exact game equalities reuse the existing finite-machine
certificates for the complete CCA experiment, including the cost of answering adaptive oracle
requests. -/
theorem isPPTOn_kemCCAGames_encryptKeyEncaps
    {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    {distinguisher : OracleDistinguisher}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
      (fun p => encrypt p.1 p.2.1 p.2.2))
    (hdecrypt : ComputableInPolyTime (fun p => decrypt p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) (encOption encBits))
    (hdist : IsOraclePPT encBool distinguisher) :
    IsPPTOn encUnary encBool
      (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt distinguisher) ∧
    IsPPTOn encUnary encBool
      (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt
        distinguisher) := by
  have hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => p.2.2.1.length == p.2.2.2.length)
      (encPair encUnary (encPair encBits (encPair encBits encBits))) encBool := by fun_prop
  have hspace : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => ctSpace p.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool :=
    hctSpace.comp (show ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (p.1, p.2.2))
      (encPair encUnary (encPair encBits encBits)) (encPair encUnary encBits) by fun_prop)
  have hdecOn : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => if ctSpace p.1 p.2.2 then decrypt p.1 p.2.1 p.2.2
        else none)
      (encPair encUnary (encPair encBits encBits)) (encOption encBits) :=
    ComputableInPolyTime.ite hspace hdecrypt (.const none)
  have hgame := isPPTOn_cca2GameOn
    (valid := fun _ _ (m₀ m₁ : List Bool) => m₀.length == m₁.length)
    (decrypt := fun n sk ct => if ctSpace n ct then decrypt n sk ct else none)
    hvalid hkeyGen hencrypt hdecOn
    (isPPT_kemToCCAAdversary hkeyLen hdist)
  exact ⟨(hgame false).congr (fun n => eval_cca2GameOn_kemToCCAAdversary_false _ _ _ _ _ _ n),
    (hgame true).congr (fun n => eval_cca2GameOn_kemToCCAAdversary_true _ _ _ _ _ _ n)⟩

/-- Supported encrypted keys decrypt to `some key`; invalid ciphertexts may still return
`none`. In particular successful decapsulation of an empty key is not rejection. -/
theorem decrypt_encryptKeyEncaps_some {keyLen : ℕ → ℕ}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    {n : ℕ} {pk sk k ct : List Bool}
    (hcorrect : ∀ m c, m.length = keyLen n →
      c ∈ (ProbComp.eval (encrypt n pk m)).support → decrypt n sk c = some m)
    (h : (k, ct) ∈ (ProbComp.eval (encryptKeyEncaps keyLen encrypt n pk)).support) :
    decrypt n sk ct = some k := by
  simp only [encryptKeyEncaps, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨k', hk, ct', hct, heq⟩ := h
  cases heq
  exact hcorrect _ _ (BitString.length_of_mem_support_uniformList hk) hct

end Cslib.Crypto.Encryption
