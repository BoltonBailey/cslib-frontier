/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Committing
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Primitives.PRF.Finite
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop

/-!
# Synthetic-IV (SIV) Misuse-Resistant and Committing Authenticated Encryption

This module provides a reusable Layer-A formalization of Synthetic-IV (SIV) misuse-resistant
authenticated encryption — specifically the concrete intermediate encryption-only left-or-right
MRAE-CPA and single-forgery misuse-allowing INT-CTXT steps motivated by [RogawayShrimpton2006]
(full version Sections 3–4 and 7: Definition 1 and Definition 5; full all-in-one two-channel
real-or-random `NonceCipher.MRAE` / Theorem 2 with pseudorandom ciphertexts and multi-verification
decryption queries remains open) — together with key/context commitment (`CMT-1`, intermediate
`CMT-2`, `CMT-4`, and the Hash-then-Encrypt `HtE` transform, [BellareHoang2022], July 23, 2024
full version, Section 3, Figure 4, Figure 6, and Theorem 3.1 at `s = 2`, pp. 10–13) directly over
`Cslib.Crypto.NonceCipher`, as used by the C2SP `ChaCha20-Poly1305-SIV` specification
([C2SPChaCha20Poly1305SIV]). Strict oracle-PPT efficiency certificates for the explicit reductions
live in the companion module `CslibFrontier.Crypto.Protocols.AEAD.SIV.Efficiency`.

## Relationship to the canonical `NonceCipher` spine

This module shares the canonical `Cslib.Crypto.NonceCipher` definitions directly wherever the query
or commitment models match:
* **Commitment (`CMT-1`, `CMT-4`):** reuses canonical `NonceCipher.CMTClaim`,
  `NonceCipher.CMTCollision`, `NonceCipher.IsCMT1Collision`, `NonceCipher.IsCMT4Collision`,
  `NonceCipher.isCMT4Collision_iff_ne_claim`, `NonceCipher.cmt1Experiment`, and
  `NonceCipher.cmt4Experiment` verbatim, adding only the intermediate key-and-nonce predicate
  `IsCMT2Collision`, collision-extraction theorems, and the `HtE` wrapper `hteCipher`.
* **INT-CTXT query & forgery types:** reuses canonical `NonceCipher.EncQuery` and
  `NonceCipher.Forgery` (and their `NonceCipher.encEncQuery` / `NonceCipher.encForgery` encodings
  in `SIV.Efficiency`).
* **Intermediate MRAE experiments (`mraeCPAExperiment`, `mraeIntCtxtExperiment`):**
  canonical `NonceCipher.MRAE` (`NonceBased.MRAE`) is an all-in-one two-channel real-or-random
  authenticated encryption game (`EncQuery ⊕ DecQuery`, requiring pseudorandom ciphertexts via
  `sampleCt` and a multi-query decryption oracle). By contrast, `mraeCPAExperiment` isolates the
  concrete encryption-only left-or-right misuse-resistant CPA step (reducing `sivCipher` to PRF of
  `s2v` plus left-or-right random-IV CPA of `enc` without assuming pseudorandom ciphertexts), and
  `mraeIntCtxtExperiment` isolates single-forgery misuse-allowing ciphertext integrity (allowing
  arbitrary nonce reuse across encryption queries, unlike nonce-respecting
  `NonceCipher.intCtxtExperiment`, without a multi-query decryption oracle).

## Structure of the development

1. **Generic SIV constructions (`sivCipher`, `singleKeySIVCipher`)**:
   * `sivCipher s2v enc dec : NonceCipher (K₁ × K₂) M D (T × C') N` computes `t = s2v k₁ ⟨n, d, m⟩`,
     encrypts `c' = enc k₂ t m`, and on decryption computes `m = dec k₂ t c'` and accepts `some m`
     iff `s2v k₁ ⟨n, d, m⟩ = t`.
   * `singleKeySIVCipher s2v enc dec : NonceCipher K M D (T × C') N` is the single-key variant
     where `enc` and `dec` may also read the nonce `n` (matching per-nonce subkey derivation in
     `ChaCha20-Poly1305-SIV`).
   * Correctness holds whenever `dec` left-inverts `enc` (`correct_sivCipher`,
     `correct_singleKeySIVCipher`), and when `enc` also right-inverts `dec` (as for stream-cipher
     XOR), decryption succeeds with `some m` iff encryption of `m` yields the ciphertext
     (`decrypt_sivCipher_eq_some_iff_encrypt`).

2. **Misuse-resistant IND-CPA (`mraeCPAExperiment`, `mraeCPAAdvantage`, `ivCPAExperiment`)**:
   * `mraeCPAExperiment` allows arbitrary nonce reuse across adaptive left-or-right queries
     `⟨pair, d, n⟩`, blocking only duplicate `(n, d, pair.msg₀)` on the left or duplicate
     `(n, d, pair.msg₁)` on the right so deterministic encryption is not trivially distinguished.
   * For `sivCipher`, replacing `s2v k₁` by a uniform random function yields exact distributional
     equality with the random-IV CPA game `ivCPAExperiment` for `enc`, giving the concrete
     reduction `mraeCPAAdvantage_sivCipher_le` with exact query bounds
     (`isQueryBounded_sivCPAToPRF`, `isQueryBounded_sivCPAToIV`).

3. **Single-forgery misuse-resistant ciphertext integrity (`mraeIntCtxtExperiment`,
   `mraeIntCtxtAdvantage`)**:
   * Models single-forgery MRAE INT-CTXT over canonical `NonceCipher.EncQuery` and
     `NonceCipher.Forgery` (one forgery output after arbitrary adaptive encryption queries, rather
     than a `q_V`-decryption-oracle game). Under arbitrary nonce reuse (including repeated
     `(n, d, m)` queries), whenever `enc k₂ t` right-inverts `dec k₂ t` on supported keys, every
     fresh valid forgery `⟨(t*, c'*), d*, n*⟩` either forces a fresh `s2v` evaluation (winning
     with probability `1 / |T|` under a random function) or mismatches a previously queried tag,
     yielding `mraeIntCtxtAdvantage ≤ PRF.advantage (sivIntCtxtToPRF A) + |T|⁻¹`
     (`mraeIntCtxtAdvantage_sivCipher_le`) with query bound `Q + 1`
     (`isQueryBounded_sivIntCtxtToPRF`).

4. **Key and context commitment (`IsCMT2Collision`, `hteCipher`, and canonical `CMT-1` / `CMT-4`)**:
   * Built directly on canonical `NonceCipher.IsCMT1Collision`, `NonceCipher.IsCMT4Collision`,
     `NonceCipher.cmt1Experiment`, and `NonceCipher.cmt4Experiment`.
   * Two-stage SIV `s2v k ⟨n, d, m⟩ = hTag (hSub (k, n), inner k ⟨n, d, m⟩)` extracts an explicit
     collision in `hSub` or `hTag` from every `IsCMT2Collision` / `NonceCipher.IsCMT1Collision`
     (`singleKeySIVCipher_twoStage_cmt2_extract`, `singleKeySIVCipher_twoStage_cmt1_extract`,
     `succProbability_cmt1Experiment_le_twoStage_collision`).
   * The Hash-then-Encrypt wrapper `hteCipher` lifts any `CMT-1` cipher plus collision-resistant
     context hash `hCtx` to `CMT-4` (`hteCipher_cmt4_extract`,
     `succProbability_cmt4Experiment_hteCipher_le`).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.SIV.SIVInput`: `(nonce, ad, msg)` triple authenticated by `s2v`.
* `Cslib.Crypto.Protocols.AEAD.SIV.MRAEQuery`: left-or-right MRAE-CPA query `(pair, ad, nonce)`.
* `Cslib.Crypto.Protocols.AEAD.SIV.MRAECPAState`: state tracking validity and seen left/right
  inputs.
* `Cslib.Crypto.Protocols.AEAD.SIV.sivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher`: generic key-split and single-key SIV
  `NonceCipher` constructions.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeCPAExperiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.mraeCPAAdvantage`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ivCPAExperiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ivCPAAdvantage`: intermediate left-or-right misuse-resistant CPA
  and random-IV CPA games.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeIntCtxtExperiment`,
  `Cslib.Crypto.Protocols.AEAD.SIV.mraeIntCtxtAdvantage`: intermediate single-forgery
  misuse-allowing INT-CTXT experiment over canonical `NonceCipher.EncQuery` and
  `NonceCipher.Forgery`.
* `Cslib.Crypto.Protocols.AEAD.SIV.sivCPAToPRF`, `Cslib.Crypto.Protocols.AEAD.SIV.sivCPAToIV`,
  `Cslib.Crypto.Protocols.AEAD.SIV.sivIntCtxtToPRF`: explicit concrete security reductions.
* `Cslib.Crypto.Protocols.AEAD.SIV.IsCollision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.IsCMT2Collision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.hteToCMT1Collision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.hteCipher`: collision predicate, intermediate `CMT-2` predicate,
  and Hash-then-Encrypt transform over canonical `NonceCipher.CMTCollision`.

## Main results

* `Cslib.Crypto.Protocols.AEAD.SIV.correct_sivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.correct_singleKeySIVCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.decrypt_sivCipher_eq_some_iff_encrypt`,
  `Cslib.Crypto.Protocols.AEAD.SIV.decrypt_singleKeySIVCipher_eq_some_iff_encrypt`: SIV
  correctness and exact decrypt-iff-encrypt characterizations.
* `Cslib.Crypto.Protocols.AEAD.SIV.isQueryBounded_sivCPAToPRF`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isQueryBounded_sivCPAToIV`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isQueryBounded_sivIntCtxtToPRF`: exact query bounds for the
  three reductions.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeCPAAdvantage_sivCipher_le`: concrete intermediate
  encryption-only MRAE-CPA reduction step.
* `Cslib.Crypto.Protocols.AEAD.SIV.mraeIntCtxtAdvantage_sivCipher_le`: concrete intermediate
  single-forgery MRAE INT-CTXT reduction step.
* `Cslib.Crypto.Protocols.AEAD.SIV.isCMT2Collision_of_isCMT1Collision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher_twoStage_cmt2_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher_twoStage_cmt1_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.succProbability_cmt1Experiment_le_twoStage_collision`,
  `Cslib.Crypto.Protocols.AEAD.SIV.correct_hteCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.hteCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.succProbability_cmt4Experiment_hteCipher_le`: committing-AEAD
  collision extractions and Hash-then-Encrypt `CMT-1` to `CMT-4` lifting over canonical
  `NonceCipher.cmt1Experiment` and `NonceCipher.cmt4Experiment`.

## References

* [P. Rogaway and T. Shrimpton, *A Provable-Security Treatment of the Key-Wrap Problem*,
  EUROCRYPT 2006][RogawayShrimpton2006], full version (ePrint 2006/221, Aug. 2007): Sections 3–4
  (Definition 1, pp. 5–9) and Section 7 (Definition 5, pp. 12–13) — background motivation for the
  intermediate SIV MRAE-CPA and single-forgery INT-CTXT steps (full all-in-one Theorem 2 with
  pseudorandom ciphertexts and multi-verification decryption queries remains open).
* [M. Bellare and V. T. Hoang, *Efficient Schemes for Committing Authenticated Encryption*,
  EUROCRYPT 2022][BellareHoang2022], full version (July 23, 2024, ePrint 2022/268): Section 3
  (`CMTD-1`/`CMTD-4` Figure 4 p. 11, Hash-then-Encrypt `HtE` Figure 6 & Theorem 3.1 p. 13, proof
  in Appendix L p. 48).
* [S. Lucas, *ChaCha20-Poly1305-SIV*, C2SP v0.0.1][C2SPChaCha20Poly1305SIV]: motivates generic
  SIV misuse resistance, two-stage key commitment (`CMT-1` / `CMT-2`), and Hash-then-Encrypt.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.SIV

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Domain structures -/

/-- A `(nonce, ad, msg)` input triple authenticated by a synthetic-IV function `s2v`. -/
structure SIVInput (N D M : Type) where
  /-- Nonce input. -/
  nonce : N
  /-- Associated data input. -/
  ad : D
  /-- Plaintext message input. -/
  msg : M
  deriving DecidableEq

instance {N D M : Type} [Fintype N] [Fintype D] [Fintype M] : Fintype (SIVInput N D M) :=
  Fintype.ofEquiv (N × D × M)
    { toFun := fun (n, d, m) => ⟨n, d, m⟩
      invFun := fun inp => (inp.nonce, inp.ad, inp.msg)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- A left-or-right chosen-plaintext query in the MRAE-CPA experiment. -/
structure MRAEQuery (M D N : Type) where
  /-- Left-or-right challenge message pair. -/
  pair : MessagePair M
  /-- Associated data. -/
  ad : D
  /-- Nonce (may repeat across queries). -/
  nonce : N

/-- State of the MRAE-CPA challenger: admissibility flag and lists of previously queried
`(nonce, ad, msg)` triples on the left and right sides. -/
structure MRAECPAState (N D M : Type) where
  /-- `true` while all queries so far have been admissible and non-repeating on both sides. -/
  ok : Bool
  /-- `(nonce, ad, msg₀)` triples queried so far. -/
  seenLeft : List (SIVInput N D M)
  /-- `(nonce, ad, msg₁)` triples queried so far. -/
  seenRight : List (SIVInput N D M)
  deriving DecidableEq

/-! ### Section 1: Generic Synthetic-IV (`SIV`) constructions -/

section Construction

variable {K K₁ K₂ M D T C' N : Type}

/-- Generic key-split Synthetic-IV (`SIV`) authenticated encryption built directly on
`Cslib.Crypto.NonceCipher`. Given a tag/synthetic-IV function `s2v : K₁ → SIVInput N D M → T` and
an IV-based encryption/decryption pair `(enc, dec)` under independent key `k₂ : K₂`:
* `encrypt (k₁, k₂) m d n` computes `t := s2v k₁ ⟨n, d, m⟩` and outputs `(t, enc k₂ t m)`;
* `decrypt (k₁, k₂) (t, c') d n` computes `m := dec k₂ t c'` and returns `some m` iff
  `s2v k₁ ⟨n, d, m⟩ = t`. -/
@[expose] def sivCipher [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) :
    NonceCipher (K₁ × K₂) M D (T × C') N where
  encrypt k m d n :=
    let t := s2v k.1 ⟨n, d, m⟩
    (t, enc k.2 t m)
  decrypt k c d n :=
    let m := dec k.2 c.1 c.2
    if s2v k.1 ⟨n, d, m⟩ = c.1 then some m else none

/-- Single-key Synthetic-IV (`SIV`) cipher where `enc` and `dec` may also depend on the nonce `n`
(supporting per-nonce subkey derivation such as `ChaCha20-Poly1305-SIV`). -/
@[expose] def singleKeySIVCipher [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M) :
    NonceCipher K M D (T × C') N where
  encrypt k m d n :=
    let t := s2v k ⟨n, d, m⟩
    (t, enc k n t m)
  decrypt k c d n :=
    let m := dec k n c.1 c.2
    if s2v k ⟨n, d, m⟩ = c.1 then some m else none

/-- `sivCipher` decryption succeeds with `some m` iff `dec k₂ t c' = m` and `s2v` reproduces `t`. -/
@[simp, scoped grind =]
theorem decrypt_sivCipher_eq_some_iff [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (k : K₁ × K₂) (c : T × C') (d : D) (n : N) (m : M) :
    (sivCipher s2v enc dec).decrypt k c d n = some m ↔
      dec k.2 c.1 c.2 = m ∧ s2v k.1 ⟨n, d, m⟩ = c.1 := by
  simp only [sivCipher]
  split_ifs with h
  · constructor
    · intro hm
      have hm' := Option.some.inj hm
      exact ⟨hm', hm' ▸ h⟩
    · rintro ⟨rfl, _⟩
      rfl
  · constructor
    · intro hm
      cases hm
    · rintro ⟨rfl, hm⟩
      exact (h hm).elim

/-- `singleKeySIVCipher` decryption succeeds with `some m` iff `dec k n t c' = m` and `s2v`
reproduces `t`. -/
@[simp, scoped grind =]
theorem decrypt_singleKeySIVCipher_eq_some_iff [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (k : K) (c : T × C') (d : D) (n : N) (m : M) :
    (singleKeySIVCipher s2v enc dec).decrypt k c d n = some m ↔
      dec k n c.1 c.2 = m ∧ s2v k ⟨n, d, m⟩ = c.1 := by
  simp only [singleKeySIVCipher]
  split_ifs with h
  · constructor
    · intro hm
      have hm' := Option.some.inj hm
      exact ⟨hm', hm' ▸ h⟩
    · rintro ⟨rfl, _⟩
      rfl
  · constructor
    · intro hm
      cases hm
    · rintro ⟨rfl, hm⟩
      exact (h hm).elim

/-- **Correctness of `sivCipher`**: decryption inverts encryption whenever `dec` left-inverts
`enc`. -/
theorem correct_sivCipher [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (hinv : ∀ k₂ t m, dec k₂ t (enc k₂ t m) = m) :
    (sivCipher s2v enc dec).Correct := by
  intro k m d n
  simp [sivCipher, hinv]

/-- **Correctness of `singleKeySIVCipher`**: decryption inverts encryption whenever `dec`
left-inverts `enc`. -/
theorem correct_singleKeySIVCipher [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (hinv : ∀ k n t m, dec k n t (enc k n t m) = m) :
    (singleKeySIVCipher s2v enc dec).Correct := by
  intro k m d n
  simp [singleKeySIVCipher, hinv]

/-- When `enc k₂ t` and `dec k₂ t` are mutual inverses, `sivCipher.decrypt` accepts `c` as `some m`
iff `sivCipher.encrypt` maps `m` to `c`. -/
theorem decrypt_sivCipher_eq_some_iff_encrypt [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (hinv : ∀ k₂ t m, dec k₂ t (enc k₂ t m) = m)
    (hright : ∀ k₂ t c', enc k₂ t (dec k₂ t c') = c')
    (k : K₁ × K₂) (c : T × C') (d : D) (n : N) (m : M) :
    (sivCipher s2v enc dec).decrypt k c d n = some m ↔
      (sivCipher s2v enc dec).encrypt k m d n = c := by
  rw [decrypt_sivCipher_eq_some_iff]
  rcases c with ⟨t, c'⟩
  constructor
  · rintro ⟨rfl, ht⟩
    simp [sivCipher, ht, hright]
  · intro h
    simp only [sivCipher, Prod.mk.injEq] at h
    exact ⟨by rw [← h.2, ← h.1, hinv], h.1⟩

/-- When `enc k n t` and `dec k n t` are mutual inverses, `singleKeySIVCipher.decrypt` accepts `c`
as `some m` iff `singleKeySIVCipher.encrypt` maps `m` to `c`. -/
theorem decrypt_singleKeySIVCipher_eq_some_iff_encrypt [DecidableEq T]
    (s2v : K → SIVInput N D M → T) (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (hinv : ∀ k n t m, dec k n t (enc k n t m) = m)
    (hright : ∀ k n t c', enc k n t (dec k n t c') = c')
    (k : K) (c : T × C') (d : D) (n : N) (m : M) :
    (singleKeySIVCipher s2v enc dec).decrypt k c d n = some m ↔
      (singleKeySIVCipher s2v enc dec).encrypt k m d n = c := by
  rw [decrypt_singleKeySIVCipher_eq_some_iff]
  rcases c with ⟨t, c'⟩
  constructor
  · rintro ⟨rfl, ht⟩
    simp [singleKeySIVCipher, ht, hright]
  · intro h
    simp only [singleKeySIVCipher, Prod.mk.injEq] at h
    exact ⟨by rw [← h.2, ← h.1, hinv], h.1⟩

/-- Sample an independent key pair `(k₁, k₂)` from `sampleK₁` and `sampleK₂`. -/
@[expose] def pairKeyGen (sampleK₁ : ProbComp K₁) (sampleK₂ : ProbComp K₂) :
    ProbComp (K₁ × K₂) := do
  let k₁ ← sampleK₁
  let k₂ ← sampleK₂
  pure (k₁, k₂)

end Construction

/-! ### Shared stateful PRF-handler evaluation helper -/

private theorem eval_interpret_prf_handler {Q R Q' R' S α : Type}
    (handler : Q → StateT S (ProbOracleComp (fun _ : Q' => R')) R)
    (f : Q' → R') (oracle : Q → StateT S PMF R)
    (hstep : ∀ q st,
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
        ((handler q).run st) = oracle q st)
    (A : ProbOracleComp (fun _ : Q => R) α) (init : S) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          handler) A).run init) =
      ProbOracleComp.runWith oracle A init := by
  rw [← OracleComp.evalWith_eq_interpret, ProbOracleComp.evalWith_run_interpret]
  simp only [OracleComp.evalWith_eq_interpret, hstep]

/-! ### Section 2: Misuse-resistant IND-CPA (MRAE-CPA) and IV-CPA -/

section MRAECPA

variable {K K₁ K₂ M D C C' T N : Type}

/-- An adaptive adversary against the MRAE-CPA experiment. -/
abbrev MRAECPAAdversary (M D C N : Type) :=
  ProbOracleComp (fun _ : MRAEQuery M D N => Option C) Bool

/-- An adaptive adversary against the random-IV CPA experiment. -/
abbrev IVCPAAdversary (M C' T : Type) :=
  ProbOracleComp (fun _ : MessagePair M => Option (T × C')) Bool

/-- Admissibility check for one MRAE-CPA query `q` in state `st`: both messages satisfy `valid`,
the nonce satisfies `validNonce`, and neither `(nonce, ad, msg₀)` nor `(nonce, ad, msg₁)` has been
queried previously on its respective side. Arbitrary nonce reuse is permitted. -/
@[expose] def mraeCPAAdmissible [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool)
    (q : MRAEQuery M D N) (st : MRAECPAState N D M) : Bool :=
  st.ok && valid q.pair.msg₀ q.pair.msg₁ && validNonce q.nonce &&
    decide (⟨q.nonce, q.ad, q.pair.msg₀⟩ ∉ st.seenLeft) &&
    decide (⟨q.nonce, q.ad, q.pair.msg₁⟩ ∉ st.seenRight)

/-- Advance `MRAECPAState` after an admissible query `q`. -/
@[expose] def mraeCPAStateStep (q : MRAEQuery M D N) (st : MRAECPAState N D M) :
    MRAECPAState N D M :=
  ⟨true, ⟨q.nonce, q.ad, q.pair.msg₀⟩ :: st.seenLeft,
    ⟨q.nonce, q.ad, q.pair.msg₁⟩ :: st.seenRight⟩

/-- Stateful left-or-right MRAE-CPA challenger oracle on `NonceCipher`. Allows arbitrary nonce
reuse and rejects only inadmissible pairs/nonces or repeated `(nonce, ad, msg₀)` /
`(nonce, ad, msg₁)` queries on either side (totalized via `ok := false` independently of `b`). -/
@[expose] def mraeCPAOracle [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (valid : M → M → Bool) (validNonce : N → Bool)
    (k : K) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M) ProbComp (Option C) :=
  fun st =>
    if mraeCPAAdmissible valid validNonce q st then
      pure (some (E.encrypt k (q.pair.select b) q.ad q.nonce), mraeCPAStateStep q st)
    else
      pure (none, ⟨false, st.seenLeft, st.seenRight⟩)

/-- Intermediate encryption-only left-or-right misuse-resistant IND-CPA experiment for a
`NonceCipher`. Unlike canonical `NonceCipher.mraeRealExperiment` / `NonceCipher.mraeIdealExperiment`
(which model all-in-one two-channel real-or-random AE with pseudorandom ciphertexts and a
decryption oracle, as in [RogawayShrimpton2006] Theorem 2), this weaker intermediate game isolates
encryption-only left-or-right privacy under arbitrary nonce reuse (blocking only duplicate
`(nonce, ad, msg_b)` triples), leaving full two-channel `NonceCipher.MRAE` open. -/
@[expose] def mraeCPAExperiment [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D C N) (b : Bool) : ProbComp Bool := do
  let k ← sampleKey
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeCPAOracle E valid validNonce k b)) A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Distinguishing advantage of `A` in `mraeCPAExperiment`. -/
noncomputable abbrev mraeCPAAdvantage [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D C N) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (mraeCPAExperiment E sampleKey valid validNonce A false))
    (ProbComp.eval (mraeCPAExperiment E sampleKey valid validNonce A true))

/-- Random-IV left-or-right CPA oracle for an IV-based encryption function `enc : K₂ → T → M → C'`:
on each admissible message pair, draws a fresh uniform `t ← T` and returns
`some (t, enc k₂ t (pair.select b))`. -/
@[expose] noncomputable def ivCPAOracle [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (k₂ : K₂) (b : Bool)
    (pair : MessagePair M) : StateT Bool ProbComp (Option (T × C')) :=
  fun ok =>
    if ok && valid pair.msg₀ pair.msg₁ then do
      let t ← ProbComp.uniform T
      pure (some (t, enc k₂ t (pair.select b)), true)
    else
      pure (none, false)

/-- Random-IV left-or-right CPA experiment for `enc : K₂ → T → M → C'`. -/
@[expose] noncomputable def ivCPAExperiment [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂) (valid : M → M → Bool)
    (A : IVCPAAdversary M C' T) (b : Bool) : ProbComp Bool := do
  let k₂ ← sampleK₂
  let (guess, ok) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ivCPAOracle enc valid k₂ b)) A).run true
  return (ok && guess)

/-- Distinguishing advantage of `A` in `ivCPAExperiment`. -/
noncomputable abbrev ivCPAAdvantage [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂) (valid : M → M → Bool)
    (A : IVCPAAdversary M C' T) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (ivCPAExperiment enc sampleK₂ valid A false))
    (ProbComp.eval (ivCPAExperiment enc sampleK₂ valid A true))

/-- Handler for `sivCPAToPRF`: simulates `mraeCPAOracle` using an external PRF oracle for `s2v`
and a locally sampled encryption key `k₂`. -/
@[expose] def sivCPAToPRFHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M) (ProbOracleComp (fun _ : SIVInput N D M => T))
      (Option (T × C')) :=
  fun st =>
    if mraeCPAAdmissible valid validNonce q st then do
      let m := q.pair.select b
      let t ← ProbOracleComp.query ⟨q.nonce, q.ad, m⟩
      pure (some (t, enc k₂ t m), mraeCPAStateStep q st)
    else
      pure (none, ⟨false, st.seenLeft, st.seenRight⟩)

/-- Explicit PRF reduction from MRAE-CPA of `sivCipher` to PRF security of `s2v` at challenge bit
`b`. -/
@[expose] def sivCPAToPRF [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbOracleComp (fun _ : SIVInput N D M => T) Bool := do
  let k₂ ← ProbOracleComp.sample sampleK₂
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sivCPAToPRFHandler enc valid validNonce k₂ b)) A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Handler for `sivCPAToIV`: enforces MRAE-CPA admissibility and non-repetition on `(n, d, m)`
locally and forwards each admissible message pair to the random-IV CPA oracle. -/
@[expose] def sivCPAToIVHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M) (ProbOracleComp (fun _ : MessagePair M => Option (T × C')))
      (Option (T × C')) :=
  fun st =>
    if mraeCPAAdmissible valid validNonce q st then do
      let reply ← ProbOracleComp.query q.pair
      pure (reply, mraeCPAStateStep q st)
    else
      pure (none, ⟨false, st.seenLeft, st.seenRight⟩)

/-- Explicit IV-CPA reduction from MRAE-CPA of `sivCipher` (with idealized `s2v`) to random-IV CPA
security of `enc`. -/
@[expose] def sivCPAToIV [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbOracleComp (fun _ : MessagePair M => Option (T × C')) Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sivCPAToIVHandler valid validNonce)) A).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- `sivCPAToPRF` issues at most one PRF query per MRAE-CPA query of `A`. -/
theorem isQueryBounded_sivCPAToPRF [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    {A : MRAECPAAdversary M D (T × C') N} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (sivCPAToPRF enc sampleK₂ valid validNonce b A).IsQueryBounded Q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun k₂ => ?_
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q st => ?_)
    hQ (MRAECPAState.mk true [] [])).bind_pure
  dsimp only [StateT.run, sivCPAToPRFHandler]
  split_ifs
  · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
  · exact .pure _ 1

/-- `sivCPAToIV` issues at most one IV-CPA query per MRAE-CPA query of `A`. -/
theorem isQueryBounded_sivCPAToIV [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (valid : M → M → Bool) (validNonce : N → Bool)
    {A : MRAECPAAdversary M D (T × C') N} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (sivCPAToIV valid validNonce A).IsQueryBounded Q := by
  refine (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q st => ?_)
    hQ (MRAECPAState.mk true [] [])).bind_pure
  dsimp only [StateT.run, sivCPAToIVHandler]
  split_ifs
  · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
  · exact .pure _ 1

private theorem eval_mraeCPAExperiment [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D C N) (b : Bool) :
    ProbComp.eval (mraeCPAExperiment E sampleKey valid validNonce A b) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (mraeCPAOracle E valid validNonce k b q st))
          A ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeCPAExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

private theorem eval_realExperiment_sivCPAToPRF
    [Fintype K₁] [Nonempty K₁] [DecidableEq N] [DecidableEq D] [DecidableEq M] [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbComp.eval (PRF.realExperiment s2v (sivCPAToPRF enc sampleK₂ valid validNonce b A)) =
      ProbComp.eval (mraeCPAExperiment (sivCipher s2v enc dec)
        (pairKeyGen (ProbComp.uniform K₁) sampleK₂) valid validNonce A b) := by
  rw [PRF.eval_realExperiment, eval_mraeCPAExperiment]
  simp only [sivCPAToPRF, pairKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, interp_norm]
  refine congrArg (PMF.bind (PMF.uniformOfFintype K₁)) (funext fun k₁ => ?_)
  refine congrArg (PMF.bind (ProbComp.eval sampleK₂)) (funext fun k₂ => ?_)
  rw [eval_interpret_prf_handler _ _
    (fun q st => ProbComp.eval
      (mraeCPAOracle (sivCipher s2v enc dec) valid validNonce (k₁, k₂) b q st))
    (fun q st => by
      dsimp only [StateT.run, sivCPAToPRFHandler, mraeCPAOracle, sivCipher]
      split_ifs <;> simp [interp_norm, pmf_norm])]
  rfl

private def cpaCacheInv {N D M T : Type} (b : Bool)
    (st : MRAECPAState N D M × List (SIVInput N D M × T)) : Prop :=
  ∀ x ∈ st.2.map Prod.fst, x ∈ if b then st.1.seenRight else st.1.seenLeft

private noncomputable def cpaIdealOracle
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M × List (SIVInput N D M × T)) PMF (Option (T × C')) :=
  fun st =>
    (ProbOracleComp.runWith
      (memoize fun _ : SIVInput N D M => PMF.uniformOfFintype T)
      ((sivCPAToPRFHandler enc valid validNonce k₂ b q).run st.1) st.2).map
      fun ⟨⟨a, s'⟩, c'⟩ => (a, s', c')

private noncomputable def cpaIVOracle
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N) :
    StateT (MRAECPAState N D M × Bool) PMF (Option (T × C')) :=
  fun st =>
    (ProbOracleComp.runWith
      (fun p ok => ProbComp.eval (ivCPAOracle enc valid k₂ b p ok))
      ((sivCPAToIVHandler valid validNonce q).run st.1) st.2).map
      fun ⟨⟨a, s'⟩, ok'⟩ => (a, s', ok')

private theorem sivCPAToPRF_ideal_step
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N)
    (st : MRAECPAState N D M × List (SIVInput N D M × T))
    (hinv : cpaCacheInv b st) :
    (cpaIdealOracle enc valid validNonce k₂ b q st).map (fun (a, s') => (a, (s'.1, true))) =
      cpaIVOracle enc valid validNonce k₂ b q (st.1, true) := by
  dsimp only [cpaIdealOracle, cpaIVOracle, StateT.run, sivCPAToPRFHandler, sivCPAToIVHandler]
  by_cases hadm : mraeCPAAdmissible valid validNonce q st.1 = true
  · simp only [hadm, ↓reduceIte]
    have hv : valid q.pair.msg₀ q.pair.msg₁ = true := by
      simp only [mraeCPAAdmissible, Bool.and_eq_true] at hadm
      exact hadm.1.1.1.2
    have hfresh : ⟨q.nonce, q.ad, q.pair.select b⟩ ∉
        (if b then st.1.seenRight else st.1.seenLeft) := by
      simp only [mraeCPAAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hadm
      cases b <;> [exact hadm.1.2; exact hadm.2]
    have hnone : st.2.lookup ⟨q.nonce, q.ad, q.pair.select b⟩ = none := by
      rw [List.lookup_eq_none_iff]
      intro e he
      exact bne_iff_ne.mpr fun hkey =>
        hfresh (hinv _ (List.mem_map.mpr ⟨e, he, hkey.symm⟩))
    simp only [runWith_norm, pmf_norm, memoize_of_none _ _ _ hnone, ivCPAOracle,
      Bool.true_and, hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

private theorem sivCPAToPRF_ideal_preserve
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (b : Bool) (q : MRAEQuery M D N)
    (st : MRAECPAState N D M × List (SIVInput N D M × T)) (hinv : cpaCacheInv b st)
    (a : Option (T × C')) (st' : MRAECPAState N D M × List (SIVInput N D M × T))
    (hmem : (a, st') ∈ (cpaIdealOracle enc valid validNonce k₂ b q st).support) :
    cpaCacheInv b st' := by
  dsimp only [cpaIdealOracle, StateT.run, sivCPAToPRFHandler] at hmem
  by_cases hadm : mraeCPAAdmissible valid validNonce q st.1 = true
  · simp only [hadm, ↓reduceIte, runWith_norm, pmf_norm] at hmem
    cases hlk : st.2.lookup ⟨q.nonce, q.ad, q.pair.select b⟩ with
    | some t =>
      simp only [memoize_of_some _ _ _ _ hlk, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      intro x hx
      cases b <;> exact List.mem_cons_of_mem _ (hinv x hx)
    | none =>
      simp only [memoize_of_none _ _ _ hlk, pmf_norm, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨t, _, _, rfl⟩
      intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases b <;> exact List.mem_cons_self
      · cases b <;> exact List.mem_cons_of_mem _ (hinv x hx)
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact hinv

private theorem eval_idealExperiment_sivCPAToPRF
    [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    ProbComp.eval (PRF.idealExperiment (sivCPAToPRF enc sampleK₂ valid validNonce b A)) =
      ProbComp.eval (ivCPAExperiment enc sampleK₂ valid (sivCPAToIV valid validNonce A) b) := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [sivCPAToPRF, ivCPAExperiment, sivCPAToIV, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind (ProbComp.eval sampleK₂)) (funext fun k₂ => ?_)
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (cpaIdealOracle enc valid validNonce k₂ b)
    (cpaIVOracle enc valid validNonce k₂ b)
    (fun st => (st.1, true)) (cpaCacheInv b)
    (sivCPAToPRF_ideal_preserve enc valid validNonce k₂ b)
    (sivCPAToPRF_ideal_step enc valid validNonce k₂ b)
    A (⟨true, [], []⟩, []) (fun _ hx => by simp at hx)
  have hpost := congrArg (PMF.map fun x : Bool × MRAECPAState N D M × Bool =>
    x.2.2 && (x.2.1.ok && x.1)) hsim
  simp only [PMF.map, runWith_norm, pmf_norm, Bool.true_and, Function.comp_def] at hpost ⊢
  exact hpost

/-- **Intermediate encryption-only MRAE-CPA step for `sivCipher`** (a step after the
Rogaway–Shrimpton SIV paradigm, [RogawayShrimpton2006] Sections 3–4 and 7; does not prove full
all-in-one two-channel real-or-random `NonceCipher.MRAE` / Theorem 2, which remains open): under
arbitrary nonce reuse (blocking only repeated `(nonce, ad, msg)` triples on either side), the
encryption-only left-or-right MRAE-CPA advantage of `sivCipher` is bounded by twice the PRF
advantage of `s2v` plus the random-IV CPA advantage of `enc`. -/
theorem mraeCPAAdvantage_sivCipher_le
    [Fintype K₁] [Nonempty K₁] [Fintype N] [DecidableEq N]
    [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T] [DecidableEq T]
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (valid : M → M → Bool) (validNonce : N → Bool)
    (A : MRAECPAAdversary M D (T × C') N) :
    mraeCPAAdvantage (sivCipher s2v enc dec) (pairKeyGen (ProbComp.uniform K₁) sampleK₂)
      valid validNonce A ≤
      PRF.advantage s2v (sivCPAToPRF enc sampleK₂ valid validNonce false A) +
      ivCPAAdvantage enc sampleK₂ valid (sivCPAToIV valid validNonce A) +
      PRF.advantage s2v (sivCPAToPRF enc sampleK₂ valid validNonce true A) := by
  let B₀ := sivCPAToPRF enc sampleK₂ valid validNonce false A
  let B₁ := sivCPAToPRF enc sampleK₂ valid validNonce true A
  have h0 := eval_realExperiment_sivCPAToPRF s2v enc dec sampleK₂ valid validNonce false A
  have h1 := eval_realExperiment_sivCPAToPRF s2v enc dec sampleK₂ valid validNonce true A
  have hi0 := eval_idealExperiment_sivCPAToPRF enc sampleK₂ valid validNonce false A
  have hi1 := eval_idealExperiment_sivCPAToPRF enc sampleK₂ valid validNonce true A
  rw [mraeCPAAdvantage, ← h0, ← h1, ivCPAAdvantage, ← hi0, ← hi1]
  game_trans [ProbComp.eval (PRF.idealExperiment B₀), ProbComp.eval (PRF.idealExperiment B₁)]
    using [le_rfl, le_rfl, (Game.advantage_comm _ _).le]

end MRAECPA

/-! ### Section 3: Misuse-resistant ciphertext integrity (MRAE INT-CTXT) -/

section MRAEIntCtxt

variable {K K₁ K₂ M D C C' T N : Type}

/-- An adaptive forger in the single-forgery MRAE ciphertext-integrity experiment, using canonical
`NonceCipher.EncQuery` and `NonceCipher.Forgery`. -/
abbrev MRAEIntCtxtAdversary (M D C N : Type) :=
  ProbOracleComp (fun _ : NonceCipher.EncQuery M D N => Option C) (NonceCipher.Forgery C D N)

/-- Misuse-allowing encryption oracle for MRAE INT-CTXT: encrypts every query with valid message
and nonce (allowing arbitrary nonce and message reuse, unlike nonce-respecting
`NonceCipher.intCtxtOracle`) and logs `⟨c, q.ad, q.nonce⟩ : NonceCipher.Forgery C D N`. -/
@[expose] def mraeIntCtxtOracle
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (k : K) (q : NonceCipher.EncQuery M D N) :
    StateT (List (NonceCipher.Forgery C D N)) ProbComp (Option C) :=
  fun log =>
    if validMsg q.msg && validNonce q.nonce then
      let c := E.encrypt k q.msg q.ad q.nonce
      pure (some c, ⟨c, q.ad, q.nonce⟩ :: log)
    else
      pure (none, log)

/-- Single-forgery misuse-resistant ciphertext-integrity experiment over canonical
`NonceCipher.EncQuery` and `NonceCipher.Forgery`: sample `k ← sampleKey`, run `A` against
`mraeIntCtxtOracle` (arbitrary adaptive encryption queries with nonce reuse, no decryption
oracle), and accept iff the returned single forgery `f` has a valid nonce, was not produced by any
encryption query (`f ∉ log`), and decrypts successfully.

This is the concrete intermediate single-forgery misuse-allowing integrity step (allowing nonce
reuse unlike `NonceCipher.intCtxtExperiment`, and evaluating one final forgery rather than a
multi-verification-query decryption oracle as in `NonceCipher.mraeRealExperiment`). -/
@[expose] def mraeIntCtxtExperiment [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D C N) : ProbComp Bool := do
  let k ← sampleKey
  let (f, log) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeIntCtxtOracle E validMsg validNonce k)) A).run []
  return (validNonce f.nonce && decide (f ∉ log) && (E.decrypt k f.ct f.ad f.nonce).isSome)

/-- Forgery success probability of `A` in `mraeIntCtxtExperiment`. -/
noncomputable abbrev mraeIntCtxtAdvantage [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D C N) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval (mraeIntCtxtExperiment E sampleKey validMsg validNonce A))

/-- Handler for `sivIntCtxtToPRF`: answers each valid encryption query using the external PRF
oracle for `s2v` and locally sampled `k₂`, recording `⟨(t, enc k₂ t q.msg), q.ad, q.nonce⟩`. -/
@[expose] def sivIntCtxtToPRFHandler
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool)
    (k₂ : K₂) (q : NonceCipher.EncQuery M D N) :
    StateT (List (NonceCipher.Forgery (T × C') D N))
      (ProbOracleComp (fun _ : SIVInput N D M => T)) (Option (T × C')) :=
  fun log =>
    if validMsg q.msg && validNonce q.nonce then do
      let t ← ProbOracleComp.query ⟨q.nonce, q.ad, q.msg⟩
      let c := (t, enc k₂ t q.msg)
      pure (some c, ⟨c, q.ad, q.nonce⟩ :: log)
    else
      pure (none, log)

/-- Explicit PRF reduction from MRAE INT-CTXT of `sivCipher` to PRF security of `s2v`. Makes at
most `Q + 1` PRF queries when `A` makes at most `Q` encryption queries. -/
@[expose] def sivIntCtxtToPRF
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    ProbOracleComp (fun _ : SIVInput N D M => T) Bool := do
  let k₂ ← ProbOracleComp.sample sampleK₂
  let (f, log) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (sivIntCtxtToPRFHandler enc validMsg validNonce k₂)) A).run []
  if validNonce f.nonce && decide (f ∉ log) then do
    let m := dec k₂ f.ct.1 f.ct.2
    let tCheck ← ProbOracleComp.query ⟨f.nonce, f.ad, m⟩
    return decide (tCheck = f.ct.1)
  else
    return false

/-- `sivIntCtxtToPRF` makes at most `Q + 1` PRF queries when `A` makes at most `Q` encryption
queries. -/
theorem isQueryBounded_sivIntCtxtToPRF
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    {A : MRAEIntCtxtAdversary M D (T × C') N} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A).IsQueryBounded (Q + 1) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun k₂ => ?_
  refine OracleComp.IsCostBounded.bind (n := Q) (m := 1) ?_ fun ⟨f, log⟩ => ?_
  · refine ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q log => ?_) hQ []
    dsimp only [StateT.run, sivIntCtxtToPRFHandler]
    split_ifs
    · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
    · exact .pure _ 1
  · dsimp only
    split_ifs
    · exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
    · exact .pure _ 1

private theorem eval_mraeIntCtxtExperiment [DecidableEq N] [DecidableEq D] [DecidableEq C]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D C N) :
    ProbComp.eval (mraeIntCtxtExperiment E sampleKey validMsg validNonce A) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q log => ProbComp.eval (mraeIntCtxtOracle E validMsg validNonce k q log))
          A []).map fun (f, log) =>
            validNonce f.nonce && decide (f ∉ log) &&
              (E.decrypt k f.ct f.ad f.nonce).isSome := by
  simp only [mraeIntCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

private theorem eval_realExperiment_sivIntCtxtToPRF
    [Fintype K₁] [Nonempty K₁] [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (validMsg : M → Bool) (validNonce : N → Bool)
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    ProbComp.eval (PRF.realExperiment s2v (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A))
      = ProbComp.eval (mraeIntCtxtExperiment (sivCipher s2v enc dec)
        (pairKeyGen (ProbComp.uniform K₁) sampleK₂) validMsg validNonce A) := by
  rw [PRF.eval_realExperiment, eval_mraeIntCtxtExperiment]
  simp only [sivIntCtxtToPRF, pairKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, interp_norm]
  refine congrArg (PMF.bind (PMF.uniformOfFintype K₁)) (funext fun k₁ => ?_)
  refine congrArg (PMF.bind (ProbComp.eval sampleK₂)) (funext fun k₂ => ?_)
  rw [eval_interpret_prf_handler _ _
    (fun q log => ProbComp.eval
      (mraeIntCtxtOracle (sivCipher s2v enc dec) validMsg validNonce (k₁, k₂) q log))
    (fun q log => by
      dsimp only [StateT.run, sivIntCtxtToPRFHandler, mraeIntCtxtOracle, sivCipher]
      split_ifs <;> simp [interp_norm, pmf_norm]), PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨f, log⟩ => ?_)
  by_cases hcond : (validNonce f.nonce && decide (f ∉ log)) = true
  · simp only [hcond, ↓reduceIte, Bool.true_and, interp_norm, pmf_norm, sivCipher]
    split_ifs with heq <;> simp [heq]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.false_and, interp_norm, pmf_norm]

private def intCtxtCacheInv [DecidableEq N] [DecidableEq D] [DecidableEq M]
    (enc : K₂ → T → M → C') (k₂ : K₂)
    (st : List (NonceCipher.Forgery (T × C') D N) × List (SIVInput N D M × T)) : Prop :=
  ∀ inp t, st.2.lookup inp = some t → ⟨(t, enc k₂ t inp.msg), inp.ad, inp.nonce⟩ ∈ st.1

private noncomputable def intCtxtIdealOracle
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool) (k₂ : K₂)
    (q : NonceCipher.EncQuery M D N) :
    StateT (List (NonceCipher.Forgery (T × C') D N) × List (SIVInput N D M × T)) PMF
      (Option (T × C')) :=
  fun st =>
    (ProbOracleComp.runWith
      (memoize fun _ : SIVInput N D M => PMF.uniformOfFintype T)
      ((sivIntCtxtToPRFHandler enc validMsg validNonce k₂ q).run st.1) st.2).map
      fun ⟨⟨a, l'⟩, c'⟩ => (a, l', c')

private theorem intCtxtCacheInv_preserve
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool) (k₂ : K₂)
    (q : NonceCipher.EncQuery M D N)
    (st : List (NonceCipher.Forgery (T × C') D N) × List (SIVInput N D M × T))
    (hinv : intCtxtCacheInv enc k₂ st)
    (a : Option (T × C'))
    (st' : List (NonceCipher.Forgery (T × C') D N) × List (SIVInput N D M × T))
    (hmem : (a, st') ∈ (intCtxtIdealOracle enc validMsg validNonce k₂ q st).support) :
    intCtxtCacheInv enc k₂ st' := by
  dsimp only [intCtxtIdealOracle, StateT.run, sivIntCtxtToPRFHandler] at hmem
  by_cases hv : (validMsg q.msg && validNonce q.nonce) = true
  · simp only [hv, ↓reduceIte, runWith_norm, pmf_norm] at hmem
    cases hlk : st.2.lookup ⟨q.nonce, q.ad, q.msg⟩ with
    | some t =>
      simp only [memoize_of_some _ _ _ _ hlk, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      intro inp t' h'
      exact List.mem_cons_of_mem _ (hinv inp t' h')
    | none =>
      simp only [memoize_of_none _ _ _ hlk, pmf_norm, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨t, _, _, rfl⟩
      intro inp t' h'
      by_cases hinp : inp = ⟨q.nonce, q.ad, q.msg⟩
      · subst hinp
        simp only [List.lookup_cons_self, Option.some.injEq] at h'
        subst h'
        exact List.mem_cons_self
      · have hbe : (inp == ⟨q.nonce, q.ad, q.msg⟩) = false := beq_false_of_ne hinp
        simp only [List.lookup_cons, hbe] at h'
        exact List.mem_cons_of_mem _ (hinv inp t' h')
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact hinv

private theorem intCtxtIdealFinish_true_le
    [DecidableEq N] [DecidableEq D] [DecidableEq M] [Fintype T] [Nonempty T]
    [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (validNonce : N → Bool) (k₂ : K₂)
    (hright : ∀ t c', enc k₂ t (dec k₂ t c') = c')
    (f : NonceCipher.Forgery (T × C') D N)
    (log : List (NonceCipher.Forgery (T × C') D N)) (cache : List (SIVInput N D M × T))
    (hinv : intCtxtCacheInv enc k₂ (log, cache)) :
    ((ProbOracleComp.runWith (memoize fun _ : SIVInput N D M => PMF.uniformOfFintype T)
        (if validNonce f.nonce && decide (f ∉ log) then do
          let tCheck ← ProbOracleComp.query ⟨f.nonce, f.ad, dec k₂ f.ct.1 f.ct.2⟩
          return decide (tCheck = f.ct.1)
        else return false)
        cache).map Prod.fst) true ≤ (Fintype.card T : ℝ≥0∞)⁻¹ := by
  by_cases hcond : (validNonce f.nonce && decide (f ∉ log)) = true
  · simp only [hcond, ↓reduceIte, runWith_norm, pmf_norm]
    cases hlk : cache.lookup ⟨f.nonce, f.ad, dec k₂ f.ct.1 f.ct.2⟩ with
    | some t' =>
      simp only [memoize_of_some _ _ _ _ hlk, pmf_norm]
      have hne : t' ≠ f.ct.1 := by
        intro heq
        have hrec := hinv _ t' hlk
        rw [heq, hright f.ct.1 f.ct.2] at hrec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.2 hrec
      simp [hne]
    | none =>
      simp only [memoize_of_none _ _ _ hlk, pmf_norm]
      simpa only [eq_comm] using
        (Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true f.ct.1).le
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm, PMF.pure_apply,
      reduceCtorEq, zero_le]

private theorem eval_idealExperiment_sivIntCtxtToPRF_true_le
    [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq C']
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (hright : ∀ k₂ ∈ (ProbComp.eval sampleK₂).support, ∀ t c', enc k₂ t (dec k₂ t c') = c')
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    ProbComp.eval (PRF.idealExperiment (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A))
      true ≤ (Fintype.card T : ℝ≥0∞)⁻¹ := by
  rw [PRF.eval_idealExperiment_eq_runWith_memoize]
  simp only [sivIntCtxtToPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_run_interpret, PMF.map_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_apply]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support (ProbComp.eval sampleK₂) fun k₂ hk₂ =>
    ?_).trans_eq (by rw [ENNReal.tsum_mul_right, (ProbComp.eval sampleK₂).tsum_coe, one_mul])
  rw [PMF.bind_apply]
  refine (Cslib.Probability.PMF.tsum_mul_mono_support _ fun ⟨f, log, cache⟩ hmem => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hinv : intCtxtCacheInv enc k₂ (log, cache) :=
    ProbOracleComp.runWith_invariant
      (intCtxtIdealOracle enc validMsg validNonce k₂)
      (intCtxtCacheInv enc k₂) (intCtxtCacheInv_preserve enc validMsg validNonce k₂)
      A ([], []) (fun _ _ h => by simp at h) f (log, cache) hmem
  exact intCtxtIdealFinish_true_le enc dec validNonce k₂ (hright k₂ hk₂) f log cache hinv

/-- **Intermediate single-forgery MRAE ciphertext-integrity step for `sivCipher`** (a step after
[RogawayShrimpton2006], Sections 3–4 and 7; does not prove multi-verification-query INT-CTXT or
full two-channel `NonceCipher.MRAE` / Theorem 2, which remain open): in the single-forgery game
under arbitrary nonce reuse (no decryption oracle), whenever `enc k₂ t` right-inverts `dec k₂ t`
on supported keys `k₂`, the forgery probability of `sivCipher` is bounded by the PRF advantage of
`s2v` plus `|T|⁻¹`. -/
theorem mraeIntCtxtAdvantage_sivCipher_le
    [Fintype K₁] [Nonempty K₁] [Fintype N] [DecidableEq N]
    [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
    [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq C']
    (s2v : K₁ → SIVInput N D M → T) (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M)
    (sampleK₂ : ProbComp K₂) (validMsg : M → Bool) (validNonce : N → Bool)
    (hright : ∀ k₂ ∈ (ProbComp.eval sampleK₂).support, ∀ t c', enc k₂ t (dec k₂ t c') = c')
    (A : MRAEIntCtxtAdversary M D (T × C') N) :
    mraeIntCtxtAdvantage (sivCipher s2v enc dec) (pairKeyGen (ProbComp.uniform K₁) sampleK₂)
      validMsg validNonce A ≤
      PRF.advantage s2v (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A) +
      (Fintype.card T : ℝ≥0)⁻¹ := by
  let B := sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce A
  have hreal := eval_realExperiment_sivIntCtxtToPRF s2v enc dec sampleK₂ validMsg validNonce A
  have hideal : Game.succProbability (ProbComp.eval (PRF.idealExperiment B)) ≤
      (Fintype.card T : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using
      eval_idealExperiment_sivIntCtxtToPRF_true_le enc dec sampleK₂ validMsg validNonce hright A
  calc mraeIntCtxtAdvantage (sivCipher s2v enc dec) (pairKeyGen (ProbComp.uniform K₁) sampleK₂)
        validMsg validNonce A
      = Game.advantage (ProbComp.eval (PRF.realExperiment s2v B)) (PMF.pure false) := by
        rw [mraeIntCtxtAdvantage, ← hreal, Game.advantage_pure_false]
    _ ≤ PRF.advantage s2v B +
        Game.advantage (ProbComp.eval (PRF.idealExperiment B)) (PMF.pure false) :=
        Game.advantage_triangle _ _ _
    _ ≤ PRF.advantage s2v B + (Fintype.card T : ℝ≥0)⁻¹ := by
        rw [Game.advantage_pure_false]
        exact add_le_add le_rfl hideal

end MRAEIntCtxt

/-! ### Section 4: Key & context commitment (`CMT-1`, `CMT-2`, `CMT-4`, `HtE`) -/

section Commitment

variable {K K' K₁ K₂ M D C C' T N X Y Z : Type}

/-- A collision `(x₁, x₂)` for a deterministic map `H : X → Y`. -/
@[expose] def IsCollision (H : X → Y) (x₁ x₂ : X) : Prop :=
  x₁ ≠ x₂ ∧ H x₁ = H x₂

instance [DecidableEq X] [DecidableEq Y] (H : X → Y) (x₁ x₂ : X) :
    Decidable (IsCollision H x₁ x₂) :=
  inferInstanceAs (Decidable (x₁ ≠ x₂ ∧ H x₁ = H x₂))

/-- `CMT-2` (key-and-nonce commitment) collision on `NonceCipher`: both opening claims satisfy
`validKey` and `validNonce`, `(lhs.key, lhs.nonce) ≠ (rhs.key, rhs.nonce)`, and decrypting `ct`
under both claims succeeds. Intermediate between canonical `NonceCipher.IsCMT1Collision` and
`NonceCipher.IsCMT4Collision`, used for two-stage per-nonce subkey extraction. -/
@[expose] def IsCMT2Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : NonceCipher.CMTCollision K D N C) :
    Prop :=
  validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
    validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
    (col.lhs.key, col.lhs.nonce) ≠ (col.rhs.key, col.rhs.nonce) ∧
    (E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce).isSome = true ∧
    (E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce).isSome = true

/-- Every canonical `CMT-1` collision is a `CMT-2` collision. -/
theorem isCMT2Collision_of_isCMT1Collision {E : NonceCipher K M D C N}
    {validKey : K → Bool} {validNonce : N → Bool} {col : NonceCipher.CMTCollision K D N C}
    (h : E.IsCMT1Collision validKey validNonce col) :
    IsCMT2Collision E validKey validNonce col :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun heq => h.2.2.2.2.1 (Prod.mk.inj heq).1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Two-stage `CMT-2` collision extraction for `singleKeySIVCipher`**: when `s2v` derives a
per-`(key, nonce)` subkey via `hSub : K × N → Y` and commits to `(subkey, inner k ⟨n, d, m⟩)` via
`hTag : Y × Z → T`, every `IsCMT2Collision` explicitly yields either a collision in `hSub` or a
collision in `hTag`. -/
theorem singleKeySIVCipher_twoStage_cmt2_extract [DecidableEq T]
    (hSub : K × N → Y) (inner : K → SIVInput N D M → Z) (hTag : Y × Z → T)
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    {validKey : K → Bool} {validNonce : N → Bool}
    {col : NonceCipher.CMTCollision K D N (T × C')}
    (h : IsCMT2Collision
      (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec)
      validKey validNonce col) :
    IsCollision hSub (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision hTag
        (hSub (col.lhs.key, col.lhs.nonce),
          inner col.lhs.key ⟨col.lhs.nonce, col.lhs.ad,
            dec col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (hSub (col.rhs.key, col.rhs.nonce),
          inner col.rhs.key ⟨col.rhs.nonce, col.rhs.ad,
            dec col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) := by
  rcases h with ⟨_, _, _, _, hne, h₁, h₂⟩
  obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.mp h₂
  rw [decrypt_singleKeySIVCipher_eq_some_iff] at hm₁ hm₂
  rcases hm₁ with ⟨rfl, ht₁⟩
  rcases hm₂ with ⟨rfl, ht₂⟩
  by_cases hsubEq : hSub (col.lhs.key, col.lhs.nonce) = hSub (col.rhs.key, col.rhs.nonce)
  · exact Or.inl ⟨hne, hsubEq⟩
  · exact Or.inr ⟨fun heq => hsubEq (Prod.mk.inj heq).1, ht₁.trans ht₂.symm⟩

/-- **Two-stage `CMT-1` collision extraction for `singleKeySIVCipher`**: specialization of
`singleKeySIVCipher_twoStage_cmt2_extract` to canonical `NonceCipher.IsCMT1Collision`. -/
theorem singleKeySIVCipher_twoStage_cmt1_extract [DecidableEq T]
    (hSub : K × N → Y) (inner : K → SIVInput N D M → Z) (hTag : Y × Z → T)
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    {validKey : K → Bool} {validNonce : N → Bool}
    {col : NonceCipher.CMTCollision K D N (T × C')}
    (h : NonceCipher.IsCMT1Collision
      (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec)
      validKey validNonce col) :
    IsCollision hSub (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision hTag
        (hSub (col.lhs.key, col.lhs.nonce),
          inner col.lhs.key ⟨col.lhs.nonce, col.lhs.ad,
            dec col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (hSub (col.rhs.key, col.rhs.nonce),
          inner col.rhs.key ⟨col.rhs.nonce, col.rhs.ad,
            dec col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) :=
  singleKeySIVCipher_twoStage_cmt2_extract hSub inner hTag enc dec
    (isCMT2Collision_of_isCMT1Collision h)

/-- **Probabilistic `CMT-1` two-stage collision reduction** (over canonical `CMTD-1`,
[BellareHoang2022], full version Section 3, Figure 4, p. 11): any adversary's canonical
`NonceCipher.cmt1Experiment` success probability against two-stage `singleKeySIVCipher` is bounded
in `ℝ≥0` by the sum of its extracted collision probabilities in `hSub` and `hTag`. -/
theorem succProbability_cmt1Experiment_le_twoStage_collision
    [DecidableEq K] [DecidableEq N] [DecidableEq T] [DecidableEq Y] [DecidableEq Z]
    (hSub : K × N → Y) (inner : K → SIVInput N D M → Z) (hTag : Y × Z → T)
    (enc : K → N → T → M → C') (dec : K → N → T → C' → M)
    (validKey : K → Bool) (validNonce : N → Bool)
    (A : ProbComp (NonceCipher.CMTCollision K D N (T × C'))) :
    Game.succProbability
        (ProbComp.eval
          (NonceCipher.cmt1Experiment
            (singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec)
            validKey validNonce A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision hSub (col.lhs.key, col.lhs.nonce)
          (col.rhs.key, col.rhs.nonce))) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision hTag
          (hSub (col.lhs.key, col.lhs.nonce),
            inner col.lhs.key ⟨col.lhs.nonce, col.lhs.ad,
              dec col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
          (hSub (col.rhs.key, col.rhs.nonce),
            inner col.rhs.key ⟨col.rhs.nonce, col.rhs.ad,
              dec col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩))) <$> A)) := by
  let E := singleKeySIVCipher (fun k inp => hTag (hSub (k, inp.nonce), inner k inp)) enc dec
  suffices h :
      ProbComp.eval (E.cmt1Experiment validKey validNonce A) true ≤
        ProbComp.eval ((fun col => decide (IsCollision hSub (col.lhs.key, col.lhs.nonce)
          (col.rhs.key, col.rhs.nonce))) <$> A) true +
        ProbComp.eval ((fun col => decide (IsCollision hTag
          (hSub (col.lhs.key, col.lhs.nonce),
            inner col.lhs.key ⟨col.lhs.nonce, col.lhs.ad,
              dec col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
          (hSub (col.rhs.key, col.rhs.nonce),
            inner col.rhs.key ⟨col.rhs.nonce, col.rhs.ad,
              dec col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩))) <$> A) true by
    ennreal_to_nnreal [Game.succProbability] using h
  simp only [NonceCipher.cmt1Experiment, ProbComp.eval_map]
  rw [PMF.map, PMF.map, PMF.map, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun col => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hw : E.isCMT1CollisionBool validKey validNonce col = true
  · have h1 := (NonceCipher.isCMT1CollisionBool_eq_true_iff E validKey validNonce col).mp hw
    rcases singleKeySIVCipher_twoStage_cmt1_extract hSub inner hTag enc dec h1 with hcol | hcol
    · simp only [Function.comp_apply, PMF.pure_apply, hw, hcol, decide_true, ↓reduceIte]
      exact le_self_add
    · simp only [Function.comp_apply, PMF.pure_apply, hw, hcol, decide_true, ↓reduceIte]
      exact le_add_self
  · simp only [Function.comp_apply, PMF.pure_apply, Bool.eq_false_iff.mpr hw, reduceCtorEq,
      ↓reduceIte, zero_le]

/-- Map a canonical `NonceCipher.CMTCollision` on `hteCipher E hCtx` to the corresponding candidate
`CMT-1` collision on `E`. -/
@[expose] def hteToCMT1Collision (hCtx : K → N → D → K')
    (col : NonceCipher.CMTCollision K D N C) : NonceCipher.CMTCollision K' Unit N C :=
  ⟨col.ct,
   ⟨hCtx col.lhs.key col.lhs.nonce col.lhs.ad, (), col.lhs.nonce⟩,
   ⟨hCtx col.rhs.key col.rhs.nonce col.rhs.ad, (), col.rhs.nonce⟩⟩

/-- Bellare–Hoang Hash-then-Encrypt (`HtE`) transform ([BellareHoang2022], July 23, 2024 full
version, Section 3, Figure 6, p. 13): hashes `(key, nonce, ad)` to a derived key
`hCtx key nonce ad` and runs the underlying empty-AD cipher `E` under that derived key. -/
@[expose] def hteCipher (E : NonceCipher K' M Unit C N) (hCtx : K → N → D → K') :
    NonceCipher K M D C N where
  encrypt k m d n := E.encrypt (hCtx k n d) m () n
  decrypt k c d n := E.decrypt (hCtx k n d) c () n

/-- `hteCipher` preserves decryption correctness. -/
theorem correct_hteCipher {E : NonceCipher K' M Unit C N} (hE : E.Correct)
    (hCtx : K → N → D → K') : (hteCipher E hCtx).Correct :=
  fun k m d n => hE (hCtx k n d) m () n

/-- **Hash-then-Encrypt `CMT-1` to `CMT-4` lift** ([BellareHoang2022], July 23, 2024 full version,
Section 3, Figure 6 and Theorem 3.1 at `s = 2`, p. 13): any canonical `CMT-4` collision against
`hteCipher E hCtx` explicitly yields either a collision in the context hash `hCtx` (viewed on
`NonceCipher.CMTClaim K D N`) or a canonical `CMT-1` collision against `E`. -/
theorem hteCipher_cmt4_extract (E : NonceCipher K' M Unit C N) (hCtx : K → N → D → K')
    {validKey : K → Bool} {validKey' : K' → Bool} {validNonce : N → Bool}
    (hCtxValid : ∀ k n d, validKey k = true → validNonce n = true →
      validKey' (hCtx k n d) = true)
    {col : NonceCipher.CMTCollision K D N C}
    (h : (hteCipher E hCtx).IsCMT4Collision validKey validNonce col) :
    IsCollision (fun c : NonceCipher.CMTClaim K D N => hCtx c.key c.nonce c.ad)
        col.lhs col.rhs ∨
      E.IsCMT1Collision validKey' validNonce (hteToCMT1Collision hCtx col) := by
  rw [NonceCipher.isCMT4Collision_iff_ne_claim] at h
  rcases h with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
  by_cases hcol : hCtx col.lhs.key col.lhs.nonce col.lhs.ad =
      hCtx col.rhs.key col.rhs.nonce col.rhs.ad
  · exact Or.inl ⟨hne, hcol⟩
  · exact Or.inr ⟨hCtxValid _ _ _ hk₁ hn₁, hCtxValid _ _ _ hk₂ hn₂, hn₁, hn₂, hcol, hd₁, hd₂⟩

/-- **Probabilistic `HtE` `CMT-1` to `CMT-4` reduction** ([BellareHoang2022], July 23, 2024 full
version, Section 3, Theorem 3.1 at `s = 2`, p. 13, Appendix L, p. 48, in decryption-based `CMTD`
form): the canonical `NonceCipher.cmt4Experiment` success probability against `hteCipher E hCtx` is
bounded in `ℝ≥0` by the `hCtx` collision probability plus the canonical
`NonceCipher.cmt1Experiment` success probability against `E` via `hteToCMT1Collision`. -/
theorem succProbability_cmt4Experiment_hteCipher_le
    [DecidableEq K] [DecidableEq K'] [DecidableEq N] [DecidableEq D]
    (E : NonceCipher K' M Unit C N) (hCtx : K → N → D → K')
    (validKey : K → Bool) (validKey' : K' → Bool) (validNonce : N → Bool)
    (hCtxValid : ∀ k n d, validKey k = true → validNonce n = true →
      validKey' (hCtx k n d) = true)
    (A : ProbComp (NonceCipher.CMTCollision K D N C)) :
    Game.succProbability (ProbComp.eval ((hteCipher E hCtx).cmt4Experiment validKey validNonce A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision
          (fun c : NonceCipher.CMTClaim K D N => hCtx c.key c.nonce c.ad)
          col.lhs col.rhs)) <$> A)) +
      Game.succProbability
        (ProbComp.eval (E.cmt1Experiment validKey' validNonce
          (hteToCMT1Collision hCtx <$> A))) := by
  suffices h :
      ProbComp.eval ((hteCipher E hCtx).cmt4Experiment validKey validNonce A) true ≤
        ProbComp.eval ((fun col => decide (IsCollision
          (fun c : NonceCipher.CMTClaim K D N => hCtx c.key c.nonce c.ad)
          col.lhs col.rhs)) <$> A) true +
        ProbComp.eval (E.cmt1Experiment validKey' validNonce
          (hteToCMT1Collision hCtx <$> A)) true by
    ennreal_to_nnreal [Game.succProbability] using h
  simp only [NonceCipher.cmt4Experiment, NonceCipher.cmt1Experiment, ProbComp.eval_map,
    PMF.map_comp, Function.comp_def]
  rw [PMF.map, PMF.map, PMF.map, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun col => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hw : (hteCipher E hCtx).isCMT4CollisionBool validKey validNonce col = true
  · have h4 := (NonceCipher.isCMT4CollisionBool_eq_true_iff _ validKey validNonce col).mp hw
    rcases hteCipher_cmt4_extract E hCtx hCtxValid h4 with hcol | h1
    · simp only [Function.comp_apply, PMF.pure_apply, hw, ↓reduceIte, hcol, decide_true]
      exact le_self_add
    · have h1b := (NonceCipher.isCMT1CollisionBool_eq_true_iff E validKey' validNonce _).mpr h1
      simp only [Function.comp_apply, PMF.pure_apply, hw, ↓reduceIte, h1b]
      exact le_add_self
  · simp only [Function.comp_apply, PMF.pure_apply, Bool.eq_false_iff.mpr hw, reduceCtorEq,
      ↓reduceIte, zero_le]

end Commitment

/-! ### Non-vacuity and boundary witnesses -/

/-- Boundary witness showing that `hright` (`enc k₂ t (dec k₂ t c') = c'`) in
`mraeIntCtxtAdvantage_sivCipher_le` cannot be dropped: when `dec` ignores a padding bit of `c'`, a
single encryption query lets a forger flip that bit and win `mraeIntCtxtExperiment` with
probability `1` even when `s2v` is constant or ideal. -/
private example :
    let enc : Unit → Bool → Unit → Bool := fun _ _ _ => false
    let dec : Unit → Bool → Bool → Unit := fun _ _ _ => ()
    let s2v : Unit → SIVInput Unit Unit Unit → Bool := fun _ _ => true
    let E := sivCipher s2v enc dec
    E.encrypt ((), ()) () () () = (true, false) ∧
    E.decrypt ((), ()) (true, true) () () = some () ∧
    (true, true) ≠ E.encrypt ((), ()) () () () := by
  decide

/-- Non-vacuity witness for `sivCipher` correctness and canonical `NonceCipher.IsCMT1Collision` /
`NonceCipher.IsCMT4Collision` distinguishability on a 1-bit toy cipher. -/
private example :
    let s2v : Bool → SIVInput Bool Bool Bool → Bool :=
      fun k inp => k ^^ inp.nonce ^^ inp.ad ^^ inp.msg
    let enc : Bool → Bool → Bool → Bool := fun k t m => k ^^ t ^^ m
    let E := sivCipher s2v enc enc
    E.decrypt (true, false) (E.encrypt (true, false) true false true) false true = some true ∧
    E.decrypt (false, false) (E.encrypt (true, false) true false true) true true = some true := by
  decide

/-- Concrete non-vacuity witness for `mraeIntCtxtAdvantage_sivCipher_le` on a 1-bit XOR SIV cipher
(`|T|⁻¹ = 1 / 2 < 1`): a zero-query forger has forgery probability strictly less than `1`. -/
private example :
    let s2v : (SIVInput Bool Bool Bool → Bool) → SIVInput Bool Bool Bool → Bool :=
      fun f inp => f inp
    let enc : Bool → Bool → Bool → Bool := fun k t m => k ^^ t ^^ m
    let A : MRAEIntCtxtAdversary Bool Bool (Bool × Bool) Bool :=
      (pure ⟨(false, false), false, false⟩ :
        ProbOracleComp (fun _ : NonceCipher.EncQuery Bool Bool Bool => Option (Bool × Bool)) _)
    mraeIntCtxtAdvantage (sivCipher s2v enc enc)
        (pairKeyGen (ProbComp.uniform (SIVInput Bool Bool Bool → Bool)) (ProbComp.uniform Bool))
        (fun _ => true) (fun _ => true) A ≤
      (Fintype.card Bool : ℝ≥0)⁻¹ ∧
      ((Fintype.card Bool : ℝ≥0)⁻¹ : ℝ≥0) < 1 := by
  intro s2v enc A
  have hbound := mraeIntCtxtAdvantage_sivCipher_le s2v enc enc (ProbComp.uniform Bool)
    (fun _ => true) (fun _ => true)
    (fun k _ t c' => by cases k <;> cases t <;> cases c' <;> rfl) A
  have hprf : PRF.advantage s2v
      (sivIntCtxtToPRF enc enc (ProbComp.uniform Bool) (fun _ => true) (fun _ => true) A) = 0 :=
    Game.advantage_self _
  rw [hprf, zero_add] at hbound
  exact ⟨hbound, by norm_num⟩

/-- Concrete nonce-reuse admissibility witness for `mraeCPAExperiment`: two queries sharing the
**same nonce `false`** with distinct left/right messages are accepted (`mraeCPAAdmissible = true`
and `ok = true`), whereas repeating an already-queried `(nonce, ad, msg_b)` triple is rejected. -/
private example :
    let q₁ : MRAEQuery Bool Bool Bool := ⟨⟨false, true⟩, false, false⟩
    let q₂ : MRAEQuery Bool Bool Bool := ⟨⟨true, false⟩, false, false⟩
    let st₀ : MRAECPAState Bool Bool Bool := ⟨true, [], []⟩
    let st₁ := mraeCPAStateStep q₁ st₀
    let st₂ := mraeCPAStateStep q₂ st₁
    mraeCPAAdmissible (fun _ _ => true) (fun _ => true) q₁ st₀ = true ∧
    mraeCPAAdmissible (fun _ _ => true) (fun _ => true) q₂ st₁ = true ∧
    st₂.ok = true ∧
    mraeCPAAdmissible (fun _ _ => true) (fun _ => true) q₁ st₂ = false := by
  decide

/-- Concrete non-vacuity witness for `mraeCPAAdvantage_sivCipher_le` under nonce reuse on a 1-bit
XOR SIV cipher: a two-query adversary reusing nonce `false` across distinct messages has concrete
MRAE-CPA advantage bounded by `0 < 1` via `mraeCPAAdvantage_sivCipher_le`. -/
private example :
    let s2v : (SIVInput Bool Bool Bool → Bool) → SIVInput Bool Bool Bool → Bool :=
      fun f inp => f inp
    let enc : Bool → Bool → Bool → Bool := fun k t m => k ^^ t ^^ m
    let A : ProbOracleComp (fun _ : MRAEQuery Bool Bool Bool => Option (Bool × Bool)) Bool := do
      let r₁ ← ProbOracleComp.query
        (spec := fun _ : MRAEQuery Bool Bool Bool => Option (Bool × Bool))
        ⟨⟨false, true⟩, false, false⟩
      let r₂ ← ProbOracleComp.query
        (spec := fun _ : MRAEQuery Bool Bool Bool => Option (Bool × Bool))
        ⟨⟨true, false⟩, false, false⟩
      pure (r₁.isSome && r₂.isSome)
    mraeCPAAdvantage (sivCipher s2v enc enc)
        (pairKeyGen (ProbComp.uniform (SIVInput Bool Bool Bool → Bool)) (ProbComp.uniform Bool))
        (fun _ _ => true) (fun _ => true) A = 0 ∧
      ((0 : ℝ≥0) < 1) := by
  intro s2v enc A
  have hbound := mraeCPAAdvantage_sivCipher_le s2v enc enc (ProbComp.uniform Bool)
    (fun _ _ => true) (fun _ => true) A
  have hprf0 : PRF.advantage s2v
      (sivCPAToPRF enc (ProbComp.uniform Bool) (fun _ _ => true) (fun _ => true) false A) = 0 :=
    Game.advantage_self _
  have hprf1 : PRF.advantage s2v
      (sivCPAToPRF enc (ProbComp.uniform Bool) (fun _ _ => true) (fun _ => true) true A) = 0 :=
    Game.advantage_self _
  have hiv : ivCPAAdvantage enc (ProbComp.uniform Bool) (fun _ _ => true)
      (sivCPAToIV (fun _ _ => true) (fun _ => true) A) = 0 := by
    rw [ivCPAAdvantage]
    suffices h : ProbComp.eval (ivCPAExperiment enc (ProbComp.uniform Bool) (fun _ _ => true)
        (sivCPAToIV (fun _ _ => true) (fun _ => true) A) false) =
      ProbComp.eval (ivCPAExperiment enc (ProbComp.uniform Bool) (fun _ _ => true)
        (sivCPAToIV (fun _ _ => true) (fun _ => true) A) true) by
      rw [h, Game.advantage_self]
    have hmap : ∀ {α β : Type} (f : α → β) (x : StateT Bool ProbComp α) (s : Bool),
        (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
      fun f x s => StateT.run_map f x s
    simp only [ivCPAExperiment, sivCPAToIV, A, interp_norm, StateT.run_bind]
    simp [sivCPAToIVHandler, ivCPAOracle, mraeCPAAdmissible, mraeCPAStateStep, interp_norm,
      StateT.run, hmap, ProbComp.eval_uniform, PMF.bind_const]
  rw [hprf0, hprf1, hiv, zero_add, add_zero] at hbound
  exact ⟨le_antisymm hbound zero_le, zero_lt_one⟩

end Cslib.Crypto.Protocols.AEAD.SIV
