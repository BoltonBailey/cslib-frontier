/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Encoding
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Chosen-ciphertext security for public-key encryption (1CCA)

This module defines the single-challenge (**1CCA**, Definition 12.2) adaptive chosen-ciphertext
security experiment for public-key encryption over an arbitrary message type `Msg` and decryption
output type `Out` ([Boneh and Shoup, Section 12.1, Attack Game 12.1 and Definitions 12.1–12.2,
printed pp. 467–469][BonehShoup2023]), together with closed strict PPT experiment compilation,
admissibility restriction, and the 1CCA → IND-CPA implication.

The fully adaptive interleaved-query multi-challenge CCA game of Attack Game 12.1 along with
Boneh–Shoup Theorem 12.1 (`INDCCA2On.indcca2InterleavedOn`, `indcca2InterleavedOn_iff_indcca2On`)
lives in `CslibFrontier/Crypto/Computational/Encryption/CCA/Interleaved.lean`.

## Source Statements ([BonehShoup2023], Section 12.1, printed pp. 467–469)

Verbatim from [BonehShoup2023], Section 12.1 (printed pp. 467–468):

> **Attack Game 12.1 (CCA security).** For a given public-key encryption scheme
> $\mathcal{E} = (G, E, D)$, defined over $(\mathcal{M}, \mathcal{C})$, and for a given adversary
> $\mathcal{A}$, we define two experiments.
> **Experiment $b$** ($b = 0, 1$):
> - The challenger computes $(pk, sk) \xleftarrow{R} G()$ and sends $pk$ to the adversary.
> - $\mathcal{A}$ then makes a series of queries to the challenger. Each query can be one of two
>   types:
>   - **Encryption query:** for $i = 1, 2, \ldots$, the $i$th encryption query consists of a pair
>     of messages $(m_{i0}, m_{i1}) \in \mathcal{M}^2$, of the same length. The challenger computes
>     $c_i \xleftarrow{R} E(pk, m_{ib})$ and sends $c_i$ to $\mathcal{A}$.
>   - **Decryption query:** for $j = 1, 2, \ldots$, the $j$th decryption query consists of a
>     ciphertext $\hat{c}_j \in \mathcal{C}$ that is not among the responses to the previous
>     encryption queries, i.e.,
>     $$\hat{c}_j \notin \{c_1, c_2, \ldots\}.$$
>     The challenger computes $\hat{m}_j \leftarrow D(sk, \hat{c}_j)$, and sends $\hat{m}_j$ to
>     $\mathcal{A}$.
> - At the end of the game, the adversary outputs a bit $\hat{b} \in \{0, 1\}$.
>
> Let $W_b$ be the event that $\mathcal{A}$ outputs $1$ in Experiment $b$ and define
> $\mathcal{A}$'s advantage with respect to $\mathcal{E}$ as
> $$\text{CCAadv}[\mathcal{A}, \mathcal{E}] := |\Pr[W_0] - \Pr[W_1]|.$$
>
> **Definition 12.1 (CCA Security).** A public-key encryption scheme $\mathcal{E}$ is called
> **semantically secure against a chosen ciphertext attack**, or simply **CCA secure**, if for all
> efficient adversaries $\mathcal{A}$, the value $\text{CCAadv}[\mathcal{A}, \mathcal{E}]$ is
> negligible.
>
> Just as we did in the symmetric-key setting, we can consider a restricted attack game in which
> the adversary makes only a single encryption query:
>
> **Definition 12.2 (1CCA security).** In Attack Game 12.1, if the adversary $\mathcal{A}$ is
> restricted to making a single encryption query, we denote its advantage by
> $\text{1CCAadv}[\mathcal{A}, \mathcal{E}]$. A public-key encryption scheme $\mathcal{E}$ is
> **one-time semantically secure against chosen ciphertext attack**, or simply, **1CCA secure**, if
> for all efficient adversaries $\mathcal{A}$, the value $\text{1CCAadv}[\mathcal{A}, \mathcal{E}]$
> is negligible.
>
> […]
>
> A similar result holds with respect to chosen ciphertext security, namely, that 1CCA security
> implies CCA security.
>
> **Theorem 12.1.** If a public-key encryption scheme $\mathcal{E}$ is 1CCA secure, then it is
> also CCA secure.
>
> In particular, for every CCA adversary $\mathcal{A}$ that plays Attack Game 12.1 with respect
> to $\mathcal{E}$, and which makes at most $Q_e$ encryption queries to its challenger, there
> exists a 1CCA adversary $\mathcal{B}$ as in Definition 12.2, where $\mathcal{B}$ is an
> elementary wrapper around $\mathcal{A}$, such that
> $$\text{CCAadv}[\mathcal{A}, \mathcal{E}] = Q_e \cdot \text{1CCAadv}[\mathcal{B}, \mathcal{E}].$$

And the two-phase decomposition of the 1CCA experiment (printed pp. 468–469):

> **Initialization phase:** the challenger generates $(pk, sk) \xleftarrow{R} G()$ and sends $pk$
> to the adversary.
> **Phase 1:** the adversary submits a series of decryption queries to the challenger; each such
> query is a ciphertext $\hat{c} \in \mathcal{C}$, to which the challenger responds with
> $\hat{m} \leftarrow D(sk, \hat{c})$.
> **Encryption query:** the adversary submits a single encryption query $(m_0, m_1)$ to the
> challenger; in Experiment $b$ (where $b = 0, 1$), the challenger responds with
> $c \xleftarrow{R} E(pk, m_b)$.
> **Phase 2:** the adversary again submits a series of decryption queries to the challenger; each
> such query is a ciphertext $\hat{c} \in \mathcal{C}$, subject to the restriction that
> $\hat{c} \ne c$, to which the challenger responds with $\hat{m} \leftarrow D(sk, \hat{c})$.
> **Finish:** at the end of the game, the adversary outputs a bit $\hat{b} \in \{0, 1\}$.

## Scope and Specializations

* **Single-challenge 1CCA (`Definition 12.2`) vs. full interleaved multi-challenge CCA and symmetric
  `SymmetricCipher.INDCCA` (`Definition 9.5`)**:
  `CCA2AdversaryOf Msg`, `cca2GameOn`, and `INDCCA2On` formalize the single-challenge public-key
  1CCA experiment (Definition 12.2, printed p. 468). Full adaptive multi-challenge CCA security
  (Attack Game 12.1 and Definition 12.1, printed pp. 467–468) and its equivalence with 1CCA
  (Theorem 12.1) are proved in
  `CslibFrontier/Crypto/Computational/Encryption/CCA/Interleaved.lean`.
* **Phase 2 challenge-rejection convention**: in Phase 2, querying the challenge ciphertext
  (`request.2 == ct` in `cca2Phase2Oracle`) returns `[] = encSilentOption encOut none` (the
  encoding of decryption rejection `none`) rather than syntactically restricting the oracle domain
  to `ĉ ≠ c`. Because the adversary is given `ct` as input to `guess` and could simulate the
  constant `[]` reply itself, this convention is equivalent to forbidding challenge queries and
  matches `SymmetricCipher.ccaOracle` in
  `CslibFrontier/Crypto/Computational/Encryption/Authenticated.lean`.
* **No associated data ($\mathcal{D} = \mathrm{Unit}$)**: encryption and decryption queries carry no
  separate associated-data argument (corresponding to $\mathcal{D} = \mathrm{Unit}$ in schemes with
  associated data such as Exercise 12.27).
* **Generic message and output types with challenge-pair admissibility**:
  `CCA2AdversaryOf (Msg : Type)` is generic in the challenge message type `Msg` (`CCA2Adversary`
  specializes to `Bool`, and `WordCCA2Adversary` to `List Bool`). `cca2GameOn` and `INDCCA2On`
  parameterize the experiment by a challenge-pair admissibility predicate
  `valid : ℕ → List Bool → Msg → Msg → Bool` (returning `false` in both experiments when the chosen
  pair fails `valid`), while `cca2Game` and `INDCCA2Of` specialize to `fun _ _ _ _ => true` for
  fixed-length message spaces (such as `Bool`) and `WordINDCCA2` specializes to Attack Game 12.1's
  equal-length rule `fun _ _ m₀ m₁ => m₀.length == m₁.length`.

## Main definitions

* `Cslib.Crypto.Encryption.CCA2AdversaryOf`, `Cslib.Crypto.Encryption.CCA2Adversary`,
  `Cslib.Crypto.Encryption.WordCCA2Adversary`: two-stage 1CCA adversaries with
  `FunctionOracleComp Unit` decryption-oracle access in Phase 1 (`choose`) and Phase 2 (`guess`).
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsPPT`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsQueryBounded`: uniform strict oracle PPT admissibility
  and per-stage decryption-query bounds.
* `Cslib.Crypto.Encryption.cca2Phase1Oracle`, `Cslib.Crypto.Encryption.cca2Phase2Oracle`,
  `Cslib.Crypto.Encryption.cca2GameOn`, `Cslib.Crypto.Encryption.cca2Game`: Phase 1 and Phase 2
  decryption oracles and the 1CCA experiment (with and without an explicit challenge-pair
  admissibility guard).
* `Cslib.Crypto.Encryption.INDCCA2On`, `Cslib.Crypto.Encryption.INDCCA2Of`,
  `Cslib.Crypto.Encryption.INDCCA2`, `Cslib.Crypto.Encryption.WordINDCCA2`: single-challenge 1CCA
  security (Definition 12.2).
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.restrict`: embedding of an adversary for the
  admissibility-restricted `cca2GameOn valid` inside the unrestricted `cca2Game`.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.ofCPA`,
  `Cslib.Crypto.Encryption.CCA2Adversary.ofCPA`: embedding of a chosen-plaintext `AdversaryOf Msg`
  as a 0-query `CCA2AdversaryOf Msg`.

## Main results

* `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsQueryBounded.mono`: monotonicity of per-stage
  decryption-query bounds for 1CCA adversaries.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsPPT.query_bounds`: polynomial query and saved-state
  length bounds for strict oracle PPT 1CCA adversaries.
* `Cslib.Crypto.Encryption.isPPTOn_run_cca2Phase1Oracle`,
  `Cslib.Crypto.Encryption.isPPTOn_run_cca2Phase2Oracle`,
  `Cslib.Crypto.Encryption.isPPTOn_cca2GameOn`,
  `Cslib.Crypto.Encryption.isPPTOn_cca2Game`: closed strict PPT compilation of Phase 1, Phase 2,
  and the complete 1CCA experiment via `IsOraclePPTOn.run_interpret_preprocess`.
* `Cslib.Crypto.Encryption.eval_cca2Game_restrict`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsPPT.restrict`,
  `Cslib.Crypto.Encryption.INDCCA2Of.indcca2On`,
  `Cslib.Crypto.Encryption.INDCCA2Of.wordINDCCA2`: unrestricted 1CCA security implies
  admissibility-restricted 1CCA security.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.isPPT_ofCPA`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.isQueryBounded_ofCPA`,
  `Cslib.Crypto.Encryption.eval_cca2GameOn_ofCPA`,
  `Cslib.Crypto.Encryption.eval_cca2Game_ofCPA`,
  `Cslib.Crypto.Encryption.INDCCA2On.indcpaOn`,
  `Cslib.Crypto.Encryption.INDCCA2Of.indcpaOf`,
  `Cslib.Crypto.Encryption.INDCCA2Of.indcpa`,
  `Cslib.Crypto.Encryption.INDCCA2.indcpa`,
  `Cslib.Crypto.Encryption.WordINDCCA2.wordINDCPA`: 1CCA security implies IND-CPA security under
  any challenge-pair admissibility predicate.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1, Definitions 12.1–12.2, Theorem 12.1,
  printed pp. 467–469).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

private theorem mul_pow_le_of_le {a k b c d : ℕ} (h : a ≤ k * b) :
    c * a ^ d ≤ c * k ^ d * b ^ d := by
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

@[local fun_prop]
private theorem decrypt_fp {Out γ : Type} {encOut : Out ↪ List Bool} {enc : γ ↪ List Bool}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (hd : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => decrypt p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encOut))
    {n : γ → ℕ} {sk ct : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hsk : ComputableInPolyTime sk enc encBits)
    (hct : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime (fun a => encSilentOption encOut (decrypt (n a) (sk a) (ct a)))
      enc encBits :=
  (hd.comp (hn.prod (hsk.prod hct))).encoding_comp

/-- A single-challenge adaptive chosen-ciphertext (1CCA, [BonehShoup2023], Section 12.1,
Attack Game 12.1 and Definition 12.2, printed pp. 467–469) adversary over message space `Msg`.
Both stages have access to the single-channel decryption oracle (`Operation = Unit`). -/
structure CCA2AdversaryOf (Msg : Type) where
  /-- Phase 1: given the unary security parameter `n` and encoded public key `pk`, make decryption
  queries, choose two challenge messages `(m₀, m₁) : Msg × Msg`, and save a state word. -/
  choose : ℕ → List Bool → FunctionOracleComp Unit (ChoiceOut Msg)
  /-- Phase 2: given `n`, the saved state word, and the challenge ciphertext `ct`, make decryption
  queries (where querying `ct` is rejected) and output a guess bit. -/
  guess : ℕ → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle PPT admissibility of both stages of a `CCA2AdversaryOf Msg` with respect
to message encoding `encMsg`. -/
structure CCA2AdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (adversary : CCA2AdversaryOf Msg) : Prop where
  /-- Phase 1 message selection is uniform strict oracle PPT on `(n, pk)`. -/
  choose : IsOraclePPT (Operation := Unit) (encChoiceOut encMsg) adversary.choose
  /-- Phase 2 guessing is uniform strict oracle PPT on `(n, state, ct)`. -/
  guess : IsOraclePPTOn (Operation := Unit) encGuessInput encBool
    (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- Per-stage decryption-query bound `(Q₁ n, Q₂ n)` for a `CCA2AdversaryOf Msg`. -/
@[expose] def CCA2AdversaryOf.IsQueryBounded {Msg : Type} (adversary : CCA2AdversaryOf Msg)
    (Q₁ Q₂ : ℕ → ℕ) : Prop :=
  (∀ n pk, (adversary.choose n pk).IsQueryBounded (Q₁ n)) ∧
  (∀ n state ct, (adversary.guess n state ct).IsQueryBounded (Q₂ n))

/-- Enlarging per-stage decryption query budgets preserves `CCA2AdversaryOf.IsQueryBounded`. -/
theorem CCA2AdversaryOf.IsQueryBounded.mono {Msg : Type} {adversary : CCA2AdversaryOf Msg}
    {Q₁ Q₂ Q₁' Q₂' : ℕ → ℕ} (hQ : adversary.IsQueryBounded Q₁ Q₂)
    (h₁ : ∀ n, Q₁ n ≤ Q₁' n) (h₂ : ∀ n, Q₂ n ≤ Q₂' n) :
    adversary.IsQueryBounded Q₁' Q₂' :=
  ⟨fun n pk => (hQ.1 n pk).mono (h₁ n), fun n st ct => (hQ.2 n st ct).mono (h₂ n)⟩

/-- Every strict oracle PPT `CCA2AdversaryOf Msg` has polynomial bounds on its Phase 1 queries and
saved-state length in terms of `(n, pk.length)`, and on its Phase 2 queries in terms of
`(n, state.length, ct.length)` for every input state word `state`. -/
theorem CCA2AdversaryOf.IsPPT.query_bounds {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : CCA2AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    ∃ c₁ d₁ c₂ d₂ cs ds : ℕ,
      (∀ n pk, (adversary.choose n pk).IsQueryBounded (c₁ * (n + pk.length + 2) ^ d₁)) ∧
      (∀ n state ct,
        (adversary.guess n state ct).IsQueryBounded
          (c₂ * (n + state.length + ct.length + 2) ^ d₂)) ∧
      (∀ n pk (State : Type)
        (oracle : Unit × List Bool → StateT State PMF (List Bool)) s s' choice,
        (choice, s') ∈ ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
            (adversary.choose n pk)).run s).support →
        choice.state.length ≤ cs * (n + pk.length + 2) ^ ds) := by
  obtain ⟨c₁, d₁, hchoose⟩ := hA.choose.query_bounds
  obtain ⟨c₂, d₂, hguess⟩ := hA.guess.query_bounds
  obtain ⟨cs, ds, hlen⟩ := hA.choose.on.length_le
  refine ⟨c₁, d₁, c₂ * 4 ^ d₂, d₂, cs * 2 ^ ds, ds, fun n pk => (hchoose n pk).1,
    fun n state ct => (hguess (n, state, ct)).1.mono (mul_pow_le_of_le (by enc_len)),
    fun n pk State oracle s s' choice hmem => ?_⟩
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
  exact ((encChoiceOut_state_length_le encMsg choice).trans
    (hlen (n, pk) State oracle s s' choice hmem)).trans
    (mul_pow_le_of_le (by enc_len))

/-- Single-bit 1CCA adversary (`Msg = Bool`). -/
abbrev CCA2Adversary : Type := CCA2AdversaryOf Bool

/-- Native uniform strict oracle PPT admissibility for a bit 1CCA adversary. -/
abbrev CCA2Adversary.IsPPT (adversary : CCA2Adversary) : Prop :=
  CCA2AdversaryOf.IsPPT encBool adversary

/-- Bit-string 1CCA adversary (`Msg = List Bool`). -/
abbrev WordCCA2Adversary : Type := CCA2AdversaryOf (List Bool)

/-- Native uniform strict oracle PPT admissibility for a bit-string 1CCA adversary. -/
abbrev WordCCA2Adversary.IsPPT (adversary : WordCCA2Adversary) : Prop :=
  CCA2AdversaryOf.IsPPT encBits adversary

/-- Phase 1 decryption oracle ([BonehShoup2023], Section 12.1, Attack Game 12.1 and Definition 12.2,
printed pp. 467–468): answer every decryption query `request.2` with
`encSilentOption encOut (decrypt n sk request.2)`. -/
@[expose] def cca2Phase1Oracle {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (sk : List Bool) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s => pure (encSilentOption encOut (decrypt n sk request.2), s)

/-- Phase 2 decryption oracle ([BonehShoup2023], Section 12.1, Attack Game 12.1 and Definition 12.2,
printed pp. 467–468): reject the challenge ciphertext (`request.2 == ct`) with `[]`
(`encSilentOption encOut none`), and answer all other queries `request.2 ≠ ct` with
`encSilentOption encOut (decrypt n sk request.2)`. Since the adversary receives `ct` as input to
`guess` and can simulate the constant `[]` reply on `ct` itself, returning `[]` on `ct` is
equivalent to forbidding the query `ĉ = c` (matching `SymmetricCipher.ccaOracle` in
`CslibFrontier/Crypto/Computational/Encryption/Authenticated.lean`). -/
@[expose] def cca2Phase2Oracle {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (sk ct : List Bool) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s =>
    if request.2 == ct then
      pure ([], s)
    else
      pure (encSilentOption encOut (decrypt n sk request.2), s)

/-- `cca2Phase1Oracle` depends on `(decrypt, sk)` only through the pointwise decryption function
`decrypt n sk`. -/
theorem cca2Phase1Oracle_congr {Out : Type} (encOut : Out ↪ List Bool)
    {d₁ d₂ : ℕ → List Bool → List Bool → Option Out} {n : ℕ} {sk₁ sk₂ : List Bool}
    (h : ∀ q, d₁ n sk₁ q = d₂ n sk₂ q) :
    cca2Phase1Oracle encOut d₁ n sk₁ = cca2Phase1Oracle encOut d₂ n sk₂ := by
  funext req s; simp [cca2Phase1Oracle, h]

/-- `cca2Phase2Oracle` depends on `(decrypt, sk)` only through the pointwise decryption function
`decrypt n sk` on ciphertexts other than the challenge `ct`. -/
theorem cca2Phase2Oracle_congr {Out : Type} (encOut : Out ↪ List Bool)
    {d₁ d₂ : ℕ → List Bool → List Bool → Option Out} {n : ℕ} {sk₁ sk₂ ct : List Bool}
    (h : ∀ q, q ≠ ct → d₁ n sk₁ q = d₂ n sk₂ q) :
    cca2Phase2Oracle encOut d₁ n sk₁ ct = cca2Phase2Oracle encOut d₂ n sk₂ ct := by
  funext req s
  by_cases hq : req.2 = ct
  · simp [cca2Phase2Oracle, hq]
  · simp [cca2Phase2Oracle, hq, h req.2 hq]

/-- Single-challenge 1CCA experiment ([BonehShoup2023], Section 12.1, Attack Game 12.1 and
Definition 12.2, printed pp. 467–468) with challenge-pair admissibility predicate
`valid : ℕ → List Bool → Msg → Msg → Bool`: sample `(pk, sk) ← keyGen n`, run Phase 1 (`choose`)
against `cca2Phase1Oracle`, check `valid n pk m₀ m₁` (returning `false` in both experiments when
invalid), encrypt `if bit then m₁ else m₀` to obtain `ct`, and run Phase 2 (`guess`) against
`cca2Phase2Oracle` rejecting `ct`. -/
@[expose] noncomputable def cca2GameOn {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let choiceOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encOut decrypt n keys.2))
    (adversary.choose n keys.1)).run ()
  let choice := choiceOut.1
  if valid n keys.1 choice.msg₀ choice.msg₁ then
    let ct ← encrypt n keys.1 (if bit then choice.msg₁ else choice.msg₀)
    let guessOut ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase2Oracle encOut decrypt n keys.2 ct))
      (adversary.guess n choice.state ct)).run ()
    return guessOut.1
  else
    return false

/-- Unconditional single-challenge 1CCA experiment (`valid := fun _ _ _ _ => true`), for
fixed-length message spaces `Msg` where every pair `(m₀, m₁) : Msg × Msg` is admissible. -/
noncomputable abbrev cca2Game {Msg Out : Type} (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  cca2GameOn (fun _ _ _ _ => true) encOut keyGen encrypt decrypt adversary bit n

/-- Single-challenge 1CCA security ([BonehShoup2023], Section 12.1, Definition 12.2, printed p. 468)
with respect to challenge-pair admissibility predicate `valid`, message encoding `encMsg`, and
decryption output encoding `encOut`. -/
@[expose] def INDCCA2On {Msg Out : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out) : Prop :=
  Game.Indistinguishable
    (fun adversary n =>
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
    (fun adversary n =>
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
    (CCA2AdversaryOf.IsPPT encMsg)

/-- Single-challenge 1CCA security ([BonehShoup2023], Section 12.1, Definition 12.2, printed p. 468)
over a fixed-length message space `Msg` (`valid := fun _ _ _ _ => true`). -/
abbrev INDCCA2Of {Msg Out : Type} (encMsg : Msg ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out) : Prop :=
  INDCCA2On (fun _ _ _ _ => true) encMsg encOut keyGen encrypt decrypt

/-- Single-challenge 1CCA security for bit encryption (`Msg = Bool`, `Out = Bool`):
[BonehShoup2023], Definition 12.2 (p. 468), that is, Attack Game 12.1 (pp. 467–468) with one
encryption query, for the message space of single bits. A Phase 2 decryption query on the
challenge ciphertext is answered with rejection, where the source forbids it. -/
abbrev INDCCA2 (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Bool) : Prop :=
  INDCCA2Of encBool encBool keyGen encrypt decrypt

/-- Single-challenge 1CCA security for bit-string encryption (`Msg = List Bool`, `Out = List Bool`)
under Attack Game 12.1's equal-length challenge rule `m₀.length == m₁.length`: [BonehShoup2023],
Definition 12.2 (p. 468), with every bit string a message. A Phase 2 decryption query on the
challenge ciphertext is answered with rejection, where the source forbids it. -/
abbrev WordINDCCA2 (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) : Prop :=
  INDCCA2On (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encBits keyGen encrypt decrypt

/-- Running Phase 1 (`adversary.choose`) against `cca2Phase1Oracle` is uniformly strict PPT in
`(n, pk, sk)` whenever `decrypt` is computable in polynomial time. -/
@[program_certificate]
theorem isPPTOn_run_cca2Phase1Oracle {Msg Out : Type} {encMsg : Msg ↪ List Bool}
    {encOut : Out ↪ List Bool} {decrypt : ℕ → List Bool → List Bool → Option Out}
    {adversary : CCA2AdversaryOf Msg}
    (hdec : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    (hA : adversary.IsPPT encMsg) :
    IsPPTOn encKeyPairInput (encProd (encChoiceOut encMsg) (encFinEnum Unit))
      (fun ⟨n, pk, sk⟩ =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (cca2Phase1Oracle encOut decrypt n sk))
          (adversary.choose n pk)).run ()) :=
  hA.choose.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool × List Bool => (caller.1, caller.2.1))
    (initial := fun _ => ())
    (resources := fun caller req =>
      (encSilentOption encOut (decrypt caller.1 caller.2.2 req)).length)
    (by fun_prop) (by realize_ppt [cca2Phase1Oracle]) (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by fun_prop)
    (fun _ _ _ _ _ hresult => by
      dsimp only [cca2Phase1Oracle] at hresult
      supp_cases hresult
      exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩)

/-- Running Phase 2 (`adversary.guess`) against `cca2Phase2Oracle` is uniformly strict PPT in
`(n, sk, state, ct)` whenever `decrypt` is computable in polynomial time. -/
@[program_certificate]
theorem isPPTOn_run_cca2Phase2Oracle {Msg Out : Type} {encMsg : Msg ↪ List Bool}
    {encOut : Out ↪ List Bool} {decrypt : ℕ → List Bool → List Bool → Option Out}
    {adversary : CCA2AdversaryOf Msg}
    (hdec : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    (hA : adversary.IsPPT encMsg) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits)))
      (encProd encBool (encFinEnum Unit))
      (fun ⟨n, sk, state, ct⟩ =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (cca2Phase2Oracle encOut decrypt n sk ct))
          (adversary.guess n state ct)).run ()) :=
  hA.guess.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool × List Bool × List Bool =>
      (caller.1, caller.2.2.1, caller.2.2.2))
    (initial := fun _ => ())
    (resources := fun caller req =>
      (encSilentOption encOut (decrypt caller.1 caller.2.1 req)).length)
    (by realize_ppt) (by realize_ppt [cca2Phase2Oracle]) (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt)
    (fun _ _ _ _ _ hresult => by
      dsimp only [cca2Phase2Oracle] at hresult
      split_ifs at hresult <;> supp_cases hresult <;>
        exact ⟨trivial, by simp, Nat.le_add_right _ _⟩)

/-- The complete `cca2GameOn` experiment is uniformly strict PPT on the unary security parameter
whenever `valid`, `keyGen`, `encrypt`, `decrypt`, and `adversary` are admissible. -/
@[program_certificate]
theorem isPPTOn_cca2GameOn {Msg Out : Type} {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {adversary : CCA2AdversaryOf Msg}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, msg⟩ => encrypt n pk msg))
    (hdecrypt : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    (hA : adversary.IsPPT encMsg) (bit : Bool) :
    IsPPTOn encUnary encBool (cca2GameOn valid encOut keyGen encrypt decrypt adversary bit) := by
  have _ := isPPTOn_run_cca2Phase1Oracle hdecrypt hA
  have _ := isPPTOn_run_cca2Phase2Oracle hdecrypt hA
  cases bit <;>
    realize_ppt [cca2GameOn]

/-- The complete `cca2Game` experiment is uniformly strict PPT on the unary security parameter
whenever `keyGen`, `encrypt`, `decrypt`, and `adversary` are admissible. -/
@[program_certificate]
theorem isPPTOn_cca2Game {Msg Out : Type} {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    {adversary : CCA2AdversaryOf Msg}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, msg⟩ => encrypt n pk msg))
    (hdecrypt : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => decrypt n sk ct)
      (encKeyedInput encBits) (encSilentOption encOut))
    (hA : adversary.IsPPT encMsg) (bit : Bool) :
    IsPPTOn encUnary encBool (cca2Game encOut keyGen encrypt decrypt adversary bit) :=
  isPPTOn_cca2GameOn (ComputableInPolyTime.const true)
    hkeyGen hencrypt hdecrypt hA bit

/-! ### Playing a restricted 1CCA game inside the unrestricted one -/

/-- The adversary that plays `cca2GameOn valid` inside the unrestricted `cca2Game`. Its `choose`
runs `adversary.choose n pk` and puts the bit `valid n pk m₀ m₁` in front of the saved state; its
`guess` returns `false` when that bit is `false` and otherwise runs `adversary.guess` on the rest of
the state. The challenge pair itself is passed on unchanged. -/
def CCA2AdversaryOf.restrict {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (adversary : CCA2AdversaryOf Msg) : CCA2AdversaryOf Msg where
  choose n pk := do
    let choice ← adversary.choose n pk
    return ⟨choice.toMessagePair, valid n pk choice.msg₀ choice.msg₁ :: choice.state⟩
  guess n state ct :=
    if state.headD false then adversary.guess n state.tail ct else pure false

/-- Running the unrestricted `cca2Game` on `adversary.restrict valid` has the same output
distribution as running `cca2GameOn valid` on `adversary`. -/
theorem eval_cca2Game_restrict {Msg Out : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (cca2Game encOut keyGen encrypt decrypt (adversary.restrict valid) bit n) =
      ProbComp.eval (cca2GameOn valid encOut keyGen encrypt decrypt adversary bit n) := by
  simp only [cca2Game, cca2GameOn, CCA2AdversaryOf.restrict, ↓reduceIte, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, apply_ite ProbComp.eval, pmf_norm]
  congr 1 with keys : 1
  congr 1 with choiceOut : 1
  cases valid n keys.1 choiceOut.1.msg₀ choiceOut.1.msg₁ <;>
    simp [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.bind_const]

/-- Restricting a uniform strict oracle PPT 1CCA adversary by a polynomial-time admissibility
predicate keeps it uniform strict oracle PPT: `choose` additionally evaluates `valid` and prepends
one bit to the saved state, and `guess` branches on that bit without querying the oracle when it is
`false`. -/
theorem CCA2AdversaryOf.IsPPT.restrict {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {adversary : CCA2AdversaryOf Msg} (hadversary : CCA2AdversaryOf.IsPPT encMsg adversary) :
    CCA2AdversaryOf.IsPPT encMsg (adversary.restrict valid) where
  choose := by
    have := hadversary.choose.on
    apply IsOraclePPTOn.isOraclePPT
    realize_ppt [CCA2AdversaryOf.restrict]
  guess := by
    have := hadversary.guess
    realize_ppt [CCA2AdversaryOf.restrict]

/-- Unrestricted 1CCA security implies 1CCA security under every polynomial-time admissibility
predicate. -/
theorem INDCCA2Of.indcca2On {Msg Out : Type} {encMsg : Msg ↪ List Bool}
    {encOut : Out ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (h : INDCCA2Of encMsg encOut keyGen encrypt decrypt)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool) :
    INDCCA2On valid encMsg encOut keyGen encrypt decrypt := by
  intro adversary hadversary
  simpa only [eval_cca2Game_restrict] using
    h (adversary.restrict valid) (hadversary.restrict hvalid)

/-- Unrestricted bit-word 1CCA security implies `WordINDCCA2`. -/
theorem INDCCA2Of.wordINDCCA2
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (h : INDCCA2Of encBits encBits keyGen encrypt decrypt) :
    WordINDCCA2 keyGen encrypt decrypt :=
  h.indcca2On (by fun_prop)

/-! ### 1CCA implies IND-CPA -/

/-- Lift a chosen-plaintext `AdversaryOf Msg` to a 0-query `CCA2AdversaryOf Msg`. -/
def CCA2AdversaryOf.ofCPA {Msg : Type} (adversary : AdversaryOf Msg) : CCA2AdversaryOf Msg where
  choose n pk := ProbOracleComp.sample (adversary.choose n pk)
  guess n state ct := ProbOracleComp.sample (adversary.guess n state ct)

/-- Lift a chosen-plaintext bit `Adversary` to a 0-query `CCA2Adversary`. -/
abbrev CCA2Adversary.ofCPA (adversary : Adversary) : CCA2Adversary :=
  CCA2AdversaryOf.ofCPA adversary

/-- Lifting a strict PPT `AdversaryOf Msg` yields a strict oracle PPT `CCA2AdversaryOf Msg`. -/
theorem CCA2AdversaryOf.isPPT_ofCPA {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    (CCA2AdversaryOf.ofCPA adversary).IsPPT encMsg where
  choose := hA.choose.on.isOraclePPTOn.isOraclePPT
  guess := hA.guess.isOraclePPTOn

/-- Lifting a strict PPT bit `Adversary` yields a strict oracle PPT `CCA2Adversary`. -/
theorem CCA2Adversary.isPPT_ofCPA {adversary : Adversary} (hA : adversary.IsPPT) :
    (CCA2Adversary.ofCPA adversary).IsPPT :=
  CCA2AdversaryOf.isPPT_ofCPA hA

/-- A lifted CPA adversary makes `0` decryption queries in both stages. -/
theorem CCA2AdversaryOf.isQueryBounded_ofCPA {Msg : Type} (adversary : AdversaryOf Msg) :
    (CCA2AdversaryOf.ofCPA adversary).IsQueryBounded (fun _ => 0) (fun _ => 0) :=
  ⟨fun n pk => ProbOracleComp.IsQueryBounded.sample (adversary.choose n pk),
    fun n state ct => ProbOracleComp.IsQueryBounded.sample (adversary.guess n state ct)⟩

/-- A lifted bit CPA adversary makes `0` decryption queries in both stages. -/
theorem CCA2Adversary.isQueryBounded_ofCPA (adversary : Adversary) :
    (CCA2Adversary.ofCPA adversary).IsQueryBounded (fun _ => 0) (fun _ => 0) :=
  CCA2AdversaryOf.isQueryBounded_ofCPA adversary

/-- Running a lifted CPA adversary in `cca2GameOn` has the same output distribution as the CPA
`gameOn` with the same challenge-pair admissibility predicate `valid`. -/
theorem eval_cca2GameOn_ofCPA {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (cca2GameOn valid encOut keyGen encrypt decrypt (CCA2AdversaryOf.ofCPA adversary) bit n) =
      ProbComp.eval (gameOn valid keyGen encrypt adversary bit n) := by
  simp only [cca2GameOn, gameOn, CCA2AdversaryOf.ofCPA,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample,
    apply_ite ProbComp.eval, pmf_norm]

/-- Running a lifted CPA adversary in `cca2Game` has the same output distribution as the CPA
`game`. -/
theorem eval_cca2Game_ofCPA {Msg Out : Type} (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (cca2Game encOut keyGen encrypt decrypt (CCA2AdversaryOf.ofCPA adversary) bit n) =
      ProbComp.eval (game keyGen encrypt adversary bit n) :=
  eval_cca2GameOn_ofCPA (fun _ _ _ _ => true) encOut keyGen encrypt decrypt adversary bit n

/-- **1CCA security implies IND-CPA security** under any challenge-pair admissibility predicate
`valid`: any encryption scheme satisfying `INDCCA2On valid` also satisfies `INDCPAOn valid`. -/
theorem INDCCA2On.indcpaOn {Msg Out : Type} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (h : INDCCA2On valid encMsg encOut keyGen encrypt decrypt) :
    INDCPAOn valid encMsg keyGen encrypt := by
  intro adversary hA
  simpa only [eval_cca2GameOn_ofCPA] using h (CCA2AdversaryOf.ofCPA adversary)
    (CCA2AdversaryOf.isPPT_ofCPA hA)

/-- **Unrestricted 1CCA security implies unrestricted IND-CPA security**: any encryption scheme
satisfying `INDCCA2Of encMsg encOut` also satisfies `INDCPAOf encMsg`. -/
theorem INDCCA2Of.indcpaOf {Msg Out : Type} {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (h : INDCCA2Of encMsg encOut keyGen encrypt decrypt) :
    INDCPAOf encMsg keyGen encrypt :=
  INDCCA2On.indcpaOn h

/-- **1CCA security implies IND-CPA security**: any bit encryption scheme satisfying `INDCCA2Of`
also satisfies `INDCPA`. -/
theorem INDCCA2Of.indcpa {Out : Type} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (h : INDCCA2Of encBool encOut keyGen encrypt decrypt) :
    INDCPA keyGen encrypt :=
  INDCCA2On.indcpaOn h

/-- Specialization of `INDCCA2Of.indcpa` to `INDCCA2`. -/
theorem INDCCA2.indcpa {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Bool}
    (h : INDCCA2 keyGen encrypt decrypt) :
    INDCPA keyGen encrypt :=
  INDCCA2On.indcpaOn h

/-- **Word 1CCA security implies word IND-CPA security**: any bit-string encryption scheme
satisfying `WordINDCCA2` also satisfies `WordINDCPA`. -/
theorem WordINDCCA2.wordINDCPA {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (h : WordINDCCA2 keyGen encrypt decrypt) :
    WordINDCPA keyGen encrypt :=
  INDCCA2On.indcpaOn h

end Cslib.Crypto.Encryption
