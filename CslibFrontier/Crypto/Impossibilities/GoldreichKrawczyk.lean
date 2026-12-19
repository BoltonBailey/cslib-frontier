/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk.HashVerifier
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Complexity.Classes.BPP.Countable
import CslibFrontier.Computability.Complexity.Classes.BPP.PPTGap
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.NumberTheory.Bertrand

/-!
# Strict-PPT Goldreich–Krawczyk Step: 3-Round Black-Box Zero Knowledge

This module formalizes the uniform strict-PPT step toward the Goldreich–Krawczyk impossibility
theorem [GoldreichKrawczyk1996]: any language `L` admitting a 3-round public-coin (prover-first:
`P₁ → commit`, `V → challenge`, `P₂ → response`, `V_dec(x, commit, challenge, response)`)
interactive proof system with positive completeness `c > 0`, negligible soundness (or sufficiently
small `q · s + 1 / |Challenge|`), and black-box computational zero knowledge against
polynomial-time keyed verifiers (`BlackBoxZeroKnowledge`) belongs to `BPP`. Consequently, no
language outside `BPP` has such a 3-round black-box zero-knowledge proof, and `NP` admits such
proofs with negligible soundness only if `NP ⊆ BPP`.

## Scope and limitations

`BlackBoxZeroKnowledge` restricts malicious verifiers to deterministic polynomial-time keyed
algorithms with polynomially bounded auxiliary input (matching [GoldreichKrawczyk1996]) and uses
uniform strict oracle-PPT simulators (`IsOraclePPTOn`) rather than expected-polynomial-time
simulators. Expected-polynomial-time simulation (as in the full statement of
[GoldreichKrawczyk1996]) remains open under `#5293`; non-black-box simulation and ≥ 4-round
protocols are outside scope.

## Proof outline

Let `(V, P)` be a 3-round public-coin proof system for `L` with challenge length `chalLen n`
(challenge space size `2 ^ chalLen n`) and black-box simulator `S` (`IsOraclePPTOn`):

1. **Lazy-random-challenge `BPP` decider (`gkDecider`)**: On input `x`, run `S x` against the
   memoized lazy uniform challenge oracle (`cachedSamplerOracle` drawing uniform `chalLen |(enc x)|`
   bitstrings), obtain a transcript `tr = ⟨a, c, z⟩`, query the same lazy oracle once more on `a`
   to obtain `c_true`, and accept iff `V.verify x tr && decide (c = c_true)`. By
   `isPPTOn_runState_cachedSamplerOracle`, `gkDecider` is uniform strict PPT (`isPPTOn_gkDecider`).
2. **Soundness via query-index guessing (`gkCheatingProverAt`, `gkUnqueriedProver`)**: Suppose
   `S x` makes at most `q` oracle queries.
   - Split accepting runs of `gkDecider` into *queried* (`a` was queried by `S x`) and *unqueried*
     (`a` was never queried by `S x`).
   - For each fresh-query index `i < q`, `gkCheatingProverAt S chalLen i` runs `S x` lazily up to
     its `(i + 1)`-th fresh query `a_i`, pauses `S`, forwards `a_i` to the honest verifier,
     injects the honest verifier's real uniform challenge `c*` into `S`, resumes `S` lazily to
     obtain `tr`, and sends `tr.response`. By exact coupling (`bind_splitAtFresh_resume`), the
     event that `tr.commit` was the `(i + 1)`-th fresh query and `gkDecider` accepts implies that
     the honest verifier accepts `gkCheatingProverAt`. Summing over `i : Fin q` bounds the queried
     acceptance probability by `q * s`.
   - On the unqueried event, `c_true` is drawn freshly after `S` outputs `tr`, so acceptance has
     probability at most `1 / 2 ^ chalLen |(enc x)|` and also at most the acceptance probability
     of the unqueried cheating prover `gkUnqueriedProver` (`≤ s`).
   - Together these yield both `Pr[gkDecider x] ≤ q * s + 1 / 2 ^ chalLen |(enc x)|`
     (`gkDecider_soundness_le_add_inv_card`) and `Pr[gkDecider x] ≤ (q + 1) * s`
     (`gkDecider_soundness_le_succ_mul`).
3. **Completeness via `(q + 1)`-wise independent polynomial-time hashing
   (`exists_polyHashKey_gkDecider_completeness_gap`)**: Let `m` bound the queries of `gkSimChecked`
   (`1 ≤ m`) and `L` bound their lengths, and choose a prime `p ≥ 2 ^ (L + 1)` (existing with
   `2 ^ M < p ≤ 2 ^ (M + 1)` by Bertrand's postulate). Consider the uniform polynomial-time keyed
   challenge verifier `gkPolyHashVerifier V` (evaluating a degree-`< m` polynomial over `ZMod p`
   via `evalPolyHashBits`) and the plain PPT distinguisher `gkPolyHashDistinguisher V`. By exact
   `m`-wise independence (`evalWithChallengeOracle_polynomialHash_eq_lazyChallenge`), averaging the
   simulated game over uniform `c : Fin m → ZMod p` matches `gkDecider` within `m * 2 ^ k / p`,
   while 1-wise marginal uniformity (`uniform_polynomialHash_eval_eq`) matches `V.honestAccept x P`
   within `2 ^ k / p` for any prover `P` regardless of message length. Choosing a maximizing key
   `c₀` yields a polynomially bounded auxiliary input `aux₀ = encodePolyHashKey c₀` bounding the
   completeness gap up to `(m + 1) * 2 ^ k / p`.
4. Combining completeness and soundness through
   `Cslib.Complexity.mem_BPP_of_isPPTOn_eventually_gap` yields `L ∈ BPP enc`
   (`mem_BPP_of_blackBoxZeroKnowledge`, `mem_BPP_of_blackBoxZeroKnowledge_of_eventually_gap`).

## Main definitions

* `Cslib.Crypto.Impossibilities.ThreeRoundTranscript`, `encThreeRoundTranscript`: 3-round
  protocol transcript `(commit, challenge, response)` with its structure encoding.
* `Cslib.Crypto.Impossibilities.ThreeRoundVerifier`, `ThreeRoundProver`, `ThreeRoundProof`:
  3-round public-coin interactive proof system with completeness `c` and soundness `s`.
* `Cslib.Crypto.Impossibilities.BlackBoxZeroKnowledge`: black-box computational zero knowledge
  with a single uniform strict oracle-PPT simulator against polynomial-time keyed challenge
  verifiers (with polynomially bounded auxiliary input) and plain uniform strict PPT distinguishers.
* `Cslib.Crypto.Impossibilities.gkPolyHashVerifier`, `gkPolyHashDistinguisher`: the polynomial-time
  `m`-wise independent hash verifier and corresponding transcript-verification distinguisher.
* `Cslib.Crypto.Impossibilities.gkSimChecked`, `gkDecider`: the Goldreich–Krawczyk
  lazy-challenge `BPP` decider and its checked oracle program.

## Main results

* `Cslib.Crypto.Impossibilities.isPPTOn_gkDecider`: uniform strict PPT witness for `gkDecider`.
* `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_add_inv_card`,
  `Cslib.Crypto.Impossibilities.gkDecider_soundness_le_succ_mul`: concrete quantitative soundness
  bounds.
* `Cslib.Crypto.Impossibilities.exists_polyHashKey_gkDecider_completeness_gap`: concrete
  polynomial-hash averaging completeness reduction.
* `Cslib.Crypto.Impossibilities.mem_BPP_of_blackBoxZeroKnowledge`,
  `Cslib.Crypto.Impossibilities.mem_BPP_of_blackBoxZeroKnowledge_of_eventually_gap`,
  `Cslib.Crypto.Impossibilities.not_exists_threeRound_blackBoxZeroKnowledge_of_not_mem_BPP`,
  `Cslib.Crypto.Impossibilities.NP_subset_BPP_of_forall_threeRound_blackBoxZeroKnowledge`:
  strict-PPT black-box zero-knowledge impossibility steps toward [GoldreichKrawczyk1996] and
  `NP ⊆ BPP` corollary.

## References

* [O. Goldreich, H. Krawczyk,
  *On the Composition of Zero-Knowledge Proof Systems*][GoldreichKrawczyk1996]
* [O. Goldreich,
  *Foundations of Cryptography (Fragments of a Book – Version 2.03)*][Goldreich1998Fragments],
  Definition 4.2.6 (p. 136), p. 145, and Definition 4.3.8 (pp. 151–152)
-/

public section

namespace Cslib.Crypto.Impossibilities

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 3-round public-coin interactive proof systems -/

/-- Transcript `(commit, challenge, response)` of a 3-round (prover-first) interactive proof:
the prover sends `commit`, the verifier sends `challenge`, and the prover sends `response`. -/
@[ext]
structure ThreeRoundTranscript where
  /-- First message sent from the prover to the verifier. -/
  commit : List Bool
  /-- Challenge message sent from the verifier to the prover. -/
  challenge : List Bool
  /-- Final response message sent from the prover to the verifier. -/
  response : List Bool

/-- Structure encoding of `ThreeRoundTranscript` as the framed triple
`(commit, challenge, response)`. -/
enc_structure encThreeRoundTranscript : ThreeRoundTranscript where
  commit : encBits, challenge : encBits, response : encBits

/-- A 3-round public-coin interactive verifier `(chalLen, verify)`:
on instance `x`, samples a uniform challenge bitstring `c` of length `chalLen |(enc x)|` after
receiving the prover's first message `a`, receives response `z`, and accepts iff
`verify x ⟨a, c, z⟩ = true`. -/
structure ThreeRoundVerifier {α : Type} (enc : α ↪ List Bool) where
  /-- Challenge bit-length as a function of `|(enc x)|`. -/
  chalLen : ℕ → ℕ
  /-- Deterministic verifier decision predicate `V_dec(x, a, c, z)`. -/
  verify : α → ThreeRoundTranscript → Bool
  /-- `chalLen` is computable in polynomial time in unary. -/
  polyTime_chalLen : ComputableInPolyTime chalLen encUnary encUnary
  /-- `verify` is computable in polynomial time on `(x, tr)`. -/
  polyTime_verify :
    ComputableInPolyTime (fun p : α × ThreeRoundTranscript => verify p.1 p.2)
      (encProd enc encThreeRoundTranscript) encBool

/-- A computationally unbounded randomized 3-round prover strategy `(P₁, P₂)`:
`firstMsg` samples `(commit, state)`, and `secondMsg state challenge` samples `response`. -/
structure ThreeRoundProver where
  /-- Private state retained by the prover between rounds 1 and 3. -/
  State : Type
  /-- First-round distribution over `(commit, state)`. -/
  firstMsg : PMF (List Bool × State)
  /-- Third-round response distribution given private state and verifier challenge. -/
  secondMsg : State → List Bool → PMF (List Bool)

namespace ThreeRoundVerifier

variable {α : Type} {enc : α ↪ List Bool}

/-- Distribution of transcripts in the honest 3-round interaction between `V` and prover `P` on
instance `x`: `P` sends `a`, `V` draws uniform `c` of length `V.chalLen |(enc x)|`, and `P` sends
`z`. -/
@[expose]
noncomputable def honestTranscript (V : ThreeRoundVerifier enc) (x : α)
    (P : ThreeRoundProver) : PMF ThreeRoundTranscript :=
  P.firstMsg.bind fun p =>
    (BitString.uniformList (V.chalLen (enc x).length)).bind fun c =>
      (P.secondMsg p.2 c).map fun z => ⟨p.1, c, z⟩

/-- Boolean acceptance experiment (`Game`) of the honest verifier `V` interacting with `P`
on `x`. -/
@[expose]
noncomputable def honestAccept (V : ThreeRoundVerifier enc) (x : α)
    (P : ThreeRoundProver) : Game :=
  (V.honestTranscript x P).map (V.verify x)

/-- Real transcript distribution when prover `P` interacts with the deterministic malicious
verifier returning challenge `f a` on first message `a`. -/
@[expose]
noncomputable def realTranscriptWith (P : ThreeRoundProver)
    (f : List Bool → List Bool) : PMF ThreeRoundTranscript :=
  P.firstMsg.bind fun p =>
    (P.secondMsg p.2 (f p.1)).map fun z => ⟨p.1, f p.1, z⟩

/-- Real distinguishing game for prover `P`, PPT distinguisher `D`, and deterministic challenge
oracle `f`: generate a real transcript with `f`, then run `D` on the resulting transcript. -/
@[expose]
noncomputable def realDistinguishGame (P : ThreeRoundProver)
    (D : ThreeRoundTranscript → ProbComp Bool) (f : List Bool → List Bool) : Game :=
  (realTranscriptWith P f).bind fun tr => ProbComp.eval (D tr)

/-- Simulated distinguishing game for black-box simulator `S`, PPT distinguisher `D`, and
deterministic challenge oracle `f`: run `S` with oracle `f`, then run `D` on the output
transcript. -/
@[expose]
noncomputable def simDistinguishGame
    (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (D : ThreeRoundTranscript → ProbComp Bool) (f : List Bool → List Bool) : Game :=
  (evalWithChallengeOracle f S).bind fun tr => ProbComp.eval (D tr)

/-- Canonical verifier-consistency oracle postprocessor: given `(x, tr)`, queries the challenge
oracle on `tr.commit` (reading `V.chalLen |(enc x)|` bits) to get `c`, and accepts iff
`V.verify x tr && decide (tr.challenge = c)`. -/
@[expose]
def verifyOracleDistinguisher (V : ThreeRoundVerifier enc) (x : α)
    (tr : ThreeRoundTranscript) : FunctionOracleComp Unit Bool := do
  let c ← List.take (V.chalLen (enc x).length) <$> ProbOracleComp.query ((), tr.commit)
  pure (V.verify x tr && decide (tr.challenge = c))

/-- `verifyOracleDistinguisher` is uniform strict oracle PPT in `(x, tr)`. -/
theorem isOraclePPTOn_verifyOracleDistinguisher (V : ThreeRoundVerifier enc) :
    IsOraclePPTOn (encProd enc encThreeRoundTranscript) encBool
      (fun p : α × ThreeRoundTranscript => V.verifyOracleDistinguisher p.1 p.2) := by
  have := V.polyTime_chalLen
  have := V.polyTime_verify
  unfold verifyOracleDistinguisher
  realize_ppt

end ThreeRoundVerifier

/-- A 3-round public-coin interactive proof system for a language `L : Set α` with completeness
`c : ℝ` and length-indexed soundness error `s : ℕ → ℝ` against unbounded provers. -/
structure ThreeRoundProof {α : Type} (enc : α ↪ List Bool) (L : Set α)
    (c : ℝ) (s : ℕ → ℝ) where
  /-- The honest 3-round public-coin verifier. -/
  verifier : ThreeRoundVerifier enc
  /-- The honest prover family (possibly computationally unbounded and randomized). -/
  prover : α → ThreeRoundProver
  /-- Completeness: on every `x ∈ L`, the honest prover convinces `verifier` with probability at
  least `c`. -/
  complete : ∀ x ∈ L, c ≤ Pr[verifier.honestAccept x (prover x)]
  /-- Soundness: on every `x ∉ L`, every computationally unbounded 3-round prover convinces
  `verifier` with probability at most `s |(enc x)|`. -/
  sound : ∀ x ∉ L, ∀ P : ThreeRoundProver,
    Pr[verifier.honestAccept x P] ≤ s (enc x).length

/-- Negligible soundness for a 3-round proof system ([Goldreich1998Fragments], Definition 4.2.6,
p. 136): there exists a `Negligible` sequence `ε : ℕ → ℝ≥0` such that on every `x ∉ L`, every
computationally unbounded cheating prover convinces `π.verifier` with probability at most
`ε |(enc x)|`. -/
@[expose]
def ThreeRoundProof.NegligibleSoundness {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
    ∀ x ∉ L, ∀ P : ThreeRoundProver, Pr[π.verifier.honestAccept x P] ≤ (ε (enc x).length : ℝ)

/-! ### Black-box computational zero knowledge -/

/-- **Black-box computational zero knowledge** (novel to this library; relates to
[GoldreichKrawczyk1996] and [Goldreich1998Fragments], p. 145 and Definition 4.3.8, pp. 151–152) for
a 3-round public-coin proof system `(V, prover)` on `L`: there exists a single uniform strict
oracle-PPT black-box simulator `S : α → FunctionOracleComp Unit ThreeRoundTranscript` such that for
every deterministic polynomial-time keyed cheating verifier
`Vstar : α → List Bool → List Bool → List Bool` outputting `V.chalLen |(enc x)|`-bit challenges,
every polynomially bounded auxiliary-input length bound `pAux`, every plain uniform strict PPT
distinguisher `D : α → List Bool → ThreeRoundTranscript → ProbComp Bool`, and every exponent
`k : ℕ`, eventually in `n = |(enc x)|`, every `x ∈ L` of length `n` and every auxiliary input `aux`
of length at most `pAux n` have distinguishing advantage at most `1 / (n + 1) ^ k`.

Malicious verifiers are restricted to deterministic polynomial-time keyed algorithms with
polynomial-length auxiliary input (matching [GoldreichKrawczyk1996]); simulators are uniform strict
PPT (`IsOraclePPTOn`) rather than expected polynomial time (expected-PPT simulation remains open
under `#5293`), and primary-source locator verification of the black-box zero-knowledge definition
remains pending. Plausible: satisfied with zero advantage by `blackBoxZeroKnowledge_trivial` and
unconditionally falsified on languages outside `BPP` (`not_blackBoxZeroKnowledge_nonBPP`). -/
@[expose]
def BlackBoxZeroKnowledge {α : Type} (enc : α ↪ List Bool) (L : Set α)
    (V : ThreeRoundVerifier enc) (prover : α → ThreeRoundProver) : Prop :=
  ∃ S : α → FunctionOracleComp Unit ThreeRoundTranscript,
    IsOraclePPTOn enc encThreeRoundTranscript S ∧
    ∀ (Vstar : α → List Bool → List Bool → List Bool),
      ComputableInPolyTime (fun p : (α × List Bool) × List Bool => Vstar p.1.1 p.1.2 p.2)
        (encProd (encProd enc encBits) encBits) encBits →
      (∀ x aux a, (Vstar x aux a).length = V.chalLen (enc x).length) →
      ∀ (pAux : ℕ → ℕ), PolynomiallyBounded pAux →
        ∀ (D : α → List Bool → ThreeRoundTranscript → ProbComp Bool),
          IsPPTOn (encProd (encProd enc encBits) encThreeRoundTranscript) encBool
            (fun p => D p.1.1 p.1.2 p.2) →
          ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
            ∀ (x : α) (aux : List Bool),
              x ∈ L → (enc x).length = n → aux.length ≤ pAux n →
              Game.advantage
                (ThreeRoundVerifier.realDistinguishGame (prover x) (D x aux) (Vstar x aux))
                (ThreeRoundVerifier.simDistinguishGame (S x) (D x aux) (Vstar x aux)) ≤
                (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ^ k

/-! ### The Goldreich–Krawczyk lazy-random-challenge BPP decider -/

/-- The oracle program run by `gkDecider`: execute the black-box simulator `S x` and then check
both `V.verify x tr` and consistency of `tr.challenge` with the challenge oracle on `tr.commit`. -/
@[expose]
def gkSimChecked {α : Type} (enc : α ↪ List Bool) (V : ThreeRoundVerifier enc)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    FunctionOracleComp Unit Bool :=
  S x >>= V.verifyOracleDistinguisher x

/-- `gkSimChecked` is uniform strict oracle PPT in `x`. -/
theorem isOraclePPTOn_gkSimChecked {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S) :
    IsOraclePPTOn enc encBool (gkSimChecked enc V S) :=
  hS.bind_with (V.isOraclePPTOn_verifyOracleDistinguisher)

/-- The Goldreich–Krawczyk uniform PPT decider: runs `gkSimChecked enc V S x` against the
memoized lazy uniform challenge oracle drawing `V.chalLen |(enc x)|`-bit challenges. -/
noncomputable def gkDecider {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) : ProbComp Bool :=
  Prod.fst <$> ((gkSimChecked enc V S x).runState fun req =>
    cachedSamplerOracle (fun _ => true) (BitString.sampleList (V.chalLen (enc x).length))
      req.2).run []

/-- Semantic evaluation of `gkDecider`: runs `gkSimChecked enc V S x` against the lazy uniform
challenge oracle `lazyChallengeHandler (BitString.uniformList (V.chalLen |(enc x)|))`. -/
theorem eval_gkDecider_eq_runWith {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    ProbComp.eval (gkDecider enc V S x) =
      (ProbOracleComp.runWith
          (lazyChallengeHandler (BitString.uniformList (V.chalLen (enc x).length)))
          (gkSimChecked enc V S x) []).map Prod.fst := by
  simp only [gkDecider, ProbComp.eval_map, ProbOracleComp.eval_runState,
    eval_cachedSamplerOracle_true_eq_lazyChallengeHandler, BitString.eval_sampleList]

/-- `gkDecider` is uniform strict PPT in `x`. -/
theorem isPPTOn_gkDecider {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S) :
    IsPPTOn enc encBool (gkDecider enc V S) := by
  have hsample : IsPPTOn enc encBits (fun x => BitString.sampleList (V.chalLen (enc x).length)) :=
    (V.polyTime_chalLen.comp (ComputableInPolyTime.encoding_length enc)).sampleList
  have hrun := isPPTOn_runState_cachedSamplerOracle
    (valid := fun _ _ => true)
    (isOraclePPTOn_gkSimChecked V hS) ComputableInPolyTime.id'
    (ComputableInPolyTime.const true) hsample
  exact hrun.map (ComputableInPolyTime.fst _ _)

/-! ### Query-splitting coupling and Goldreich–Krawczyk cheating provers -/

/-- Outcome of lazily running a simulator up to its `(i + 1)`-th fresh oracle query. -/
inductive SplitResult (α : Type) where
  /-- The program terminated before making an `(i + 1)`-th fresh query. -/
  | done (out : α) (cache : List (List Bool × List Bool))
  /-- The program paused at its `(i + 1)`-th fresh query `commit`, with current `cache` and
  continuation `cont`. -/
  | paused (commit : List Bool) (cache : List (List Bool × List Bool))
      (cont : List Bool → FunctionOracleComp Unit α)

/-- Execute `prog` against `lazyChallengeHandler chalDist` until either `prog` halts or it makes
a fresh cache-miss query when `cache.length = i`, at which point it pauses and returns that query,
the current cache, and the continuation. -/
@[expose]
noncomputable def splitAtFresh {α : Type} (chalDist : PMF (List Bool)) (i : ℕ) :
    FunctionOracleComp Unit α → List (List Bool × List Bool) → PMF (SplitResult α)
  | .pure a, cache => PMF.pure (.done a cache)
  | .liftBind (.inl n) cont, cache =>
      (ProbComp.unifOracle n).bind fun r => splitAtFresh chalDist i (cont r) cache
  | .liftBind (.inr ((), a)) cont, cache =>
      match cache.lookup a with
      | some c => splitAtFresh chalDist i (cont c) cache
      | none =>
          if cache.length = i then PMF.pure (.paused a cache cont)
          else chalDist.bind fun c => splitAtFresh chalDist i (cont c) ((a, c) :: cache)

/-- Resume a `SplitResult` by injecting challenge `cStar` into a paused execution (recording
`(a, cStar)` in the cache) and running the continuation lazily to completion. -/
@[expose]
noncomputable def resumeSplit {α : Type} (chalDist : PMF (List Bool))
    (res : SplitResult α) (cStar : List Bool) :
    PMF (α × List (List Bool × List Bool)) :=
  match res with
  | .done out cache => PMF.pure (out, cache)
  | .paused a cache cont =>
      ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont cStar) ((a, cStar) :: cache)

/-- Exact coupling: splitting a lazy run at fresh query index `i` and injecting an independent
fresh challenge `cStar ← chalDist` has the exact same joint `(output, cache)` distribution as
running lazily from start to finish. -/
theorem bind_splitAtFresh_resume {α : Type} (chalDist : PMF (List Bool)) (i : ℕ)
    (prog : FunctionOracleComp Unit α) (cache : List (List Bool × List Bool)) :
    ((splitAtFresh chalDist i prog cache).bind fun res =>
        chalDist.bind fun cStar => resumeSplit chalDist res cStar) =
      ProbOracleComp.runWith (lazyChallengeHandler chalDist) prog cache := by
  induction prog generalizing cache with
  | pure a =>
    simp only [splitAtFresh, PMF.pure_bind, resumeSplit, PMF.bind_const]
    rfl
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      have hrun :
          ProbOracleComp.runWith (lazyChallengeHandler chalDist)
              (PFunctor.FreeM.liftBind (Sum.inl n) cont) cache =
            (ProbComp.unifOracle n).bind fun r =>
              ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont r) cache := by
        change (ProbOracleComp.runWith (lazyChallengeHandler chalDist)
            (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) cache) = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          ProbComp.eval_unifFin]
        rfl
      rw [hrun]
      simp only [splitAtFresh, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun r => ih r cache)
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      have hrun :
          ProbOracleComp.runWith (lazyChallengeHandler chalDist)
              (PFunctor.FreeM.liftBind (Sum.inr ((), a)) cont) cache =
            (Cslib.memoize (fun _ => chalDist) a cache).bind fun p =>
              ProbOracleComp.runWith (lazyChallengeHandler chalDist) (cont p.1) p.2 := by
        change (ProbOracleComp.runWith (lazyChallengeHandler chalDist)
            (ProbOracleComp.query ((), a) >>= cont) cache) = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, lazyChallengeHandler_apply]
      rw [hrun]
      simp only [splitAtFresh, Cslib.memoize]
      cases hlook : cache.lookup a with
      | some c =>
        simpa only [PMF.monad_pure_eq_pure, PMF.pure_bind] using ih c cache
      | none =>
        by_cases hlen : cache.length = i
        · simp only [ite_eq_left hlen, PMF.pure_bind, resumeSplit, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, PMF.bind_bind]
        · simp only [ite_eq_right hlen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.bind_bind, PMF.pure_bind]
          exact congrArg (PMF.bind _) (funext fun c => ih c ((a, c) :: cache))

/-- Support invariant of `splitAtFresh`: starting with `cache.length ≤ i`, a `.done` result ends
with `cache'.length ≤ i` and a `.paused` result pauses at `cache'.length = i`. -/
theorem mem_support_splitAtFresh {α : Type} (chalDist : PMF (List Bool)) (i : ℕ)
    (prog : FunctionOracleComp Unit α) (cache : List (List Bool × List Bool))
    (hcache : cache.length ≤ i) {res : SplitResult α}
    (hres : res ∈ (splitAtFresh chalDist i prog cache).support) :
    (∀ out cache', res = .done out cache' → cache'.length ≤ i) ∧
      (∀ a cache' cont, res = .paused a cache' cont → cache'.length = i) := by
  induction prog generalizing cache with
  | pure a =>
    supp_cases hres [splitAtFresh]
    exact ⟨fun _ _ h => (by cases h; exact hcache), fun _ _ _ h => nomatch h⟩
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      supp_cases hres [splitAtFresh] with ⟨r, _, hr⟩
      exact ih r cache hcache hr
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      simp only [splitAtFresh] at hres
      cases hlook : cache.lookup a with
      | some c => exact ih c cache hcache (by simpa [hlook] using hres)
      | none =>
        simp only [hlook] at hres
        by_cases hlen : cache.length = i
        · simp only [ite_eq_left hlen] at hres
          supp_cases hres
          exact ⟨(fun _ _ h => nomatch h), (fun _ _ _ h => by cases h; exact hlen)⟩
        · simp only [ite_eq_right hlen] at hres
          supp_cases hres with ⟨c, _, hc⟩
          exact ih c ((a, c) :: cache) (by simp; omega) hc

/-- Every lazy run of `lazyChallengeHandler` only appends new entries to the chronological list
`cache.reverse`. -/
private theorem cache_prefix_of_mem_support_lazy {α : Type}
    (chalDist : PMF (List Bool)) (prog : FunctionOracleComp Unit α)
    (cache : List (List Bool × List Bool)) {out : α} {cache' : List (List Bool × List Bool)}
    (hmem : (out, cache') ∈
      (ProbOracleComp.runWith (lazyChallengeHandler chalDist) prog cache).support) :
    ∃ extra, cache'.reverse = cache.reverse ++ extra :=
  ProbOracleComp.runWith_invariant (lazyChallengeHandler chalDist)
    (fun cur => ∃ extra, cur.reverse = cache.reverse ++ extra)
    (fun ⟨⟨⟩, a⟩ cur ⟨extra, hextra⟩ ans nxt hstep => by
      rw [lazyChallengeHandler_apply] at hstep
      rcases (RandomOracle.mem_support_memoize_iff _ a cur (ans, nxt)).mp hstep with
        ⟨_, hnxt⟩ | ⟨_, _, hnxt⟩
      · dsimp only at hnxt
        exact ⟨extra, hnxt ▸ hextra⟩
      · dsimp only at hnxt
        exact ⟨extra ++ [(a, ans)], by simp [hnxt, List.reverse_cons, hextra, List.append_assoc]⟩)
    prog cache ⟨[], by simp⟩ out cache' hmem

/-- Every entry recorded by `lazyChallengeHandler (BitString.uniformList k)` from `[]` has a
challenge of length `k`. -/
private theorem length_snd_of_mem_support_lazy {α : Type} (k : ℕ)
    (prog : FunctionOracleComp Unit α) {out : α} {cache : List (List Bool × List Bool)}
    (hmem : (out, cache) ∈
      (ProbOracleComp.runWith (lazyChallengeHandler (BitString.uniformList k)) prog []).support) :
    ∀ entry ∈ cache, entry.2.length = k :=
  ProbOracleComp.runWith_invariant _ (fun cur => ∀ entry ∈ cur, entry.2.length = k)
    (fun ⟨⟨⟩, a⟩ cur hcur ans nxt hstep => by
      rw [lazyChallengeHandler_apply] at hstep
      exact (RandomOracle.memoize_invariant _ (fun _ c => c.length = k) a cur hcur
        (fun _ hc => BitString.length_of_mem_support_uniformList hc) (ans, nxt) hstep).2)
    prog [] (by simp) out cache hmem

/-- The `i`-th fresh-query cheating prover `P*_i`: runs `S` lazily up to its `(i + 1)`-th fresh
query `a_i`, forwards `a_i` to the honest verifier, injects the honest verifier's challenge `c*`
into `S`, resumes `S` lazily to get `tr`, and outputs `tr.response`. -/
private noncomputable def gkCheatingProverAt
    (S : FunctionOracleComp Unit ThreeRoundTranscript) (chalLen i : ℕ) : ThreeRoundProver where
  State := SplitResult ThreeRoundTranscript
  firstMsg :=
    (splitAtFresh (BitString.uniformList chalLen) i S []).map fun res =>
      (match res with | .paused a _ _ => a | .done _ _ => [], res)
  secondMsg res cStar :=
    (resumeSplit (BitString.uniformList chalLen) res cStar).map fun p => p.1.response

/-- The unqueried-transcript cheating prover: runs `S` lazily to completion, sends `tr.commit`,
and answers any honest verifier challenge with `tr.response`. -/
private noncomputable def gkUnqueriedProver
    (S : FunctionOracleComp Unit ThreeRoundTranscript) (chalLen : ℕ) : ThreeRoundProver where
  State := ThreeRoundTranscript
  firstMsg :=
    (ProbOracleComp.runWith (lazyChallengeHandler (BitString.uniformList chalLen)) S []).map
      fun p => (p.1.commit, p.1)
  secondMsg tr _ := PMF.pure tr.response

/-! ### Concrete Goldreich–Krawczyk soundness bounds -/

/-- Named trace record coupling `splitAtFresh`, the fresh challenge `cStar`, and `resumeSplit`. -/
private structure SplitTrace where
  res : SplitResult ThreeRoundTranscript
  cStar : List Bool
  tr : ThreeRoundTranscript
  cache : List (List Bool × List Bool)

/-- Unfolding `ProbComp.eval (gkDecider enc V S x)` into a lazy run of `S x` followed by the
final cache lookup / fresh-challenge consistency check. -/
theorem eval_gkDecider_eq_bind {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    ProbComp.eval (gkDecider enc V S x) =
      (ProbOracleComp.runWith
          (lazyChallengeHandler (BitString.uniformList (V.chalLen (enc x).length)))
          (S x) []).bind fun ⟨tr, cache⟩ =>
        match cache.lookup tr.commit with
        | some c =>
            PMF.pure (V.verify x tr && decide (tr.challenge = c.take (V.chalLen (enc x).length)))
        | none =>
            (BitString.uniformList (V.chalLen (enc x).length)).map fun c =>
              V.verify x tr && decide (tr.challenge = c.take (V.chalLen (enc x).length)) := by
  rw [eval_gkDecider_eq_runWith]
  simp only [gkSimChecked, ThreeRoundVerifier.verifyOracleDistinguisher,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ⟨tr, cache⟩ => ?_)
  simp only [lazyChallengeHandler_apply, Cslib.memoize]
  cases cache.lookup tr.commit with
  | some c => simp [PMF.monad_pure_eq_pure]
  | none => simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]

/-- Per-index soundness bound: the event that `tr.commit` was introduced at fresh-query index `i`
and `tr` verifies with the cached challenge is bounded by
`Pr[V.honestAccept x (gkCheatingProverAt ...)]`. -/
private theorem prob_queried_at_le_cheatingProverAt {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) (i : ℕ) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    Pr[(ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []).map fun p =>
        V.verify x p.1 && decide (p.2.reverse[i]? = some (p.1.commit, p.1.challenge))] ≤
      Pr[V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i)] := by
  intro chalDist
  let joint : PMF SplitTrace :=
    (splitAtFresh chalDist i S []).bind fun res =>
      chalDist.bind fun cStar =>
        (resumeSplit chalDist res cStar).map fun p => ⟨res, cStar, p.1, p.2⟩
  have hlhs :
      (ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []).map
        (fun p => V.verify x p.1 && decide (p.2.reverse[i]? = some (p.1.commit, p.1.challenge))) =
      joint.map (fun t =>
        V.verify x t.tr && decide (t.cache.reverse[i]? = some (t.tr.commit, t.tr.challenge))) := by
    rw [← bind_splitAtFresh_resume chalDist i S []]
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hrhs :
      V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i) =
      joint.map (fun t =>
        V.verify x ⟨match t.res with | .paused a _ _ => a | .done _ _ => [],
          t.cStar, t.tr.response⟩) := by
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      gkCheatingProverAt, joint, chalDist, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
  rw [hlhs, hrhs]
  have hle :
      (joint.map fun t =>
          V.verify x t.tr && decide (t.cache.reverse[i]? = some (t.tr.commit, t.tr.challenge)))
        true ≤
      (joint.map fun t =>
          V.verify x ⟨match t.res with | .paused a _ _ => a | .done _ _ => [],
            t.cStar, t.tr.response⟩) true := by
    refine PMF.map_true_mono joint fun t hmem hp => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    supp_cases hmem [joint] with ⟨res', hres', cStar', _, ⟨tr', cache''⟩, hresum, rfl⟩
    have hinv := mem_support_splitAtFresh chalDist i S [] (Nat.zero_le i) hres'
    cases res' with
    | done out cache_done =>
      have hlen := hinv.1 out cache_done rfl
      simp only [resumeSplit] at hresum
      supp_cases hresum
      rw [List.getElem?_eq_none (by simp; omega)] at hp
      exact nomatch hp.2
    | paused a cache_mid cont =>
      have hlen := hinv.2 a cache_mid cont rfl
      obtain ⟨extra, hextra⟩ := cache_prefix_of_mem_support_lazy chalDist (cont cStar')
        ((a, cStar') :: cache_mid) hresum
      have hget : cache''.reverse[i]? = some (a, cStar') := by
        rw [hextra, List.reverse_cons, List.append_assoc,
          List.getElem?_append_right (by simp [hlen]), List.length_reverse, hlen, Nat.sub_self]
        rfl
      have hpair := Option.some.inj (hget.symm.trans hp.2)
      cases tr'
      simp_all
  ennreal_to_real at hle
  exact hle

/-- Split `Pr[gkDecider x]` into the queried-commitment term and the unqueried-commitment term. -/
private theorem prob_gkDecider_eq_queried_add_unqueried {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) (S x) []
    Pr[gkDecider enc V S x] =
      Pr[(runS.map fun p =>
          match p.2.lookup p.1.commit with
          | some c => V.verify x p.1 && decide (p.1.challenge = c)
          | none => false : Game)] +
      Pr[(runS.bind fun p =>
          match p.2.lookup p.1.commit with
          | some _ => PMF.pure false
          | none =>
            chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c) : Game)] := by
  intro chalDist runS
  have heq :
      (ProbComp.eval (gkDecider enc V S x)) true =
        (runS.map fun p =>
            match p.2.lookup p.1.commit with
            | some c => V.verify x p.1 && decide (p.1.challenge = c)
            | none => false) true +
        (runS.bind fun p =>
            match p.2.lookup p.1.commit with
            | some _ => PMF.pure false
            | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) true := by
    rw [eval_gkDecider_eq_bind enc V S x, PMF.bind_apply, PMF.map_apply, PMF.bind_apply,
      ← tsum_add]
    refine tsum_congr fun ⟨tr, cache⟩ => ?_
    by_cases hmem : (tr, cache) ∈ runS.support
    · cases hlook : cache.lookup tr.commit with
      | some c =>
        have hc_len : c.length = V.chalLen (enc x).length :=
          length_snd_of_mem_support_lazy _ (S x) hmem (tr.commit, c)
            (List.mem_of_lookup_eq_some hlook)
        simp only [hlook, List.take_of_length_le hc_len.le, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, mul_zero, add_zero]
        by_cases hb : (V.verify x tr && decide (tr.challenge = c)) = true
        · simp [runS, chalDist, hb]
        · simp [Bool.eq_false_iff.mpr hb]
      | none =>
        simp only [hlook, Bool.true_eq_false, ↓reduceIte, zero_add]
        refine congrArg (runS (tr, cache) * ·) ?_
        simp only [PMF.map_apply, chalDist]
        refine tsum_congr fun c => ?_
        by_cases hc : c ∈ chalDist.support
        · rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hc).le]
        · have h0 : BitString.uniformList (V.chalLen (enc x).length) c = 0 :=
            (PMF.apply_eq_zero_iff chalDist c).mpr hc
          simp [h0]
    · simp [(PMF.apply_eq_zero_iff runS (tr, cache)).mpr hmem, runS, chalDist]
  ennreal_to_real at heq
  exact heq

/-- Upper bound on the queried-commitment term by the sum over `i : Fin q` of the cheating provers
`gkCheatingProverAt`. -/
private theorem prob_queried_le_sum_cheatingProverAt {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript)
    (x : α) {q : ℕ} (hQ : S.IsQueryBounded q) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []
    Pr[(runS.map fun p =>
        match p.2.lookup p.1.commit with
        | some c => V.verify x p.1 && decide (p.1.challenge = c)
        | none => false : Game)] ≤
      ∑ i : Fin q,
        Pr[V.honestAccept x (gkCheatingProverAt S (V.chalLen (enc x).length) i.val)] := by
  intro chalDist runS
  have hsum :
      (runS.map fun p =>
          match p.2.lookup p.1.commit with
          | some c => V.verify x p.1 && decide (p.1.challenge = c)
          | none => false) true ≤
        ∑ i : Fin q,
          (runS.map fun p =>
            V.verify x p.1 &&
              decide (p.2.reverse[i.val]? = some (p.1.commit, p.1.challenge))) true := by
    refine PMF.map_true_le_sum runS Finset.univ fun ⟨tr, cache⟩ hmem hp => ?_
    cases hlook : cache.lookup tr.commit with
    | none => simp [hlook] at hp
    | some c =>
      simp only [hlook, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hver, rfl⟩ := hp
      have hlen : cache.length ≤ q := length_le_of_mem_runState_cachedSamplerOracle hQ (by
        rwa [ProbOracleComp.eval_runState, eval_cachedSamplerOracle_true_eq_lazyChallengeHandler,
          BitString.eval_sampleList])
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp
        (List.mem_reverse.mpr (List.mem_of_lookup_eq_some hlook))
      exact ⟨⟨i, by simp at hi; omega⟩, Finset.mem_univ _,
        by simp [hver, List.getElem?_eq_getElem hi, hget]⟩
  ennreal_to_real at hsum
  exact hsum.trans
    (Finset.sum_le_sum fun i _ => prob_queried_at_le_cheatingProverAt enc V S x i.val)

/-- The unqueried-commitment acceptance probability is at most `1 / 2 ^ chalLen |(enc x)|`. -/
private theorem prob_unqueried_le_inv_card {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []
    Pr[runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)] ≤
      1 / (2 : ℝ) ^ V.chalLen (enc x).length := by
  intro chalDist runS
  have hle_enn :
      (runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) true ≤
      ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := by
    rw [PMF.bind_apply]
    calc ∑' p, runS p * (match p.2.lookup p.1.commit with
            | some _ => PMF.pure false
            | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) true
        ≤ ∑' p, runS p * ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := by
          refine tsum_le_tsum fun ⟨tr, cache⟩ => mul_le_mul' le_rfl ?_
          cases cache.lookup tr.commit with
          | some _ => simp
          | none =>
            have hstep1 :
                (chalDist.map fun c => V.verify x tr && decide (tr.challenge = c)) true ≤
                  (chalDist.map fun c => decide (tr.challenge = c)) true :=
              PMF.map_true_mono chalDist fun c _ h => by
                simp only [Bool.and_eq_true] at h
                exact h.2
            have hstep2 : (chalDist.map fun c => decide (tr.challenge = c)) true =
                chalDist tr.challenge := by
              rw [PMF.map_apply, tsum_eq_single tr.challenge] <;> simp
            exact (hstep1.trans_eq hstep2).trans (by
              simpa only [one_div] using
                BitString.uniformList_apply_le (V.chalLen (enc x).length) tr.challenge)
      _ = (∑' p, runS p) * ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := ENNReal.tsum_mul_right
      _ = ((2 : ENNReal) ^ V.chalLen (enc x).length)⁻¹ := by rw [runS.tsum_coe, one_mul]
  ennreal_to_real at hle_enn
  simpa [one_div] using hle_enn

/-- The unqueried-commitment acceptance probability is also bounded by the acceptance probability of
`gkUnqueriedProver`. -/
private theorem prob_unqueried_le_unqueriedProver {α : Type} (enc : α ↪ List Bool)
    (V : ThreeRoundVerifier enc) (S : FunctionOracleComp Unit ThreeRoundTranscript) (x : α) :
    let chalDist := BitString.uniformList (V.chalLen (enc x).length)
    let runS := ProbOracleComp.runWith (lazyChallengeHandler chalDist) S []
    Pr[runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)] ≤
      Pr[V.honestAccept x (gkUnqueriedProver S (V.chalLen (enc x).length))] := by
  intro chalDist runS
  let joint : PMF ((ThreeRoundTranscript × List (List Bool × List Bool)) × List Bool) :=
    runS.bind fun p => chalDist.map fun c => (p, c)
  have hlhs :
      (runS.bind fun p =>
        match p.2.lookup p.1.commit with
        | some _ => PMF.pure false
        | none => chalDist.map fun c => V.verify x p.1 && decide (p.1.challenge = c)) =
      joint.map fun q =>
        match q.1.2.lookup q.1.1.commit with
        | some _ => false
        | none => V.verify x q.1.1 && decide (q.1.1.challenge = q.2) := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    cases p.2.lookup p.1.commit with
    | some _ => simp only [PMF.map, Function.comp_def, PMF.bind_const]
    | none => rfl
  have hrhs :
      V.honestAccept x (gkUnqueriedProver S (V.chalLen (enc x).length)) =
      joint.map fun q => V.verify x ⟨q.1.1.commit, q.2, q.1.1.response⟩ := by
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      gkUnqueriedProver, joint, runS, chalDist, PMF.map_bind, PMF.bind_map, PMF.pure_map,
      PMF.map_comp, Function.comp_def]
    rfl
  rw [hlhs, hrhs]
  have hle :
      (joint.map fun q =>
          match q.1.2.lookup q.1.1.commit with
          | some _ => false
          | none => V.verify x q.1.1 && decide (q.1.1.challenge = q.2)) true ≤
      (joint.map fun q => V.verify x ⟨q.1.1.commit, q.2, q.1.1.response⟩) true := by
    refine PMF.map_true_mono joint fun ⟨⟨tr, cache⟩, c⟩ _ hp => ?_
    cases hlook : cache.lookup tr.commit with
    | some _ => simp [hlook] at hp
    | none =>
      simp only [hlook, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hver, hceq⟩ := hp
      cases tr
      simp_all
  ennreal_to_real at hle
  exact hle

/-- **Concrete Goldreich–Krawczyk soundness bound (`q · s + 1 / |Challenge|`)**:
if `x ∉ L` and `(S x).IsQueryBounded q`, then
`Pr[gkDecider enc V S x] ≤ q * s |(enc x)| + 1 / 2 ^ chalLen |(enc x)|`. -/
theorem gkDecider_soundness_le_add_inv_card {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) {x : α} (hx : x ∉ L)
    {q : ℕ} (hQ : (S x).IsQueryBounded q) :
    Pr[gkDecider enc π.verifier S x] ≤
      (q : ℝ) * s (enc x).length + 1 / (2 : ℝ) ^ π.verifier.chalLen (enc x).length := by
  rw [prob_gkDecider_eq_queried_add_unqueried]
  have h1 :
      ∑ i : Fin q,
          Pr[π.verifier.honestAccept x
            (gkCheatingProverAt (S x) (π.verifier.chalLen (enc x).length) i.val)] ≤
        (q : ℝ) * s (enc x).length :=
    (Finset.sum_le_sum fun _ _ => π.sound x hx _).trans_eq (by simp)
  exact add_le_add ((prob_queried_le_sum_cheatingProverAt enc π.verifier (S x) x hQ).trans h1)
    (prob_unqueried_le_inv_card enc π.verifier (S x) x)

/-- **Concrete Goldreich–Krawczyk soundness bound (`(q + 1) · s`)**:
bounding the unqueried branch by `gkUnqueriedProver` yields
`Pr[gkDecider enc V S x] ≤ (q + 1) * s |(enc x)|` without any lower bound on `chalLen`. -/
theorem gkDecider_soundness_le_succ_mul {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) {x : α} (hx : x ∉ L)
    {q : ℕ} (hQ : (S x).IsQueryBounded q) :
    Pr[gkDecider enc π.verifier S x] ≤ ((q + 1 : ℕ) : ℝ) * s (enc x).length := by
  rw [prob_gkDecider_eq_queried_add_unqueried]
  have h1 :
      ∑ i : Fin q,
          Pr[π.verifier.honestAccept x
            (gkCheatingProverAt (S x) (π.verifier.chalLen (enc x).length) i.val)] ≤
        (q : ℝ) * s (enc x).length :=
    (Finset.sum_le_sum fun _ _ => π.sound x hx _).trans_eq (by simp)
  have h2 := (prob_unqueried_le_unqueriedProver enc π.verifier (S x) x).trans (π.sound x hx _)
  have h3 := add_le_add
    ((prob_queried_le_sum_cheatingProverAt enc π.verifier (S x) x hQ).trans h1) h2
  cast_linarith

/-! ### Polynomial-hash keyed verifier and completeness reduction -/

/-- Uniform deterministic polynomial-time keyed cheating verifier evaluating the polynomial hash
keyed by `aux` and emitting `V.chalLen |(enc x)|` challenge bits. -/
@[expose]
def gkPolyHashVerifier {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (x : α) (aux a : List Bool) : List Bool :=
  evalPolyHashBits (V.chalLen (enc x).length) aux a

/-- `gkPolyHashVerifier` always outputs a challenge of length `V.chalLen |(enc x)|`. -/
@[simp, scoped grind =]
theorem length_gkPolyHashVerifier {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (x : α) (aux a : List Bool) :
    (gkPolyHashVerifier V x aux a).length = V.chalLen (enc x).length :=
  length_evalPolyHashBits _ _ _

/-- `gkPolyHashVerifier` is polynomial-time computable in `((x, aux), a)`. -/
theorem computableInPolyTime_gkPolyHashVerifier {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) :
    ComputableInPolyTime
      (fun p : (α × List Bool) × List Bool => gkPolyHashVerifier V p.1.1 p.1.2 p.2)
      (encProd (encProd enc encBits) encBits) encBits := by
  have := V.polyTime_chalLen
  exact computableInPolyTime_evalPolyHashBits (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- Plain PPT distinguisher checking both `V.verify x tr` and consistency of `tr.challenge` with
`gkPolyHashVerifier V x aux tr.commit` (no oracle access required). -/
@[expose]
def gkPolyHashDistinguisher {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (x : α) (aux : List Bool) (tr : ThreeRoundTranscript) :
    ProbComp Bool :=
  pure (V.verify x tr && decide (tr.challenge = gkPolyHashVerifier V x aux tr.commit))

/-- `gkPolyHashDistinguisher` is uniform strict PPT in `((x, aux), tr)`. -/
theorem isPPTOn_gkPolyHashDistinguisher {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) :
    IsPPTOn (encProd (encProd enc encBits) encThreeRoundTranscript) encBool
      (fun p => gkPolyHashDistinguisher V p.1.1 p.1.2 p.2) := by
  have := V.polyTime_verify
  have hhash : ComputableInPolyTime
      (fun p : (α × List Bool) × ThreeRoundTranscript =>
        gkPolyHashVerifier V p.1.1 p.1.2 p.2.commit)
      (encProd (encProd enc encBits) encThreeRoundTranscript) encBits :=
    (computableInPolyTime_gkPolyHashVerifier V).comp
      (g := fun p : (α × List Bool) × ThreeRoundTranscript => (p.1, p.2.commit)) (by realize_ppt)
  unfold gkPolyHashDistinguisher
  realize_ppt

private theorem advantage_honestAccept_polyHash_avg_le {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver) (x : α)
    {p m : ℕ} [NeZero p] (hm : 1 ≤ m) :
    let k := V.chalLen (enc x).length
    (Game.advantage (V.honestAccept x P)
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.realDistinguishGame P
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c))) : ℝ) ≤
      (2 : ℝ) ^ k / p := by
  intro k
  have havg :
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.realDistinguishGame P
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c))) =
      P.firstMsg.bind fun pr =>
        (zmodLowBitsDist p k).bind fun ch =>
          (P.secondMsg pr.2 ch).map fun z => V.verify x ⟨pr.1, ch, z⟩ := by
    simp only [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
      gkPolyHashDistinguisher, ProbComp.eval_pure, decide_true, Bool.and_true, pmf_norm]
    pmf_swap with pr
    rw [← uniform_polynomialHash_eval_eq (p := p) hm k pr.1, PMF.bind_map]
    simp only [gkPolyHashVerifier, PMF.map, Function.comp_def]
    rfl
  have hhon : V.honestAccept x P =
      P.firstMsg.bind fun pr =>
        (BitString.uniformList k).bind fun ch =>
          (P.secondMsg pr.2 ch).map fun z => V.verify x ⟨pr.1, ch, z⟩ := by
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript, pmf_norm]
    rfl
  rw [hhon, havg]
  refine Game.coe_advantage_bind_le_of_support P.firstMsg _ _ fun pr _ => ?_
  have hc := Game.coe_advantage_bind_le_of_closeTo (closeTo_zmodLowBitsDist_uniformList p k).symm
    (fun ch => (P.secondMsg pr.2 ch).map fun z => V.verify x ⟨pr.1, ch, z⟩)
  ennreal_to_real at hc
  exact hc

private theorem advantage_polyHash_sim_avg_gkDecider_le {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α)
    {p m L : ℕ} [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (hQ : (gkSimChecked enc V S x).IsQueryBounded m)
    (hL : (gkSimChecked enc V S x).QueriesSatisfy (fun q => q.2.length ≤ L)) :
    let k := V.chalLen (enc x).length
    (Game.advantage
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.simDistinguishGame (S x)
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c)))
      (ProbComp.eval (gkDecider enc V S x)) : ℝ) ≤
      (m : ℝ) * ((2 : ℝ) ^ k / p) := by
  intro k
  have hsim_step (aux : List Bool) :
      ThreeRoundVerifier.simDistinguishGame (S x) (gkPolyHashDistinguisher V x aux)
          (gkPolyHashVerifier V x aux) =
        evalWithChallengeOracle (gkPolyHashVerifier V x aux) (gkSimChecked enc V S x) := by
    simp only [ThreeRoundVerifier.simDistinguishGame, gkSimChecked,
      ThreeRoundVerifier.verifyOracleDistinguisher, gkPolyHashDistinguisher,
      evalWithChallengeOracle_bind, evalWithChallengeOracle_map, evalWithChallengeOracle_query,
      evalWithChallengeOracle_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun tr => ?_)
    rw [List.take_of_length_le (length_gkPolyHashVerifier V x aux tr.commit).le]
  have hsim :
      ((PMF.uniformOfFintype (Fin m → ZMod p)).bind fun c =>
        ThreeRoundVerifier.simDistinguishGame (S x)
          (gkPolyHashDistinguisher V x (encodePolyHashKey c))
          (gkPolyHashVerifier V x (encodePolyHashKey c))) =
      (ProbOracleComp.runWith (lazyChallengeHandler (zmodLowBitsDist p k))
        (gkSimChecked enc V S x) []).map Prod.fst := by
    simp only [hsim_step]
    exact evalWithChallengeOracle_polynomialHash_eq_lazyChallenge hp (gkSimChecked enc V S x) hQ hL
  rw [hsim, eval_gkDecider_eq_runWith]
  exact advantage_runWith_lazyChallenge_zmod_le (gkSimChecked enc V S x) hQ []

/-- **Concrete Goldreich–Krawczyk polynomial-hash completeness reduction**: for any `m`-query-
bounded `gkSimChecked` (`1 ≤ m`) with queries of length at most `L` and any prime `p ≥ 2 ^ (L + 1)`,
there exists a degree-`< m` polynomial key `c₀ : Fin m → ZMod p` whose polynomial-time keyed
verifier `gkPolyHashVerifier V` and plain PPT distinguisher `gkPolyHashDistinguisher V` witness any
completeness gap of `gkDecider` up to `(m + 1) * 2 ^ (V.chalLen |(enc x)|) / p`. -/
theorem exists_polyHashKey_gkDecider_completeness_gap {α : Type} {enc : α ↪ List Bool}
    (V : ThreeRoundVerifier enc) (P : ThreeRoundProver)
    (S : α → FunctionOracleComp Unit ThreeRoundTranscript) (x : α)
    {p m L : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hp : 2 ^ (L + 1) ≤ p)
    (hQ : (gkSimChecked enc V S x).IsQueryBounded m)
    (hL : (gkSimChecked enc V S x).QueriesSatisfy (fun q => q.2.length ≤ L)) :
    ∃ c₀ : Fin m → ZMod p,
      let aux := encodePolyHashKey c₀
      Pr[V.honestAccept x P] - Pr[gkDecider enc V S x] ≤
        (Game.advantage
          (ThreeRoundVerifier.realDistinguishGame P (gkPolyHashDistinguisher V x aux)
            (gkPolyHashVerifier V x aux))
          (ThreeRoundVerifier.simDistinguishGame (S x) (gkPolyHashDistinguisher V x aux)
            (gkPolyHashVerifier V x aux)) : ℝ) +
          ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ V.chalLen (enc x).length / p) := by
  let realG (c : Fin m → ZMod p) : Game :=
    ThreeRoundVerifier.realDistinguishGame P (gkPolyHashDistinguisher V x (encodePolyHashKey c))
      (gkPolyHashVerifier V x (encodePolyHashKey c))
  let simG (c : Fin m → ZMod p) : Game :=
    ThreeRoundVerifier.simDistinguishGame (S x) (gkPolyHashDistinguisher V x (encodePolyHashKey c))
      (gkPolyHashVerifier V x (encodePolyHashKey c))
  obtain ⟨c₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin m → ZMod p => Game.advantage (realG c) (simG c)) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  let μ := PMF.uniformOfFintype (Fin m → ZMod p)
  have h1 := advantage_honestAccept_polyHash_avg_le V P x (p := p) hm
  have h2 : (Game.advantage (μ.bind realG) (μ.bind simG) : ℝ) ≤
      (Game.advantage (realG c₀) (simG c₀) : ℝ) :=
    Game.coe_advantage_bind_le_of_support μ realG simG fun c _ =>
      NNReal.coe_le_coe.mpr (hmax c (Finset.mem_univ c))
  have h3 := advantage_polyHash_sim_avg_gkDecider_le V S x hp hQ hL
  have htot : (Game.advantage (V.honestAccept x P) (ProbComp.eval (gkDecider enc V S x)) : ℝ) ≤
      (2 : ℝ) ^ V.chalLen (enc x).length / p +
        (Game.advantage (realG c₀) (simG c₀) : ℝ) +
        (m : ℝ) * ((2 : ℝ) ^ V.chalLen (enc x).length / p) := by
    game_trans [μ.bind realG, μ.bind simG] using [h1, h2, h3]
  have hdiff : Pr[V.honestAccept x P] - Pr[gkDecider enc V S x] ≤
      (Game.advantage (V.honestAccept x P) (ProbComp.eval (gkDecider enc V S x)) : ℝ) := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    exact le_abs_self _
  cast_linarith

/-- Helper: when `p > 2 ^ (k + m + n + 2)`, the polynomial-hash truncation error
`(m + 1) * (2 ^ k / p)` is bounded by `1 / (n + 1)`. -/
private theorem polyHash_err_le_inv_succ {k m n p : ℕ} (hp_gt : 2 ^ (k + m + n + 2) < p) :
    ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k / p) ≤ 1 / ((n : ℝ) + 1) := by
  have hpow_nat : 2 ^ k * (m + 1) * (n + 1) ≤ p := by
    have hprod : 2 ^ k * (m + 1) * (n + 1) ≤ 2 ^ k * 2 ^ (m + 1) * 2 ^ (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
    have hexp : 2 ^ k * 2 ^ (m + 1) * 2 ^ (n + 1) ≤ 2 ^ (k + m + n + 2) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hprod.trans (hexp.trans hp_gt.le)
  have hpow_r : (2 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ p := by
    exact_mod_cast hpow_nat
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr ((Nat.pos_of_ne_zero (by positivity)).trans hp_gt)
  rw [mul_div_assoc', div_le_div_iff₀ hp_pos (by positivity)]
  linarith

/-- Helper: asymptotic completeness bound for `gkDecider` from a simulator satisfying the
`BlackBoxZeroKnowledge` indistinguishability property against polynomial-time keyed verifiers. -/
private theorem gkDecider_eventually_completeness_ge {α : Type} {enc : α ↪ List Bool}
    {L : Set α} (V : ThreeRoundVerifier enc) (prover : α → ThreeRoundProver)
    {S : α → FunctionOracleComp Unit ThreeRoundTranscript}
    (hS : IsOraclePPTOn enc encThreeRoundTranscript S)
    (hS_zk : ∀ (Vstar : α → List Bool → List Bool → List Bool),
      ComputableInPolyTime (fun p : (α × List Bool) × List Bool => Vstar p.1.1 p.1.2 p.2)
        (encProd (encProd enc encBits) encBits) encBits →
      (∀ x aux a, (Vstar x aux a).length = V.chalLen (enc x).length) →
      ∀ (pAux : ℕ → ℕ), PolynomiallyBounded pAux →
        ∀ (D : α → List Bool → ThreeRoundTranscript → ProbComp Bool),
          IsPPTOn (encProd (encProd enc encBits) encThreeRoundTranscript) encBool
            (fun p => D p.1.1 p.1.2 p.2) →
          ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
            ∀ (x : α) (aux : List Bool),
              x ∈ L → (enc x).length = n → aux.length ≤ pAux n →
              Game.advantage
                (ThreeRoundVerifier.realDistinguishGame (prover x) (D x aux) (Vstar x aux))
                (ThreeRoundVerifier.simDistinguishGame (S x) (D x aux) (Vstar x aux)) ≤
                (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ^ k) :
    ∃ N₁ : ℕ, ∀ x : α, N₁ ≤ (enc x).length → x ∈ L →
      Pr[V.honestAccept x (prover x)] - 2 / (((enc x).length : ℝ) + 1) ≤
        Pr[gkDecider enc V S x] := by
  obtain ⟨cM, dM, hqbounds⟩ := (isOraclePPTOn_gkSimChecked V hS).query_bounds
  obtain ⟨fC, hfC_poly, hC⟩ := V.polyTime_chalLen.polyBounded_length
  let qLen : ℕ → ℕ := fun n => cM * (n + 1) ^ dM
  let m : ℕ → ℕ := fun n => qLen n + 1
  let M : ℕ → ℕ := fun n => (qLen n + 1) + (V.chalLen n + m n + n + 2)
  let pAux : ℕ → ℕ := fun n => (m n + 1) * (2 * (M n + 2) + 1)
  have hchal_poly : PolynomiallyBounded V.chalLen :=
    hfC_poly.mono_of_le fun n => by
      simpa only [encUnary_apply, List.length_replicate] using hC n
  have hq_poly : PolynomiallyBounded qLen := PolynomiallyBounded.of_forall_le cM dM fun _ => le_rfl
  have hm_poly : PolynomiallyBounded m := hq_poly.add (.const 1)
  have hM_poly : PolynomiallyBounded M :=
    (hq_poly.add (.const 1)).add (((hchal_poly.add hm_poly).add .id).add (.const 2))
  have hpAux_poly : PolynomiallyBounded pAux :=
    (hm_poly.add (.const 1)).mul (((PolynomiallyBounded.const 2).mul
      (hM_poly.add (.const 2))).add (.const 1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hS_zk (gkPolyHashVerifier V) (computableInPolyTime_gkPolyHashVerifier V)
      (length_gkPolyHashVerifier V) pAux hpAux_poly (gkPolyHashDistinguisher V)
      (isPPTOn_gkPolyHashDistinguisher V) 1)
  refine ⟨N₁, fun x hxlen hxL => ?_⟩
  let n := (enc x).length
  obtain ⟨p, hp_prime, hp_gt, hp_le2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ M n) (by positivity)
  have hp_le : p ≤ 2 ^ (M n + 1) := by simpa only [pow_succ, mul_comm] using hp_le2
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_L : 2 ^ (qLen n + 1) ≤ p :=
    (Nat.pow_le_pow_right (by norm_num) (by dsimp only [M]; omega)).trans hp_gt.le
  have hp_err : 2 ^ (V.chalLen n + m n + n + 2) < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by dsimp only [M]; omega)) hp_gt
  have hQm : (gkSimChecked enc V S x).IsQueryBounded (m n) :=
    (hqbounds x).1.mono (Nat.le_succ _)
  obtain ⟨c₀, hgap⟩ := exists_polyHashKey_gkDecider_completeness_gap V (prover x) S x
    (p := p) (m := m n) (L := qLen n) (Nat.succ_pos _) hp_L hQm (hqbounds x).2
  have haux_le : (encodePolyHashKey c₀).length ≤ pAux n :=
    length_encodePolyHashKey_le hp_le c₀
  have hadv_r := NNReal.coe_le_coe.mpr (hN₁ n hxlen x (encodePolyHashKey c₀) hxL rfl haux_le)
  simp only [NNReal.coe_div, NNReal.coe_one, pow_one, NNReal.coe_add, NNReal.coe_natCast] at hadv_r
  have herr_le := polyHash_err_le_inv_succ hp_err
  dsimp only at hgap
  change Pr[V.honestAccept x (prover x)] - 2 / ((n : ℝ) + 1) ≤ Pr[gkDecider enc V S x]
  have htwo : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  linarith

/-! ### Impossibility steps: Goldreich–Krawczyk (1996) -/

/-- Strict-PPT black-box zero-knowledge step toward [GoldreichKrawczyk1996] (general gap;
expected-polynomial-time simulation remains open under `#5293`): if a language `L` has a 3-round
public-coin interactive proof with completeness `c`, black-box zero knowledge
(`BlackBoxZeroKnowledge`), and soundness `s` such that for every polynomial query bound `q`,
`q n * s n + 1 / 2 ^ chalLen n` eventually stays below some constant `t < c`, then
`L ∈ BPP enc`. -/
theorem mem_BPP_of_blackBoxZeroKnowledge_of_eventually_gap {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (hzk : BlackBoxZeroKnowledge enc L π.verifier π.prover)
    (hgap : ∀ q : ℕ → ℕ, PolynomiallyBounded q →
      ∃ t : ℝ, t < c ∧
        ∀ᶠ n in Filter.atTop,
          (q n : ℝ) * s n + 1 / (2 : ℝ) ^ π.verifier.chalLen n ≤ t) :
    L ∈ BPP enc := by
  obtain ⟨S, hS_ppt, hS_zk⟩ := hzk
  obtain ⟨cQ, dQ, hqbounds⟩ := hS_ppt.query_bounds
  let q : ℕ → ℕ := fun n => cQ * (n + 1) ^ dQ
  have hq_poly : PolynomiallyBounded q := by
    dsimp only [q]
    fun_prop
  obtain ⟨t, htc, ht_ev⟩ := hgap q hq_poly
  obtain ⟨N₁, hN₁⟩ := gkDecider_eventually_completeness_ge π.verifier π.prover hS_ppt hS_zk
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ht_ev
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / (c - t))
  let N₀ : ℕ := max N₁ (max N₂ N₃)
  refine mem_BPP_of_isPPTOn_eventually_gap (D := gkDecider enc π.verifier S)
    (c := (c + t) / 2) (s := t) (N₀ := N₀) (isPPTOn_gkDecider π.verifier hS_ppt) (by linarith)
    ?_ ?_
  · intro x hxlen hxL
    have hn1 : N₁ ≤ (enc x).length := (le_max_left _ _).trans hxlen
    have hn3 : N₃ ≤ (enc x).length := ((le_max_right _ _).trans (le_max_right _ _)).trans hxlen
    have hcomp := hN₁ x hn1 hxL
    have hε_le : 2 / (((enc x).length : ℝ) + 1) ≤ (c - t) / 2 := by
      have hden : 4 / (c - t) < ((enc x).length : ℝ) + 1 := by cast_linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      rw [div_lt_iff₀ (sub_pos.mpr htc)] at hden
      linarith
    linarith [π.complete x hxL]
  · intro x hxlen hxL
    have hn2 : N₂ ≤ (enc x).length := ((le_max_left _ _).trans (le_max_right _ _)).trans hxlen
    exact (gkDecider_soundness_le_add_inv_card π S hxL (hqbounds x).1).trans
      (hN₂ (enc x).length hn2)

/-- Strict-PPT black-box zero-knowledge step toward [GoldreichKrawczyk1996]
(expected-polynomial-time simulation remains open under `#5293`): any language `L` admitting a
3-round public-coin interactive proof with positive completeness `c > 0`, negligible soundness
(`π.NegligibleSoundness`), and black-box computational zero knowledge (`BlackBoxZeroKnowledge`)
belongs to `BPP enc`. -/
theorem mem_BPP_of_blackBoxZeroKnowledge {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {c : ℝ} {s : ℕ → ℝ} (π : ThreeRoundProof enc L c s)
    (hc : 0 < c) (hs : π.NegligibleSoundness)
    (hzk : BlackBoxZeroKnowledge enc L π.verifier π.prover) :
    L ∈ BPP enc := by
  obtain ⟨S, hS_ppt, hS_zk⟩ := hzk
  obtain ⟨cQ, dQ, hqbounds⟩ := hS_ppt.query_bounds
  obtain ⟨ε_s, hε_s_neg, hε_s_sound⟩ := hs
  let π' : ThreeRoundProof enc L c (fun n => (ε_s n : ℝ)) :=
    ⟨π.verifier, π.prover, π.complete, hε_s_sound⟩
  let q1 : ℕ → ℕ := fun n => cQ * (n + 1) ^ dQ + 1
  have hq1_poly : PolynomiallyBounded q1 := by
    dsimp only [q1]
    fun_prop
  have hprod_neg : Negligible (fun n => (q1 n : ℝ≥0) * ε_s n) :=
    hε_s_neg.polynomiallyBounded_mul hq1_poly
  obtain ⟨M, hM⟩ := exists_nat_gt (6 / c)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := (div_pos (by norm_num) hc).trans hM
    exact_mod_cast this
  have hprod_ev := hprod_neg.eventually_le_inv_polynomial (p := fun _ => M)
    (PolynomiallyBounded.const M) (fun _ => hMpos)
  obtain ⟨N₁, hN₁⟩ := gkDecider_eventually_completeness_ge π.verifier π.prover hS_ppt hS_zk
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hprod_ev
  let N₀ : ℕ := max N₁ (max N₂ M)
  have h2invM : (2 : ℝ) / M ≤ c / 3 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hMpos) (by norm_num : (0 : ℝ) < 3)]
    rw [div_lt_iff₀ hc] at hM
    linarith
  have hinvM : (1 : ℝ) / M ≤ c / 3 := by
    have : (1 : ℝ) / M ≤ 2 / M := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg M)
    linarith
  refine mem_BPP_of_isPPTOn_eventually_gap (D := gkDecider enc π.verifier S)
    (c := 2 * c / 3) (s := c / 3) (N₀ := N₀) (isPPTOn_gkDecider π.verifier hS_ppt)
    (by linarith) ?_ ?_
  · intro x hxlen hxL
    have hn1 : N₁ ≤ (enc x).length := (le_max_left _ _).trans hxlen
    have hnM : M ≤ (enc x).length := ((le_max_right _ _).trans (le_max_right _ _)).trans hxlen
    have hcomp := hN₁ x hn1 hxL
    have hle_M : (M : ℝ) ≤ ((enc x).length : ℝ) + 1 := by cast_linarith
    have hε_le : 2 / (((enc x).length : ℝ) + 1) ≤ c / 3 :=
      (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hMpos) hle_M).trans h2invM
    linarith [π.complete x hxL]
  · intro x hxlen hxL
    have hn2 : N₂ ≤ (enc x).length := ((le_max_left _ _).trans (le_max_right _ _)).trans hxlen
    have hsound := gkDecider_soundness_le_succ_mul π' S hxL (hqbounds x).1
    have hbound : (((cQ * ((enc x).length + 1) ^ dQ + 1 : ℕ) : ℝ) * (ε_s (enc x).length : ℝ)) =
        ((q1 (enc x).length : ℝ≥0) * ε_s (enc x).length : ℝ≥0) := by
      simp [q1]
    exact hsound.trans (hbound ▸ (hN₂ (enc x).length hn2).trans hinvM)

/-- Contrapositive step of `mem_BPP_of_blackBoxZeroKnowledge`: no language outside `BPP enc` has a
3-round public-coin black-box zero-knowledge proof with positive completeness and negligible
soundness. -/
theorem not_exists_threeRound_blackBoxZeroKnowledge_of_not_mem_BPP {α : Type}
    {enc : α ↪ List Bool} {L : Set α} (hL : L ∉ BPP enc) {c : ℝ} (hc : 0 < c) :
    ¬ ∃ (s : ℕ → ℝ) (π : ThreeRoundProof enc L c s),
        π.NegligibleSoundness ∧ BlackBoxZeroKnowledge enc L π.verifier π.prover :=
  fun ⟨_, π, hs, hzk⟩ => hL (mem_BPP_of_blackBoxZeroKnowledge π hc hs hzk)

/-- Strict-PPT black-box zero-knowledge `NP ⊆ BPP` step toward [GoldreichKrawczyk1996]
(expected-polynomial-time simulation remains open under `#5293`): if every language in `NP enc`
admits a 3-round public-coin black-box zero-knowledge interactive proof with positive completeness
and negligible soundness, then `NP enc ⊆ BPP enc`. -/
theorem NP_subset_BPP_of_forall_threeRound_blackBoxZeroKnowledge {α : Type}
    {enc : α ↪ List Bool}
    (h : ∀ L ∈ NP enc, ∃ (c : ℝ) (s : ℕ → ℝ) (π : ThreeRoundProof enc L c s),
      0 < c ∧ π.NegligibleSoundness ∧ BlackBoxZeroKnowledge enc L π.verifier π.prover) :
    NP enc ⊆ BPP enc := by
  intro L hL
  obtain ⟨c, s, π, hc, hs, hzk⟩ := h L hL
  exact mem_BPP_of_blackBoxZeroKnowledge π hc hs hzk

/-! ### Non-vacuity and negative/boundary witnesses -/

private def trivialThreeRoundVerifier : ThreeRoundVerifier encBits where
  chalLen n := n
  verify x _ := x.headD false
  polyTime_chalLen := ComputableInPolyTime.id'
  polyTime_verify := by
    have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
      polytime
    exact hhead.comp (ComputableInPolyTime.fst _ _)

private noncomputable def trivialThreeRoundProver : ThreeRoundProver where
  State := Unit
  firstMsg := PMF.pure ([], ())
  secondMsg _ _ := PMF.pure []

private noncomputable def trivialThreeRoundProof :
    ThreeRoundProof encBits { w : List Bool | w.headD false = true } 1 (fun _ => 0) where
  verifier := trivialThreeRoundVerifier
  prover _ := trivialThreeRoundProver
  complete x hx := by
    have h : x.headD false = true := hx
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      trivialThreeRoundVerifier, trivialThreeRoundProver, PMF.map_bind, PMF.pure_bind,
      PMF.map_comp, Function.comp_def, h]
    simp [PMF.bind_const]
  sound x hx P := by
    have h : x.headD false = false := Bool.eq_false_iff.mpr hx
    simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
      trivialThreeRoundVerifier, PMF.map_bind, PMF.map_comp, Function.comp_def, h]
    simp

/-- Non-vacuity witness: there exists a 3-round public-coin proof on a nontrivial language having
negligible soundness (`ε = 0`). -/
theorem negligibleSoundness_trivialThreeRoundProof :
    ∃ (L : Set (List Bool)) (s : ℕ → ℝ) (π : ThreeRoundProof encBits L 1 s),
      [true] ∈ L ∧ [false] ∉ L ∧ π.NegligibleSoundness :=
  ⟨_, _, trivialThreeRoundProof, by simp, by simp,
    ⟨fun _ => 0, negligible_zero, fun x hx P => trivialThreeRoundProof.sound x hx P⟩⟩

/-- Non-vacuity witness: there exists a 3-round public-coin proof on a nontrivial language
simultaneously satisfying `NegligibleSoundness` and `BlackBoxZeroKnowledge` with exact simulation
(zero distinguishing advantage) via a 1-query PPT black-box simulator. -/
theorem blackBoxZeroKnowledge_trivial :
    ∃ (L : Set (List Bool)) (s : ℕ → ℝ) (π : ThreeRoundProof encBits L 1 s),
      [true] ∈ L ∧ [false] ∉ L ∧ π.NegligibleSoundness ∧
        BlackBoxZeroKnowledge encBits L π.verifier π.prover := by
  refine ⟨_, _, trivialThreeRoundProof, by simp, by simp,
    ⟨fun _ => 0, negligible_zero, fun x hx P => trivialThreeRoundProof.sound x hx P⟩, ?_⟩
  let S : List Bool → FunctionOracleComp Unit ThreeRoundTranscript := fun x => do
    let c ← List.take x.length <$> ProbOracleComp.query ((), [])
    pure ⟨[], c, []⟩
  have hS_ppt : IsOraclePPTOn encBits encThreeRoundTranscript S :=
    (IsOraclePPTOn.query_take () (ComputableInPolyTime.const [])
      (ComputableInPolyTime.encoding_length encBits)).map
      (encThreeRoundTranscript_mk_polyTime (ComputableInPolyTime.const [])
        ComputableInPolyTime.id' (ComputableInPolyTime.const []))
  refine ⟨S, hS_ppt, fun Vstar _ hVlen _ _ D _ _ =>
    Filter.Eventually.of_forall fun n x aux _ _ _ => ?_⟩
  have heq :
      ThreeRoundVerifier.realDistinguishGame (trivialThreeRoundProof.prover x) (D x aux)
          (Vstar x aux) =
        ThreeRoundVerifier.simDistinguishGame (S x) (D x aux) (Vstar x aux) := by
    have htake : (Vstar x aux []).take x.length = Vstar x aux [] :=
      List.take_of_length_le (hVlen x aux []).le
    simp only [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
      ThreeRoundVerifier.simDistinguishGame, trivialThreeRoundProof, trivialThreeRoundProver, S,
      evalWithChallengeOracle_bind, evalWithChallengeOracle_map, evalWithChallengeOracle_query,
      evalWithChallengeOracle_pure, PMF.pure_bind, PMF.pure_map, htake]
  rw [heq, Game.advantage_self]
  exact zero_le

private def alwaysAcceptThreeRoundVerifier (k : ℕ) : ThreeRoundVerifier encBits where
  chalLen _ := k
  verify _ _ := true
  polyTime_chalLen := ComputableInPolyTime.const k
  polyTime_verify := ComputableInPolyTime.const true

/-! Unqueried-challenge tightness boundary witness: when `S_noQuery` never queries the oracle and
outputs a fixed `k`-bit challenge against `alwaysAcceptThreeRoundVerifier k`, `gkDecider` accepts
with probability *exactly* `1 / 2 ^ k`. -/
private example (k : ℕ) (x : List Bool) :
    let S_noQuery : List Bool → FunctionOracleComp Unit ThreeRoundTranscript :=
      fun _ => pure ⟨[], List.replicate k false, []⟩
    Pr[gkDecider encBits (alwaysAcceptThreeRoundVerifier k) S_noQuery x] =
      1 / (2 : ℝ) ^ k := by
  intro S_noQuery
  have heval : ProbComp.eval (gkDecider encBits (alwaysAcceptThreeRoundVerifier k) S_noQuery x) =
      (BitString.uniformList k).map fun c => decide (List.replicate k false = c.take k) := by
    rw [eval_gkDecider_eq_bind]
    simp only [S_noQuery, alwaysAcceptThreeRoundVerifier, ProbOracleComp.runWith_pure,
      PMF.pure_bind, List.lookup_nil, Bool.true_and]
    rfl
  have hmap :
      ((BitString.uniformList k).map fun c =>
          decide (List.replicate k false = c.take k)) true =
        ((2 : ENNReal) ^ k)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single (List.replicate k false)]
    · simp [BitString.uniformList_apply]
    · intro c hc
      by_cases hlen : c.length = k
      · have hne : List.replicate k false ≠ c.take k := by
          rw [List.take_of_length_le hlen.le]
          exact Ne.symm hc
        simp [hne]
      · simp [BitString.uniformList_apply, hlen]
  change ((ProbComp.eval (gkDecider encBits (alwaysAcceptThreeRoundVerifier k) S_noQuery x))
      true).toReal = 1 / (2 : ℝ) ^ k
  rw [heval, hmap]
  simp [one_div]

/-- Unconditional falsification of `ThreeRoundProof.NegligibleSoundness`: for any challenge length
`k`, the always-accepting verifier accepts every non-member `List.replicate (n + 1) false` of
`{ w | w.headD false = true }` with probability `1`, directly refuting `π.NegligibleSoundness`. -/
theorem not_negligibleSoundness_alwaysAccept (k : ℕ) :
    ∃ (L : Set (List Bool)) (s : ℕ → ℝ) (π : ThreeRoundProof encBits L 1 s),
      (∀ n, π.verifier.chalLen n = k) ∧ ¬ π.NegligibleSoundness := by
  let L : Set (List Bool) := { w : List Bool | w.headD false = true }
  have hacc : ∀ x : List Bool,
      Pr[(alwaysAcceptThreeRoundVerifier k).honestAccept x trivialThreeRoundProver] = 1 :=
    fun x => by
      simp only [ThreeRoundVerifier.honestAccept, ThreeRoundVerifier.honestTranscript,
        alwaysAcceptThreeRoundVerifier, trivialThreeRoundProver, PMF.map_bind, PMF.pure_bind,
        PMF.map_comp, Function.comp_def]
      simp [PMF.bind_const]
  let π : ThreeRoundProof encBits L 1 (fun _ => 1) :=
    { verifier := alwaysAcceptThreeRoundVerifier k
      prover := fun _ => trivialThreeRoundProver
      complete := fun x _ => (hacc x).ge
      sound := fun x _ P => PMF.toReal_apply_le_one _ _ }
  refine ⟨L, fun _ => 1, π, fun _ => rfl, fun ⟨ε, hneg, hbound⟩ => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hneg.eventually_le_inv_polynomial (p := fun _ => 2) (PolynomiallyBounded.const 2)
      (fun _ => by norm_num))
  have hb := hbound (List.replicate (N + 1) false) (by simp [L, List.replicate_succ])
    trivialThreeRoundProver
  rw [hacc, encBits_apply, List.length_replicate] at hb
  have hle := hN (N + 1) (Nat.le_succ N)
  norm_num at hle
  linarith

/-- Unconditional falsification of `BlackBoxZeroKnowledge`: for any language `L ∉ BPP encBits`,
a 3-round prover on `Set.univ` whose response encodes membership in `L` is not black-box zero
knowledge (otherwise the simulator would place `L ∈ BPP encBits`). -/
theorem not_blackBoxZeroKnowledge_nonBPP :
    ∃ (V : ThreeRoundVerifier encBits) (prover : List Bool → ThreeRoundProver),
      ¬ BlackBoxZeroKnowledge encBits Set.univ V prover := by
  classical
  obtain ⟨L, hL⟩ := exists_not_mem_BPP
  let prover : List Bool → ThreeRoundProver := fun x =>
    { State := Unit
      firstMsg := PMF.pure ([], ())
      secondMsg := fun _ _ => PMF.pure [decide (x ∈ L)] }
  refine ⟨alwaysAcceptThreeRoundVerifier 0, prover, fun ⟨S, hS_ppt, hS_zk⟩ => hL ?_⟩
  let V0 : List Bool → List Bool → List Bool → List Bool := fun _ _ _ => []
  let D_dist : List Bool → List Bool → ThreeRoundTranscript → ProbComp Bool :=
    fun _ _ tr => pure (tr.response.headD false)
  have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
    polytime
  have hD_ppt : IsPPTOn (encProd (encProd encBits encBits) encThreeRoundTranscript) encBool
      (fun p => D_dist p.1.1 p.1.2 p.2) :=
    (hhead.comp (encThreeRoundTranscript_response_polyTime (ComputableInPolyTime.snd _ _))).isPPTOn
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hS_zk V0 (ComputableInPolyTime.const []) (fun _ _ _ => rfl) (fun _ => 0)
      (PolynomiallyBounded.const 0) D_dist hD_ppt 1)
  let decider : List Bool → ProbComp Bool := fun x =>
    (fun tr => tr.response.headD false) <$> (S x).run fun _ => pure []
  have hdec_ppt : IsPPTOn encBits encBool decider :=
    hS_ppt.isPPTOn_runEmptyOracle.map
      (hhead.comp (encThreeRoundTranscript_response_polyTime ComputableInPolyTime.id'))
  have hclose : ∀ x : List Bool, max N₁ 3 ≤ x.length →
      |(if x ∈ L then (1 : ℝ) else 0) - Pr[decider x]| ≤ 1 / 3 := fun x hx => by
    have hadv := NNReal.coe_le_coe.mpr
      (hN₁ x.length ((le_max_left N₁ 3).trans hx) x [] trivial rfl (by simp))
    have hreal : Pr[ThreeRoundVerifier.realDistinguishGame (prover x) (D_dist x []) (V0 x [])] =
        if x ∈ L then 1 else 0 := by
      by_cases hxL : x ∈ L <;>
        simp [ThreeRoundVerifier.realDistinguishGame, ThreeRoundVerifier.realTranscriptWith,
          prover, D_dist, hxL]
    have hsim : Pr[ThreeRoundVerifier.simDistinguishGame (S x) (D_dist x []) (V0 x [])] =
        Pr[decider x] := by
      simp only [ThreeRoundVerifier.simDistinguishGame, evalWithChallengeOracle_eq, D_dist, V0,
        decider, ProbComp.eval_map, ProbComp.eval_pure]
      rfl
    simp only [NNReal.coe_div, NNReal.coe_one, pow_one, NNReal.coe_add, NNReal.coe_natCast,
      Game.coe_advantage, Game.coe_succProbability, hreal, hsim] at hadv
    have hinv : 1 / ((x.length : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      cast_linarith [(le_max_right N₁ 3).trans hx]
    exact hadv.trans hinv
  refine mem_BPP_of_isPPTOn_eventually_gap (D := decider) (c := 2 / 3) (s := 1 / 3)
    (N₀ := max N₁ 3) hdec_ppt (by norm_num) ?_ ?_
  · intro x hx hxL
    have habs := hclose x hx
    rw [ite_eq_left hxL] at habs
    linarith [(le_abs_self _).trans habs]
  · intro x hx hxL
    have habs := hclose x hx
    rw [ite_eq_right hxL] at habs
    linarith [(neg_le_abs _).trans habs]

end Cslib.Crypto.Impossibilities
