/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.NP
public import CslibFrontier.Crypto.Computational.MerkleTree.Extract
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.PCP.Completeness
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Rewinding compact PCP-table extraction for Kilian's protocol

This module constructs an explicit, uniform strict probabilistic polynomial-time rewinding
extractor `kilianTableExtractor` for Kilian's succinct interactive argument over any
`O(log |enc x|)`-coin PCP verifier `V` (`CslibFrontier.Crypto.Computational.Kilian`) and keyed
hash `H`, paired with a strict-PPT Merkle position-binding reduction
`kilianExtractorBindingAdversary` (`CslibFrontier.Crypto.Computational.MerkleTree.Extract`).

Given security parameter `n`, key `k`, and prover `P : KilianProver α`:
1. `kilianTableExtractor` runs `P.commit n k` once to obtain `cm = { stmt, root, state }`.
2. Enumerating every `ρ₀ ∈ BitString.enumList (V.coins cm.stmt)` (of polynomial size `2 ^ r`
   under the logarithmic coin bound) and every repetition slot `i < n`, `kilianCollectRuns`
   rewinds `P.answer n cm.state` `T n` times with slot `i` fixed to `ρ₀` and independent uniform
   challenges in the remaining `n - 1` slots.
3. `kilianExtractTableFromRuns` invokes `merkleExtractVector` on the verified openings from all
   accepted transcripts to assemble a compact bit table `table` of length
   `(V.queryTable cm.stmt).length`.

## Honest scope ([BarakGoldreich2001], Construction 3.4 and Lemma 3.5)

* **Compact PCP-table extraction (a step toward Barak–Goldreich weak proof of knowledge):**
  Barak and Goldreich prove weak proof of knowledge against non-uniform provers with an implicit
  reverse-sampling oracle for superpolynomial PCPs. Here adversaries and extractors are uniform
  strict PPT (`KilianProver.IsPPT`, `IsPPT`), and the extracted object is an explicit compact PCP
  table `table` for the `O(log |enc x|)`-coin verifier. **No NP witness `w` is extracted** by
  `kilianTableExtractor`.
* **Coupled single-`(k, cm)` extraction vs. resampled amplification:**
  `kilianCoupledExtractFailGame` runs a single verification execution and `kilianCollectRuns` from
  the **same** sampled `(k, cm)` (`cm ← P.commit n k`), so `HashFamily.kilianTableExtraction`
  bounds `Pr[accept(k, cm) ∧ ¬passes(extract(k, cm))]` by `(p n + 1)⁻¹ + ν n` with a single
  prover-independent per-`(ρ₀, i)` attempt schedule `T` (total per-key `P.answer` calls
  `2 ^ V.coins cm.stmt * n * T n`, certified by `length_of_mem_support_kilianCollectRuns`). The
  uncoupled marginal inequality `succProbability_kilianAcceptGame_le_extracted` is retained only
  as a corollary. Note that `kilianAmplifiedExtractor` in `Kilian.Knowledge` resamples `(k, cm)`
  independently on each round and therefore amplifies only for fixed statements or universal
  first-stage invariants on `P.commit`, not adaptively per accepted `(k, cm)` transcript.
* **Rational coin-acceptance fractions `< 1` vs. exact 100% `V.tableVerifier`:** for any rational
  fraction `num / den < 1` and any noticeable inverse-polynomial slack `1 / (p n + 1)`,
  `HashFamily.kilianTableExtraction` provides one prover-independent polynomial-time schedule `T`
  such that for every strict-PPT `P`, `kilianTableExtractor H V P T` runs in strict PPT and the
  coupled acceptance-without-extraction failure probability is at most `1 / (p n + 1) + negl n`
  (with finite-parameter slack `(num / den) ^ n + n * θ + M * (1 - θ) ^ T n + Adv^bind`).
  Exact 100% agreement (`V.tableVerifier (x, table) = true`) is not claimed: a cheating prover
  with acceptance probability `1 - o(1)` can silently abort whenever a single designated rare coin
  `ρ₀` appears in its `n` challenges (`Pr[abort] ≤ n / 2^r = o(1)`), hiding `ρ₀`'s witness bit
  from any black-box rewinder.
* **Membership corollary (`kilianExtract_mem_of_isPCP`,
  `HashFamily.kilianTableExtraction_npRelation`):** at threshold `1 / 2`, every extracted table
  accepted on `> (2 ^ V.coins x) / 2` coins certifies `ext.stmt ∈ L` when `V` is a PCP verifier
  with soundness error `≤ 1 / 2`; for an `NPRelation`, `∃ w, R.IsWitness ext.stmt w` follows
  existentially from `ext.stmt ∈ R.language` without extracting an explicit NP witness `w`.

Locators in [BarakGoldreich2001] are not re-verified against the primary PDF in this checkout
(`locator not re-verified against primary PDF`; full proof-of-knowledge and headline audit tracked
in #643, #6060).

## Main definitions

* `Cslib.Crypto.KilianChallengeRun`, `Cslib.Crypto.encKilianChallengeRun`: a challenge tuple paired
  with the prover's response, and its framed encoding.
* `Cslib.Crypto.KilianExtractedTable`, `Cslib.Crypto.encKilianExtractedTable`: the committed
  statement, Merkle root, and extracted compact table, and its framed encoding.
* `Cslib.Crypto.kilianAcceptGame`, `Cslib.Crypto.kilianExtractionFracGame`,
  `Cslib.Crypto.kilianCoupledExtractFailGame`: single-run prover acceptance, strict-fraction table
  extraction, and coupled single-`(k, cm)` acceptance-without-extraction failure experiments.
* `Cslib.Crypto.kilianRunsToOpenings`, `Cslib.Crypto.kilianExtractTableFromRuns`,
  `Cslib.Crypto.kilianRunsBindingOutput`: deterministic transcript extraction and conflict
  detection.
* `Cslib.Crypto.kilianPlantedRun`, `Cslib.Crypto.kilianCollectRuns`,
  `Cslib.Crypto.kilianTableExtractor`, `Cslib.Crypto.kilianExtractorBindingAdversary`: the
  rewinding table extractor and its paired Merkle position-binding adversary.

## Main results

* `Cslib.Crypto.length_kilianExtractTableFromRuns`,
  `Cslib.Crypto.accepts_kilianExtractTableFromRuns_or_breaksBinding`: either
  `kilianRunsBindingOutput` breaks position binding, or every accepted transcript agrees with
  `V.proofOfTable x table`.
* `Cslib.Crypto.isPPT_kilianTableExtractor`,
  `Cslib.Crypto.isPPT_kilianExtractorBindingAdversary`: uniform strict PPT efficiency.
* `Cslib.Crypto.length_of_mem_support_kilianCollectRuns`: exact per-key `P.answer` trial count
  `2 ^ V.coins cm.stmt * n * T n` of `kilianCollectRuns`.
* `Cslib.Crypto.succProbability_kilianCoupledExtractFailGame_le`,
  `Cslib.Crypto.succProbability_kilianAcceptGame_le_coupled_add`,
  `Cslib.Crypto.succProbability_kilianAcceptGame_le_extracted`: exact finite-parameter coupled
  rewinding extraction bound (and uncoupled marginal corollary) for any threshold `num / den` and
  per-`(ρ₀, i)` coin-and-slot repetition count `T n` (total `2 ^ V.coins cm.stmt * n * T n`
  `P.answer` calls per key).
* `Cslib.Crypto.HashFamily.kilianTableExtraction`,
  `Cslib.Crypto.kilianExtract_mem_of_isPCP`,
  `Cslib.Crypto.HashFamily.kilianTableExtraction_npRelation`: rewinding compact PCP-table
  extraction bounds under `HashFamily` and existential `NP` membership consequences (without
  extracting an explicit NP witness `w`).

## References

* [B. Barak, O. Goldreich, *Universal Arguments and their Applications*][BarakGoldreich2001],
  Construction 3.4 and Lemma 3.5.
* [J. Kilian, *A note on efficient zero-knowledge proofs and arguments*][Kilian1992].
-/

@[expose] public section

namespace Cslib.Crypto

open Complexity Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

variable {α : Type}

/-! ### Transcript structures and deterministic table extraction -/

/-- One verifier challenge tuple paired with the prover's opening response. -/
@[ext]
structure KilianChallengeRun where
  /-- The verifier's random challenge strings for the repetition. -/
  challenges : List (List Bool)
  /-- The prover's response to `challenges`. -/
  response : KilianResponse
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of a `KilianChallengeRun`: framed challenges followed by the prover response. -/
enc_structure encKilianChallengeRun : KilianChallengeRun where
  challenges : (encList encBits), response : encKilianResponse

/-- The output of rewinding extraction: the chosen statement, committed Merkle root, and
reconstructed compact PCP bit table. -/
@[ext]
structure KilianExtractedTable (α : Type) where
  /-- The statement output by the prover's first stage. -/
  stmt : α
  /-- The Merkle root committed by the prover's first stage. -/
  root : List Bool
  /-- The extracted compact table indexed by `V.queryTable stmt`. -/
  table : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `KilianExtractedTable`: the statement, Merkle root, and compact table. -/
enc_structure encKilianExtractedTable (enc : α ↪ List Bool) : KilianExtractedTable α where
  stmt : enc, root : encBits, table : encBits

/-- Single-run prover acceptance game (without checking `stmt ∉ L`): sample a uniform `n`-bit
hash key, commit with `P.commit`, sample `n` PCP challenges, run `P.answer`, and verify. -/
noncomputable def kilianAcceptGame (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (P : KilianProver α) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let cm ← P.commit n k
  let ρs ← kilianChallenges V n cm.stmt
  let resp ← P.answer n cm.state ρs
  return kilianVerify H V k cm.stmt cm.root ρs resp

/-- Collect all verified Merkle openings from accepted `KilianChallengeRun`s, converted to
`MerkleIndexedOpening`s below `(V.queryTable x).length`. -/
def kilianRunsToOpenings (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (k : List Bool) (x : α) (root : List Bool) (runs : List KilianChallengeRun) :
    List MerkleIndexedOpening :=
  let raw := (runs.filter fun run =>
    kilianVerify H V k x root run.challenges run.response).flatMap fun run =>
      (kilianOpenings V x run.challenges run.response).map fun pair =>
        let (addr, opening) := pair
        { position := kilianPosition V x addr, opening := ⟨[opening.leaf], opening.path⟩ }
  merkleVerifiedOpenings H k (kilianDepth V x) (V.queryTable x).length root raw

/-- Reconstruct a compact PCP table from `runs` by collecting verified openings from accepted
runs via `merkleExtractVector`. -/
def kilianExtractTableFromRuns (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (k : List Bool) (x : α) (root : List Bool) (runs : List KilianChallengeRun) : List Bool :=
  (merkleExtractVector (V.queryTable x).length [false]
    (kilianRunsToOpenings H V k x root runs)).map fun word => word.headD false

/-- Extract a `MerkleBindingOutput` from any conflicting pair of verified openings in `runs`. -/
def kilianRunsBindingOutput (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (k : List Bool) (x : α) (root : List Bool) (runs : List KilianChallengeRun) :
    MerkleBindingOutput :=
  merkleVectorBindingOutput root (kilianRunsToOpenings H V k x root runs)

@[simp]
theorem length_kilianExtractTableFromRuns {H : List Bool → List Bool → List Bool}
    {V : PCPVerifier α} {k : List Bool} {x : α} {root : List Bool}
    {runs : List KilianChallengeRun} :
    (kilianExtractTableFromRuns H V k x root runs).length = (V.queryTable x).length := by
  simp [kilianExtractTableFromRuns]

/-- **Deterministic transcript-extraction dichotomy**: for any list of runs, either
`kilianRunsBindingOutput` breaks `merkleBreaksBinding`, or every accepted run's valid-length
challenges accept the proof `V.proofOfTable x (kilianExtractTableFromRuns ...)`. -/
theorem accepts_kilianExtractTableFromRuns_or_breaksBinding
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {n : ℕ} {k : List Bool}
    {x : α} {root : List Bool} {runs : List KilianChallengeRun} :
    merkleBreaksBinding H (fun _ leaf => leaf.length == 1) n k
        (kilianRunsBindingOutput H V k x root runs) = true ∨
      ∀ run ∈ runs, kilianVerify H V k x root run.challenges run.response = true →
        ∀ ρ ∈ run.challenges, ρ.length = V.coins x →
          V.accepts x (V.proofOfTable x (kilianExtractTableFromRuns H V k x root runs)) ρ =
            true := by
  let raw := (runs.filter fun run =>
    kilianVerify H V k x root run.challenges run.response).flatMap fun run =>
      (kilianOpenings V x run.challenges run.response).map fun pair =>
        let (addr, opening) := pair
        ({ position := kilianPosition V x addr,
           opening := ⟨[opening.leaf], opening.path⟩ } : MerkleIndexedOpening)
  rcases getD_merkleExtractVector_or_merkleBreaksBinding (H := H)
      (leafSpace := fun _ leaf => leaf.length == 1) (n := n) (k := k) (d := kilianDepth V x)
      (len := (V.queryTable x).length) (root := root) [false] (openings := raw)
      (fun entry hent => by
        simp only [mem_merkleVerifiedOpenings, raw, List.mem_flatMap, List.mem_map] at hent
        obtain ⟨⟨_, ⟨_, ⟨_, _⟩, _, rfl⟩⟩, -, -⟩ := hent
        rfl) with
    hbreak | hcons
  · exact Or.inl hbreak
  · refine Or.inr fun run hrun hver ρ hρ hρlen => ?_
    have hacc := hver
    simp only [kilianVerify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hacc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    have hmem : (run.challenges[i], run.response[i]'(hacc.1 ▸ hi)) ∈
        run.challenges.zip run.response :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hi, hacc.1], by simp⟩
    refine accepts_kilianProof (H := H) (k := k) (root := root)
      (ρs := [run.challenges[i]]) (response := [run.response[i]'(hacc.1 ▸ hi)])
      (by simpa [kilianVerify] using hacc.2 _ hmem)
      (π := fun j => (kilianExtractTableFromRuns H V k x root runs).getD j false)
      (fun ⟨q, o⟩ hqo => ?_) (List.mem_singleton_self _) hρlen
    have hqo' : (q, o) ∈
        (V.queries (x, run.challenges[i])).zip (run.response[i]'(hacc.1 ▸ hi)) := by
      simpa [kilianOpenings] using hqo
    have hko : (q, o) ∈ kilianOpenings V x run.challenges run.response :=
      List.mem_flatMap.mpr ⟨_, hmem, hqo'⟩
    have hvec := congrArg (·.headD false) <|
      hcons ⟨kilianPosition V x q, ⟨[o.leaf], o.path⟩⟩ <|
        mem_merkleVerifiedOpenings.mpr ⟨List.mem_flatMap.mpr ⟨run, List.mem_filter.mpr ⟨hrun, hver⟩,
          List.mem_map.mpr ⟨_, hko, rfl⟩⟩, kilianPosition_lt hρlen (List.of_mem_zip hqo').1,
          merkleVerify_of_mem_kilianOpenings hver hko⟩
    rw [kilianExtractTableFromRuns, List.getD_eq_getElem?_getD, List.getElem?_map]
    dsimp only [kilianRunsToOpenings]
    rw [List.getD_eq_getElem?_getD] at hvec
    cases hopt : (merkleExtractVector (V.queryTable x).length [false]
      (merkleVerifiedOpenings H k (kilianDepth V x) (V.queryTable x).length root
        raw))[kilianPosition V x q]? <;>
      simpa [hopt] using hvec.symm

/-! ### Rewinding table extractor and strict-PPT certificates -/

/-- Run `P.answer` once on `n` challenges with coordinate `i` fixed to `ρ₀` and the other `n - 1`
coordinates sampled independently from `BitString.sampleList (V.coins cm.stmt)`. -/
noncomputable def kilianPlantedRun (V : PCPVerifier α) (P : KilianProver α)
    (n : ℕ) (cm : KilianCommitment α) (ρ₀ : List Bool) (i : ℕ) :
    ProbComp KilianChallengeRun := do
  let ρs ← kilianChallenges V n cm.stmt
  let ρs' := ρs.set i ρ₀
  let resp ← P.answer n cm.state ρs'
  return { challenges := ρs', response := resp }

/-- Rewind `P.answer` across all `V.coins cm.stmt`-bit PCP coins `ρ₀`, all `n` slots
`i ∈ List.range n`, and `T n` fresh trials per `(ρ₀, i)`. -/
noncomputable def kilianCollectRuns (V : PCPVerifier α) (P : KilianProver α) (T : ℕ → ℕ)
    (n : ℕ) (cm : KilianCommitment α) : ProbComp (List KilianChallengeRun) := do
  let nested ← (BitString.enumList (V.coins cm.stmt)).mapM fun ρ₀ =>
    (List.range n).mapM fun i =>
      OracleComp.replicate (T n) (kilianPlantedRun V P n cm ρ₀ i)
  return nested.flatten.flatten

/-- Uniform strict-PPT rewinding table extractor for Kilian's protocol: commits once with
`P.commit`, collects rewound transcripts via `kilianCollectRuns`, and reconstructs a compact PCP
table via `kilianExtractTableFromRuns`. -/
noncomputable def kilianTableExtractor (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (P : KilianProver α) (T : ℕ → ℕ) (n : ℕ) (k : List Bool) :
    ProbComp (KilianExtractedTable α) := do
  let cm ← P.commit n k
  let runs ← kilianCollectRuns V P T n cm
  return { stmt := cm.stmt, root := cm.root,
           table := kilianExtractTableFromRuns H V k cm.stmt cm.root runs }

/-- Binding adversary paired with `kilianTableExtractor`: executes the identical rewinding
collection and emits any conflicting pair of accepted openings found in the transcripts. -/
noncomputable def kilianExtractorBindingAdversary (H : List Bool → List Bool → List Bool)
    (V : PCPVerifier α) (P : KilianProver α) (T : ℕ → ℕ) : MerkleBindingAdversary :=
  fun n k => do
    let cm ← P.commit n k
    let runs ← kilianCollectRuns V P T n cm
    return kilianRunsBindingOutput H V k cm.stmt cm.root runs

/-- Strict-fraction table-extraction experiment: runs `kilianTableExtractor` and returns `true`
iff the expanded proof `V.proofOfTable ext.stmt ext.table` passes strictly more than `num / den`
fraction of all `2 ^ V.coins ext.stmt` PCP coins. -/
noncomputable def kilianExtractionFracGame (H : List Bool → List Bool → List Bool)
    (V : PCPVerifier α) (P : KilianProver α) (T : ℕ → ℕ) (num den n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let ext ← kilianTableExtractor H V P T n k
  return decide
    (num * 2 ^ V.coins ext.stmt <
      den * V.acceptCount ext.stmt (V.proofOfTable ext.stmt ext.table))

/-- Coupled single-`(k, cm)` acceptance-without-extraction failure experiment: samples a single
hash key `k` and commitment `cm ← P.commit n k`, then runs one verification challenge execution
and `kilianCollectRuns` from the **same** `(k, cm)`, returning `true` iff the verifier accepts the
run while the table reconstructed for `cm.stmt` fails to exceed the `num / den` coin-acceptance
fraction. -/
noncomputable def kilianCoupledExtractFailGame (H : List Bool → List Bool → List Bool)
    (V : PCPVerifier α) (P : KilianProver α) (T : ℕ → ℕ) (num den n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let cm ← P.commit n k
  let ρs ← kilianChallenges V n cm.stmt
  let resp ← P.answer n cm.state ρs
  let runs ← kilianCollectRuns V P T n cm
  let table := kilianExtractTableFromRuns H V k cm.stmt cm.root runs
  return kilianVerify H V k cm.stmt cm.root ρs resp &&
    !decide (num * 2 ^ V.coins cm.stmt <
      den * V.acceptCount cm.stmt (V.proofOfTable cm.stmt table))

/-- Every run list in the support of `kilianCollectRuns V P T n cm` contains exactly
`2 ^ V.coins cm.stmt * n * T n` trials: `T n` calls to `P.answer` for each of the
`2 ^ V.coins cm.stmt` PCP coins `ρ₀` and `n` challenge slots `i < n`. -/
theorem length_of_mem_support_kilianCollectRuns {V : PCPVerifier α} {P : KilianProver α}
    {T : ℕ → ℕ} {n : ℕ} {cm : KilianCommitment α} {runs : List KilianChallengeRun}
    (hruns : runs ∈ (ProbComp.eval (kilianCollectRuns V P T n cm)).support) :
    runs.length = 2 ^ V.coins cm.stmt * n * T n := by
  supp_cases hruns [kilianCollectRuns] with ⟨nested, hnested, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hnested
  have hflat : ∀ {β : Type} (ls : List (List β)) (m : ℕ),
      (∀ l ∈ ls, l.length = m) → ls.flatten.length = ls.length * m := fun ls m h => by
    rw [List.length_flatten, List.map_congr_left h, List.map_const', List.sum_replicate,
      smul_eq_mul]
  have hmid : ∀ x ∈ nested, x.length = n ∧ ∀ y ∈ x, y.length = T n := by
    intro x hx
    obtain ⟨_, _, hxmem⟩ := hnested.flip.exists_mem_of_mem hx
    rw [ProbComp.mem_support_mapM_iff] at hxmem
    refine ⟨by rw [← hxmem.length_eq, List.length_range], fun y hy => ?_⟩
    obtain ⟨_, _, hymem⟩ := hxmem.flip.exists_mem_of_mem hy
    exact ((ProbComp.mem_support_replicate_iff _ _ _).mp hymem).1
  rw [hflat nested.flatten (T n) fun y hy => by
      obtain ⟨x, hx, hyx⟩ := List.mem_flatten.mp hy
      exact (hmid x hx).2 y hyx,
    hflat nested n fun x hx => (hmid x hx).1, ← hnested.length_eq, BitString.length_enumList]

section Efficiency

/-- Private stage-0 bundle for Kilian rewinding extraction: security parameter, hash key, and
prover commitment. -/
private structure KilianStage0 (α : Type) where
  /-- Security parameter `n` (unary `encUnary`). -/
  secParam : ℕ
  /-- Hash-function key word (`encBits`). -/
  key : List Bool
  /-- Prover commitment (`encKilianCommitment enc`). -/
  cm : KilianCommitment α

/-- Private stage-1 bundle for Kilian rewinding extraction: security parameter, prover commitment,
and planted challenge coin tape. -/
private structure KilianStage1 (α : Type) where
  /-- Security parameter `n` (unary `encUnary`). -/
  secParam : ℕ
  /-- Prover commitment (`encKilianCommitment enc`). -/
  cm : KilianCommitment α
  /-- Planted PCP verifier coin tape (`encBits`). -/
  coin : List Bool

/-- Private flat encoding of `KilianStage0 α`: framed unary `secParam`, framed `encBits` `key`,
then `encKilianCommitment enc` `cm`. -/
private enc_structure encKilianStage0 (enc : α ↪ List Bool) : KilianStage0 α where
  secParam : encUnary,
  key : encBits,
  cm : (encKilianCommitment enc)

/-- Private flat encoding of `KilianStage1 α`: framed unary `secParam`, framed
`encKilianCommitment enc` `cm`, then `encBits` `coin`. -/
private enc_structure encKilianStage1 (enc : α ↪ List Bool) : KilianStage1 α where
  secParam : encUnary,
  cm : (encKilianCommitment enc),
  coin : encBits

private theorem computableInPolyTime_kilianRunsToOpenings {H : List Bool → List Bool → List Bool}
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c : ℕ}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length)
    (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime
      (fun q : KilianStage0 α × List KilianChallengeRun =>
        kilianRunsToOpenings H V q.1.key q.1.cm.stmt q.1.cm.root q.2)
      (encProd (encKilianStage0 enc) (encList encKilianChallengeRun))
      (encList encMerkleIndexedOpening) := by
  let encE := encProd (encKilianStage0 enc) (encList encKilianChallengeRun)
  have _ := PCPVerifier.isPolyTime_queryTable hV hcoins
  have _ : ComputableInPolyTime
      (fun p : (KilianStage0 α × List KilianChallengeRun) × KilianChallengeRun =>
        kilianVerify H V p.1.1.key p.1.1.cm.stmt p.1.1.cm.root p.2.challenges p.2.response)
      (encProd encE encKilianChallengeRun) encBool :=
    (computableInPolyTime_kilianVerify hH hlen hV hcoins).comp
      (g := fun p : (KilianStage0 α × List KilianChallengeRun) × KilianChallengeRun =>
        ({ key := p.1.1.key, stmt := p.1.1.cm.stmt, root := p.1.1.cm.root,
           challenges := p.2.challenges, response := p.2.response } : KilianView α))
      (by realize_ppt)
  have _ := computableInPolyTime_kilianOpenings hV
  exact computableInPolyTime_merkleVerifiedOpenings hH hlen (by realize_ppt)
    (by realize_ppt [kilianDepth]) (by realize_ppt) (by realize_ppt)
    (by realize_ppt [kilianPosition])

private theorem isPPT_kilianCollectPost {V : PCPVerifier α} {enc : α ↪ List Bool} {c : ℕ}
    {P : KilianProver α} {T : ℕ → ℕ} {β : Type} {encOut : β ↪ List Bool}
    (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hP : P.IsPPT enc)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (post : List Bool → α → List Bool → List KilianChallengeRun → β)
    (hpost : ComputableInPolyTime
      (fun q : KilianStage0 α × List KilianChallengeRun =>
        post q.1.key q.1.cm.stmt q.1.cm.root q.2)
      (encProd (encKilianStage0 enc) (encList encKilianChallengeRun)) encOut) :
    IsPPT encOut (fun n k => do
      let cm ← P.commit n k
      let runs ← kilianCollectRuns V P T n cm
      return post k cm.stmt cm.root runs) := by
  have _ := isPPTOn_kilianChallenges hV
  have _ := PCPVerifier.isPolyTime_enumCoins hV hcoins
  have hplanted : IsPPTOn (encProd (encKilianStage1 enc) encUnary) encKilianChallengeRun
      (fun q => kilianPlantedRun V P q.1.secParam q.1.cm q.1.coin q.2) := by
    realize_ppt [kilianPlantedRun]
  have hinner : IsPPTOn (encKilianStage1 enc) (encList (encList encKilianChallengeRun))
      (fun p => (List.range p.secParam).mapM fun i =>
        OracleComp.replicate (T p.secParam) (kilianPlantedRun V P p.secParam p.cm p.coin i)) :=
    IsPPTOn.mapMWith (element := encUnary) (program := fun (p : KilianStage1 α) (i : ℕ) =>
      OracleComp.replicate (T p.secParam) (kilianPlantedRun V P p.secParam p.cm p.coin i))
      (IsPPTOn.replicate hplanted (by realize_ppt)) (by realize_ppt)
  have _ := hinner.preprocess (input := encProd (encKilianStage0 enc) encBits)
    (prepare := fun (p, coin) => (⟨p.secParam, p.cm, coin⟩ : KilianStage1 α)) (by realize_ppt)
  have _ : IsPPTOn (encKilianStage0 enc) (encList encKilianChallengeRun)
      (fun p => kilianCollectRuns V P T p.secParam p.cm) := by
    realize_ppt [kilianCollectRuns]
  have hRuns : IsPPTOn (encKilianStage0 enc) encOut (fun p : KilianStage0 α => do
      let runs ← kilianCollectRuns V P T p.secParam p.cm
      return post p.key p.cm.stmt p.cm.root runs) := by
    realize_ppt
  have _ := hRuns.preprocess
    (input := encProd (encProd encUnary encBits) (encKilianCommitment enc))
    (prepare := fun ((n, k), cm) => (⟨n, k, cm⟩ : KilianStage0 α)) (by realize_ppt)
  realize_ppt

/-- **Uniform strict-PPT efficiency of `kilianTableExtractor`**: when `H`, `V`, `P`, and the
rewind count `T` are polynomial-time / strict PPT (and `V` uses `O(log |enc x|)` coins),
`kilianTableExtractor` is uniform strict PPT. -/
theorem isPPT_kilianTableExtractor {H : List Bool → List Bool → List Bool} {V : PCPVerifier α}
    {enc : α ↪ List Bool} {c : ℕ} {P : KilianProver α} {T : ℕ → ℕ}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length)
    (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hP : P.IsPPT enc)
    (hT : ComputableInPolyTime T encUnary encUnary) :
    IsPPT (encKilianExtractedTable enc) (kilianTableExtractor H V P T) := by
  refine isPPT_kilianCollectPost hV hcoins hP hT
    (fun k x root runs => ({ stmt := x, root := root,
                             table := kilianExtractTableFromRuns H V k x root runs } :
      KilianExtractedTable α)) ?_
  have _ := PCPVerifier.isPolyTime_queryTable hV hcoins
  have _ := computableInPolyTime_merkleExtractVector (by realize_ppt :
      ComputableInPolyTime (fun q : KilianStage0 α × List KilianChallengeRun =>
        (V.queryTable q.1.cm.stmt).length) _ encUnary)
    (ComputableInPolyTime.const [false])
    (computableInPolyTime_kilianRunsToOpenings hH hlen hV hcoins)
  realize_ppt [kilianExtractTableFromRuns]

/-- **Uniform strict-PPT efficiency of `kilianExtractorBindingAdversary`**: the conflict-emitting
binding adversary paired with `kilianTableExtractor` is uniform strict PPT under the same
hypotheses. -/
theorem isPPT_kilianExtractorBindingAdversary {H : List Bool → List Bool → List Bool}
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c : ℕ} {P : KilianProver α} {T : ℕ → ℕ}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length)
    (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hP : P.IsPPT enc)
    (hT : ComputableInPolyTime T encUnary encUnary) :
    IsPPT encMerkleBindingOutput (kilianExtractorBindingAdversary H V P T) :=
  isPPT_kilianCollectPost hV hcoins hP hT
    (fun k x root runs => kilianRunsBindingOutput H V k x root runs)
    (computableInPolyTime_merkleVectorBindingOutput (by realize_ppt)
      (computableInPolyTime_kilianRunsToOpenings hH hlen hV hcoins))

end Efficiency

/-! ### Exact finite-parameter rewinding extraction bound -/

section Bound

private noncomputable def kilianSingleRun (V : PCPVerifier α) (P : KilianProver α)
    (n : ℕ) (cm : KilianCommitment α) : ProbComp KilianChallengeRun := do
  let ρs ← kilianChallenges V n cm.stmt
  let resp ← P.answer n cm.state ρs
  return { challenges := ρs, response := resp }

private theorem eval_kilianChallenges_set (V : PCPVerifier α) (n i : ℕ) (hi : i < n) (x : α) :
    ProbComp.eval (do
      let ρ₀ ← BitString.sampleList (V.coins x)
      let ρs ← kilianChallenges V n x
      pure (ρs.set i ρ₀)) =
      ProbComp.eval (kilianChallenges V n x) := by
  have hsp := ProbComp.eval_replicate_splice (BitString.sampleList (V.coins x)) i (n - 1 - i)
  rw [kilianChallenges, show n = i + ((n - 1 - i) + 1) by omega]
  simp only [pmf_norm]
  simp_rw [← hsp]
  simp only [pmf_norm]
  pmf_hoist (ProbComp.eval (OracleComp.replicate i (BitString.sampleList (V.coins x))))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun front hfront => ?_
  have hlen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hfront).1
  simp only [← hlen, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero,
    PMF.bind_const]

private theorem mem_of_mem_support_kilianPlantedRun {V : PCPVerifier α} {P : KilianProver α}
    {n i : ℕ} (hi : i < n) {cm : KilianCommitment α} {ρ₀ : List Bool}
    {run : KilianChallengeRun}
    (hrun : run ∈ (ProbComp.eval (kilianPlantedRun V P n cm ρ₀ i)).support) :
    run.challenges[i]? = some ρ₀ ∧ ρ₀ ∈ run.challenges := by
  supp_cases hrun [kilianPlantedRun] with ⟨ρs, hρs, resp, -, rfl⟩
  rw [kilianChallenges, ProbComp.mem_support_replicate_iff] at hρs
  have hget : (ρs.set i ρ₀)[i]? = some ρ₀ := by simp [hρs.1.symm ▸ hi]
  exact ⟨hget, List.mem_of_getElem? hget⟩

private theorem toOuterMeasure_kilianSingleRun_getElem_le (V : PCPVerifier α) (P : KilianProver α)
    (n i : ℕ) (hi : i < n) (cm : KilianCommitment α) (ρ₀ : List Bool)
    (acc : KilianChallengeRun → Bool) :
    (ProbComp.eval (kilianSingleRun V P n cm)).toOuterMeasure
        {run | run.challenges[i]? = some ρ₀ ∧ acc run = true} ≤
      ((1 : ℝ≥0∞) / 2 ^ V.coins cm.stmt) *
        (ProbComp.eval (kilianPlantedRun V P n cm ρ₀ i)).toOuterMeasure {run | acc run = true} := by
  have hbind : ProbComp.eval (kilianSingleRun V P n cm) =
      (ProbComp.eval (BitString.sampleList (V.coins cm.stmt))).bind fun ρ' =>
        ProbComp.eval (kilianPlantedRun V P n cm ρ' i) := by
    simp only [kilianSingleRun, kilianPlantedRun, ProbComp.eval_bind]
    conv_lhs => rw [← eval_kilianChallenges_set V n i hi cm.stmt]
    simp [ProbComp.eval_bind, PMF.bind_bind, Function.comp_def]
  rw [hbind, PMF.toOuterMeasure_bind_apply, tsum_eq_single ρ₀]
  · rw [BitString.eval_sampleList]
    exact mul_le_mul' (BitString.uniformList_apply_le _ _)
      (MeasureTheory.measure_mono fun _ h => h.2)
  · intro ρ' hne
    rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support, mul_zero]
    intro run hsup ⟨hget, _⟩
    exact hne (Option.some.inj ((mem_of_mem_support_kilianPlantedRun hi hsup).1.symm.trans hget))

private theorem toOuterMeasure_mapM_all_le {β γ : Type} (bs : List β) (m : β → ProbComp γ)
    (Q : γ → Prop) {b₀ : β} (hb₀ : b₀ ∈ bs) :
    (ProbComp.eval (bs.mapM m)).toOuterMeasure {ys | ∀ y ∈ ys, Q y} ≤
      (ProbComp.eval (m b₀)).toOuterMeasure {y | Q y} := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hb₀
  rw [← ProbComp.eval_mapM_splice, ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply,
    Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
  refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hy : Q y
  · rw [Set.indicator_of_mem hy]
    exact Probability.PMF.toOuterMeasure_le_one _ _
  · rw [Set.indicator_of_notMem hy]
    refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun ys hys hQ => ?_).le
    supp_cases hys with ⟨_, _, _, _, rfl⟩
    exact hy (hQ y (by simp))

open Classical in
private noncomputable def kilianGoodCoins (H : List Bool → List Bool → List Bool)
    (V : PCPVerifier α) (P : KilianProver α) (n : ℕ) (k : List Bool) (cm : KilianCommitment α)
    (θ : ℝ) : List (List Bool) :=
  (BitString.enumList (V.coins cm.stmt)).filter fun ρ₀ =>
    decide (∃ i : Fin n, θ ≤
      ((ProbComp.eval (kilianPlantedRun V P n cm ρ₀ i.val)).toOuterMeasure
        {y | kilianVerify H V k cm.stmt cm.root y.challenges y.response = true}).toReal)

open Classical in
private theorem kilianSingleRun_bound_of_threshold
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α) (P : KilianProver α)
    (n : ℕ) (k : List Bool) (cm : KilianCommitment α) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    let r := V.coins cm.stmt
    let acc : KilianChallengeRun → Bool :=
      fun run => kilianVerify H V k cm.stmt cm.root run.challenges run.response
    let good := kilianGoodCoins H V P n k cm θ
    (ProbComp.eval (kilianSingleRun V P n cm)).toOuterMeasure {y | acc y = true} ≤
      ((good.length : ℝ≥0∞) / 2 ^ r) ^ n + (n : ℝ≥0∞) * ENNReal.ofReal θ := by
  intro r acc good
  let run := ProbComp.eval (kilianSingleRun V P n cm)
  let bad : Finset (List Bool) := (BitString.enumList r).toFinset.filter (· ∉ good)
  refine (PMF.toOuterMeasure_mono _ ?_).trans
    ((MeasureTheory.measure_union_le {y | ∀ ρ ∈ y.challenges, ρ ∈ good}
      (⋃ i : Fin n, ⋃ ρ₀ ∈ bad, {y | y.challenges[i.val]? = some ρ₀ ∧ acc y = true})).trans
      (add_le_add ?_ ?_))
  · intro y ⟨hyacc, hysup⟩
    by_cases hgood : ∀ ρ ∈ y.challenges, ρ ∈ good
    · exact Or.inl hgood
    · push Not at hgood
      obtain ⟨ρ₀, hρ₀mem, hρ₀not⟩ := hgood
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ₀mem
      supp_cases hysup [run, kilianSingleRun] with ⟨ρs, hρs, _, -, rfl⟩
      rw [kilianChallenges, ProbComp.mem_support_replicate_iff] at hρs
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hρs.1 ▸ hi⟩, Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr <| BitString.mem_enumList.mpr <|
          BitString.length_of_mem_support_uniformList (by simpa using hρs.2 _ hρ₀mem), hρ₀not⟩)
        ⟨by simp [hi], hyacc⟩⟩)
  · have hmap : run.map (·.challenges) = ProbComp.eval (kilianChallenges V n cm.stmt) := by
      simp only [run, kilianSingleRun, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure,
        PMF.pure_map, PMF.bind_const, PMF.bind_pure]
    rw [show {y : KilianChallengeRun | ∀ ρ ∈ y.challenges, ρ ∈ good} =
          (·.challenges) ⁻¹' {ρs | ∀ ρ ∈ ρs, decide (ρ ∈ good) = true} from
            Set.ext fun _ => by simp,
      ← PMF.toOuterMeasure_map_apply, hmap, kilianChallenges,
      ProbComp.toOuterMeasure_replicate_forall, BitString.eval_sampleList,
      show {ρ | decide (ρ ∈ good) = true} = (good.toFinset : Set (List Bool)) from
        Set.ext fun _ => by simp]
    refine pow_le_pow_left ((BitString.toOuterMeasure_uniformList_finset_le r good.toFinset).trans
      ?_) n
    rw [one_div, ← div_eq_mul_inv]
    gcongr
    exact_mod_cast List.toFinset_card_le good
  · refine ((MeasureTheory.measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun _ _ => MeasureTheory.measure_biUnion_finset_le _ _)).trans ?_
    have hcard : (bad.card : ℝ≥0∞) ≤ 2 ^ r := by
      exact_mod_cast (Finset.card_filter_le _ _).trans <|
        (List.toFinset_card_le _).trans_eq (BitString.length_enumList r)
    calc ∑ i : Fin n, ∑ ρ₀ ∈ bad,
            run.toOuterMeasure {y | y.challenges[i.val]? = some ρ₀ ∧ acc y = true}
        ≤ ∑ _ : Fin n, ∑ _ ∈ bad, ((1 : ℝ≥0∞) / 2 ^ r) * ENNReal.ofReal θ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ρ₀ hρ₀ => ?_
          obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hρ₀
          refine (toOuterMeasure_kilianSingleRun_getElem_le V P n i.val i.isLt cm ρ₀ acc).trans
            (mul_le_mul_of_nonneg_left ?_ zero_le)
          refine (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _)
            hθ0).mpr ?_
          by_contra hlt
          exact hnot (List.mem_filter.mpr ⟨List.mem_toFinset.mp hmem,
            decide_eq_true ⟨i, (not_le.mp hlt).le⟩⟩)
      _ ≤ (n : ℝ≥0∞) * ((2 ^ r : ℝ≥0∞) * (((1 : ℝ≥0∞) / 2 ^ r) * ENNReal.ofReal θ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
      _ = (n : ℝ≥0∞) * ENNReal.ofReal θ := by
          rw [← mul_assoc (2 ^ r : ℝ≥0∞), one_div,
            ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

open Classical in
private theorem kilianCollectRuns_cover_failure_le
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α) (P : KilianProver α)
    (T : ℕ → ℕ) (n M : ℕ) (k : List Bool) (cm : KilianCommitment α) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hM : 2 ^ V.coins cm.stmt ≤ M) :
    let acc : KilianChallengeRun → Bool :=
      fun run => kilianVerify H V k cm.stmt cm.root run.challenges run.response
    let good := kilianGoodCoins H V P n k cm θ
    (ProbComp.eval (kilianCollectRuns V P T n cm)).toOuterMeasure
        {runs | ∀ ρ₀ ∈ good, ∃ run ∈ runs, acc run = true ∧ ρ₀ ∈ run.challenges}ᶜ ≤
      (M : ℝ≥0∞) * ENNReal.ofReal ((1 - θ) ^ T n) := by
  intro acc good
  let collected := ProbComp.eval (kilianCollectRuns V P T n cm)
  let fail (ρ₀ : List Bool) (run : KilianChallengeRun) : Bool :=
    !(acc run && decide (ρ₀ ∈ run.challenges))
  rw [show {runs : List KilianChallengeRun |
        ∀ ρ₀ ∈ good, ∃ run ∈ runs, acc run = true ∧ ρ₀ ∈ run.challenges}ᶜ =
      ⋃ ρ₀ ∈ good.toFinset, {runs | ∀ run ∈ runs, fail ρ₀ run = true} from
    Set.ext fun _ => by simp [fail, imp_iff_not_or]]
  have hsingle (ρ₀ : List Bool) (hρ₀ : ρ₀ ∈ good.toFinset) :
      collected.toOuterMeasure {runs | ∀ run ∈ runs, fail ρ₀ run = true} ≤
        ENNReal.ofReal ((1 - θ) ^ T n) := by
    obtain ⟨hmem, hhex⟩ := List.mem_filter.mp (List.mem_toFinset.mp hρ₀)
    obtain ⟨i, hi⟩ := of_decide_eq_true hhex
    have hfailOne : (ProbComp.eval (kilianPlantedRun V P n cm ρ₀ i.val)).toOuterMeasure
        {y | fail ρ₀ y = true} ≤ ENNReal.ofReal (1 - θ) := by
      rw [Probability.PMF.toOuterMeasure_congr_on_support _ (t := {y | acc y = true}ᶜ)
          fun y hy => by simp [fail, (mem_of_mem_support_kilianPlantedRun i.isLt hy).2],
        ENNReal.ofReal_sub 1 hθ0, ENNReal.ofReal_one]
      exact Probability.PMF.toOuterMeasure_compl_le_one_sub _ _ (ENNReal.ofReal_le_of_le_toReal hi)
    calc collected.toOuterMeasure {runs | ∀ run ∈ runs, fail ρ₀ run = true}
        = (ProbComp.eval ((BitString.enumList (V.coins cm.stmt)).mapM fun ρ =>
            (List.range n).mapM fun j =>
              OracleComp.replicate (T n) (kilianPlantedRun V P n cm ρ j))).toOuterMeasure
            {nested | ∀ x ∈ nested, ∀ z ∈ x, ∀ run ∈ z, fail ρ₀ run = true} := by
          rw [show collected = (ProbComp.eval ((BitString.enumList (V.coins cm.stmt)).mapM fun ρ =>
                (List.range n).mapM fun j =>
                  OracleComp.replicate (T n) (kilianPlantedRun V P n cm ρ j))).map
              (fun nested => nested.flatten.flatten) by
                simp [collected, kilianCollectRuns, ProbComp.eval_map],
            PMF.toOuterMeasure_map_apply]
          congr 1
          ext nested
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_flatten]
          exact ⟨fun h x hx z hz r hr => h r ⟨z, ⟨x, hx, hz⟩, hr⟩,
            fun h r ⟨z, ⟨x, hx, hz⟩, hr⟩ => h x hx z hz r hr⟩
      _ ≤ _ := (toOuterMeasure_mapM_all_le _ _ _ hmem).trans
          (toOuterMeasure_mapM_all_le _ _ _ (List.mem_range.mpr i.isLt))
      _ = ((ProbComp.eval (kilianPlantedRun V P n cm ρ₀ i.val)).toOuterMeasure
            {y | fail ρ₀ y = true}) ^ T n := ProbComp.toOuterMeasure_replicate_forall _ _ _
      _ ≤ ENNReal.ofReal ((1 - θ) ^ T n) :=
          (pow_le_pow_left hfailOne _).trans_eq (ENNReal.ofReal_pow (sub_nonneg.mpr hθ1) _).symm
  refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hsingle).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast (List.toFinset_card_le good).trans
    ((List.length_filter_le _ _).trans (by simpa [BitString.length_enumList] using hM))

private theorem eval_kilianCoupledExtractFailGame_true
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α) (P : KilianProver α)
    (T : ℕ → ℕ) (num den n : ℕ) :
    ProbComp.eval (kilianCoupledExtractFailGame H V P T num den n) true =
      ∑' k, ProbComp.eval (BitString.sampleList n) k *
        ∑' cm, ProbComp.eval (P.commit n k) cm *
          ((ProbComp.eval (kilianSingleRun V P n cm)).toOuterMeasure
              {run | kilianVerify H V k cm.stmt cm.root run.challenges run.response = true} *
            (ProbComp.eval (kilianCollectRuns V P T n cm)).toOuterMeasure
              {runs | num * 2 ^ V.coins cm.stmt < den * V.acceptCount cm.stmt
                (V.proofOfTable cm.stmt
                  (kilianExtractTableFromRuns H V k cm.stmt cm.root runs))}ᶜ) := by
  rw [kilianCoupledExtractFailGame, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_congr fun k => congrArg (_ * ·) ?_
  rw [ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_congr fun cm => congrArg (_ * ·) ?_
  have hinner := Probability.PMF.bind_and_apply_true (ProbComp.eval (kilianSingleRun V P n cm))
    (ProbComp.eval (kilianCollectRuns V P T n cm))
    (fun run => kilianVerify H V k cm.stmt cm.root run.challenges run.response)
    (fun runs => !decide (num * 2 ^ V.coins cm.stmt < den * V.acceptCount cm.stmt
      (V.proofOfTable cm.stmt (kilianExtractTableFromRuns H V k cm.stmt cm.root runs))))
  rw [Probability.PMF.map_apply_eq_toOuterMeasure,
    Probability.PMF.map_apply_eq_toOuterMeasure] at hinner
  simp only [kilianSingleRun, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind] at hinner ⊢
  simpa only [Set.compl_def, Set.mem_ofPred_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] using hinner

/-- **Exact finite-parameter coupled rewinding extraction bound** for Kilian's protocol: for any
rational threshold `num / den` (`0 < den`), per-`(ρ₀, i)` coin-and-slot attempt budget `T n`
(totaling `2 ^ V.coins cm.stmt * n * T n` prover-answer calls per key), per-instance acceptance
threshold `θ ∈ [0, 1]`, and coin-space bound `2 ^ V.coins cm.stmt ≤ M`, the coupled probability
that a run accepts on `(k, cm)` while the table extracted from the **same** `(k, cm)` fails to
exceed `num / den` of PCP coins is bounded by `(num / den) ^ n + n * θ + M * (1 - θ) ^ T n` plus
the Merkle binding error of `kilianExtractorBindingAdversary`. -/
theorem succProbability_kilianCoupledExtractFailGame_le
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianProver α}
    (T : ℕ → ℕ) (num den n M : ℕ) {θ : ℝ}
    (hden : 0 < den) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      2 ^ V.coins cm.stmt ≤ M) :
    (Game.succProbability (ProbComp.eval (kilianCoupledExtractFailGame H V P T num den n)) : ℝ) ≤
      ((num : ℝ) / den) ^ n + (n : ℝ) * θ + (M : ℝ) * (1 - θ) ^ T n +
        (Game.succProbability (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P T) n)) : ℝ) := by
  classical
  have hden0 : (den : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  let errConst : ℝ≥0∞ := ((num : ℝ≥0∞) / den) ^ n + (n : ℝ≥0∞) * ENNReal.ofReal θ +
    (M : ℝ≥0∞) * ENNReal.ofReal ((1 - θ) ^ T n)
  let B k (cm : KilianCommitment α) := {runs | merkleBreaksBinding H (fun _ l => l.length == 1)
    n k (kilianRunsBindingOutput H V k cm.stmt cm.root runs) = true}
  let col (cm : KilianCommitment α) := ProbComp.eval (kilianCollectRuns V P T n cm)
  suffices hENN : ProbComp.eval (kilianCoupledExtractFailGame H V P T num den n) true ≤ errConst +
      ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
        (kilianExtractorBindingAdversary H V P T) n) true by
    have h1θ : 0 ≤ (1 - θ) ^ T n := pow_nonneg (sub_nonneg.mpr hθ1) _
    dsimp only [errConst] at hENN
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
    ennreal_to_real using hENN
  calc ProbComp.eval (kilianCoupledExtractFailGame H V P T num den n) true
      = _ := eval_kilianCoupledExtractFailGame_true H V P T num den n
    _ ≤ ∑' k, ProbComp.eval (BitString.sampleList n) k * ∑' cm, ProbComp.eval (P.commit n k) cm *
          (errConst + (col cm).toOuterMeasure (B k cm)) :=
        Probability.PMF.tsum_mul_mono_support _ fun k hk =>
          Probability.PMF.tsum_mul_mono_support _ fun cm hcm => ?_
    _ = _ := by
        simp only [col, B, merkleBindingGame, kilianExtractorBindingAdversary,
          ← Probability.PMF.map_apply_eq_toOuterMeasure, PMF.map, Function.comp_def, pmf_norm,
          PMF.bind_apply, mul_add, tsum_add, Probability.PMF.tsum_mul_const]
  let good := kilianGoodCoins H V P n k cm θ
  by_cases hcase : den * good.length ≤ num * 2 ^ V.coins cm.stmt
  · refine ((mul_le_mul_of_nonneg_left (Probability.PMF.toOuterMeasure_le_one _ _) zero_le).trans_eq
      (mul_one _)).trans (((kilianSingleRun_bound_of_threshold H V P n k cm hθ0).trans
        (add_le_add (pow_le_pow_left ?_ n) le_rfl)).trans (le_self_add.trans le_self_add))
    ennreal_to_real
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (den : ℝ)]
    exact_mod_cast hcase
  · refine ((mul_le_mul_of_nonneg_right (Probability.PMF.toOuterMeasure_le_one _ _)
        zero_le).trans_eq (one_mul _)).trans
      ((MeasureTheory.measure_mono (t := _ ∪ B k cm) fun runs hnotE => ?_).trans
      ((MeasureTheory.measure_union_le _ _).trans <| add_le_add
        ((kilianCollectRuns_cover_failure_le H V P T n M k cm hθ0 hθ1
          (hM k (BitString.length_of_mem_support_uniformList (by simpa using hk)) cm hcm)).trans
          le_add_self) le_rfl))
    rcases accepts_kilianExtractTableFromRuns_or_breaksBinding (H := H) (V := V) (n := n)
        (k := k) (x := cm.stmt) (root := cm.root) (runs := runs) with hbrk | hcons
    · exact Or.inr hbrk
    · refine Or.inl fun hcov => hnotE <| (lt_of_not_ge hcase).trans_le
        (Nat.mul_le_mul_left den <| (List.countP_eq_length_filter ..).symm.trans_le
          ((List.countP_mono_left fun ρ₀ hρ₀ hpred => ?_).trans_eq (BitString.countP_enumList _ _)))
      obtain ⟨run, hrun, hrunAcc, hρ₀in⟩ := hcov ρ₀ (List.mem_filter.mpr ⟨hρ₀, hpred⟩)
      exact hcons run hrun hrunAcc ρ₀ hρ₀in (BitString.mem_enumList.mp hρ₀)

/-- Marginal decomposition of `kilianAcceptGame` through `kilianCoupledExtractFailGame` and
`kilianExtractionFracGame`: accepting on `(k, cm)` occurs either when extraction fails on that
same `(k, cm)` or when extraction succeeds. -/
theorem succProbability_kilianAcceptGame_le_coupled_add
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α) (P : KilianProver α)
    (T : ℕ → ℕ) (num den n : ℕ) :
    Game.succProbability (ProbComp.eval (kilianAcceptGame H V P n)) ≤
      Game.succProbability (ProbComp.eval (kilianCoupledExtractFailGame H V P T num den n)) +
        Game.succProbability (ProbComp.eval (kilianExtractionFracGame H V P T num den n)) := by
  classical
  let A k (cm : KilianCommitment α) :=
    {run : KilianChallengeRun |
      kilianVerify H V k cm.stmt cm.root run.challenges run.response = true}
  let E k (cm : KilianCommitment α) := {runs | num * 2 ^ V.coins cm.stmt < den *
    V.acceptCount cm.stmt
      (V.proofOfTable cm.stmt (kilianExtractTableFromRuns H V k cm.stmt cm.root runs))}
  let col (cm : KilianCommitment α) := ProbComp.eval (kilianCollectRuns V P T n cm)
  have hENN : ProbComp.eval (kilianAcceptGame H V P n) true ≤
      ProbComp.eval (kilianCoupledExtractFailGame H V P T num den n) true +
        ProbComp.eval (kilianExtractionFracGame H V P T num den n) true := by
    calc ProbComp.eval (kilianAcceptGame H V P n) true
        = ∑' k, ProbComp.eval (BitString.sampleList n) k * ∑' cm, ProbComp.eval (P.commit n k) cm *
            (ProbComp.eval (kilianSingleRun V P n cm)).toOuterMeasure (A k cm) := by
          simp [kilianAcceptGame, kilianSingleRun, A, ← Probability.PMF.map_apply_eq_toOuterMeasure,
            PMF.map, Function.comp_def, pmf_norm, PMF.bind_apply]
      _ ≤ ∑' k, ProbComp.eval (BitString.sampleList n) k * ∑' cm, ProbComp.eval (P.commit n k) cm *
            ((ProbComp.eval (kilianSingleRun V P n cm)).toOuterMeasure (A k cm) *
              (col cm).toOuterMeasure (E k cm)ᶜ + (col cm).toOuterMeasure (E k cm)) := by
          refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun cm => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
          have h1 : (col cm).toOuterMeasure (E k cm)ᶜ + (col cm).toOuterMeasure (E k cm) = 1 := by
            rw [add_comm, Probability.PMF.toOuterMeasure_add_compl_ennreal]
          calc (ProbComp.eval (kilianSingleRun V P n cm)).toOuterMeasure (A k cm)
              = (ProbComp.eval (kilianSingleRun V P n cm)).toOuterMeasure (A k cm) *
                  ((col cm).toOuterMeasure (E k cm)ᶜ + (col cm).toOuterMeasure (E k cm)) := by
                rw [h1, mul_one]
            _ ≤ _ := by
                rw [mul_add]
                exact add_le_add le_rfl
                  ((mul_le_mul_of_nonneg_right (Probability.PMF.toOuterMeasure_le_one _ _)
                    zero_le).trans_eq (one_mul _))
      _ = _ := by
          simp only [mul_add, tsum_add]
          rw [eval_kilianCoupledExtractFailGame_true]
          congr 1
          simp only [kilianExtractionFracGame, kilianTableExtractor, col, E,
            ← Probability.PMF.map_decide_apply_true, PMF.map, Function.comp_def, pmf_norm,
            PMF.bind_apply]
  simpa only [Game.succProbability, ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)] using
    ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hENN

/-- Uncoupled marginal corollary of `succProbability_kilianCoupledExtractFailGame_le` and
`succProbability_kilianAcceptGame_le_coupled_add`: bounds `kilianAcceptGame` by
`(num / den) ^ n + n * θ + M * (1 - θ) ^ T n` plus the binding error of
`kilianExtractorBindingAdversary` and `kilianExtractionFracGame` (with per-`(ρ₀, i)` attempt budget
`T n`, totaling `2 ^ V.coins cm.stmt * n * T n` prover-answer calls per key). For adaptive
mixed-statement provers, use `succProbability_kilianCoupledExtractFailGame_le` directly. -/
theorem succProbability_kilianAcceptGame_le_extracted
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianProver α}
    (T : ℕ → ℕ) (num den n M : ℕ) {θ : ℝ}
    (hden : 0 < den) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      2 ^ V.coins cm.stmt ≤ M) :
    (ProbComp.eval (kilianAcceptGame H V P n) true).toReal ≤
      ((num : ℝ) / den) ^ n + (n : ℝ) * θ + (M : ℝ) * (1 - θ) ^ T n +
        (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P T) n) true).toReal +
        (ProbComp.eval (kilianExtractionFracGame H V P T num den n) true).toReal := by
  have hsplit := NNReal.coe_le_coe.mpr
    (succProbability_kilianAcceptGame_le_coupled_add H V P T num den n)
  have hc := succProbability_kilianCoupledExtractFailGame_le (H := H) (V := V) (P := P)
    T num den n M hden hθ0 hθ1 hM
  simp only [Game.succProbability, NNReal.coe_add, ENNReal.coe_toNNReal_eq_toReal] at hsplit hc
  linarith

end Bound

/-! ### Asymptotic weak knowledge extraction and NP witness consequence -/

section Asymptotic

/-- Rewinding compact PCP-table extraction step for Kilian's protocol under any
collision-resistant `HashFamily` and `O(log |enc x|)`-coin PCP verifier `V` (a step toward
[BarakGoldreich2001], Construction 3.4 and Lemma 3.5, uniform strict-PPT compact-table counterpart;
locator not re-verified against primary PDF; full witness extraction and headline audit tracked in
#643, #6060): for any strict rational acceptance threshold `num / den < 1` and any polynomial
inverse slack `(p n + 1)⁻¹`, there exists one prover-independent polynomial-time per-`(ρ₀, i)`
attempt schedule `T` such that for every uniform strict-PPT prover `P : KilianProver α`,
`kilianTableExtractor H V P T` runs in uniform strict PPT and the coupled single-`(k, cm)`
acceptance-without-extraction failure probability `kilianCoupledExtractFailGame H V P T num den n`
is at most `(p n + 1)⁻¹ + ν n` for negligible `ν`. No NP witness `w` is extracted. -/
theorem HashFamily.kilianTableExtraction {H : List Bool → List Bool → List Bool}
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c : ℕ}
    (hH : HashFamily H) (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (p : ℕ → ℕ) (hp : ComputableInPolyTime p encUnary encUnary)
    {num den : ℕ} (hnum : num < den) :
    ∃ T : ℕ → ℕ,
      ComputableInPolyTime T encUnary encUnary ∧
      ∀ (P : KilianProver α), P.IsPPT enc →
        IsPPT (encKilianExtractedTable enc) (kilianTableExtractor H V P T) ∧
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ n : ℕ,
            Game.succProbability (ProbComp.eval
              (kilianCoupledExtractFailGame H V P T num den n)) ≤
                ((p n + 1 : ℕ) : ℝ≥0)⁻¹ + ν n := by
  let T : ℕ → ℕ := fun n => n * ((p n + 1) * (n + 1))
  have hT : ComputableInPolyTime T encUnary encUnary := by fun_prop
  refine ⟨T, hT, fun P hP => ?_⟩
  obtain ⟨c₁, d₁, hlen₁⟩ := hP.commit.on.length_le
  let M : ℕ → ℕ := fun n => (2 * (c₁ * (3 * n + 2) ^ d₁ + 1)) ^ c
  have hM : ∀ n k, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      2 ^ V.coins cm.stmt ≤ M n := fun n k hk cm hcm => by
    have h₁ := hlen₁ (n, k) cm hcm
    rw [show (encProd encUnary encBits (n, k)).length + 1 = 3 * n + 2 by enc_len [hk]] at h₁
    have hx : (enc cm.stmt).length ≤ c₁ * (3 * n + 2) ^ d₁ := by
      enc_len [encKilianCommitment_apply, encKilianMessage_apply] at h₁
    refine (Nat.pow_le_pow_right (by decide) (hcoins cm.stmt)).trans
      ((pow_mul' 2 c _).trans_le (Nat.pow_le_pow_left ?_ c))
    rcases Nat.eq_zero_or_pos (enc cm.stmt).length with hm | hm
    · simp [hm]
    · rw [pow_succ']
      exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 hm.ne').trans (by omega))
  have hden : 0 < den := by omega
  have hratio : (num : ℝ≥0) / den < 1 :=
    (div_lt_one (by exact_mod_cast hden)).mpr (by exact_mod_cast hnum)
  have hν₃ := (merklePositionBinding_of_hashFamily hH fun _ leaf => leaf.length == 1).negligible _
    (isPPT_kilianExtractorBindingAdversary hH.polyTime hH.length_eq hV hcoins hP hT)
  refine ⟨isPPT_kilianTableExtractor hH.polyTime hH.length_eq hV hcoins hP hT,
    fun n => ((num : ℝ≥0) / den) ^ n + (M n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n +
      Game.succProbability (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
        (kilianExtractorBindingAdversary H V P T) n)),
    by negligible, fun n => ?_⟩
  let θ : ℝ := 1 / (((p n + 1) * (n + 1) : ℕ) : ℝ)
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by cast_nlinarith) (by positivity)
  have hfin := succProbability_kilianCoupledExtractFailGame_le (H := H) (V := V) (P := P)
    T num den n (M n) hden (by positivity) hθ1 (hM n)
  have hnθ : (n : ℝ) * θ ≤ ((p n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [show θ = 1 / _ from rfl, mul_one_div, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith
  have hexpPow : (1 - θ) ^ T n ≤ (1 / 2 : ℝ) ^ n := by
    refine (Real.one_sub_pow_le_exp hθ1 (c := (n : ℝ)) ?_).trans (Real.exp_le_half_pow n le_rfl)
    dsimp only [θ, T]
    push_cast
    field_simp
    rfl
  rw [← NNReal.coe_le_coe]
  simp only [Game.succProbability, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv,
    NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hfin ⊢
  cast_nlinarith

/-- **PCP soundness witness consequence for extracted compact tables**: whenever `V` is a PCP
verifier for `L` with soundness error `≤ 1 / 2` and an extracted `KilianExtractedTable` satisfies
the strict half-coin acceptance predicate (`1 * 2 ^ V.coins ext.stmt < 2 * acceptCount ...`), the
committed statement belongs to `L`. -/
theorem kilianExtract_mem_of_isPCP {enc : α ↪ List Bool} {r q : ℕ → ℕ} {V : PCPVerifier α}
    {L : Set α} (hpcp : IsPCPVerifier enc r q V L) (ext : KilianExtractedTable α)
    (hfrac : 1 * 2 ^ V.coins ext.stmt <
      2 * V.acceptCount ext.stmt (V.proofOfTable ext.stmt ext.table)) :
    ext.stmt ∈ L := by
  by_contra hx
  have hsound := hpcp.sound ext.stmt hx (V.proofOfTable ext.stmt ext.table)
  omega

/-- Rewinding compact PCP-table extraction step for arbitrary NP relations (full witness
extraction and headline audit tracked in #643, #6060): under a collision-resistant `HashFamily`,
every `R : NPRelation enc` admits a polynomial-time `O(log n)`-coin PCP verifier `V` and witness
compiler `compile` (from the PCP completeness bridge) such that for any polynomial slack index `p`,
one prover-independent polynomial-time per-`(ρ₀, i)` attempt schedule `T` bounds the coupled
single-`(k, cm)` acceptance-without-extraction failure probability (`kilianCoupledExtractFailGame`)
of every uniform strict-PPT prover by `(p n + 1)⁻¹ + ν n`. No NP witness `w` is extracted
constructively by `kilianTableExtractor`; the existential guarantee `∃ w, R.IsWitness ext.stmt w`
is a non-constructive PCP-soundness consequence of `ext.stmt ∈ R.language` via
`kilianExtract_mem_of_isPCP`. -/
theorem HashFamily.kilianTableExtraction_npRelation {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (enc : α ↪ List Bool) (R : NPRelation enc) :
    ∃ (V : PCPVerifier α) (compile : α × List Bool → List Bool) (c d : ℕ),
      V.PolyTime enc ∧
      IsPCPVerifier enc (fun m => c * (Nat.log 2 m + 1)) (fun _ => d) V R.language ∧
      ComputableInPolyTime compile (encProd enc encBits) encBits ∧
      (∀ x w, R.IsWitness x w → V.tableVerifier (x, compile (x, w)) = true) ∧
      (∀ ext : KilianExtractedTable α,
        1 * 2 ^ V.coins ext.stmt <
          2 * V.acceptCount ext.stmt (V.proofOfTable ext.stmt ext.table) →
        ∃ w, R.IsWitness ext.stmt w) ∧
      ∀ p : ℕ → ℕ, ComputableInPolyTime p encUnary encUnary →
        ∃ T : ℕ → ℕ,
          ComputableInPolyTime T encUnary encUnary ∧
          ∀ (P : KilianProver α), P.IsPPT enc →
            IsPPT (encKilianExtractedTable enc) (kilianTableExtractor H V P T) ∧
            ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
              ∀ n : ℕ,
                Game.succProbability (ProbComp.eval
                  (kilianCoupledExtractFailGame H V P T 1 2 n)) ≤
                    ((p n + 1 : ℕ) : ℝ≥0)⁻¹ + ν n := by
  obtain ⟨V, compile, c, d, hV, hpcp, hcompile, hcomp⟩ := exists_pcpVerifier_of_npRelation enc R
  refine ⟨V, compile, c, d, hV, hpcp, hcompile, hcomp, fun ext hfrac => ?_, ?_⟩
  · exact (R.mem_language).mp (kilianExtract_mem_of_isPCP hpcp ext hfrac)
  · intro p hp
    exact hH.kilianTableExtraction hV hpcp.coins_le p hp (by norm_num : 1 < 2)

end Asymptotic

end Cslib.Crypto
