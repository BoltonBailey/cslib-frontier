/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.Micali
public import CslibFrontier.Crypto.Computational.Kilian.Soundness
public import CslibFrontier.Crypto.Computational.Kilian.Succinct
public import CslibFrontier.Crypto.Computational.MerkleTree.ROMExtract
public import CslibFrontier.Computability.Complexity.Classes.NP.Relation
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Sum
import CslibFrontier.Computability.PCP.Completeness
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.SuppCases

/-!
# Soundness of Micali's Computationally Sound Proofs in the Random Oracle Model

This module proves an explicit soundness bound for an unsalted, two-channel adaptation of
Micali's non-interactive random-oracle compilation of Kilian's protocol ([Micali2000];
[ChiesaYogev2024], Construction 21.1.1 and Theorem 21.2.1, printed pp. 239–242) by
combining the straight-line Merkle trace extractor of
`CslibFrontier/Crypto/Computational/MerkleTree/ROMExtract.lean` with a union bound over the
Fiat–Shamir challenge queries:

1. **Pure / fixed-trace soundness bridge (`micaliVerifyPure_sound_of_traceCollisionFree`).**
   Given a deterministic Merkle hash `H k` (or unkeyed `hTree`), a Fiat–Shamir oracle `hFS`, and a
   recorded Merkle query-answer trace `tr : List (List Bool × List Bool)`: if `tr` is
   collision-free (`TraceCollisionFree tr`) and records every hash evaluation along the openings of
   `proof : MicaliProof` (`AllOpeningsQueriedInTrace`), then whenever `micaliVerifyPure` accepts
   `(x, proof)`, the PCP verifier `V` accepts the single extracted proof
   `micaliExtractProof V tr x proof.root` on every challenge string `ρ ∈ hFS (x, proof.root)` of
   length `V.coins x`. Equivalently, an accepting Micali proof whose opened paths lie in `tr`
   either exhibits a collision in `tr` (`¬ TraceCollisionFree tr`, from which
   `extractTraceCollision` extracts a concrete hash collision when `TraceConsistentWith (H k) tr`)
   or convinces `V` on the extracted PCP proof
   (`not_traceCollisionFree_or_accepts_of_micaliVerifyPure`,
   `exists_collision_of_micaliVerifyPure_of_rejects`).
2. **Fiat–Shamir challenge union bound & two-stage ROM soundness
   (`toOuterMeasure_run_memoize_not_fsTraceSound_le`, `toOuterMeasure_twoStageMicali_le`).**
   For any false statement `x ∉ L` and any fixed Merkle root `rt` (which determines the extracted
   PCP proof `micaliExtractProof V tr x rt` from `tr`), a fresh challenge draw
   `ρs ← kilianChallenges V m x` makes `V` accept on all `m` repetitions with probability at most
   `(1 / 2) ^ m` (`toOuterMeasure_kilianChallenges_accepts_le`, shared with Kilian soundness in
   `CslibFrontier.Crypto.Computational.Kilian.Soundness`). Across at most `Q_FS` queries to
   the lazy Fiat–Shamir oracle, the probability that any queried `(x, rt)` with `x ∉ L` passes all
   `m` PCP repetitions against `micaliExtractProof V tr x rt` is at most `Q_FS * (1 / 2) ^ m`.
   Combining this bound with `toOuterMeasure_run_memoize_not_traceCollisionFree_le` bounds a
   two-stage execution (a `Q_MT`-query Merkle phase followed by a `(t_FS + 1)`-query Fiat–Shamir
   phase) by `(t_FS + 1) * (1 / 2) ^ m + Q_MT * (Q_MT * (1 / 2 ^ σ))`.
3. **Full adaptive two-channel ROM soundness (`micaliSoundness_bound`).**
   When a randomized single-stage cheating prover
   `P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)` interleaves private coin sampling
   (`unifSpec`), Merkle hash queries (`Sum.inl`), and Fiat-Shamir queries (`Sum.inr`) arbitrarily,
   a fresh `σ`-bit Merkle digest preserves the extracted proof `micaliExtractProof V tr x rt` of
   every earlier Fiat-Shamir query `(x, rt)` unless it collides with an existing Merkle digest,
   inverts the left or right child of an existing Merkle query, or hits an earlier Fiat-Shamir root
   `rt` (`micaliExtractProof_cons_of_ne`), while private coin draws leave the ROM state unchanged
   and cost `0` on both oracle channels. Bounding this joint bad event across `Q_MT` Merkle queries
   and `t_FS + 1` Fiat–Shamir queries (the prover's `t_FS` queries plus the verifier's evaluation
   query) yields the unconditional ROM soundness bound for this unsalted two-channel variant:
   `micaliSoundnessGame V L P σ m true ≤`
   `(t_FS + 1) * (1 / 2) ^ m + Q_MT * ((3 * Q_MT + (t_FS + 1)) * (1 / 2 ^ σ))`.
4. **Unsalted two-channel CS proofs for NP relations and languages
   (`exists_micaliCSProof_of_npRelation`, `exists_micaliCSProof_of_mem_NP`).** Combining this
   unsalted two-channel Micali construction with the PCP theorem and its witness compiler
   (`exists_pcpVerifier_of_npRelation`) gives unconditional non-interactive random-oracle CS proofs
   with polylogarithmic proof size for any NP relation `R : NPRelation enc` and every language
   `L ∈ NP`, with a polynomial-time map `compile` sending arbitrary `R`-witnesses to accepted
   compact PCP tables (`V.tableVerifier`).

The cited construction includes privacy parameters and a salt in the Fiat-Shamir query; here
that query is `(x, root)`. Part 2's auxiliary single-channel / two-stage lemmas operate on
deterministic `OracleComp` programs, whereas the full adaptive Micali ROM soundness theorems
(`micaliSoundness_bound`, `micaliSoundness_bound_of_prover_verifier`,
`exists_micaliCSProof_of_npRelation`, `exists_micaliCSProof_of_mem_NP`) cover arbitrary randomized
`ProbOracleComp (MicaliSpec α)` cheating provers with private coins (`unifSpec`). Our explicit
error expression counts all Merkle queries in the prover and verifier execution, including queries
on malformed paths, and is not the source's literal multi-extraction bound. The separate-budget
corollary requires a verifier bound only for outputs in `P.support`. Native ROM-oracle verifier
runtime and truncation of oversized proofs are established in
`CslibFrontier.Crypto.Computational.Kilian.MicaliRaw`.

## Main definitions

* `Cslib.Crypto.AllOpeningsQueriedInTrace`: all Merkle opening paths in a `KilianResponse` are
  recorded in a hash trace `tr`.
* `Cslib.Crypto.micaliExtractCompactTable`, `Cslib.Crypto.micaliExtractProof`: straight-line
  extraction of the compact bit table and full PCP proof from a Merkle trace `tr`.
* `Cslib.Crypto.FSTraceSound`, `Cslib.Crypto.MicaliGoodState`: soundness invariants on the
  Fiat–Shamir trace and combined `(tr_MT, tr_FS)` ROM state.
* `Cslib.Crypto.micaliMTCost`, `Cslib.Crypto.micaliFSCost`, `Cslib.Crypto.micaliProbMTCost`,
  `Cslib.Crypto.micaliProbFSCost`: per-channel query cost functions on `MicaliSpec α` and
  `probOracleSpec (MicaliSpec α)` (assigning cost `0` to private coin draws).
* `Cslib.Crypto.micaliSoundnessProg`, `Cslib.Crypto.micaliSoundnessGame`,
  `Cslib.Crypto.micaliMemoize`: the Micali ROM soundness experiment and its list-cache handler.
* `Cslib.Crypto.micaliProofBits`: payload bit length of a `MicaliProof`.

## Main results

* `Cslib.Crypto.kilianVerify_sound_of_traceCollisionFree`,
  `Cslib.Crypto.micaliVerifyPure_sound_of_traceCollisionFree`,
  `Cslib.Crypto.not_traceCollisionFree_or_accepts_of_micaliVerifyPure`,
  `Cslib.Crypto.exists_collision_of_micaliVerifyPure_of_rejects`: pure fixed-trace soundness and
  dual collision extraction for Micali verification.
* `Cslib.Crypto.toOuterMeasure_run_memoize_not_fsTraceSound_le`,
  `Cslib.Crypto.toOuterMeasure_twoStageMicali_le`: Fiat–Shamir challenge union bound and two-stage
  ROM soundness bound.
* `Cslib.Crypto.micaliExtractProof_cons_of_ne`: invariance of extracted PCP proofs under
  non-inverting Merkle trace extensions.
* `Cslib.Crypto.micaliSoundness_bound`, `Cslib.Crypto.micaliSoundness_bound_of_prover_verifier`:
  explicit ROM soundness bounds for the unsalted two-channel variant against adaptive randomized
  cheating provers.
* `Cslib.Crypto.micaliProofBits_micaliProvePure_le`,
  `Cslib.Crypto.micaliProofBits_micaliProvePure_le_log`: succinctness of honest Micali proofs.
* `Cslib.Crypto.exists_micaliCSProof_of_npRelation`,
  `Cslib.Crypto.exists_micaliCSProof_of_mem_NP`: every NP relation and language in `NP` has an
  unsalted two-channel Micali CS proof system in the random oracle model, with polynomial-time
  witness compilation from arbitrary NP witnesses.

## References

* [S. Micali, *Computationally Sound Proofs*][Micali2000]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 21.1.1 and Theorem 21.2.1, printed pp. 239–242, March 25, 2026 version.
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [J. Kilian, *A note on efficient zero-knowledge proofs and arguments*][Kilian1992]
-/

public section

namespace Cslib.Crypto

open Complexity Probability OracleComp Turing.MultiTapeTM
open scoped ENNReal

variable {α : Type}

/-! ### Part 1: Pure / Fixed-Trace Soundness Bridge -/

/-- Every Merkle authentication path in `response` for challenge strings `ρs` on statement `x` has
all of its hash steps recorded in `tr`. -/
@[expose]
def AllOpeningsQueriedInTrace (H : List Bool → List Bool → List Bool) (k : List Bool)
    (V : PCPVerifier α) (tr : List (List Bool × List Bool)) (x : α)
    (ρs : List (List Bool)) (response : KilianResponse) : Prop :=
  ∀ o ∈ kilianOpenings V x ρs response,
    o.casesOn fun a opening =>
      PathQueriedInTrace H k tr (kilianPosition V x a) [opening.leaf] opening.path

instance (H : List Bool → List Bool → List Bool) (k : List Bool) (V : PCPVerifier α)
    (tr : List (List Bool × List Bool)) (x : α) (ρs : List (List Bool))
    (response : KilianResponse) :
    Decidable (AllOpeningsQueriedInTrace H k V tr x ρs response) :=
  letI : DecidablePred (fun o : _ × MerkleOpening Bool =>
    o.casesOn fun a opening =>
      PathQueriedInTrace H k tr (kilianPosition V x a) [opening.leaf] opening.path) :=
    fun ⟨_, _⟩ => inferInstance
  inferInstanceAs (Decidable (∀ o ∈ kilianOpenings V x ρs response,
    o.casesOn fun a opening =>
      PathQueriedInTrace H k tr (kilianPosition V x a) [opening.leaf] opening.path))

/-- Extract the compact bit table (of length `2 ^ kilianDepth V x`) committed under Merkle root
`rt` from a recorded hash query-answer trace `tr`, taking the first bit (`headD false`) of each
extracted leaf. -/
@[expose]
def micaliExtractCompactTable (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (x : α) (rt : List Bool) : List Bool :=
  (extractTableFromTrace tr (kilianDepth V x) rt []).map fun leaf => leaf.headD false

/-- Extract the full PCP proof (indexed by PCP addresses `a`) committed under Merkle root `rt`
from a recorded hash query-answer trace `tr`. -/
@[expose]
def micaliExtractProof (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (x : α) (rt : List Bool) : List Bool :=
  kilianProof V x fun j => (micaliExtractCompactTable V tr x rt).getD j false

@[simp]
theorem length_micaliExtractCompactTable (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (x : α) (rt : List Bool) :
    (micaliExtractCompactTable V tr x rt).length = 2 ^ kilianDepth V x := by
  simp [micaliExtractCompactTable]

private theorem getD_micaliExtractCompactTable (V : PCPVerifier α)
    (tr : List (List Bool × List Bool)) (x : α) (rt : List Bool) (i : ℕ) :
    (micaliExtractCompactTable V tr x rt).getD i false =
      ((extractTableFromTrace tr (kilianDepth V x) rt []).getD i []).headD false := by
  simp only [micaliExtractCompactTable, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (extractTableFromTrace tr (kilianDepth V x) rt [])[i]? <;> rfl

/-- If `tr` is collision-free and records the authentication path of an accepted one-bit leaf
`[b]` at position `i`, then entry `i` of `micaliExtractCompactTable V tr x rt` is `b`. -/
private theorem getD_micaliExtractCompactTable_eq_of_merkleVerify
    {H : List Bool → List Bool → List Bool} {k : List Bool} {V : PCPVerifier α}
    {tr : List (List Bool × List Bool)} {x : α} {rt : List Bool} {i : ℕ} {b : Bool}
    {path : List (List Bool)} (hfree : TraceCollisionFree tr)
    (hpath : PathQueriedInTrace H k tr i [b] path)
    (hver : merkleVerify H k (kilianDepth V x) rt i [b] path = true) :
    (micaliExtractCompactTable V tr x rt).getD i false = b := by
  rw [getD_micaliExtractCompactTable,
    getD_extractTableFromTrace_eq_of_merkleVerify hfree hpath hver, List.headD_cons]

/-- **Fixed-trace soundness of `kilianVerify`**: if `tr` is collision-free and records all hash
steps of every opening in `response`, then `kilianVerify H V k x rt ρs response = true` implies
that the PCP verifier `V` accepts the single extracted proof `micaliExtractProof V tr x rt` on
every challenge string `ρ ∈ ρs` of length `V.coins x`. -/
theorem kilianVerify_sound_of_traceCollisionFree
    {H : List Bool → List Bool → List Bool} {k : List Bool} {V : PCPVerifier α}
    {tr : List (List Bool × List Bool)} {x : α} {rt : List Bool}
    {ρs : List (List Bool)} {response : KilianResponse}
    (hfree : TraceCollisionFree tr)
    (hpaths : AllOpeningsQueriedInTrace H k V tr x ρs response)
    (hver : kilianVerify H V k x rt ρs response = true)
    {ρ : List Bool} (hρ : ρ ∈ ρs) (hlen : ρ.length = V.coins x) :
    V.accepts x (micaliExtractProof V tr x rt) ρ = true := by
  refine accepts_kilianProof hver (fun ⟨a, opening⟩ ho => ?_) hρ hlen
  exact (getD_micaliExtractCompactTable_eq_of_merkleVerify hfree (hpaths (a, opening) ho)
    (merkleVerify_of_mem_kilianOpenings hver ho)).symm

/-- **Pure / fixed-trace soundness bridge for Micali verification**
([ChiesaYogev2024], Lemma 18.5.7 and Theorem 21.2.1): if `tr` is collision-free and records all
hash steps of the openings in `proof : MicaliProof`, then
`micaliVerifyPure hTree hFS V x proof = true` implies that the PCP verifier `V` accepts the
extracted proof `micaliExtractProof V tr x proof.root` on every challenge string
`ρ ∈ hFS (x, proof.root)` of length `V.coins x`. -/
theorem micaliVerifyPure_sound_of_traceCollisionFree
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {tr : List (List Bool × List Bool)} {x : α} {proof : MicaliProof}
    (hfree : TraceCollisionFree tr)
    (hpaths : AllOpeningsQueriedInTrace (fun _ => hTree) [] V tr x
      (hFS (x, proof.root)) proof.response)
    (hver : micaliVerifyPure hTree hFS V x proof = true)
    {ρ : List Bool} (hρ : ρ ∈ hFS (x, proof.root)) (hlen : ρ.length = V.coins x) :
    V.accepts x (micaliExtractProof V tr x proof.root) ρ = true :=
  kilianVerify_sound_of_traceCollisionFree hfree hpaths hver hρ hlen

/-- **Disjunctive fixed-trace soundness of `micaliVerifyPure`**: if `micaliVerifyPure` accepts
`proof` and all opened paths are in `tr`, then either `tr` contains a hash collision
(`¬ TraceCollisionFree tr`) or `V` accepts the extracted proof
`micaliExtractProof V tr x proof.root` on every challenge string of length `V.coins x` in
`hFS (x, proof.root)`. -/
theorem not_traceCollisionFree_or_accepts_of_micaliVerifyPure
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {tr : List (List Bool × List Bool)} {x : α} {proof : MicaliProof}
    (hpaths : AllOpeningsQueriedInTrace (fun _ => hTree) [] V tr x
      (hFS (x, proof.root)) proof.response)
    (hver : micaliVerifyPure hTree hFS V x proof = true) :
    ¬ TraceCollisionFree tr ∨
      ∀ ρ ∈ hFS (x, proof.root), ρ.length = V.coins x →
        V.accepts x (micaliExtractProof V tr x proof.root) ρ = true := by
  by_cases hfree : TraceCollisionFree tr
  · exact Or.inr fun ρ hρ hlen =>
      micaliVerifyPure_sound_of_traceCollisionFree hfree hpaths hver hρ hlen
  · exact Or.inl hfree

/-- **Dual collision extraction for `micaliVerifyPure`**: if `tr` is consistent with `H k` and
records all opened paths of a proof accepted by `micaliVerifyPure (H k) hFS V x proof`, yet `V`
rejects the extracted proof `micaliExtractProof V tr x proof.root` on some challenge
`ρ ∈ hFS (x, proof.root)` of length `V.coins x`, then `tr` contains two distinct queries with the
same hash under `H k`. -/
theorem exists_collision_of_micaliVerifyPure_of_rejects
    {H : List Bool → List Bool → List Bool} {k : List Bool}
    {hFS : α × List Bool → List (List Bool)} {V : PCPVerifier α}
    {tr : List (List Bool × List Bool)} {x : α} {proof : MicaliProof}
    (hcons : TraceConsistentWith (H k) tr)
    (hpaths : AllOpeningsQueriedInTrace H k V tr x (hFS (x, proof.root)) proof.response)
    (hver : micaliVerifyPure (H k) hFS V x proof = true)
    {ρ : List Bool} (hρ : ρ ∈ hFS (x, proof.root)) (hlen : ρ.length = V.coins x)
    (hrej : V.accepts x (micaliExtractProof V tr x proof.root) ρ = false) :
    ∃ q₁ ∈ tr.map Prod.fst, ∃ q₂ ∈ tr.map Prod.fst, q₁ ≠ q₂ ∧ H k q₁ = H k q₂ := by
  by_contra hno_col
  have hall : ∀ o ∈ kilianOpenings V x (hFS (x, proof.root)) proof.response,
      extractLeafFromTrace tr (kilianDepth V x) proof.root (kilianPosition V x o.1) =
        some [o.2.leaf] := fun ⟨a, opening⟩ ho =>
    by_contra fun hne => hno_col <| exists_collision_of_extractLeafFromTrace_ne hcons
      (hpaths (a, opening) ho) (merkleVerify_of_mem_kilianOpenings (H := H) (k := k) hver ho) hne
  have hacc : V.accepts x (micaliExtractProof V tr x proof.root) ρ = true :=
    accepts_kilianProof hver (fun ⟨a, opening⟩ ho => by
      have hi := (merkleVerify_eq_true_iff.mp (merkleVerify_of_mem_kilianOpenings hver ho)).2.1
      rw [getD_micaliExtractCompactTable, getD_extractTableFromTrace hi, hall (a, opening) ho]
      rfl) hρ hlen
  exact Bool.false_ne_true (hrej.symm.trans hacc)

/-! ### Part 2: Fiat–Shamir Challenge Union Bound & Two-Stage ROM Soundness -/

/-- A Fiat–Shamir query-answer trace `tr_FS` has no accepting false-statement entry relative to the
Merkle trace `tr` if for every recorded `((x, rt), ρs) ∈ tr_FS` with `x ∉ L`, the PCP verifier `V`
rejects `micaliExtractProof V tr x rt` on at least one challenge `ρ ∈ ρs`. -/
@[expose]
def FSTraceSound (V : PCPVerifier α) (L : Set α) (tr : List (List Bool × List Bool))
    (tr_FS : List ((α × List Bool) × List (List Bool))) : Prop :=
  ∀ x rt ρs, ((x, rt), ρs) ∈ tr_FS → x ∉ L →
    ¬ ∀ ρ ∈ ρs, V.accepts x (micaliExtractProof V tr x rt) ρ = true

@[simp]
theorem fsTraceSound_nil (V : PCPVerifier α) (L : Set α) (tr : List (List Bool × List Bool)) :
    FSTraceSound V L tr [] := by
  rintro _ _ _ ⟨⟩

private theorem fsTraceSound_cons_iff {V : PCPVerifier α} {L : Set α}
    {tr : List (List Bool × List Bool)} {x : α} {rt : List Bool} {ρs : List (List Bool)}
    {tr_FS : List ((α × List Bool) × List (List Bool))} :
    FSTraceSound V L tr (((x, rt), ρs) :: tr_FS) ↔
      (x ∉ L → ¬ ∀ ρ ∈ ρs, V.accepts x (micaliExtractProof V tr x rt) ρ = true) ∧
        FSTraceSound V L tr tr_FS := by
  refine ⟨fun h => ⟨h x rt ρs List.mem_cons_self, fun x' rt' ρs' he => h x' rt' ρs'
    (List.mem_cons_of_mem _ he)⟩, fun ⟨hhead, htail⟩ x' rt' ρs' he => ?_⟩
  rcases List.mem_cons.mp he with ⟨⟨rfl, rfl⟩, rfl⟩ | he
  exacts [hhead, htail x' rt' ρs' he]

/-- **Single-step Fiat–Shamir bad-event bound**: from a Fiat–Shamir trace `tr_FS` satisfying
`FSTraceSound V L tr tr_FS`, one call to the lazy Fiat–Shamir oracle violates `FSTraceSound` with
probability at most `(1 / 2) ^ m`. -/
private theorem toOuterMeasure_memoize_not_fsTraceSound_step [BEq α] (V : PCPVerifier α)
    (L : Set α) (m : ℕ) (tr : List (List Bool × List Bool))
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (q : α × List Bool) {tr_FS : List ((α × List Bool) × List (List Bool))}
    (htr : FSTraceSound V L tr tr_FS) :
    (memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1))
      q tr_FS).toOuterMeasure {out | ¬ FSTraceSound V L tr out.2} ≤ (1 / 2) ^ m := by
  rcases q with ⟨x, rt⟩
  cases hlookup : tr_FS.lookup (x, rt) with
  | some ρs => simp [memoize_of_some _ _ _ _ hlookup, htr]
  | none =>
    rw [memoize_of_none _ _ _ hlookup]
    change ((ProbComp.eval (kilianChallenges V m x)).map
      (fun ρs => (ρs, ((x, rt), ρs) :: tr_FS))).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hx : x ∈ L
    · simp [fsTraceSound_cons_iff, hx, htr]
    · refine le_trans ?_ (toOuterMeasure_kilianChallenges_accepts_le V m
          (hsound x hx (micaliExtractProof V tr x rt)))
      exact (ProbComp.eval (kilianChallenges V m x)).toOuterMeasure.mono fun ρs hbad =>
        not_not.mp fun hnot => hbad (fsTraceSound_cons_iff.mpr ⟨fun _ => hnot, htr⟩)

/-- **Fiat-Shamir challenge union bound**: any deterministic `OracleComp` program making at most
`Q_FS` queries to the lazy Fiat-Shamir oracle starting from the empty trace violates
`FSTraceSound V L tr` with probability at most `Q_FS * (1 / 2) ^ m`. -/
theorem toOuterMeasure_run_memoize_not_fsTraceSound_le [BEq α] {β : Type}
    (V : PCPVerifier α) (L : Set α) (m : ℕ) (tr : List (List Bool × List Bool))
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {prog : OracleComp (MicaliFSSpec α) β} {Q_FS : ℕ} (hQ : IsQueryBounded prog Q_FS) :
    ((OracleComp.interpret
      (memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)))
      prog).run []).toOuterMeasure {out | ¬ FSTraceSound V L tr out.2} ≤
      (Q_FS : ℝ≥0∞) * (1 / 2) ^ m := by
  simpa using OracleComp.toOuterMeasure_bad_le
    (handler := memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)))
    (bad := fun tr_FS => ¬ FSTraceSound V L tr tr_FS)
    (fun _ => 1)
    (fun _ => (1 / 2) ^ m)
    0
    (fun q tr_FS htr => by
      simpa only [Nat.cast_one, one_mul] using
        toOuterMeasure_memoize_not_fsTraceSound_step V L m tr hsound q (not_not.mp htr))
    (fun _ _ _ _ _ _ => le_self_add) hQ hQ (s := []) (not_not.mpr (fsTraceSound_nil V L tr))

/-- List-cache state for the two-channel Micali random oracle: a Merkle hash trace and a
Fiat–Shamir challenge trace. -/
abbrev MicaliTraceState (α : Type) :=
  List (List Bool × List Bool) × List ((α × List Bool) × List (List Bool))

/-- Good-state invariant of the two-channel Micali ROM state `(tr_MT, tr_FS)`: the Merkle trace
`tr_MT` is collision-free and the Fiat–Shamir trace `tr_FS` has no accepting false-statement entry
relative to `tr_MT`. -/
@[expose]
def MicaliGoodState (V : PCPVerifier α) (L : Set α) : MicaliTraceState α → Prop
  | (tr_MT, tr_FS) => TraceCollisionFree tr_MT ∧ FSTraceSound V L tr_MT tr_FS

@[simp]
theorem micaliGoodState_nil (V : PCPVerifier α) (L : Set α) :
    MicaliGoodState V L ([], []) :=
  ⟨traceCollisionFree_nil, fsTraceSound_nil V L []⟩

/-- **Two-stage ROM soundness bound** (for deterministic two-stage `OracleComp` programs,
combining `toOuterMeasure_run_memoize_not_traceCollisionFree_le` with
`toOuterMeasure_run_memoize_not_fsTraceSound_le`): if a first stage `mtProg` makes at most `Q_MT`
queries to a uniform `σ`-bit Merkle random oracle (producing a state `st` and Merkle trace `tr`) and
a second stage `fsProg st` makes at most `t_FS + 1` queries to the Fiat–Shamir random oracle
(producing a Fiat–Shamir trace `tr_FS`), then the probability that the final trace state
`(tr, tr_FS)` is not a `MicaliGoodState` (`tr` has a collision or `tr_FS` violates
`FSTraceSound V L tr`) is at most `(t_FS + 1) * (1 / 2) ^ m + Q_MT * (Q_MT * (1 / 2 ^ σ))`. -/
theorem toOuterMeasure_twoStageMicali_le [BEq α] {γ β : Type}
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {mtProg : OracleComp MerkleHashSpec γ} {fsProg : γ → OracleComp (MicaliFSSpec α) β}
    {Q_MT t_FS : ℕ} (hMT : IsQueryBounded mtProg Q_MT)
    (hFS : ∀ st, IsQueryBounded (fsProg st) (t_FS + 1)) :
    (((OracleComp.interpret (memoize (fun _ : List Bool => BitString.uniformList σ))
      mtProg).run []).bind fun (st, tr) =>
        ((OracleComp.interpret
          (memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)))
          (fsProg st)).run []).map fun (res, tr_FS) =>
            (res, tr, tr_FS)).toOuterMeasure
      {out | ¬ MicaliGoodState V L out.2} ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        (Q_MT : ℝ≥0∞) * ((Q_MT : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  refine (Probability.PMF.toOuterMeasure_bind_failure_le _ _
    {y | TraceCollisionFree y.2} _ (((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m) ?_).trans ?_
  · rintro ⟨st, tr⟩ _ hcol
    rw [PMF.toOuterMeasure_map_apply]
    let fsHandler := memoize fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)
    refine le_trans ?_ (toOuterMeasure_run_memoize_not_fsTraceSound_le V L m tr hsound (hFS st))
    exact ((OracleComp.interpret fsHandler (fsProg st)).run []).toOuterMeasure.mono
      fun ⟨_, tr_FS⟩ hbad hfs => hbad ⟨hcol, hfs⟩
  · exact (add_le_add (toOuterMeasure_run_memoize_not_traceCollisionFree_le σ hMT) le_rfl).trans
      (add_comm _ _).le

/-! ### Part 3: Full Adaptive Two-Channel ROM Soundness -/

/-! #### Invariance of trace extraction under non-inverting Merkle additions -/

/-- Prepending `(q, ans)` to `tr` leaves `micaliExtractProof` at `rt` unchanged whenever `ans ≠ rt`
and `ans` does not equal `undelimit p.1` or `dropDelimited p.1` for any `p ∈ tr`. -/
theorem micaliExtractProof_cons_of_ne (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (q : List Bool) {ans rt : List Bool} (x : α) (hrt : ans ≠ rt)
    (hchildren : ∀ p ∈ tr, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    micaliExtractProof V ((q, ans) :: tr) x rt = micaliExtractProof V tr x rt := by
  simp only [micaliExtractProof, micaliExtractCompactTable,
    extractTableFromTrace_cons_of_ne tr q (kilianDepth V x) [] hrt hchildren]

/-! #### Two-channel query costs, good-state invariant, and accumulated bad-state lemma -/

/-- Cost of a Micali oracle call on the Merkle hash channel (`Sum.inl`). -/
@[expose]
def micaliMTCost : List Bool ⊕ (α × List Bool) → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost of a Micali oracle call on the Fiat-Shamir channel (`Sum.inr`). -/
@[expose]
def micaliFSCost : List Bool ⊕ (α × List Bool) → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Merkle hash query cost on `ProbOracleComp (MicaliSpec α)`: private coin draws cost `0`,
Merkle hash queries cost `1`, and Fiat-Shamir queries cost `0`. -/
abbrev micaliProbMTCost : ℕ ⊕ (List Bool ⊕ (α × List Bool)) → ℕ :=
  Sum.elim (fun _ => 0) micaliMTCost

/-- Fiat-Shamir query cost on `ProbOracleComp (MicaliSpec α)`: private coin draws and Merkle hash
queries cost `0`, and Fiat-Shamir queries cost `1`. -/
abbrev micaliProbFSCost : ℕ ⊕ (List Bool ⊕ (α × List Bool)) → ℕ :=
  Sum.elim (fun _ => 0) micaliFSCost

/-- `micaliVerify V x proof` always makes at most `1` Fiat-Shamir query (`(x, proof.root)`). -/
private theorem isCostBounded_micaliFSCost_micaliVerify (V : PCPVerifier α) (x : α)
    (proof : MicaliProof) :
    IsCostBounded micaliFSCost (micaliVerify V x proof) 1 := by
  unfold micaliVerify
  exact (IsCostBounded.query (spec := MicaliSpec α) (cost := micaliFSCost)
    (Sum.inr (x, proof.root))).bind fun ρs =>
      IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
        (kilianVerifyProg V x proof.root ρs proof.response)

open Classical in
/-- The Micali soundness execution as a `ProbOracleComp (MicaliSpec α)` program: run the
randomized cheating prover `P` to obtain `(x, proof)`, run `micaliVerify V x proof`, and return
`true` when `x ∉ L` and the verifier accepts. -/
@[expose] noncomputable def micaliSoundnessProg (V : PCPVerifier α) (L : Set α)
    (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) :
    ProbOracleComp (MicaliSpec α) Bool := do
  let (x, proof) ← P
  let ok ← OracleComp.liftRight (spec₁ := unifSpec) (micaliVerify V x proof)
  return decide (x ∉ L) && ok

/-- If the randomized cheating prover `P` makes at most `t_FS` Fiat-Shamir queries, then
`micaliSoundnessProg V L P` makes at most `t_FS + 1` Fiat-Shamir queries. -/
theorem isCostBounded_micaliFSCost_micaliSoundnessProg (V : PCPVerifier α) (L : Set α)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_FS : ℕ}
    (hFS : IsCostBounded micaliProbFSCost P t_FS) :
    IsCostBounded micaliProbFSCost (micaliSoundnessProg V L P) (t_FS + 1) := by
  unfold micaliSoundnessProg
  open Classical in
  exact hFS.bind fun (x, proof) =>
    ((isCostBounded_micaliFSCost_micaliVerify V x proof).liftRight
      (cost := micaliProbFSCost) fun _ => le_rfl).bind_pure

/-- If the randomized cheating prover `P` makes at most `t_MT` Merkle hash queries and
`micaliVerify V x proof` makes at most `q_V` Merkle hash queries for every `(x, proof)` that `P`
can output, then `micaliSoundnessProg V L P` makes at most `t_MT + q_V` Merkle hash queries. -/
theorem isCostBounded_micaliMTCost_micaliSoundnessProg (V : PCPVerifier α) (L : Set α)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_MT q_V : ℕ}
    (hMT : IsCostBounded micaliProbMTCost P t_MT)
    (hV : ∀ x proof, (x, proof) ∈ P.support →
      IsCostBounded micaliMTCost (micaliVerify V x proof) q_V) :
    IsCostBounded micaliProbMTCost (micaliSoundnessProg V L P) (t_MT + q_V) := by
  unfold micaliSoundnessProg
  open Classical in
  exact hMT.bind_on_support fun (x, proof) hmem =>
    ((hV x proof hmem).liftRight (cost := micaliProbMTCost) fun _ => le_rfl).bind_pure

/-- The Micali ROM soundness experiment with `σ`-bit Merkle digests and `m` PCP repetitions: runs
`micaliSoundnessProg V L P` (with fresh private randomness for `P`) against the shared lazy random
oracle `RandomOracle.answer (micaliOracleDist V σ m)` starting from an empty cache. -/
@[expose] noncomputable def micaliSoundnessGame [DecidableEq α] (V : PCPVerifier α) (L : Set α)
    (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (σ m : ℕ) : PMF Bool :=
  (ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
    (micaliSoundnessProg V L P) (fun _ => none)).map Prod.fst

/-- Two-channel association-list handler implementing
`RandomOracle.answer (micaliOracleDist V σ m)`: Merkle queries are memoized in the first trace and
Fiat-Shamir queries in the second. -/
noncomputable abbrev micaliMemoize [BEq α] (V : PCPVerifier α) (σ m : ℕ) :
    (q : List Bool ⊕ (α × List Bool)) → StateT (MicaliTraceState α) PMF (MicaliSpec α q) :=
  RandomOracle.memoizeSum (fun _ : List Bool => BitString.uniformList σ)
    (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1))

/-- `micaliSoundnessGame` has the same output distribution as running `micaliSoundnessProg` under
`micaliMemoize` from the empty trace pair `([], [])`. -/
private theorem micaliSoundnessGame_eq_run_micaliMemoize [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (σ m : ℕ) :
    micaliSoundnessGame V L P σ m =
      (ProbOracleComp.runWith (micaliMemoize V σ m) (micaliSoundnessProg V L P) ([], [])).map
        Prod.fst := by
  simpa only [micaliSoundnessGame, PMF.map_comp, Function.comp_def, show RandomOracle.Cache.sum
      (RandomOracle.ofList ([] : List (List Bool × List Bool)))
      (RandomOracle.ofList ([] : List ((α × List Bool) × List (List Bool)))) = fun _ => none
    from funext fun | .inl _ | .inr _ => rfl] using (congrArg (PMF.map Prod.fst) <|
    ProbOracleComp.runWith_map_state (micaliMemoize V σ m)
      (RandomOracle.answer (micaliOracleDist V σ m))
      (fun st => RandomOracle.Cache.sum (RandomOracle.ofList st.1) (RandomOracle.ofList st.2))
      (fun q ⟨_, _⟩ => by
        rw [show micaliOracleDist V σ m = sumHandler _ _ from funext fun | .inl _ | .inr _ => rfl]
        rcases q with q | q <;>
          simp only [micaliMemoize, RandomOracle.memoizeSum_inl, RandomOracle.memoizeSum_inr,
            RandomOracle.answer_sum_inl, RandomOracle.answer_sum_inr,
            ← RandomOracle.memoize_map_ofList, PMF.map_comp, Function.comp_def]
        · rfl
        · rfl)
      (micaliSoundnessProg V L P) ([], [])).symm

/-- The list of digests in `(tr_MT, tr_FS)` that a fresh Merkle hash answer must avoid in order to
preserve `MicaliGoodState`: existing Merkle outputs, left/right child digests of existing Merkle
queries, and roots of existing Fiat–Shamir queries. -/
private def micaliForbiddenDigests : MicaliTraceState α → List (List Bool)
  | (tr_MT, tr_FS) =>
    tr_MT.map Prod.snd ++ tr_MT.map (fun (msg, _) => undelimit msg) ++
      tr_MT.map (fun (msg, _) => dropDelimited msg) ++ tr_FS.map (fun ((_, rt), _) => rt)

private theorem length_micaliForbiddenDigests (tr_MT : List (List Bool × List Bool))
    (tr_FS : List ((α × List Bool) × List (List Bool))) :
    (micaliForbiddenDigests (tr_MT, tr_FS)).length = 3 * tr_MT.length + tr_FS.length := by
  simp only [micaliForbiddenDigests, List.length_append, List.length_map]
  omega

/-- If `MicaliGoodState V L (tr_MT, tr_FS)` holds and prepending `(msg, ans)` to `tr_MT` violates
`MicaliGoodState`, then `ans` belongs to `micaliForbiddenDigests (tr_MT, tr_FS)`. -/
private theorem mem_micaliForbiddenDigests_of_not_micaliGoodState_cons
    {V : PCPVerifier α} {L : Set α} {tr_MT : List (List Bool × List Bool)}
    {tr_FS : List ((α × List Bool) × List (List Bool))} {msg ans : List Bool}
    (hgood : MicaliGoodState V L (tr_MT, tr_FS))
    (hbad : ¬ MicaliGoodState V L ((msg, ans) :: tr_MT, tr_FS)) :
    ans ∈ micaliForbiddenDigests (tr_MT, tr_FS) := by
  obtain ⟨hfree, hfs⟩ := hgood
  by_contra hnot_mem
  simp only [micaliForbiddenDigests, List.mem_append, List.mem_map, not_or, not_exists,
    not_and] at hnot_mem
  obtain ⟨⟨⟨hnot_snd, hnot_left⟩, hnot_right⟩, hnot_rt⟩ := hnot_mem
  refine hbad ⟨traceCollisionFree_cons_iff.mpr
    ⟨hfree, fun p hp heq => (hnot_snd p hp heq).elim⟩, fun x rt ρs he hx => ?_⟩
  rw [micaliExtractProof_cons_of_ne V tr_MT msg x (fun heq => hnot_rt ((x, rt), ρs) he heq.symm)
    fun ⟨m, a⟩ hp => ⟨mt Eq.symm (hnot_left (m, a) hp), mt Eq.symm (hnot_right (m, a) hp)⟩]
  exact hfs x rt ρs he hx

/-- **Single-step bad-state bound for `micaliMemoize`**: from a good state `(tr_MT, tr_FS)`, a call
`q` violates `MicaliGoodState V L` with probability at most
`micaliMTCost q * ((3 * tr_MT.length + tr_FS.length) * (1 / 2 ^ σ)) +
micaliFSCost q * (1 / 2) ^ m`. -/
private theorem toOuterMeasure_micaliMemoize_not_goodState_step [BEq α]
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (q : List Bool ⊕ (α × List Bool)) :
    ∀ {st : MicaliTraceState α}, MicaliGoodState V L st →
      (micaliMemoize V σ m q st).toOuterMeasure {out | ¬ MicaliGoodState V L out.2} ≤
        (micaliMTCost q : ℝ≥0∞) *
          ((let (tr_MT, tr_FS) := st; ((3 * tr_MT.length + tr_FS.length : ℕ) : ℝ≥0∞)) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) +
        (micaliFSCost q : ℝ≥0∞) * (1 / 2) ^ m
  | (tr_MT, tr_FS), hst => by
    cases q with
    | inl msg =>
      simp only [micaliMTCost, micaliFSCost, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
        add_zero, RandomOracle.memoizeSum_inl, PMF.toOuterMeasure_map_apply]
      cases hlookup : tr_MT.lookup msg with
      | some ans => simp [memoize_of_some _ _ _ _ hlookup, hst]
      | none =>
        rw [memoize_of_none _ _ _ hlookup]
        change ((BitString.uniformList σ).map
          (fun ans => (ans, (msg, ans) :: tr_MT))).toOuterMeasure _ ≤ _
        rw [PMF.toOuterMeasure_map_apply]
        refine le_trans ?_ (by
          simpa [length_micaliForbiddenDigests] using
            PMF.toOuterMeasure_uniformList_mem_list_le σ (micaliForbiddenDigests (tr_MT, tr_FS)))
        exact (BitString.uniformList σ).toOuterMeasure.mono fun ans hans =>
          mem_micaliForbiddenDigests_of_not_micaliGoodState_cons hst hans
    | inr xrt =>
      simp only [micaliMTCost, micaliFSCost, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
        zero_add, RandomOracle.memoizeSum_inr, PMF.toOuterMeasure_map_apply]
      let fsHandler := memoize fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)
      refine le_trans ?_
        (toOuterMeasure_memoize_not_fsTraceSound_step V L m tr_MT hsound xrt hst.2)
      exact (fsHandler xrt tr_FS).toOuterMeasure.mono fun _ hbad hfs => hbad ⟨hst.1, hfs⟩

/-- **Accumulated bad-state bound for `micaliMemoize`**: any randomized `ProbOracleComp` program
with Merkle query budget `Q_MT` and Fiat-Shamir query budget `Q_FS` starting from `([], [])`
violates `MicaliGoodState V L` with probability at most
`Q_FS * (1 / 2) ^ m + Q_MT * ((3 * Q_MT + Q_FS) * (1 / 2 ^ σ))`. -/
private theorem toOuterMeasure_run_micaliMemoize_not_goodState_le [BEq α] {β : Type}
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {prog : ProbOracleComp (MicaliSpec α) β} {Q_MT Q_FS : ℕ}
    (hMT : IsCostBounded micaliProbMTCost prog Q_MT)
    (hFS : IsCostBounded micaliProbFSCost prog Q_FS) :
    (ProbOracleComp.runWith (micaliMemoize V σ m) prog ([], [])).toOuterMeasure
      {out | ¬ MicaliGoodState V L out.2} ≤
      (Q_FS : ℝ≥0∞) * (1 / 2) ^ m +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + Q_FS : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  let u : ℝ≥0∞ := (1 : ℝ≥0∞) / 2 ^ σ
  have hstep (a b k : ℕ) (h : a ≤ b + k) : (a : ℝ≥0∞) * u ≤ (b : ℝ≥0∞) * u + (k : ℝ≥0∞) * u :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le).trans_eq
      (by rw [Nat.cast_add, add_mul])
  refine (toOuterMeasure_bad_le_two
    (handler := sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (micaliMemoize V σ m))
    (bad := fun st => ¬ MicaliGoodState V L st) micaliProbMTCost micaliProbFSCost
    (fun (tr_MT, tr_FS) => ((3 * tr_MT.length + tr_FS.length : ℕ) : ℝ≥0∞) * u)
    (3 * u) u ((1 / 2) ^ m)
    (fun
      | .inl n, st, hst => (PMF.toOuterMeasure_bind_apply (ProbComp.unifOracle n)
          (fun a => PMF.pure (a, st)) _).trans_le (by simp [not_not.mp hst])
      | .inr q, st, hst =>
        toOuterMeasure_micaliMemoize_not_goodState_step V L σ m hsound q (not_not.mp hst))
    (fun
      | .inl n, (tr_MT, tr_FS), _, x, hx, _ => by
        rcases (PMF.mem_support_bind_iff (ProbComp.unifOracle n) _ x).mp hx with ⟨_, _, ha⟩
        simp [(PMF.mem_support_pure_iff _ _).mp (by simpa using ha)]
      | .inr (.inl msg), (tr_MT, tr_FS), _, x, hx, _ => by
        supp_cases hx [RandomOracle.memoizeSum_inl] with ⟨⟨_, tr_MT'⟩, hmem, rfl⟩
        have := RandomOracle.length_le_of_mem_support_memoize _ msg tr_MT hmem
        simpa [micaliMTCost, micaliFSCost] using hstep (3 * tr_MT'.length + tr_FS.length)
          (3 * tr_MT.length + tr_FS.length) 3 (by dsimp at this; omega)
      | .inr (.inr xrt), (tr_MT, tr_FS), _, x, hx, _ => by
        supp_cases hx [RandomOracle.memoizeSum_inr] with ⟨⟨_, tr_FS'⟩, hmem, rfl⟩
        have := RandomOracle.length_le_of_mem_support_memoize _ xrt tr_FS hmem
        simpa [micaliMTCost, micaliFSCost] using hstep (3 * tr_MT.length + tr_FS'.length)
          (3 * tr_MT.length + tr_FS.length) 1 (by dsimp at this; omega))
    hMT hFS (s := ([], [])) (not_not.mpr (micaliGoodState_nil V L))).trans (le_of_eq ?_)
  simp only [List.length_nil, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, u]
  ring

/-! #### Support invariants of `memoize`, `kilianVerifyProg` and `micaliVerify` -/

private theorem allOpenings_of_mem_support_mapM_kilianCheckProg
    (dist : List Bool → PMF (List Bool)) (V : PCPVerifier α) (x : α) (root : List Bool)
    (ra : List (List Bool × List (MerkleOpening Bool)))
    {tr tr' : List (List Bool × List Bool)} {checks : List Bool}
    (hmem : (checks, tr') ∈
      ((OracleComp.interpret (memoize dist)
        (ra.mapM fun (ρ, answers) => kilianCheckProg V x root ρ answers)).run tr).support)
    (hall : checks.all id = true)
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    ∀ p ∈ ra, ∀ o ∈ (V.queries (x, p.1)).zip p.2,
      let (a, opening) := o
      PathQueriedInTrace (fun _ => h) [] tr' (kilianPosition V x a)
        [opening.leaf] opening.path := by
  induction ra generalizing tr checks with
  | nil => rintro _ ⟨⟩
  | cons hd tl ih =>
    rcases hd with ⟨ρ, answers⟩
    supp_cases hmem [List.mapM_cons, kilianCheckProg, run_interpret_bind, run_interpret_pure]
      with ⟨_, ⟨⟨subchecks, tr₁⟩, hsub, rfl⟩, ⟨cs, tr₂⟩, hcs, rfl, rfl⟩
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
    rcases hall with ⟨⟨⟨_, hsub_all⟩, _⟩, hcs_all⟩
    obtain ⟨hlk₂, hsub₂, -, -⟩ := RandomOracle.mem_support_run_memoize_lookup dist _ hcs
    have hhd := pathQueriedInTrace_of_mem_support_mapM_merkleVerifyProg hsub hsub_all
      (kilianDepth V x) (fun _ => root) (fun (a, _) => kilianPosition V x a)
      (fun (_, opening) => [opening.leaf]) (fun (_, opening) => opening.path)
      (fun ⟨_, _⟩ => rfl) fun k v hk => hh k v (hlk₂ k v hk)
    rintro p hp ⟨a, opening⟩ ho
    rcases List.mem_cons.mp hp with rfl | htl
    · exact fun q hq => hsub₂ _ (hhd (a, opening) ho q hq)
    · exact ih hcs hcs_all p htl (a, opening) ho

/-- Any accepting run of `kilianVerifyProg V x root ρs response` under `memoize dist` records every
opening path in `tr'`, so `AllOpeningsQueriedInTrace (fun _ => h) [] V tr' x ρs response` holds. -/
private theorem allOpeningsQueriedInTrace_of_mem_support_kilianVerifyProg
    (dist : List Bool → PMF (List Bool)) (V : PCPVerifier α) (x : α) (root : List Bool)
    (ρs : List (List Bool)) (response : KilianResponse)
    {tr tr' : List (List Bool × List Bool)}
    (hmem : (true, tr') ∈
      ((OracleComp.interpret (memoize dist)
        (kilianVerifyProg V x root ρs response)).run tr).support)
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    AllOpeningsQueriedInTrace (fun _ => h) [] V tr' x ρs response := by
  supp_cases hmem [kilianVerifyProg, run_interpret_bind, run_interpret_pure]
    with ⟨⟨checks, tr₁⟩, hchecks, hok, rfl⟩
  have hchecks_all : checks.all id = true := (Bool.and_eq_true_iff.mp hok.symm).2
  rintro ⟨a, opening⟩ ho
  obtain ⟨p, hp, ho⟩ := List.mem_flatMap.mp ho
  exact allOpenings_of_mem_support_mapM_kilianCheckProg dist V x root (ρs.zip response)
    hchecks hchecks_all hh p hp (a, opening) ho

/-- Any outcome `(true, st')` in the support of `micaliSoundnessProg V L P` under `micaliMemoize`
must violate `MicaliGoodState V L st'`. -/
private theorem not_micaliGoodState_of_mem_support_micaliSoundnessProg [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) {st' : MicaliTraceState α}
    (hmem : (true, st') ∈
      (ProbOracleComp.runWith (micaliMemoize V σ m) (micaliSoundnessProg V L P)
        ([], [])).support) :
    ¬ MicaliGoodState V L st' := by
  supp_cases hmem [micaliSoundnessProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret] with
    ⟨⟨⟨x, proof⟩, st₁⟩, hP, ⟨ok, st₃⟩, hMV, hwin, rfl⟩
  obtain ⟨hx_not_L, rfl⟩ : x ∉ L ∧ ok = true := by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hwin.symm
  supp_cases hMV [micaliVerify, run_interpret_bind] with ⟨⟨ρs, st₂⟩, hFS_call, hKV⟩
  obtain ⟨⟨hnodup_MT₁, hsupp_MT₁⟩, hnodup_FS₁, hsupp_FS₁⟩ :=
    ProbOracleComp.runWith_invariant (micaliMemoize V σ m)
      (fun st =>
        ((st.1.map Prod.fst).Nodup ∧ ∀ e ∈ st.1, e.2 ∈ (BitString.uniformList σ).support) ∧
        ((st.2.map Prod.fst).Nodup ∧
          ∀ e ∈ st.2, e.2 ∈ (ProbComp.eval (kilianChallenges V m e.1.1)).support))
      (fun
        | .inl msg, ⟨_, _⟩, ⟨h₁, h₂⟩, _, _, hs =>
          let ⟨_, hm, heq⟩ := RandomOracle.mem_support_memoizeSum_inl.mp hs
          heq ▸ ⟨(mem_support_memoize_nodup _ msg h₁.1 h₁.2 hm).2.2, h₂⟩
        | .inr xrt, ⟨_, _⟩, ⟨h₁, h₂⟩, _, _, hs =>
          let ⟨_, hm, heq⟩ := RandomOracle.mem_support_memoizeSum_inr.mp hs
          heq ▸ ⟨h₁, (mem_support_memoize_nodup _ xrt h₂.1 h₂.2 hm).2.2⟩)
      P ([], []) (by simp) (x, proof) st₁ hP
  rcases st₁ with ⟨tr_MT₁, tr_FS₁⟩
  supp_cases hFS_call [liftRight_query, run_interpret_query, RandomOracle.memoizeSum_inr]
    with ⟨⟨ρs', tr_FS₂⟩, hfs_mem, rfl, rfl⟩
  obtain ⟨hρs_in_FS₂, -, -, hsupp_FS₂⟩ := mem_support_memoize_nodup
    (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)) (x, proof.root)
    hnodup_FS₁ hsupp_FS₁ hfs_mem
  supp_cases hKV [RandomOracle.run_interpret_memoizeSum_liftLeft]
    with ⟨⟨ok', tr_MT₃⟩, hkv_mem, rfl, rfl⟩
  obtain ⟨-, hnodup_MT₃, -, heval⟩ :=
    mem_support_run_memoize_invariant (fun _ : List Bool => BitString.uniformList σ)
      (kilianVerifyProg V x proof.root ρs' proof.response) hnodup_MT₁ hsupp_MT₁ hkv_mem
  set hTree : List Bool → List Bool := fun q => (tr_MT₃.lookup q).getD []
  have hpaths := allOpeningsQueriedInTrace_of_mem_support_kilianVerifyProg _ V x proof.root ρs'
    proof.response hkv_mem (h := hTree) fun k v hv => by simp [hTree, hv]
  have hver : kilianVerify (fun _ => hTree) V [] x proof.root ρs' proof.response = true := by
    simpa [evalPure_kilianVerifyProg] using
      (heval hTree (traceConsistentWith_lookup_of_nodup tr_MT₃ [] hnodup_MT₃)).symm
  have hsupp_ρs := (ProbComp.mem_support_replicate_iff ..).mp (hsupp_FS₂ _ hρs_in_FS₂)
  rintro ⟨hfree, hfs_sound⟩
  exact hfs_sound x proof.root ρs' hρs_in_FS₂ hx_not_L fun ρ hρ =>
    kilianVerify_sound_of_traceCollisionFree hfree hpaths hver hρ
      (BitString.length_of_mem_support_uniformList (by simpa using hsupp_ρs.2 ρ hρ))

/-- **Adaptive ROM soundness for the unsalted two-channel variant** (compare [Micali2000];
[ChiesaYogev2024], Theorem 21.2.1, printed pp. 241-242):
for any PCP verifier `V` whose soundness error on statements outside `L` is at most `1 / 2` per
repetition, and any randomized cheating prover `P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)`
making at most `t_FS` Fiat-Shamir queries such that the combined execution
`micaliSoundnessProg V L P` makes at most `Q_MT` Merkle hash queries, the probability that `P`
outputs `(x, proof)` with `x ∉ L` accepted by `micaliVerify` is at most
`(t_FS + 1) * (1 / 2) ^ m + Q_MT * ((3 * Q_MT + (t_FS + 1)) * (1 / 2 ^ σ))`. -/
theorem micaliSoundness_bound [DecidableEq α] (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded micaliProbFSCost P t_FS)
    (hMT : IsCostBounded micaliProbMTCost (micaliSoundnessProg V L P) Q_MT) :
    micaliSoundnessGame V L P σ m true ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  rw [micaliSoundnessGame_eq_run_micaliMemoize]
  refine (Probability.PMF.map_apply_le_toOuterMeasure _ Prod.fst true
    (s := {out | ¬ MicaliGoodState V L out.2}) fun ⟨_, _⟩ hmem hres =>
      not_micaliGoodState_of_mem_support_micaliSoundnessProg V L σ m P (hres ▸ hmem)).trans
    (toOuterMeasure_run_micaliMemoize_not_goodState_le V L σ m hsound hMT
      (isCostBounded_micaliFSCost_micaliSoundnessProg V L hFS))

/-- **Adaptive ROM soundness for the unsalted two-channel variant (separate prover/verifier Merkle
budgets)** (compare [Micali2000]; [ChiesaYogev2024], Theorem 21.2.1, printed pp. 241–242): if the
randomized cheating prover `P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)` makes at most
`t_MT` Merkle hash queries and at most `t_FS` Fiat–Shamir queries, and `micaliVerify V x proof`
makes at most `q_V` Merkle hash queries for outputs in `P.support`, then `micaliSoundnessGame`
accepts a false statement with probability at most
`(t_FS + 1) * (1 / 2) ^ m + (t_MT + q_V) * ((3 * (t_MT + q_V) + (t_FS + 1)) * (1 / 2 ^ σ))`. -/
theorem micaliSoundness_bound_of_prover_verifier [DecidableEq α] (V : PCPVerifier α) (L : Set α)
    (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded micaliProbMTCost P t_MT)
    (hFS : IsCostBounded micaliProbFSCost P t_FS)
    (hV : ∀ x proof, (x, proof) ∈ P.support →
      IsCostBounded micaliMTCost (micaliVerify V x proof) q_V) :
    micaliSoundnessGame V L P σ m true ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  micaliSoundness_bound V L σ m hsound hFS
    (isCostBounded_micaliMTCost_micaliSoundnessProg V L hMT hV)

/-! ### Part 4: Succinctness of Micali Proofs and CS-Proofs for `NP` -/

/-- The payload bits of a non-interactive Micali proof: the Merkle root and the opening
responses. -/
@[expose]
def micaliProofBits (proof : MicaliProof) : ℕ :=
  proof.root.length + kilianResponseBits proof.response

/-- **Honest Micali proof size** in the PCP parameters: with `σ`-bit Merkle digests and `m`
Fiat–Shamir challenge strings of `r = V.coins x` bits, the honest proof `micaliProvePure` has at
most `σ + m * (q * (1 + (r + ⌈log₂ q⌉) * σ))` payload bits. -/
theorem micaliProofBits_micaliProvePure_le {hTree : List Bool → List Bool}
    {hFS : α × List Bool → List (List Bool)} {V : PCPVerifier α} {σ m : ℕ}
    (hlen : ∀ y, (hTree y).length = σ) {x : α} {table : List Bool}
    (hm : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x)
    {q : ℕ} (hq : ∀ ρ : List Bool, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ q) :
    micaliProofBits (micaliProvePure hTree hFS V x table) ≤
      σ + m * (q * (1 + (V.coins x + Nat.clog 2 q) * σ)) := by
  set H : List Bool → List Bool → List Bool := fun k y =>
    if k.length = σ then hTree y else List.replicate k.length false
  set k₀ : List Bool := List.replicate σ false
  have hH_eq : H k₀ = hTree := funext fun y => by simp [H, k₀]
  have hlenH : ∀ k y, (H k y).length = k.length := fun k y => by
    by_cases hk : k.length = σ <;> simp [H, hk, hlen y]
  have hstep_eq : merklePathStep (fun _ => hTree) [] = merklePathStep H k₀ :=
    funext fun _ => by simp [merklePathStep, merkleParents, hH_eq]
  have hrespond (ρs : List (List Bool)) :
      kilianRespond (fun _ => hTree) V [] x table ρs = kilianRespond H V k₀ x table ρs := by
    simp [kilianRespond, kilianOpen, merklePath, merkleLeafLevel, hstep_eq, hH_eq]
  have hroot : (kilianCommit (fun _ => hTree) V [] x table).length ≤ σ :=
    (length_merkleRoot (H := fun _ => hTree) (k := []) hlen _).le
  have hresp := kilianResponseBits_kilianRespond_le hlenH (k := k₀) (table := table) hq hρs
  have hdepth : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length *
      (q * (1 + kilianDepth V x * k₀.length)) ≤
      m * (q * (1 + (V.coins x + Nat.clog 2 q) * σ)) := by
    rw [hm, List.length_replicate]
    gcongr
    exact kilianDepth_le hq
  simp only [micaliProofBits, micaliProvePure, hrespond]
  omega

/-- **Polylogarithmic Micali proof size**: for a verifier with at most `c * (log₂ |enc x| + 1)`
random bits and at most `q` queries per random string, the honest proof `micaliProvePure` with
`σ`-bit Merkle digests and `m` repetitions has at most
`(1 + q + q * c + q * ⌈log₂ q⌉) * (σ + m + 1) ^ 2 * (log₂ |enc x| + 1)` payload bits. -/
theorem micaliProofBits_micaliProvePure_le_log {enc : α ↪ List Bool} {c : ℕ}
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ m : ℕ} (hlen : ∀ y, (hTree y).length = σ)
    {x : α} {table : List Bool}
    (hm : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x)
    {q : ℕ} (hq : ∀ ρ : List Bool, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ q)
    (hcoins : V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) :
    micaliProofBits (micaliProvePure hTree hFS V x table) ≤
      (1 + q + q * c + q * Nat.clog 2 q) * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) := by
  set ℓ := Nat.log 2 (enc x).length + 1
  set L := Nat.clog 2 q
  have hℓ : 1 ≤ ℓ := Nat.le_add_left 1 _
  have hstep : σ + m * (q * (1 + (V.coins x + L) * σ)) ≤
      σ + m * (q * (1 + (c * ℓ + L) * σ)) := by gcongr
  refine ((micaliProofBits_micaliProvePure_le hlen hm hρs hq).trans hstep).trans ?_
  have hms : m * σ ≤ (σ + m + 1) ^ 2 := by nlinarith
  have hmℓ : m ≤ (σ + m + 1) ^ 2 * ℓ := by nlinarith
  have h₄ : m * σ ≤ (σ + m + 1) ^ 2 * ℓ := by nlinarith
  nlinarith [Nat.mul_le_mul_left q hmℓ,
    Nat.mul_le_mul_left (q * c) (Nat.mul_le_mul_right ℓ hms), Nat.mul_le_mul_left (q * L) h₄]

/-- **Unsalted two-channel Micali CS proofs for arbitrary NP relations in the Random Oracle
Model** (compare [Micali2000]; [ChiesaYogev2024], Construction 21.1.1 and Theorem 21.2.1): every
NP relation `R : NPRelation enc` has a polynomial-time PCP verifier `V` with `O(log n)` random bits
and at most `d` queries per random string together with a polynomial-time witness compiler
`compile : α × List Bool → List Bool` such that:
* `compile` turns every `R`-witness into a table accepted by `V.tableVerifier`, and the honest
  unsalted two-channel Micali ROM protocol accepts `compile (x, w)` with probability `1` for every
  `R.IsWitness x w` (`micaliHonestGame_eq_pure_true`),
* the protocol satisfies the unconditional ROM soundness bound `micaliSoundness_bound` against any
  randomized cheating prover `P` with Fiat–Shamir budget `t_FS` and total Merkle budget `Q_MT`, and
* honest proofs have `O((σ + m + 1)² · (log₂ |enc x| + 1))` payload bits. -/
theorem exists_micaliCSProof_of_npRelation [DecidableEq α] {enc : α ↪ List Bool}
    (R : NPRelation enc) :
    ∃ (V : PCPVerifier α) (compile : α × List Bool → List Bool) (c d : ℕ),
      V.PolyTime enc ∧
      (∀ x, V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) ∧
      (∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) ∧
      ComputableInPolyTime compile (encProd enc encBits) encBits ∧
      (∀ x, x ∈ R.language ↔ ∃ table, V.tableVerifier (x, table) = true) ∧
      (∀ x w, R.IsWitness x w → V.tableVerifier (x, compile (x, w)) = true) ∧
      (∀ x w, R.IsWitness x w →
        ∀ σ m, micaliHonestGame V x (compile (x, w)) σ m = PMF.pure true) ∧
      (∀ (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (t_FS Q_MT σ m : ℕ),
        IsCostBounded micaliProbFSCost P t_FS →
        IsCostBounded micaliProbMTCost (micaliSoundnessProg V R.language P) Q_MT →
        micaliSoundnessGame V R.language P σ m true ≤
          ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
            (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))) ∧
      ∃ C : ℕ, ∀ (σ m : ℕ) (hTree : List Bool → List Bool)
        (hFS : α × List Bool → List (List Bool)) (x : α) (table : List Bool),
        (∀ y, (hTree y).length = σ) →
        (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m →
        (∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x) →
          micaliProofBits (micaliProvePure hTree hFS V x table) ≤
            C * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) := by
  obtain ⟨V, compile, c, d, hV, hpcp, hcompile, hacc⟩ := exists_pcpVerifier_of_npRelation enc R
  have hq (x : α) (ρ : List Bool) (hρ : ρ.length = V.coins x) : (V.queries (x, ρ)).length ≤ d :=
    by simpa using hpcp.length_queries_le x ρ hρ
  exact ⟨V, compile, c, d, hV, hpcp.coins_le, hq, hcompile, hpcp.mem_iff_exists_tableVerifier,
    hacc, fun x w hw σ m => micaliHonestGame_eq_pure_true V (hacc x w hw) σ m,
    fun P t_FS Q_MT σ m hFS hMT => micaliSoundness_bound V R.language σ m hpcp.sound hFS hMT,
    _, fun σ m hTree hFS x table hlen hm hρs =>
      micaliProofBits_micaliProvePure_le_log hlen hm hρs (fun ρ hρ => hq x ρ hρ)
        (hpcp.coins_le x)⟩

/-- **Unsalted two-channel Micali CS proofs for `NP` in the Random Oracle Model** (compare
[Micali2000]; [ChiesaYogev2024], Construction 21.1.1 and Theorem 21.2.1): every language `L ∈ NP`
has a polynomial-time PCP verifier `V` with `O(log n)` random bits and a constant number of queries
whose accepted compact tables (`V.tableVerifier`) characterize `L`, such that the unsalted
two-channel non-interactive ROM protocol over `V`:
* accepts the honest prover with probability `1` on every accepted compact table
  (`micaliHonestGame_eq_pure_true`),
* satisfies the unconditional ROM soundness bound `micaliSoundness_bound` against any randomized
  cheating prover `P` with Fiat–Shamir budget `t_FS` and total Merkle budget `Q_MT`, and
* produces honest proofs of `O((σ + m + 1)² · (log₂ |enc x| + 1))` payload bits. -/
theorem exists_micaliCSProof_of_mem_NP [DecidableEq α] {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ NP enc) :
    ∃ (V : PCPVerifier α) (c d : ℕ), V.PolyTime enc ∧
      (∀ x, V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) ∧
      (∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) ∧
      (∀ x, x ∈ L ↔ ∃ table, V.tableVerifier (x, table) = true) ∧
      (∀ x table, V.tableVerifier (x, table) = true →
        ∀ σ m, micaliHonestGame V x table σ m = PMF.pure true) ∧
      (∀ (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (t_FS Q_MT σ m : ℕ),
        IsCostBounded micaliProbFSCost P t_FS →
        IsCostBounded micaliProbMTCost (micaliSoundnessProg V L P) Q_MT →
        micaliSoundnessGame V L P σ m true ≤
          ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
            (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))) ∧
      ∃ C : ℕ, ∀ (σ m : ℕ) (hTree : List Bool → List Bool)
        (hFS : α × List Bool → List (List Bool)) (x : α) (table : List Bool),
        (∀ y, (hTree y).length = σ) →
        (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m →
        (∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x) →
          micaliProofBits (micaliProvePure hTree hFS V x table) ≤
            C * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) := by
  obtain ⟨R, rfl⟩ := (mem_NP_iff_exists_npRelation (enc := enc)).mp hL
  obtain ⟨V, _, c, d, hV, hcoins, hq, -, hmem, -, -, hsound, hbits⟩ :=
    exists_micaliCSProof_of_npRelation R
  exact ⟨V, c, d, hV, hcoins, hq, hmem,
    fun x table htable σ m => micaliHonestGame_eq_pure_true V htable σ m, hsound, hbits⟩

end Cslib.Crypto
