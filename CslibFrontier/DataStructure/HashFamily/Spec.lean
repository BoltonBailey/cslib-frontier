/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ObliviousSequence
public import CslibFrontier.Probability.KWiseIndependent.Coupling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Uniform

/-!
# Multi-Epoch Hash-Family Oblivious-Sequence Specifications

This file defines oblivious-sequence specifications (`Cslib.DataStructure.ObliviousSequenceSpec`)
for resamplable hash families over a key universe `Fin U` and codomain `Fin m` with operations
`Op.resample` (starting a new resampling epoch with an independently sampled seed) and `Op.eval u`
(evaluating the active hash function at `u : Fin U`), with no cap on the number of distinct keys
queried per epoch (`ValidOpSeq _ := True`):

* `kWiseSpec k U m`: on every oblivious operation sequence `ops` (including epochs querying `n > k`
  distinct keys), the transcript distribution `μ` equals `evalOps ν id ops` for some `k`-wise
  independent hash-function law `ν : PMF (Fin U → Fin m)` (`IsKWiseIndependentLaw k U m ν`). This
  enforces `TranscriptMatches`, within-epoch consistency on repeated keys, cross-epoch independence
  across `.resample`, and exact uniform marginals on every `≤ k`-key subset of each epoch; on
  sequences satisfying `BoundedEpochKeys k ops`, it is equivalent to `μ = idealTranscriptPMF m ops`.
* `whpKWiseSpec k U m δ`: relaxes this contract on every oblivious operation sequence `ops` to
  `TranscriptMatches` on `μ.support` together with an `E * δ` coupling bound
  (`Cslib.Probability.PMF.CoupledWithin`) against `evalOps ν id ops` for some `k`-wise independent
  law `ν : PMF (Fin U → Fin m)`, where `E = epochCount ops` is the number of resampling epochs.
* `kWiseSpec_contract_evalOps` and `whpKWiseSpec_contract_evalOps_prod`: prove that any finite-seed
  `k`-wise independent hash family satisfies `kWiseSpec` on all `ops`, and any two-level finite-seed
  hash family whose top seed falls in a `k`-wise independent set `GoodTop` with failure probability
  `δ` satisfies `whpKWiseSpec k U m δ` on all `ops`.

## Scope

* Because `ObliviousSequenceSpec.Contract ops μ` constrains each fixed oblivious sequence `ops`
  individually, `whpKWiseSpec` states a per-`ops` coupling bound of `(epochCount ops : ℝ≥0∞) * δ`
  rather than a single global `(1 - δ)` good event shared simultaneously across adaptive or multiple
  operation sequences (though `whpKWiseSpec_contract_evalOps_prod` constructs an `ops`-independent
  ideal law `ν`).
* `whpKWiseSpec_contract_evalOps_prod` and `whpKWiseSpec_contract_evalOps_equiv` assume an
  `ops`-independent good top-seed set `GoodTop` ensuring `k`-wise independence over the whole
  universe `Fin U`, matching unconditional two-level families such as double tabulation and
  excluding universe-reduction constructions whose good top-seed event depends on the queried keys.

## Main definitions

* `Cslib.DataStructure.HashFamily.Op`, `Cslib.DataStructure.HashFamily.Result`,
  `Cslib.DataStructure.HashFamily.Label`: hash-family operations (`.resample` and `.eval u`),
  observation types (`PUnit` and `Fin m`), and input-output labels.
* `Cslib.DataStructure.HashFamily.BoundedEpochKeys`, `Cslib.DataStructure.HashFamily.epochCount`,
  `Cslib.DataStructure.HashFamily.idealTranscriptPMF`,
  `Cslib.DataStructure.HashFamily.evalOpsFromSeed`, `Cslib.DataStructure.HashFamily.evalOps`,
  `Cslib.DataStructure.HashFamily.IsKWiseIndependentLaw`: epoch key-count bounds, ideal multi-epoch
  uniform hash transcripts, concrete multi-epoch seed evaluation, and `k`-wise independent
  hash-function laws.
* `Cslib.DataStructure.HashFamily.kWiseSpec`, `Cslib.DataStructure.HashFamily.whpKWiseSpec`: exact
  and high-probability `k`-wise independent hash-family specifications for arbitrary oblivious
  operation sequences.

## Main results

* `Cslib.DataStructure.HashFamily.evalOpsFromSeed_eq_of_afterCurrentEpoch_eq_none`,
  `Cslib.DataStructure.HashFamily.evalOpsFromSeed_eq_of_afterCurrentEpoch_eq_some`,
  `Cslib.DataStructure.HashFamily.evalOps_eq_of_afterCurrentEpoch_eq_none`,
  `Cslib.DataStructure.HashFamily.evalOps_eq_of_afterCurrentEpoch_eq_some`,
  `Cslib.DataStructure.HashFamily.evalOpsFromSeed_map_equiv`,
  `Cslib.DataStructure.HashFamily.evalOps_map_eval`: epoch decomposition and seed-transport
  equations for `evalOpsFromSeed` and `evalOps`.
* `Cslib.DataStructure.HashFamily.kWiseSpec_contract_iff_eq_idealTranscriptPMF`,
  `Cslib.DataStructure.HashFamily.whpKWiseSpec_contract_coupledWithin_idealTranscriptPMF`: recovery
  of exact/coupled `idealTranscriptPMF` laws on `BoundedEpochKeys k ops` sequences.
* `Cslib.DataStructure.HashFamily.kWiseSpec_contract_evalOps`: any finite-seed `k`-wise independent
  hash family satisfies `kWiseSpec` under uniform resampling on all `ops`.
* `Cslib.DataStructure.HashFamily.whpKWiseSpec_contract_evalOps_prod`,
  `Cslib.DataStructure.HashFamily.whpKWiseSpec_contract_evalOps_equiv`: any two-level hash family
  with a `(1 - δ)`-good top-seed event satisfies `whpKWiseSpec k U m δ` under uniform resampling on
  all `ops`.

## References

* [J. L. Carter, M. N. Wegman, *Universal classes of hash functions*][CarterWegman1979]
* [M. N. Wegman, J. L. Carter, *New hash functions and their use in authentication and set
  equality*][WegmanCarter1981]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5][Vadhan2012]
* [M. Mitzenmacher, E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017]
-/

public section

open scoped ENNReal NNReal Cslib.Probability.PMF
open Cslib.Probability Cslib.Probability.PMF MeasureTheory ProbabilityTheory

universe u v w

namespace Cslib.DataStructure.HashFamily

/-- Operations of a resamplable hash-family data structure over universe `Fin U`:
* `resample`: draw a fresh hash function from the family (starting a new resampling epoch);
* `eval u`: evaluate the current hash function at key `u : Fin U`. -/
inductive Op (U : ℕ) where
  | resample : Op U
  | eval (u : Fin U) : Op U
  deriving DecidableEq

/-- Observation type returned by each `Op U` for codomain `Fin m`:
`PUnit` for `.resample` and `Fin m` for `.eval u`. -/
abbrev Result {U : ℕ} (m : ℕ) : Op U → Type
  | .resample => PUnit
  | .eval _ => Fin m

/-- Input-output label pairing an `Op U` operation with its `Result m` observation. -/
abbrev Label (U m : ℕ) : Type := Sigma (@Result U m)

/-- The finite set of distinct keys queried in the current epoch of `ops` (before the first
`.resample` operation). -/
@[expose] def currentEpochKeys {U : ℕ} : List (Op U) → Finset (Fin U)
  | [] => ∅
  | .resample :: _ => ∅
  | .eval u :: rest => insert u (currentEpochKeys rest)

@[simp]
theorem currentEpochKeys_nil {U : ℕ} : currentEpochKeys ([] : List (Op U)) = ∅ := rfl

@[simp]
theorem currentEpochKeys_resample {U : ℕ} (rest : List (Op U)) :
    currentEpochKeys (.resample :: rest) = ∅ := rfl

@[simp]
theorem currentEpochKeys_eval {U : ℕ} (u : Fin U) (rest : List (Op U)) :
    currentEpochKeys (.eval u :: rest) = insert u (currentEpochKeys rest) := rfl

/-- The suffix of `ops` following the first `.resample` operation, or `none` if `ops` contains no
`.resample`. -/
@[expose] def afterCurrentEpoch {U : ℕ} : List (Op U) → Option (List (Op U))
  | [] => none
  | .resample :: rest => some rest
  | .eval _ :: rest => afterCurrentEpoch rest

@[simp]
theorem afterCurrentEpoch_nil {U : ℕ} : afterCurrentEpoch ([] : List (Op U)) = none := rfl

@[simp]
theorem afterCurrentEpoch_resample {U : ℕ} (rest : List (Op U)) :
    afterCurrentEpoch (.resample :: rest) = some rest := rfl

@[simp]
theorem afterCurrentEpoch_eval {U : ℕ} (u : Fin U) (rest : List (Op U)) :
    afterCurrentEpoch (.eval u :: rest) = afterCurrentEpoch rest := rfl

/-- When `afterCurrentEpoch ops = some rest`, `rest` is strictly shorter than `ops`. -/
theorem length_lt_of_afterCurrentEpoch_eq_some {U : ℕ} {ops rest : List (Op U)}
    (h : afterCurrentEpoch ops = some rest) : rest.length < ops.length := by
  induction ops with
  | nil => cases h
  | cons o _ ih =>
    cases o with
    | resample =>
      cases h
      exact Nat.lt_succ_self _
    | eval _ => exact Nat.lt_succ_of_lt (ih h)

/-- Number of `.resample` operations in `ops`. -/
@[expose] def resampleCount {U : ℕ} : List (Op U) → ℕ
  | [] => 0
  | .resample :: rest => 1 + resampleCount rest
  | .eval _ :: rest => resampleCount rest

/-- Total number of resampling epochs in `ops` (the initial epoch plus one for each `.resample`). -/
@[expose] def epochCount {U : ℕ} (ops : List (Op U)) : ℕ :=
  1 + resampleCount ops

@[simp]
theorem epochCount_pos {U : ℕ} (ops : List (Op U)) : 0 < epochCount ops := by
  simp [epochCount]

theorem resampleCount_eq_zero_of_afterCurrentEpoch_eq_none {U : ℕ} {ops : List (Op U)}
    (h : afterCurrentEpoch ops = none) : resampleCount ops = 0 := by
  induction ops with
  | nil => rfl
  | cons o _ ih =>
    cases o with
    | resample => cases h
    | eval _ => exact ih h

theorem resampleCount_eq_succ_of_afterCurrentEpoch_eq_some {U : ℕ} {ops rest : List (Op U)}
    (h : afterCurrentEpoch ops = some rest) : resampleCount ops = 1 + resampleCount rest := by
  induction ops with
  | nil => cases h
  | cons o _ ih =>
    cases o with
    | resample =>
      cases h
      rfl
    | eval _ => exact ih h

/-- Admissibility predicate asserting that every resampling epoch of `ops` queries at most `k`
distinct keys. -/
@[expose] def BoundedEpochKeys {U : ℕ} (k : ℕ) (ops : List (Op U)) : Prop :=
  (currentEpochKeys ops).card ≤ k ∧
    match _h : afterCurrentEpoch ops with
    | none => True
    | some rest => BoundedEpochKeys k rest
termination_by ops.length
decreasing_by exact length_lt_of_afterCurrentEpoch_eq_some _h

theorem BoundedEpochKeys.card_currentEpochKeys_le {U : ℕ} {k : ℕ} {ops : List (Op U)}
    (h : BoundedEpochKeys k ops) : (currentEpochKeys ops).card ≤ k := by
  rw [BoundedEpochKeys] at h
  exact h.1

theorem BoundedEpochKeys.of_afterCurrentEpoch_eq_some {U : ℕ} {k : ℕ}
    {ops rest : List (Op U)} (h : BoundedEpochKeys k ops)
    (hafter : afterCurrentEpoch ops = some rest) : BoundedEpochKeys k rest := by
  rw [BoundedEpochKeys, hafter] at h
  exact h.2

@[simp]
theorem boundedEpochKeys_nil {U : ℕ} (k : ℕ) : BoundedEpochKeys k ([] : List (Op U)) := by
  simp [BoundedEpochKeys]

/-- Deterministic transcript of the current epoch of `ops` (before the first `.resample`),
determined by the restriction `g : currentEpochKeys ops → Fin m` of the hash function to the keys
queried in that epoch. -/
@[expose] def currentEpochPrefixTranscript {U : ℕ} (m : ℕ) :
    (ops : List (Op U)) → (currentEpochKeys ops → Fin m) → List (Label U m)
  | [], _ => []
  | .resample :: _, _ => []
  | .eval u :: rest, g =>
    ⟨.eval u, g ⟨u, Finset.mem_insert_self u (currentEpochKeys rest)⟩⟩ ::
      currentEpochPrefixTranscript m rest
        (fun x => g ⟨x.val, Finset.mem_insert_of_mem x.property⟩)

/-- Ideal multi-epoch transcript distribution of a `k`-wise independent hash family with codomain
`Fin m`: in each epoch, the values on `currentEpochKeys ops` are drawn uniformly from
`currentEpochKeys ops → Fin m`, independently of all subsequent epochs. -/
@[expose] noncomputable def idealTranscriptPMF {U : ℕ} (m : ℕ) [NeZero m]
    (ops : List (Op U)) : PMF (List (Label U m)) :=
  let epochPMF :=
    (PMF.uniformOfFintype (currentEpochKeys ops → Fin m)).map
      (currentEpochPrefixTranscript m ops)
  match _h : afterCurrentEpoch ops with
  | none => epochPMF
  | some rest =>
    epochPMF.bind fun pref =>
      (idealTranscriptPMF m rest).map fun tailOut =>
        pref ++ (⟨.resample, PUnit.unit⟩ :: tailOut)
termination_by ops.length
decreasing_by exact length_lt_of_afterCurrentEpoch_eq_some _h

/-- Step-by-step evaluation of `ops : List (Op U)` starting from an active seed `θ : Seed`:
`.eval u` deterministically returns `eval θ u` without changing `θ`, while `.resample` draws a
fresh seed `θ' ← seedLaw` and continues with `θ'`. -/
@[expose] noncomputable def evalOpsFromSeed {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m) (θ : Seed) :
    List (Op U) → PMF (List (Label U m))
  | [] => PMF.pure []
  | .eval u :: rest =>
    (evalOpsFromSeed seedLaw eval θ rest).map (fun out => ⟨.eval u, eval θ u⟩ :: out)
  | .resample :: rest =>
    seedLaw.bind (fun θ' =>
      (evalOpsFromSeed seedLaw eval θ' rest).map (fun out => ⟨.resample, PUnit.unit⟩ :: out))

/-- Multi-epoch transcript distribution induced by drawing an initial seed `θ₀ ← seedLaw` and
executing `ops : List (Op U)` via `evalOpsFromSeed`. -/
@[expose] noncomputable def evalOps {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m)
    (ops : List (Op U)) : PMF (List (Label U m)) :=
  seedLaw.bind (fun θ₀ => evalOpsFromSeed seedLaw eval θ₀ ops)

/-- A distribution `ν : PMF (Fin U → Fin m)` over hash functions `Fin U → Fin m` is `k`-wise
independent when restricting a draw `f ← ν` to any key subset `T : Finset (Fin U)` of cardinality
`#T ≤ k` yields `PMF.uniformOfFintype (T → Fin m)`. -/
@[expose] def IsKWiseIndependentLaw (k U m : ℕ) [NeZero m] (ν : PMF (Fin U → Fin m)) : Prop :=
  ∀ T : Finset (Fin U), T.card ≤ k →
    ν.map (fun f => T.restrict f) = PMF.uniformOfFintype (T → Fin m)

/-- The uniform distribution over all functions `Fin U → Fin m` is `k`-wise independent for every
`k`. -/
theorem isKWiseIndependentLaw_uniformOfFintype (k U m : ℕ) [NeZero m] :
    IsKWiseIndependentLaw k U m (PMF.uniformOfFintype (Fin U → Fin m)) :=
  fun _ hT => uniformOfFintype_map_restrict_eq (Probability.isKWiseIndependentHash_id k) hT

/-- Pushing forward a uniform finite seed along a `k`-wise independent hash family
`eval : Seed → Fin U → Fin m` yields a `k`-wise independent function law. -/
theorem isKWiseIndependentLaw_map_eval {Seed : Type u} {k U m : ℕ}
    [Fintype Seed] [Nonempty Seed] [NeZero m] {eval : Seed → Fin U → Fin m}
    (hk : Probability.IsKWiseIndependentHash k eval) :
    IsKWiseIndependentLaw k U m ((PMF.uniformOfFintype Seed).map eval) := by
  intro T hT
  rw [PMF.map_comp]
  exact uniformOfFintype_map_restrict_eq hk hT

/-- Exact `k`-wise independent hash-family specification over universe `Fin U` and codomain
`Fin m`: accepts every oblivious operation sequence `ops` (with no `≤ k` per-epoch key cap) and
requires the output transcript distribution `μ` to equal `evalOps ν id ops` for some `k`-wise
independent function law `ν : PMF (Fin U → Fin m)`. This guarantees `TranscriptMatches`,
within-epoch consistency on repeated keys, cross-epoch independence across `.resample`, and exact
uniform marginals on every `≤ k`-key subset of each epoch. -/
abbrev kWiseSpec (k U m : ℕ) [NeZero m] : ObliviousSequenceSpec where
  Op := Op U
  Result := Result m
  ValidOpSeq _ := True
  Contract ops μ :=
    ∃ ν : PMF (Fin U → Fin m),
      IsKWiseIndependentLaw k U m ν ∧ μ = evalOps ν id ops

/-- High-probability `k`-wise independent hash-family specification with per-epoch failure bound
`δ : ℝ≥0∞`: accepts every oblivious operation sequence `ops` (with no `≤ k` per-epoch key cap) and
requires every supported transcript to match `ops` and `μ` to be coupled within
`(epochCount ops : ℝ≥0∞) * δ` of `evalOps ν id ops` for some `k`-wise independent function law
`ν : PMF (Fin U → Fin m)`.

Note that `Contract ops μ` gives a per-`ops` coupling bound rather than a single global `(1 - δ)`
good event shared simultaneously across multiple or adaptive sequences. -/
abbrev whpKWiseSpec (k U m : ℕ) [NeZero m] (δ : ℝ≥0∞) : ObliviousSequenceSpec where
  Op := Op U
  Result := Result m
  ValidOpSeq _ := True
  Contract ops μ :=
    (∀ out ∈ μ.support, TranscriptMatches ops out) ∧
    ∃ ν : PMF (Fin U → Fin m),
      IsKWiseIndependentLaw k U m ν ∧
      CoupledWithin μ (evalOps ν id ops) ((epochCount ops : ℝ≥0∞) * δ)

/-- Every transcript in the support of `evalOpsFromSeed` matches `ops`. -/
theorem transcriptMatches_of_mem_support_evalOpsFromSeed {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m) (θ : Seed) (ops : List (Op U)) :
    ∀ out ∈ (evalOpsFromSeed seedLaw eval θ ops).support, TranscriptMatches ops out := by
  induction ops generalizing θ with
  | nil =>
    intro out hout
    exact (PMF.mem_support_pure_iff _ _).mp hout ▸ rfl
  | cons o rest ih =>
    cases o with
    | eval u =>
      rw [evalOpsFromSeed, PMF.support_map, Set.forall_mem_image]
      intro tailOut htail
      exact (transcriptMatches_cons (.eval u) (eval θ u) rest tailOut).mpr (ih θ tailOut htail)
    | resample =>
      rw [evalOpsFromSeed, Cslib.Probability.PMF.forall_mem_support_bind]
      intro θ' _
      rw [PMF.support_map, Set.forall_mem_image]
      intro tailOut htail
      exact (transcriptMatches_cons .resample PUnit.unit rest tailOut).mpr (ih θ' tailOut htail)

/-- Every transcript in the support of `evalOps` matches `ops`. -/
theorem transcriptMatches_of_mem_support_evalOps {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m) (ops : List (Op U)) :
    ∀ out ∈ (evalOps seedLaw eval ops).support, TranscriptMatches ops out :=
  Cslib.Probability.PMF.forall_mem_support_bind.mpr fun θ₀ _ =>
    transcriptMatches_of_mem_support_evalOpsFromSeed seedLaw eval θ₀ ops

private theorem restrict_comp_inclusion {U m : ℕ} (f : Fin U → Fin m) (u : Fin U)
    (s : Finset (Fin U)) :
    (fun x : s => (insert u s).restrict f ⟨x.val, Finset.mem_insert_of_mem x.property⟩) =
      s.restrict f := rfl

/-- On a single-epoch sequence (`afterCurrentEpoch ops = none`), `evalOpsFromSeed` reduces to a
point mass on `currentEpochPrefixTranscript` applied to the restricted hash function
`(currentEpochKeys ops).restrict (eval θ)`. -/
theorem evalOpsFromSeed_eq_of_afterCurrentEpoch_eq_none {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m) (θ : Seed)
    {ops : List (Op U)} (hafter : afterCurrentEpoch ops = none) :
    evalOpsFromSeed seedLaw eval θ ops =
      PMF.pure (currentEpochPrefixTranscript m ops ((currentEpochKeys ops).restrict (eval θ))) := by
  induction ops with
  | nil => rfl
  | cons o rest ih =>
    cases o with
    | resample => cases hafter
    | eval u =>
      simp only [afterCurrentEpoch_eval] at hafter
      simp only [evalOpsFromSeed, ih hafter, _root_.PMF.pure_map, currentEpochPrefixTranscript,
        currentEpochKeys_eval, restrict_comp_inclusion]
      rfl

/-- When `afterCurrentEpoch ops = some rest`, `evalOpsFromSeed` decomposes into the
deterministic current-epoch prefix `currentEpochPrefixTranscript` followed by `.resample` and an
independent draw from `evalOps seedLaw eval rest`. -/
theorem evalOpsFromSeed_eq_of_afterCurrentEpoch_eq_some {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m) (θ : Seed)
    {ops rest : List (Op U)} (hafter : afterCurrentEpoch ops = some rest) :
    evalOpsFromSeed seedLaw eval θ ops =
      (evalOps seedLaw eval rest).map (fun tailOut =>
        currentEpochPrefixTranscript m ops ((currentEpochKeys ops).restrict (eval θ)) ++
          (⟨.resample, PUnit.unit⟩ :: tailOut)) := by
  induction ops with
  | nil => cases hafter
  | cons o tail ih =>
    cases o with
    | resample =>
      injection hafter with hEq
      subst hEq
      simp [evalOpsFromSeed, evalOps, currentEpochPrefixTranscript, PMF.map_bind]
    | eval u =>
      simp only [afterCurrentEpoch_eval] at hafter
      simp only [evalOpsFromSeed, ih hafter, PMF.map_comp, Function.comp_def,
        currentEpochPrefixTranscript, currentEpochKeys_eval, restrict_comp_inclusion,
        List.cons_append]
      rfl

/-- On a single-epoch sequence (`afterCurrentEpoch ops = none`), `evalOps` is the pushforward of
the restricted seed distribution `seedLaw.map (fun θ => (currentEpochKeys ops).restrict (eval θ))`
under `currentEpochPrefixTranscript m ops`. -/
theorem evalOps_eq_of_afterCurrentEpoch_eq_none {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m)
    {ops : List (Op U)} (hafter : afterCurrentEpoch ops = none) :
    evalOps seedLaw eval ops =
      (seedLaw.map (fun θ => (currentEpochKeys ops).restrict (eval θ))).map
        (currentEpochPrefixTranscript m ops) := by
  rw [PMF.map_comp]
  simp only [evalOps, evalOpsFromSeed_eq_of_afterCurrentEpoch_eq_none seedLaw eval _ hafter,
    Function.comp_def, _root_.PMF.map]

/-- When `afterCurrentEpoch ops = some rest`, `evalOps` decomposes into the current-epoch prefix
distribution bound to an independent tail draw `evalOps seedLaw eval rest`. -/
theorem evalOps_eq_of_afterCurrentEpoch_eq_some {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m)
    {ops rest : List (Op U)} (hafter : afterCurrentEpoch ops = some rest) :
    evalOps seedLaw eval ops =
      ((seedLaw.map (fun θ => (currentEpochKeys ops).restrict (eval θ))).map
        (currentEpochPrefixTranscript m ops)).bind (fun pref =>
          (evalOps seedLaw eval rest).map (fun tailOut =>
            pref ++ (⟨.resample, PUnit.unit⟩ :: tailOut))) := by
  simp only [evalOps, evalOpsFromSeed_eq_of_afterCurrentEpoch_eq_some seedLaw eval _ hafter,
    PMF.bind_map, Function.comp_def]

/-- Pushing forward `seedLaw` along `eval : Seed → Fin U → Fin m` turns `evalOpsFromSeed` into
function-space evaluation with `id`. -/
theorem evalOpsFromSeed_map_eval {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m) (θ : Seed) (ops : List (Op U)) :
    evalOpsFromSeed seedLaw eval θ ops =
      evalOpsFromSeed (seedLaw.map eval) id (eval θ) ops := by
  induction ops generalizing θ with
  | nil => rfl
  | cons o rest ih =>
    cases o with
    | eval _ => simp [evalOpsFromSeed, ih θ]
    | resample =>
      simp only [evalOpsFromSeed, PMF.bind_map, Function.comp_def]
      exact congrArg (seedLaw.bind ·) (funext fun θ' => by rw [ih θ'])

/-- Pushing forward `seedLaw` along `eval : Seed → Fin U → Fin m` turns `evalOps` into
function-space evaluation `evalOps (seedLaw.map eval) id ops`. -/
theorem evalOps_map_eval {Seed : Type u} {U m : ℕ}
    (seedLaw : PMF Seed) (eval : Seed → Fin U → Fin m) (ops : List (Op U)) :
    evalOps seedLaw eval ops = evalOps (seedLaw.map eval) id ops := by
  simp only [evalOps, PMF.bind_map, Function.comp_def]
  exact congrArg (seedLaw.bind ·) (funext fun θ₀ => evalOpsFromSeed_map_eval seedLaw eval θ₀ ops)

/-- On any sequence with at most `k` distinct keys per epoch (`BoundedEpochKeys k ops`),
`evalOps ν id ops` for any `k`-wise independent law `ν` coincides with
`idealTranscriptPMF m ops`. -/
theorem evalOps_eq_idealTranscriptPMF_of_isKWiseIndependentLaw {k U m : ℕ} [NeZero m]
    {ν : PMF (Fin U → Fin m)} (hν : IsKWiseIndependentLaw k U m ν)
    {ops : List (Op U)} (hv : BoundedEpochKeys k ops) :
    evalOps ν id ops = idealTranscriptPMF m ops := by
  have hrest_unif :
      ν.map (fun θ => (currentEpochKeys ops).restrict (id θ)) =
        PMF.uniformOfFintype (currentEpochKeys ops → Fin m) :=
    hν (currentEpochKeys ops) hv.card_currentEpochKeys_le
  rw [idealTranscriptPMF]
  cases hafter : afterCurrentEpoch ops with
  | none =>
    rw [evalOps_eq_of_afterCurrentEpoch_eq_none _ _ hafter, hrest_unif]
  | some rest =>
    have ih := evalOps_eq_idealTranscriptPMF_of_isKWiseIndependentLaw hν
      (hv.of_afterCurrentEpoch_eq_some hafter)
    rw [evalOps_eq_of_afterCurrentEpoch_eq_some _ _ hafter, hrest_unif, ih]
termination_by ops.length
decreasing_by exact length_lt_of_afterCurrentEpoch_eq_some hafter

/-- Every distribution satisfying `(kWiseSpec k U m).Contract ops` is supported on transcripts
matching `ops`. -/
theorem kWiseSpec_contract_transcriptMatches {k U m : ℕ} [NeZero m]
    {ops : List (Op U)} {μ : PMF (List (Label U m))}
    (hk : (kWiseSpec k U m).Contract ops μ) :
    ∀ out ∈ μ.support, TranscriptMatches ops out := by
  rcases hk with ⟨ν, _, rfl⟩
  exact transcriptMatches_of_mem_support_evalOps ν id ops

/-- On any sequence querying at most `k` distinct keys per epoch (`BoundedEpochKeys k ops`),
`(kWiseSpec k U m).Contract ops μ` is equivalent to `μ = idealTranscriptPMF m ops`. -/
theorem kWiseSpec_contract_iff_eq_idealTranscriptPMF {k U m : ℕ} [NeZero m]
    {ops : List (Op U)} (hv : BoundedEpochKeys k ops) {μ : PMF (List (Label U m))} :
    (kWiseSpec k U m).Contract ops μ ↔ μ = idealTranscriptPMF m ops := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ν, hν, rfl⟩
    exact evalOps_eq_idealTranscriptPMF_of_isKWiseIndependentLaw hν hv
  · rintro rfl
    exact ⟨PMF.uniformOfFintype (Fin U → Fin m), isKWiseIndependentLaw_uniformOfFintype k U m,
      (evalOps_eq_idealTranscriptPMF_of_isKWiseIndependentLaw
        (isKWiseIndependentLaw_uniformOfFintype k U m) hv).symm⟩

/-- On any sequence querying at most `k` distinct keys per epoch (`BoundedEpochKeys k ops`),
`(whpKWiseSpec k U m δ).Contract ops μ` implies `CoupledWithin μ (idealTranscriptPMF m ops)` within
`(epochCount ops : ℝ≥0∞) * δ`. -/
theorem whpKWiseSpec_contract_coupledWithin_idealTranscriptPMF {k U m : ℕ} [NeZero m]
    {δ : ℝ≥0∞} {ops : List (Op U)} (hv : BoundedEpochKeys k ops) {μ : PMF (List (Label U m))}
    (h : (whpKWiseSpec k U m δ).Contract ops μ) :
    CoupledWithin μ (idealTranscriptPMF m ops) ((epochCount ops : ℝ≥0∞) * δ) := by
  rcases h with ⟨_, ν, hν, hcoupled⟩
  rwa [evalOps_eq_idealTranscriptPMF_of_isKWiseIndependentLaw hν hv] at hcoupled

/-- **Fundamental bridge theorem for exact `k`-wise independent hash families**:
if `eval : Seed → Fin U → Fin m` satisfies `IsKWiseIndependentHash k eval`, then on every oblivious
operation sequence `ops` (with arbitrarily many distinct keys per epoch),
`evalOps (PMF.uniformOfFintype Seed) eval ops` satisfies `(kWiseSpec k U m).Contract ops`. -/
theorem kWiseSpec_contract_evalOps {Seed : Type u} {k U m : ℕ}
    [Fintype Seed] [Nonempty Seed] [NeZero m] {eval : Seed → Fin U → Fin m}
    (hk : Probability.IsKWiseIndependentHash k eval)
    (ops : List (Op U)) :
    (kWiseSpec k U m).Contract ops
      (evalOps (PMF.uniformOfFintype Seed) eval ops) :=
  ⟨(PMF.uniformOfFintype Seed).map eval, isKWiseIndependentLaw_map_eval hk,
    evalOps_map_eval _ _ _⟩

/-- Every distribution satisfying `(kWiseSpec k U m).Contract ops` also satisfies
`(whpKWiseSpec k U m δ).Contract ops` for any `δ : ℝ≥0∞`. -/
theorem whpKWiseSpec_contract_of_kWiseSpec {k U m : ℕ} [NeZero m] (δ : ℝ≥0∞)
    {ops : List (Op U)} {μ : PMF (List (Label U m))}
    (hk : (kWiseSpec k U m).Contract ops μ) :
    (whpKWiseSpec k U m δ).Contract ops μ := by
  rcases hk with ⟨ν, hν, rfl⟩
  exact ⟨transcriptMatches_of_mem_support_evalOps ν id ops, ν, hν,
    (CoupledWithin.refl _).mono (by simp)⟩

private theorem coupledWithin_evalOps_id {U m : ℕ}
    {ν₁ ν₂ : PMF (Fin U → Fin m)} {δ : ℝ≥0∞}
    (h : CoupledWithin ν₁ ν₂ δ) (ops : List (Op U)) :
    CoupledWithin (evalOps ν₁ id ops) (evalOps ν₂ id ops)
      ((epochCount ops : ℝ≥0∞) * δ) := by
  have hepoch :
      CoupledWithin
        ((ν₁.map (fun f => (currentEpochKeys ops).restrict f)).map
          (currentEpochPrefixTranscript m ops))
        ((ν₂.map (fun f => (currentEpochKeys ops).restrict f)).map
          (currentEpochPrefixTranscript m ops)) δ :=
    (h.map (fun f => (currentEpochKeys ops).restrict f)).map (currentEpochPrefixTranscript m ops)
  cases hafter : afterCurrentEpoch ops with
  | none =>
    rw [evalOps_eq_of_afterCurrentEpoch_eq_none _ _ hafter,
      evalOps_eq_of_afterCurrentEpoch_eq_none _ _ hafter]
    simpa [epochCount, resampleCount_eq_zero_of_afterCurrentEpoch_eq_none hafter] using hepoch
  | some rest =>
    have hepoch_cnt : (epochCount ops : ℝ≥0∞) * δ = δ + (epochCount rest : ℝ≥0∞) * δ := by
      simp only [epochCount, resampleCount_eq_succ_of_afterCurrentEpoch_eq_some hafter]
      push_cast; ring
    rw [evalOps_eq_of_afterCurrentEpoch_eq_some _ _ hafter,
      evalOps_eq_of_afterCurrentEpoch_eq_some _ _ hafter, hepoch_cnt]
    exact hepoch.map₂ (coupledWithin_evalOps_id h rest)
      fun pref tailOut => pref ++ (⟨.resample, PUnit.unit⟩ :: tailOut)
termination_by ops.length
decreasing_by exact length_lt_of_afterCurrentEpoch_eq_some hafter

private theorem coupledWithin_bind_eq_on {α : Type u} {β : Type v}
    (p : PMF α) (f g : α → PMF β) (good : Set α)
    (hgood : ∀ a ∈ good, f a = g a) :
    CoupledWithin (p.bind f) (p.bind g) (p.toOuterMeasure goodᶜ) :=
  CloseTo.coupledWithin fun event => by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ good
    · simp [ha, hgood a ha]
    · have hmem : a ∈ goodᶜ := ha
      rw [Set.indicator_of_mem hmem]
      calc p a * (f a).toOuterMeasure event
          ≤ p a * 1 := by gcongr; exact PMF.toOuterMeasure_le_one _ _
        _ ≤ p a * (g a).toOuterMeasure event + p a := by
          rw [mul_one]
          exact le_add_self

/-- **Fundamental bridge theorem for two-level high-probability `k`-wise hash families**:
if `eval : TopSeed → BotSeed → Fin U → Fin m` is `k`-wise independent over the full universe
`Fin U` on every good top seed `α ∈ GoodTop` (independently of `ops`), then under uniform
resampling on `TopSeed × BotSeed`, every oblivious sequence `ops` satisfies
`(whpKWiseSpec k U m δ).Contract ops` with bad-seed measure
`δ = (#(Finset.univ \ GoodTop) : ℝ≥0∞) / Fintype.card TopSeed`. -/
theorem whpKWiseSpec_contract_evalOps_prod {TopSeed : Type u} {BotSeed : Type v}
    {k U m : ℕ} [Fintype TopSeed] [Nonempty TopSeed] [DecidableEq TopSeed]
    [Fintype BotSeed] [Nonempty BotSeed]
    [NeZero m] (eval : TopSeed → BotSeed → Fin U → Fin m)
    (GoodTop : Finset TopSeed)
    (hgood : ∀ α ∈ GoodTop, Probability.IsKWiseIndependentHash k (eval α))
    (ops : List (Op U)) :
    (whpKWiseSpec k U m
      (((Finset.univ \ GoodTop).card : ℝ≥0∞) / Fintype.card TopSeed)).Contract ops
      (evalOps (PMF.uniformOfFintype (TopSeed × BotSeed)) (fun p => eval p.1 p.2) ops) := by
  let ν_ideal : PMF (Fin U → Fin m) :=
    (PMF.uniformOfFintype TopSeed).bind fun α =>
      if α ∈ GoodTop then (PMF.uniformOfFintype BotSeed).map (eval α)
      else PMF.uniformOfFintype (Fin U → Fin m)
  have hν_kwise : IsKWiseIndependentLaw k U m ν_ideal := by
    intro T hT
    dsimp only [ν_ideal]
    rw [PMF.map_bind]
    have hconst :
        (fun α : TopSeed =>
          (if α ∈ GoodTop then (PMF.uniformOfFintype BotSeed).map (eval α)
           else PMF.uniformOfFintype (Fin U → Fin m)).map (fun f => T.restrict f)) =
          fun _ => PMF.uniformOfFintype (T → Fin m) := by
      funext α
      by_cases hα : α ∈ GoodTop
      · simp only [hα, ↓reduceIte, PMF.map_comp]
        exact uniformOfFintype_map_restrict_eq (hgood α hα) hT
      · simp only [hα, ↓reduceIte]
        exact isKWiseIndependentLaw_uniformOfFintype k U m T hT
    rw [hconst, PMF.bind_const]
  have hprod :
      (PMF.uniformOfFintype (TopSeed × BotSeed)).map (fun p => eval p.1 p.2) =
        (PMF.uniformOfFintype TopSeed).bind fun α =>
          (PMF.uniformOfFintype BotSeed).map (eval α) := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    refine congrArg ((PMF.uniformOfFintype TopSeed).bind ·) (funext fun α => ?_)
    simp [PMF.map_comp, Function.comp_def]
  have hcompl :
      (PMF.uniformOfFintype TopSeed).toOuterMeasure (GoodTop : Set TopSeed)ᶜ =
        ((Finset.univ \ GoodTop).card : ℝ≥0∞) / Fintype.card TopSeed := by
    have hset : ((GoodTop : Set TopSeed)ᶜ : Set TopSeed) =
        ((Finset.univ \ GoodTop : Finset TopSeed) : Set TopSeed) := by
      ext a
      simp
    rw [hset, PMF.toOuterMeasure_apply_finset]
    simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
  have hsingle :
      CoupledWithin
        ((PMF.uniformOfFintype (TopSeed × BotSeed)).map (fun p => eval p.1 p.2))
        ν_ideal
        (((Finset.univ \ GoodTop).card : ℝ≥0∞) / Fintype.card TopSeed) := by
    rw [hprod, ← hcompl]
    exact coupledWithin_bind_eq_on (PMF.uniformOfFintype TopSeed)
      (fun α => (PMF.uniformOfFintype BotSeed).map (eval α))
      (fun α => if α ∈ GoodTop then (PMF.uniformOfFintype BotSeed).map (eval α)
        else PMF.uniformOfFintype (Fin U → Fin m))
      (GoodTop : Set TopSeed)
      (fun α hα => by simp [Finset.mem_coe.mp hα])
  refine ⟨transcriptMatches_of_mem_support_evalOps _ _ ops, ν_ideal, hν_kwise, ?_⟩
  rw [evalOps_map_eval]
  exact coupledWithin_evalOps_id hsingle ops

/-- Relabelling the seed type along an equivalence `e : Seed₁ ≃ Seed₂` transports
`evalOpsFromSeed` by pushing forward `seedLaw` along `e` and pulling back `eval` along `e.symm`. -/
theorem evalOpsFromSeed_map_equiv {Seed₁ : Type u} {Seed₂ : Type v} {U m : ℕ}
    (seedLaw : PMF Seed₁) (eval : Seed₁ → Fin U → Fin m)
    (e : Seed₁ ≃ Seed₂) (θ : Seed₁) (ops : List (Op U)) :
    evalOpsFromSeed seedLaw eval θ ops =
      evalOpsFromSeed (seedLaw.map e) (fun s => eval (e.symm s)) (e θ) ops := by
  induction ops generalizing θ with
  | nil => rfl
  | cons o rest ih =>
    cases o with
    | eval _ => simp [evalOpsFromSeed, ih θ]
    | resample =>
      simp only [evalOpsFromSeed, PMF.bind_map, Function.comp_def]
      exact congrArg (seedLaw.bind ·) (funext fun θ' => by rw [ih θ'])

/-- Transport `whpKWiseSpec_contract_evalOps_prod` along a seed equivalence
`e : Seed ≃ (TopSeed × BotSeed)`. -/
theorem whpKWiseSpec_contract_evalOps_equiv {Seed : Type w}
    {TopSeed : Type u} {BotSeed : Type v}
    {k U m : ℕ} [Fintype Seed] [Nonempty Seed]
    [Fintype TopSeed] [Nonempty TopSeed] [DecidableEq TopSeed]
    [Fintype BotSeed] [Nonempty BotSeed]
    [NeZero m] (eval : Seed → Fin U → Fin m)
    (e : Seed ≃ (TopSeed × BotSeed))
    (GoodTop : Finset TopSeed)
    (hgood : ∀ α ∈ GoodTop, Probability.IsKWiseIndependentHash k (fun β => eval (e.symm (α, β))))
    (ops : List (Op U)) :
    (whpKWiseSpec k U m
      (((Finset.univ \ GoodTop).card : ℝ≥0∞) / Fintype.card TopSeed)).Contract ops
      (evalOps (PMF.uniformOfFintype Seed) eval ops) := by
  have heq : evalOps (PMF.uniformOfFintype Seed) eval ops =
      evalOps (PMF.uniformOfFintype (TopSeed × BotSeed)) (fun p => eval (e.symm p)) ops := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, evalOps, evalOps, PMF.bind_map]
    exact congrArg ((PMF.uniformOfFintype Seed).bind ·)
      (funext fun θ₀ => evalOpsFromSeed_map_equiv _ _ e θ₀ ops)
  rw [heq]
  exact whpKWiseSpec_contract_evalOps_prod (fun α β => eval (e.symm (α, β)))
    GoodTop hgood ops

end Cslib.DataStructure.HashFamily
