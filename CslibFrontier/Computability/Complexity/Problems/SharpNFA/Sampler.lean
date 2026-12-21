/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Languages.Probabilistic.Rational
public import Mathlib.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.SuppCases

/-!
# A capped word-counting sampler for binary automata

A layer retains sample lists and thinning rates for each state. A word extension is assigned to
its first eligible predecessor before the normalization draw, so its two distinct extensions do
not share that draw. This modifies Algorithms 2 and 4 of [MeelDeColnet2025, pp. 9–10].
The module supplies exposed executable `ProbComp` models for the global-cap and per-replica clipped
samplers together with the two-candidate product law, bounded-count rate update, single-state
support invariant, and guard / length-zero equations. Median-of-repetitions amplification,
approximation guarantees, and Word RAM machine-time bounds remain open and are tracked in
cslib-frontier #9669.

## Main definitions

* `Cslib.Complexity.SharpNFA.SamplerParameters`: replica, batch, and sample-cap parameters.
* `Cslib.Complexity.SharpNFA.StateSamples`: per-state thinning rate and replica word lists.
* `Cslib.Complexity.SharpNFA.median`: upper median of a list under a linear order.
* `Cslib.Complexity.SharpNFA.candidates`: eligible single-bit extensions assigned to their first
  witnessing predecessor.
* `Cslib.Complexity.SharpNFA.normalize`: independent per-extension rational thinning in `ProbComp`.
* `Cslib.Complexity.SharpNFA.rateOfCount`, `Cslib.Complexity.SharpNFA.batchTotals`,
  `Cslib.Complexity.SharpNFA.rateOfSamples`: median-based rate update from batch totals.
* `Cslib.Complexity.SharpNFA.sampleState`: single-state normalization, rate update, and thinning
  step.
* `Cslib.Complexity.SharpNFA.initialSamples`, `Cslib.Complexity.SharpNFA.sampleLayer`,
  `Cslib.Complexity.SharpNFA.runCore`: globally capped `ProbComp` estimator and its layer step.
* `Cslib.Complexity.SharpNFA.clippedLayer`, `Cslib.Complexity.SharpNFA.runClippedCore`,
  `Cslib.Complexity.SharpNFA.clippedParameters`: per-replica clipped variant and finite-history
  parameter schedule.

## Main results

* `Cslib.Complexity.SharpNFA.normalize_two`: two extensions are retained with the product of their
  individual `ProbComp.bernoulliRat` probabilities.
* `Cslib.Complexity.SharpNFA.rateOfSamples_has_bounded_count`: bounded replica sizes restrict the
  next rate to at most `batchSize * bound + 1` values for a fixed predecessor rate.
* `Cslib.Complexity.SharpNFA.mem_support_sampleState`: every outcome of `sampleState` preserves
  replica count, keeps inactive replicas empty, retains only words reaching the target state, and
  produces a rate bounded by `1` and every incoming predecessor's rate.

## References

* [MeelDeColnet2025] Kuldeep S. Meel and Alexis de Colnet, *Towards Practical FPRAS for #NFA:
  Exploiting the Power of Dependence*, PACMMOD 3(2), 2025.
-/

public section

namespace Cslib.Complexity.SharpNFA

/-- Per-run sample and median parameters. -/
structure SamplerParameters where
  /-- Number of replicas per batch. -/
  batchSize : ℕ
  /-- Number of batches. -/
  batches : ℕ
  /-- Cumulative sample limit. The clipped core applies this separately to each replica. -/
  sampleCap : ℕ

/-- Per-state thinning rate and stored word lists across all replicas. -/
structure StateSamples where
  /-- Current thinning rate for the state. -/
  rate : ℚ
  /-- Stored sample word lists indexed by replica. -/
  replicas : Array (List (List Bool))

/-- Upper median of a list under a linear order, returning `fallback` on the empty list. -/
@[expose] def median {α : Type} [LinearOrder α] (fallback : α) (values : List α) : α :=
  (values.mergeSort (fun a b => decide (a ≤ b)))[values.length / 2]?.getD fallback

/-- Eligible single-bit extensions into state `j` from replica `r` of layer `prev`, keeping only
extensions whose first witnessing predecessor is the source state. -/
@[expose] def candidates (x : Instance) (j : Fin x.states) (prev : Array StateSamples)
    (r : ℕ) : List ((List Bool) × ℚ) :=
  (List.finRange x.states).flatMap fun i =>
    let source := prev[i.val]?.getD ⟨1, #[]⟩
    (source.replicas[r]?.getD []).flatMap fun w =>
      [false, true].filterMap fun b =>
        if x.predecessor (x.reachable w) b j == some i then
          some (w ++ [b], source.rate)
        else none

/-- Every candidate extension for state `j` reaches `j` in the automaton. -/
theorem reachable_of_mem_candidates {x : Instance} {j : Fin x.states}
    {prev : Array StateSamples} {r : ℕ} {w : List Bool} {p : ℚ}
    (hc : (w, p) ∈ candidates x j prev r) : x.reachable w j = true := by
  simp only [candidates, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hc
  obtain ⟨i, u, _, b, _, hpred⟩ := hc
  split at hpred
  · rename_i heq
    have hpred' : x.predecessor (x.reachable u) b j = some i := beq_iff_eq.mp heq
    cases hpred
    rw [Instance.reachable_append, hpred']
    rfl
  · cases hpred

/-- Retain each eligible extension with a fresh rational coin of rate `rho / prior`
clamped to the unit interval. -/
@[expose] def normalize (rho : ℚ) (extensions : List (List Bool × ℚ)) :
    ProbComp (List (List Bool)) :=
  extensions.filterMapM fun (w, prior) => do
    let keep ← ProbComp.bernoulliRat (rho / prior)
    pure (if keep then some w else none)

/-- Every word retained by `normalize rho extensions` comes from `extensions`. -/
theorem mem_of_mem_support_normalize {rho : ℚ} {extensions : List (List Bool × ℚ)}
    {ws : List (List Bool)} (hws : ws ∈ (ProbComp.eval (normalize rho extensions)).support)
    {w : List Bool} (hw : w ∈ ws) : ∃ p, (w, p) ∈ extensions := by
  induction extensions generalizing ws with
  | nil =>
    rw [normalize, List.filterMapM_nil] at hws
    supp_cases hws
    cases hw
  | cons hd tl ih =>
    rcases hd with ⟨w0, p0⟩
    rw [normalize, List.filterMapM_cons] at hws
    supp_cases hws with ⟨opt, ⟨keep, _, rfl⟩, hws⟩
    cases keep with
    | false =>
      obtain ⟨p, hp⟩ := ih hws hw
      exact ⟨p, List.mem_cons_of_mem _ hp⟩
    | true =>
      supp_cases hws with ⟨rest, hrest, rfl⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨p0, List.mem_cons_self⟩
      · obtain ⟨p, hp⟩ := ih hrest hw'
        exact ⟨p, List.mem_cons_of_mem _ hp⟩

/-- On two candidates, the probability of retaining both is the product of their individual
coin probabilities. In particular, two extensions of one prefix use separate draws. -/
theorem normalize_two (rho p p' : ℚ) (w w' : List Bool) :
    ProbComp.evalRat (normalize rho [(w, p), (w', p')]) [w, w'] =
      ProbComp.evalRat (ProbComp.bernoulliRat (rho / p)) true *
        ProbComp.evalRat (ProbComp.bernoulliRat (rho / p')) true := by
  have h : normalize rho [(w, p), (w', p')] = (do
      let a ← ProbComp.bernoulliRat (rho / p)
      let b ← ProbComp.bernoulliRat (rho / p')
      pure ((if a then [w] else []) ++ (if b then [w'] else []))) := by
    simp only [normalize, List.filterMapM, List.filterMapM.loop, bind_assoc, pure_bind]
    refine congrArg (ProbComp.bernoulliRat (rho / p) >>= ·) (funext fun a => ?_)
    cases a <;>
      exact congrArg (ProbComp.bernoulliRat (rho / p') >>= ·) (funext fun b => by cases b <;> rfl)
  rw [h, ProbComp.evalRat_bind, Fintype.sum_bool]
  simp [ProbComp.evalRat_map]

/-- The median count determines the next rate once the predecessor rates have been fixed.
A zero median leaves the rate at the minimum predecessor rate. -/
@[expose] def rateOfCount (rho : ℚ) (batchSize middle : ℕ) : ℚ :=
  if middle = 0 then rho else min rho (rho * batchSize / middle)

/-- Sum `size` over the `params.batchSize` replicas in each of the `params.batches` batches. -/
@[expose] def batchTotals (params : SamplerParameters) (size : ℕ → ℕ) : List ℕ :=
  (List.range params.batches).map fun b =>
    (List.range params.batchSize).foldl (fun acc r => acc + size (b * params.batchSize + r)) 0

/-- Estimate the next rate using the median of the integer totals of the replica batches. -/
@[expose] def rateOfSamples (params : SamplerParameters) (rho : ℚ) (size : ℕ → ℕ) : ℚ :=
  rateOfCount rho params.batchSize (median 0 (batchTotals params size))

/-- The updated rate never exceeds the incoming predecessor rate `rho`. -/
theorem rateOfSamples_le (params : SamplerParameters) (rho : ℚ) (size : ℕ → ℕ) :
    rateOfSamples params rho size ≤ rho := by
  unfold rateOfSamples rateOfCount
  split_ifs <;> simp

/-- Bounded-size replicas give at most `batchSize * bound + 1` possible next rates for a
fixed predecessor rate, since the only new input to the update is a bounded integer. -/
theorem rateOfSamples_has_bounded_count (params : SamplerParameters) (rho : ℚ)
    {size : ℕ → ℕ} {bound : ℕ} (hsize : ∀ i, size i ≤ bound) :
    ∃ middle : Fin (params.batchSize * bound + 1),
      rateOfSamples params rho size = rateOfCount rho params.batchSize middle := by
  have foldBound (b : ℕ) (xs : List ℕ) (acc : ℕ) :
      xs.foldl (fun a r => a + size (b * params.batchSize + r)) acc ≤
        acc + xs.length * bound := by
    induction xs generalizing acc with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hr := hsize (b * params.batchSize + r)
      have hi := ih (acc + size (b * params.batchSize + r))
      omega
  let totals := batchTotals params size
  have htotal : ∀ i ∈ totals, i ≤ params.batchSize * bound := by
    intro i hi
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    simpa only [Nat.zero_add, List.length_range] using foldBound b (List.range params.batchSize) 0
  have hmedian : median 0 totals ≤ params.batchSize * bound := by
    unfold median
    cases h : (totals.mergeSort fun a b => decide (a ≤ b))[totals.length / 2]? with
    | none => exact Nat.zero_le _
    | some i =>
      have hm := List.mem_of_getElem? h
      exact htotal _ ((List.mergeSort_perm _ _).mem_iff.mp hm)
  exact ⟨⟨median 0 totals, Nat.lt_succ_of_le hmedian⟩, rfl⟩

/-- Sample the next thinning rate and thinned replica word lists for state `j` from the previous
layer `prev`, skipping inactive replicas. -/
@[expose] def sampleState (x : Instance) (params : SamplerParameters) (prev : Array StateSamples)
    (j : Fin x.states) (active : ℕ → Bool := fun _ => true) : ProbComp StateSamples := do
  let rho := (List.finRange x.states).foldl (fun rate i =>
    if x.transition i false j || x.transition i true j then
      min rate (prev[i.val]?.getD ⟨1, #[]⟩).rate else rate) 1
  let staged ← (List.range (params.batchSize * params.batches)).toArray.mapM fun r =>
    if active r then normalize rho (candidates x j prev r) else pure []
  let rate := rateOfSamples params rho fun r => (staged[r]?.getD []).length
  let samples ← staged.mapM fun batch => normalize rate (batch.map (·, rho))
  pure ⟨rate, samples⟩

/-- Every outcome of `sampleState` has `params.batchSize * params.batches` replicas, leaves
inactive replicas empty, keeps only words reaching `j`, and chooses a thinning rate bounded by
`1` and by every incoming predecessor's rate. -/
theorem mem_support_sampleState {x : Instance} {params : SamplerParameters}
    {prev : Array StateSamples} {j : Fin x.states} {active : ℕ → Bool} {s : StateSamples}
    (hs : s ∈ (ProbComp.eval (sampleState x params prev j active)).support) :
    s.replicas.size = params.batchSize * params.batches ∧
      (∀ r : ℕ, active r = false → s.replicas[r]?.getD [] = []) ∧
      (∀ r : ℕ, ∀ w ∈ s.replicas[r]?.getD [], x.reachable w j = true) ∧
      s.rate ≤ 1 ∧
      (∀ i : Fin x.states, (x.transition i false j || x.transition i true j) = true →
        s.rate ≤ (prev[i.val]?.getD ⟨1, #[]⟩).rate) := by
  let step (rate : ℚ) (i : Fin x.states) : ℚ :=
    if x.transition i false j || x.transition i true j then
      min rate (prev[i.val]?.getD ⟨1, #[]⟩).rate
    else rate
  have fold_le (xs : List (Fin x.states)) (acc : ℚ) :
      xs.foldl step acc ≤ acc ∧
        ∀ i ∈ xs, (x.transition i false j || x.transition i true j) = true →
          xs.foldl step acc ≤ (prev[i.val]?.getD ⟨1, #[]⟩).rate := by
    induction xs generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      simp only [List.foldl_cons, step]
      split_ifs with htr
      · obtain ⟨h1, h2⟩ := ih (min acc (prev[hd.val]?.getD ⟨1, #[]⟩).rate)
        exact ⟨h1.trans (min_le_left _ _), fun i hi hti => (List.mem_cons.mp hi).elim
          (fun h => h ▸ h1.trans (min_le_right _ _)) (fun hi' => h2 i hi' hti)⟩
      · obtain ⟨h1, h2⟩ := ih acc
        exact ⟨h1, fun i hi hti => (List.mem_cons.mp hi).elim
          (fun h => absurd (h ▸ hti) htr) (fun hi' => h2 i hi' hti)⟩
  obtain ⟨hrho1, hrho2⟩ := fold_le (List.finRange x.states) 1
  dsimp only [sampleState] at hs
  rw [List.mapM_toArray] at hs
  supp_cases hs with ⟨_, ⟨stagedList, hstaged, rfl⟩, _, hsamples, rfl⟩
  rw [show stagedList.toArray.mapM _ =
      List.toArray <$> stagedList.mapM _ from List.mapM_toArray] at hsamples
  supp_cases hsamples with ⟨sampleList, hsampleList, rfl⟩
  rw [ProbComp.support_eval, OracleComp.mem_supportWith_mapM_iff] at hstaged hsampleList
  have hlen1 : stagedList.length = params.batchSize * params.batches := by
    simpa [List.length_range] using hstaged.length_eq.symm
  have hlen2 : sampleList.length = params.batchSize * params.batches :=
    hsampleList.length_eq.symm.trans hlen1
  have hrate_le := rateOfSamples_le params ((List.finRange x.states).foldl step 1)
    fun r => (stagedList.toArray[r]?.getD []).length
  have hmem (r : ℕ) (w : List Bool) (hw : w ∈ sampleList.toArray[r]?.getD []) :
      active r = true ∧ x.reachable w j = true := by
    by_cases hr : r < params.batchSize * params.batches
    · rw [Array.getElem?_eq_getElem (by simpa using hlen2 ▸ hr), Option.getD_some] at hw
      have hsm := (ProbComp.support_eval _).symm.subset
        (hsampleList.get (hlen1 ▸ hr) (hlen2 ▸ hr))
      obtain ⟨_, hp⟩ := mem_of_mem_support_normalize hsm hw
      obtain ⟨_, hw1, rfl, -⟩ := List.mem_map.mp hp
      have hst := (ProbComp.support_eval _).symm.subset
        (hstaged.get (by simpa using hr) (hlen1 ▸ hr))
      rw [show (List.range (params.batchSize * params.batches)).get ⟨r, by simpa using hr⟩ = r from
        List.getElem_range _] at hst
      split_ifs at hst with hact
      · obtain ⟨p, hp'⟩ := mem_of_mem_support_normalize hst hw1
        exact ⟨hact, reachable_of_mem_candidates hp'⟩
      · supp_cases hst
        exact nomatch (hst ▸ hw1)
    · simp [List.getElem?_eq_none (by omega : sampleList.length ≤ r)] at hw
  exact ⟨by simpa using hlen2,
    fun r hact => List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
      simpa [hact] using (hmem r w hw).1,
    fun r w hw => (hmem r w hw).2,
    hrate_le.trans hrho1,
    fun i hi => hrate_le.trans (hrho2 i (List.mem_finRange i) hi)⟩

/-- Layer-0 state samples placing the empty word in every replica of `x.start`. -/
@[expose] def initialSamples (x : Instance) (count : ℕ) : Array StateSamples :=
  (List.finRange x.states).toArray.map fun i =>
    if i = x.start then ⟨1, Array.replicate count [[]]⟩
    else ⟨1, Array.replicate count []⟩

/-- Advance one layer of the globally capped sampler, returning `none` if the cumulative sample
count reaches `params.sampleCap`. -/
@[expose] def sampleLayer (x : Instance) (params : SamplerParameters)
    (prev : Array StateSamples) (total : ℕ) : ProbComp (Option (Array StateSamples × ℕ)) :=
  (List.finRange x.states).foldlM (fun result j =>
    match result with
    | none => pure none
    | some (acc, oldSize) => do
      let next ← sampleState x params prev j
      let size := next.replicas.foldl (fun s ws => s + ws.length) oldSize
      pure (if size ≥ params.sampleCap then none else some (acc.push next, size)))
    (some (#[], total))

/-- One capped execution of the estimator with independent draws for distinct extensions.
A cap breach or an empty accepted slice returns zero. -/
@[expose] def runCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  let count := params.batchSize * params.batches
  if count ≥ params.sampleCap || !x.reachableAtLength x.length x.accept then return 0
  let last ← (List.range x.length).foldlM (fun state _ =>
    match state with
    | none => pure none
    | some (prev, size) => sampleLayer x params prev size) (some (initialSamples x count, count))
  return match last with
  | none => 0
  | some (rows, _) => (rows[x.accept.val]?.getD ⟨1, #[]⟩).rate⁻¹

/-- `runCore` returns `pure 0` when the initial replica count already reaches `params.sampleCap`
or when no word of length `x.length` reaches `x.accept`. -/
theorem runCore_eq_pure_zero {x : Instance} {params : SamplerParameters}
    (h : params.sampleCap ≤ params.batchSize * params.batches ∨
      x.reachableAtLength x.length x.accept = false) :
    runCore x params = pure 0 := by
  have hcond : (decide (params.batchSize * params.batches ≥ params.sampleCap) ||
      !x.reachableAtLength x.length x.accept) = true := by
    rcases h with h | h <;> simp [h]
  simp [runCore, hcond]

/-- At length zero, `runCore` returns the exact `acceptedWordCount` whenever the initial replica
count stays below `params.sampleCap`. -/
theorem runCore_length_zero {x : Instance} {params : SamplerParameters}
    (hlen : x.length = 0) (hcap : params.batchSize * params.batches < params.sampleCap) :
    runCore x params = pure (acceptedWordCount x : ℚ) := by
  rcases x with ⟨states, length, start, accept, transition⟩
  cases hlen
  by_cases hsa : start = accept
  · subst hsa
    simp [acceptedWordCount, Instance.reachable, runCore, initialSamples,
      Instance.reachableAtLength, Nat.not_le.mpr hcap]
  · rw [show acceptedWordCount ⟨states, 0, start, accept, transition⟩ = 0 by
      simp [acceptedWordCount, Instance.reachable, hsa], Nat.cast_zero]
    exact runCore_eq_pure_zero (Or.inr (by simp [Instance.reachableAtLength, hsa]))

/-- Advance one layer of the per-replica clipped sampler, permanently discarding any replica whose
cumulative sample count reaches `params.sampleCap`. -/
@[expose] def clippedLayer (x : Instance) (params : SamplerParameters)
    (prev : Array StateSamples) (used : Array ℕ) : ProbComp (Array StateSamples × Array ℕ) :=
  (List.finRange x.states).foldlM (fun (rows, totals) j => do
    let active := fun r => decide (totals[r]?.getD params.sampleCap < params.sampleCap)
    let next ← sampleState x params prev j active
    let kept := next.replicas.mapIdx fun r ws =>
      let prevUsed := totals[r]?.getD params.sampleCap
      if prevUsed + ws.length < params.sampleCap then
        (ws, prevUsed + ws.length)
      else ([], params.sampleCap)
    pure (rows.push ⟨next.rate, kept.map Prod.fst⟩, kept.map Prod.snd)) (#[], used)

/-- Replace the global abort by permanently discarding each replica at its own cumulative cap.
Discarded replicas contribute empty lists to later batch totals. -/
@[expose] def runClippedCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  if params.sampleCap ≤ 1 || !x.reachableAtLength x.length x.accept then return 0
  let count := params.batchSize * params.batches
  let (rows, _) ← (List.range x.length).foldlM (fun (rows, totals) _ =>
    clippedLayer x params rows totals) (initialSamples x count, Array.replicate count 1)
  return (rows[x.accept.val]?.getD ⟨1, #[]⟩).rate⁻¹

/-- `runClippedCore` returns `pure 0` when `params.sampleCap ≤ 1` or when no word of length
`x.length` reaches `x.accept`. -/
theorem runClippedCore_eq_pure_zero {x : Instance} {params : SamplerParameters}
    (h : params.sampleCap ≤ 1 ∨ x.reachableAtLength x.length x.accept = false) :
    runClippedCore x params = pure 0 := by
  have hcond : (decide (params.sampleCap ≤ 1) ||
      !x.reachableAtLength x.length x.accept) = true := by
    rcases h with h | h <;> simp [h]
  simp [runClippedCore, hcond]

/-- At length zero, `runClippedCore` returns the exact `acceptedWordCount` whenever
`1 < params.sampleCap`. -/
theorem runClippedCore_length_zero {x : Instance} {params : SamplerParameters}
    (hlen : x.length = 0) (hcap : 1 < params.sampleCap) :
    runClippedCore x params = pure (acceptedWordCount x : ℚ) := by
  rcases x with ⟨states, length, start, accept, transition⟩
  cases hlen
  by_cases hsa : start = accept
  · subst hsa
    simp [acceptedWordCount, Instance.reachable, runClippedCore, initialSamples,
      Instance.reachableAtLength, Nat.not_le.mpr hcap]
  · rw [show acceptedWordCount ⟨states, 0, start, accept, transition⟩ = 0 by
      simp [acceptedWordCount, Instance.reachable, hsa], Nat.cast_zero]
    exact runClippedCore_eq_pure_zero (Or.inr (by simp [Instance.reachableAtLength, hsa]))

/-- Parameters for the finite-history analysis with inverse relative error `p`.
The batch count allows a union bound over all possible prior rates.
The accuracy analysis for these parameters is tracked in cslib-frontier #9669. -/
@[expose] def clippedParameters (x : Instance) (p : ℕ) : SamplerParameters :=
  let stateCount := 1 + x.length * x.states
  let batchSize := 64 * (x.length + 1) * (p + 1)^2
  let cap := 16 * batchSize * stateCount
  let branches := 2 * batchSize * cap + 1
  ⟨batchSize, 8 * (Nat.clog 2 (16 * stateCount) + stateCount * Nat.clog 2 branches) + 1, cap⟩

end Cslib.Complexity.SharpNFA
