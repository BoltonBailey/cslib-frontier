/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedExtension

/-!
# Descriptor reads below a budget

A descriptor at budget `M` and slack `d` reads only row calls whose clock plus `d` is at most
`M`, and vector calls at the same clocks; a descriptor that visits has a positive slack. Its
endpoint, value digits and contribution, the row increment of a group, and the digits of the
final clamped row of a task at budget `M` are therefore unchanged when the reads are changed
only at clocks `M` and above.

This allows reads to be built budget by budget: a step computes the answers at clock `L` from
the answers below `L`, and the resulting reads answer each clock by the step applied to
themselves.

## Main definitions

* `DescriptorRead.EqBelow`: two reads have the same base ports and agree on every call with clock
  below a budget.
* `DescriptorRead.splice`: the answers of one read below a budget and of another above it.
* `DescriptorRead.ofSteps`: the reads built by a step, budget by budget.

## Main results

* `DescriptorRead.Agrees.of_pos_eq`, `DescriptorRead.Agrees.splice`: agreement with a port
  system having the same ports at the clocks read, and of the reads restricted below the budget.
* `DescriptorRead.splice_eq_of_eqBelow`: the reads restricted below `M` depend only on the reads
  below `M`.
* `DescriptorRead.ofSteps_position`, `DescriptorRead.ofSteps_row`, `DescriptorRead.ofSteps_vector`:
  where the step's positions (rows, vectors) are local, the limit answers each position (row,
  vector) by the step applied to the limit.
* `Desc.encodedEndpoint_congr`, `Desc.portDigits_congr`, `DescriptorRead.incrementDigits_congr`:
  the endpoint, value digits and increment at budget `M` depend only on the reads below `M`.
* `encodedRowDigits_congr`: so do the digits of the final clamped row of a task at budget `M`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.RowCompression Cslib.SignedDigitStream
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

namespace DescriptorRead

variable {m : ℕ}

/-- Two descriptor reads have the same base ports and agree on every row and vector call whose
clock is below `M`. -/
structure EqBelow (read read' : DescriptorRead m) (M : ℕ) : Prop where
  /-- The base port targets agree. -/
  basePort : read.basePort = read'.basePort
  /-- The base port weights agree. -/
  baseCount : read.baseCount = read'.baseCount
  /-- The position reads agree below `M`. -/
  position : ∀ r : RowCallData m, r.clock < M → read.position r = read'.position r
  /-- The row digit reads agree below `M`. -/
  row : ∀ r : RowCallData m, r.clock < M → read.row r = read'.row r
  /-- The vector digit reads agree below `M`. -/
  vector : ∀ v : VecCallData, v.clock < M → read.vector v = read'.vector v

/-! ### Reads built budget by budget -/

/-- The base ports of `read`, its answers to the calls below `L`, and the answers of `fresh` to
every other call. -/
@[expose] def splice (read fresh : DescriptorRead m) (L : ℕ) : DescriptorRead m where
  basePort := read.basePort
  baseCount := read.baseCount
  position r := if r.clock < L then read.position r else fresh.position r
  row r := if r.clock < L then read.row r else fresh.row r
  vector v := if v.clock < L then read.vector v else fresh.vector v

/-- Restricting to the clocks below `M` forgets every difference at the clocks `M` and above. -/
theorem splice_eq_of_eqBelow {read read' fresh : DescriptorRead m} {M : ℕ}
    (h : read.EqBelow read' M) : read.splice fresh M = read'.splice fresh M := by
  simp only [splice, DescriptorRead.mk.injEq]
  refine ⟨h.basePort, h.baseCount, funext fun r => ?_, funext fun r => ?_, funext fun w => ?_⟩
  · split_ifs with hr
    exacts [h.position r hr, rfl]
  · split_ifs with hr
    exacts [h.row r hr, rfl]
  · split_ifs with hr
    exacts [h.vector w hr, rfl]

/-- The reads built below a budget, with the given base ports. Level `L + 1` keeps the answers
of level `L` below `L` and answers every other call by `step L` applied to level `L`. Level `0`
answers no call. -/
private def readBelow (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) : ℕ → DescriptorRead m
  | 0 => ⟨basePort, baseCount, fun _ _ => none, fun _ _ _ => zeroDig, fun _ _ _ => zeroDig⟩
  | L + 1 => (readBelow basePort baseCount step L).splice
      (step L (readBelow basePort baseCount step L)) L

/-- The reads built budget by budget, with the given base ports: a call at clock `k` is answered
by `step k` from the answers below `k`. -/
def ofSteps (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) : DescriptorRead m where
  basePort := basePort
  baseCount := baseCount
  position r := (readBelow basePort baseCount step (r.clock + 1)).position r
  row r := (readBelow basePort baseCount step (r.clock + 1)).row r
  vector v := (readBelow basePort baseCount step (v.clock + 1)).vector v

/-- The built reads have the given base port targets. -/
@[simp]
theorem ofSteps_basePort (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) :
    (ofSteps basePort baseCount step).basePort = basePort := by
  unfold ofSteps
  rfl

/-- The built reads have the given base port weights. -/
@[simp]
theorem ofSteps_baseCount (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) :
    (ofSteps basePort baseCount step).baseCount = baseCount := by
  unfold ofSteps
  rfl

/-- **Each level is stable**: level `L` answers every call below `L` as `ofSteps` does. -/
private theorem readBelow_eqBelow (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (step : ℕ → DescriptorRead m → DescriptorRead m) (L : ℕ) :
    (readBelow basePort baseCount step L).EqBelow (ofSteps basePort baseCount step) L := by
  induction L with
  | zero =>
    exact ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨hp, hc, ihp, ihr, ihv⟩ := ih
    refine ⟨hp, hc, fun r hr => ?_, fun r hr => ?_, fun v hv => ?_⟩
    · rw [readBelow.eq_2]
      by_cases hlt : r.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ihp r hlt
      · obtain hL : r.clock = L := by omega
        change _ = (readBelow basePort baseCount step (r.clock + 1)).position r
        rw [hL, readBelow.eq_2]
    · rw [readBelow.eq_2]
      by_cases hlt : r.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ihr r hlt
      · obtain hL : r.clock = L := by omega
        change _ = (readBelow basePort baseCount step (r.clock + 1)).row r
        rw [hL, readBelow.eq_2]
    · rw [readBelow.eq_2]
      by_cases hlt : v.clock < L
      · simp only [splice, ite_eq_left hlt]
        exact ihv v hlt
      · obtain hL : v.clock = L := by omega
        change _ = (readBelow basePort baseCount step (v.clock + 1)).vector v
        rw [hL, readBelow.eq_2]

/-- **The reads built from a step are its fixed point** where the step is local: if the position
of the step at the clock of `r` reads only the base ports and the calls below that clock, the
built position at `r` is the step's answer from the reads themselves. -/
theorem ofSteps_position {basePort : ℕ → ℕ → Option ℕ} {baseCount : ℕ → ℕ → ℕ}
    {step : ℕ → DescriptorRead m → DescriptorRead m} (r : RowCallData m)
    (h : ∀ read read' : DescriptorRead m, read.EqBelow read' r.clock →
      (step r.clock read).position r = (step r.clock read').position r) :
    (ofSteps basePort baseCount step).position r =
      (step r.clock (ofSteps basePort baseCount step)).position r := by
  change (readBelow basePort baseCount step (r.clock + 1)).position r = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ (readBelow_eqBelow basePort baseCount step r.clock)

/-- Where the row digits of the step at the clock of `r` read only the base ports and the calls
below that clock, the built row digits at `r` are the step's answers from the reads themselves. -/
theorem ofSteps_row {basePort : ℕ → ℕ → Option ℕ} {baseCount : ℕ → ℕ → ℕ}
    {step : ℕ → DescriptorRead m → DescriptorRead m} (r : RowCallData m)
    (h : ∀ read read' : DescriptorRead m, read.EqBelow read' r.clock →
      (step r.clock read).row r = (step r.clock read').row r) :
    (ofSteps basePort baseCount step).row r =
      (step r.clock (ofSteps basePort baseCount step)).row r := by
  change (readBelow basePort baseCount step (r.clock + 1)).row r = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ (readBelow_eqBelow basePort baseCount step r.clock)

/-- Where the vector digits of the step at the clock of `v` read only the base ports and the calls
below that clock, the built vector digits at `v` are the step's answers from the reads
themselves. -/
theorem ofSteps_vector {basePort : ℕ → ℕ → Option ℕ} {baseCount : ℕ → ℕ → ℕ}
    {step : ℕ → DescriptorRead m → DescriptorRead m} (v : VecCallData)
    (h : ∀ read read' : DescriptorRead m, read.EqBelow read' v.clock →
      (step v.clock read).vector v = (step v.clock read').vector v) :
    (ofSteps basePort baseCount step).vector v =
      (step v.clock (ofSteps basePort baseCount step)).vector v := by
  change (readBelow basePort baseCount step (v.clock + 1)).vector v = _
  simp only [readBelow.eq_2, splice, lt_irrefl, ↓reduceIte]
  exact h _ _ (readBelow_eqBelow basePort baseCount step v.clock)

end DescriptorRead

namespace DescriptorRead.Agrees

variable {P N : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {read : DescriptorRead HP.m}
  {Q Q' : PortSystem P B N} {c M d : ℕ}

/-- Agreement transfers to a port system with the same base ports, and the same ports at the
clocks read. -/
theorem of_pos_eq (h : read.Agrees Q E c M d) (hbase : Q'.base = Q.base)
    (hpos : ∀ k, k + d ≤ M → ∀ τ, Q'.pos τ k = Q.pos τ k) : read.Agrees Q' E c M d where
  basePort x q := by
    rw [hbase]
    exact h.basePort x q
  baseCount_le := h.baseCount_le
  stage x q y hy := h.stage x q y (hbase ▸ hy)
  position τ clock σ port z hclock := by
    rw [h.position τ clock σ port z hclock, hpos clock hclock τ]
  row τ clock σ port x hclock := by
    rw [h.row τ clock σ port x hclock, PortSystem.val, PortSystem.val, hpos clock hclock τ]
  vector := h.vector

/-- Agreement below `M` survives restricting the reads to the clocks below `M`. -/
theorem splice {fresh : DescriptorRead HP.m} (h : read.Agrees Q E c M 1) :
    (read.splice fresh M).Agrees Q E c M 1 where
  basePort := h.basePort
  baseCount_le := h.baseCount_le
  stage := h.stage
  position τ clock σ port z hclock := by
    simp only [DescriptorRead.splice, show clock < M by omega, ↓reduceIte]
    exact h.position τ clock σ port z hclock
  row τ clock σ port x hclock := by
    simp only [DescriptorRead.splice, show clock < M by omega, ↓reduceIte]
    exact h.row τ clock σ port x hclock
  vector τ clock σ x hclock := by
    simp only [DescriptorRead.splice, show clock < M by omega, ↓reduceIte]
    exact h.vector τ clock σ x hclock

end DescriptorRead.Agrees

/-! ### Locality of the descriptor reads -/

namespace Desc

variable {m : ℕ}

/-- A visit context has a positive slack, and leaves it below the budget. -/
private theorem visitContext_slack (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (M d P : ℕ) (σ : EnvData 3) {visit : DescVisitData}
    (h : D.visitContext p τ M d P σ = some visit) : 0 < d ∧ visit.tableBudget + d ≤ M := by
  simp only [visitContext] at h
  split at h
  · rename_i hvalid
    cases h
    simp only [admissibleData, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have := Cslib.LogSpaceEstimation.slackCount_le (M := M) (h := lineOffset τ.frame.a) (d := d)
      (D.exponent τ.frame.a d)
    exact ⟨by omega, D.budget_add_slack_le hvalid.2.1⟩
  · cases h

/-- The endpoint of a descriptor reads only the positions of calls whose clocks pay a positive
slack. -/
theorem encodedEndpoint_congr (D : Desc m) (port : ℕ → ℕ → Option ℕ) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    {lookup lookup' : RowCallData m → ℕ → Option ℕ}
    (h : ∀ r : RowCallData m, r.clock + d ≤ M → 0 < d → lookup r = lookup' r) (x : ℕ) :
    D.encodedEndpoint port p τ rounds N M d P σ lookup x =
      D.encodedEndpoint port p τ rounds N M d P σ lookup' x := by
  unfold encodedEndpoint
  cases hv : D.visitPrelude p τ M d P σ x with
  | none => rfl
  | some visit =>
    obtain ⟨hd, hb⟩ := D.visitContext_slack p τ M d P σ (visitContext_eq_some_of_visitPrelude hv)
    have hl (t : RowTaskData m) (q : ℕ) := h ⟨t, visit.tableBudget, visit.environment, q⟩ hb hd
    simp only [Option.bind_some, lineEndpoint, hl]

/-- The value digits of the line of a descriptor read only the base weights and the calls at the
visit's budget. -/
private theorem lineDigits_congr (D : Desc m) {read read' : DescriptorRead m} {L : ℕ}
    (h : read.EqBelow read' L) (c : ℕ) (τ : RowTaskData m) (rounds N d P : ℕ)
    {visit : DescVisitData} (hv : visit.tableBudget < L) (x : ℕ) :
    D.lineDigits read c τ rounds N d P visit x = D.lineDigits read' c τ rounds N d P visit x := by
  have hp (t : RowTaskData m) (q : ℕ) :=
    h.position ⟨t, visit.tableBudget, visit.environment, q⟩ hv
  have hr (t : RowTaskData m) (q : ℕ) := h.row ⟨t, visit.tableBudget, visit.environment, q⟩ hv
  have hvec (t : RowTaskData m) (q l : ℕ) :=
    h.vector (RowCallData.sourceDetectorCall ⟨t, visit.tableBudget, visit.environment, q⟩ l) hv
  simp only [lineDigits, h.baseCount, hp, hr, hvec]

/-- The value digits of a descriptor read only the base weights and the calls below the
budget. -/
theorem portDigits_congr (D : Desc m) {read read' : DescriptorRead m} {M d : ℕ}
    (h : read.EqBelow read' M) (c : ℕ) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N P : ℕ) (σ : EnvData 3) (x : ℕ) :
    D.portDigits read c p τ rounds N M d P σ x = D.portDigits read' c p τ rounds N M d P σ x := by
  have key (visit : DescVisitData) (hv : D.visitPrelude p τ M d P σ x = some visit) :
      D.lineDigits read c τ rounds N d P visit x = D.lineDigits read' c τ rounds N d P visit x := by
    obtain ⟨hd, hb⟩ := D.visitContext_slack p τ M d P σ (visitContext_eq_some_of_visitPrelude hv)
    exact D.lineDigits_congr h c τ rounds N d P (by omega) x
  unfold portDigits
  generalize D.visitPrelude p τ M d P σ x = o at key
  cases o with
  | none => simp only [Option.elim_none]
  | some visit =>
    simp only [Option.elim_some]
    exact key visit rfl

/-- The contribution of a descriptor reads only the base ports and the calls below the
budget. -/
private theorem contributionDigits_congr (D : Desc m) {read read' : DescriptorRead m} {M d : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N P ζBits c margin : ℕ) (σ : EnvData 3) (x y : ℕ) (ν : Fin 2) :
    D.contributionDigits read p τ rounds N M d P ζBits c margin σ x y ν =
      D.contributionDigits read' p τ rounds N M d P ζBits c margin σ x y ν := by
  unfold contributionDigits
  rw [h.basePort, D.encodedEndpoint_congr read'.basePort p τ rounds N M d P σ
    (fun r hr hd => h.position r (by omega)) x, D.portDigits_congr h]

end Desc

/-- **The row increment at budget `M` reads only the base ports and the calls below `M`.** -/
theorem DescriptorRead.incrementDigits_congr {m : ℕ} {read read' : DescriptorRead m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N P ζBits c margin : ℕ) (σ : EnvData 3) (x : ℕ) :
    read.incrementDigits p τ rounds N M P ζBits c margin σ x =
      read'.incrementDigits p τ rounds N M P ζBits c margin σ x := by
  funext j y ν
  unfold incrementDigits
  simp only [Desc.contributionDigits_congr _ h]

variable {P : ℕ} [NeZero P]

/-- The encoded candidates at budget `M` read only the base ports and the positions below `M`. -/
private theorem encodedCandidateRow_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (N : ℕ) (τ : RowTask P concreteParams)
    (σ : Environment P 3) (x : ZMod P) :
    encodedCandidateRow read p N τ M σ x = encodedCandidateRow read' p N τ M σ x := by
  have hend (j e : ℕ) :=
    (Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint_congr
      read'.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
      (fun r hr hd => h.position r (by omega)) x.val
  simp only [encodedCandidateRow, h.basePort, hend]

/-- **The digits of the final clamped row at budget `M` read only the base ports and the calls
below `M`.** So do its final positions and streams. -/
theorem encodedRowDigits_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (N ζBits ηBits c margin : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :
    encodedRowDigits read p N ζBits ηBits c margin τ M σ x =
      encodedRowDigits read' p N ζBits ηBits c margin τ M σ x := by
  unfold encodedRowDigits encodedGroupDigits encodedIncrement
  rw [encodedCandidateRow_congr h, DescriptorRead.incrementDigits_congr h]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
