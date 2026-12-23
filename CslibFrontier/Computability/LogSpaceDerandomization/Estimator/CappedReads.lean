/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ReadsBelow

/-!
# Capped positions computed from the reads

The ports of a row at budget `M` are the final positions computed from the reads below `M`, cut
at the capacity and the source mask. A row of correction kind keeps only the exposed ports into
columns with at most `K` exposed ports, and the exposure test reads stream prefixes of the
clamped row computed from the same reads.

These positions are defined here from the reads alone. When the reads below `M` agree with a
port system covering below `M`, a port system extending it by one budget has exactly these
positions at `M` and covers the rows of `M`. Reads whose positions are built budget by budget
from these positions therefore agree with one port system at every budget, provided their row
and vector digits do.

## Main definitions

* `cappedPos`: the position of a port at budget `M`, cut and, for correction rows, capped.
* `cappedPositionRead`: the same positions on stored calls and natural-number cursors.
* `cappedReads`: reads built budget by budget with these positions and supplied row and vector
  digit steps.

## Main results

* `cappedPos_congr`: the positions at budget `M` read only the base ports and the calls below
  `M`.
* `cappedReads_position`: the built reads answer every position by `cappedPositionRead` of
  themselves.
* `cappedReads_vector`: where the supplied vector digits are local, the built reads answer every
  vector by them, applied to the built reads.
* `PortSystem.exists_cappedPos_readAgrees_of_rows`: if the rows and vectors read at each clock
  are correct once the positions and lower answers are, one port system with the positions
  `cappedPos` covers every budget and agrees with the reads at every budget.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime]

open Classical in
/-- The position of port `i` of a row at budget `M`, computed from the reads: the final position,
cut at the capacity and the source mask. A row of correction kind keeps only the exposed ports
into columns with at most `K` exposed ports, as `PortSystem.capPos`. -/
@[expose] noncomputable def cappedPos (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x : ZMod P) (i : Fin N) :
    Option (ZMod P) :=
  let cut (x : ZMod P) (i : Fin N) : Option (ZMod P) :=
    if τ.frame.X (copyBase P concreteParams) σ x ∧
        i.val < compatibleCapacity concreteParams.K 1 0 then
      encodedPos read p N ζBits ηBits c margin τ M σ x i.val
    else none
  let exposed := PortSystem.Exposed τ σ
    (encodedEntry read p N ζBits ηBits c margin precision τ M σ)
    (encodedRank read p N ζBits ηBits c margin precision τ M σ)
  if τ.kind.isCorrection = true then
    (cut x i).filter fun y => decide (exposed x y ∧
      #{q : ZMod P × Fin N | cut q.1 q.2 = some y ∧ exposed q.1 y} ≤ K)
  else cut x i

/-- **The positions at budget `M` read only the base ports and the calls below `M`.** -/
theorem cappedPos_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) (i : Fin N) :
    cappedPos read p N ζBits ηBits c margin precision K τ M σ x i =
      cappedPos read' p N ζBits ηBits c margin precision K τ M σ x i := by
  have entry : encodedEntry read p N ζBits ηBits c margin precision τ M σ =
      encodedEntry read' p N ζBits ηBits c margin precision τ M σ := by
    funext x z
    simp only [encodedEntry, encodedStreams, encodedRowDigits_congr h]
  have rank : encodedRank read p N ζBits ηBits c margin precision τ M σ =
      encodedRank read' p N ζBits ηBits c margin precision τ M σ := by
    funext x
    simp only [encodedRank, encodedStreams, encodedPos, encodedRowDigits_congr h]
  have pos : encodedPos read p N ζBits ηBits c margin τ M σ =
      encodedPos read' p N ζBits ηBits c margin τ M σ := by
    funext x
    simp only [encodedPos, encodedRowDigits_congr h]
  unfold cappedPos
  rw [entry, rank, pos]

variable (P) in
/-- The positions `cappedPos` on a stored call, at the call's own clock and a natural-number
cursor. A call that stores an invalid frame or a port of at least `N` has no position. -/
@[expose] noncomputable def cappedPositionRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (z : ℕ) : Option ℕ :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t ∧
      r.port < N then
    (cappedPos read p N ζBits ηBits c margin precision K (r.task.toTask h.1 h.2.1) r.clock
      (toEnv P r.environment) z ⟨r.port, h.2.2⟩).map ZMod.val
  else none

/-- On the stored call of a task, environment, port and cursor, the read position is
`cappedPos`. -/
theorem cappedPositionRead_ofTask (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
    {N : ℕ} (ζBits ηBits c margin precision K : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedPositionRead P read p N ζBits ηBits c margin precision K
        ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val =
      (cappedPos read p N ζBits ηBits c margin precision K τ M σ x port).map ZMod.val := by
  rw [cappedPositionRead,
    dite_eq_left_of_eq_true (eq_true ⟨τ.frame.ne, τ.frame.usage_le, port.isLt⟩)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv, ZMod.natCast_zmod_val]

/-- The read positions are below `P`. -/
theorem cappedPositionRead_lt {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
    {N ζBits ηBits c margin precision K : ℕ} {r : RowCallData concreteParams.m} {z y : ℕ}
    (h : cappedPositionRead P read p N ζBits ηBits c margin precision K r z = some y) : y < P := by
  rw [cappedPositionRead] at h
  split_ifs at h
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ZMod.val_lt y

/-- The read positions of a call read only the base ports and the calls below its clock. -/
theorem cappedPositionRead_congr {read read' : DescriptorRead concreteParams.m}
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (h : read.EqBelow read' r.clock) :
    cappedPositionRead P read p N ζBits ηBits c margin precision K r =
      cappedPositionRead P read' p N ζBits ηBits c margin precision K r := by
  funext z
  simp only [cappedPositionRead, cappedPos_congr h]

variable (P) in
/-- Reads built budget by budget with the given base ports, whose positions at each clock are
`cappedPositionRead` of the reads below it. The row and vector digits at each clock are supplied
by `rowStep` and `vecStep` from the reads below it. -/
@[expose] noncomputable def cappedReads (p : EstimatorParams)
    (N ζBits ηBits c margin precision K : ℕ) (basePort : ℕ → ℕ → Option ℕ)
    (baseCount : ℕ → ℕ → ℕ)
    (rowStep :
      ℕ → DescriptorRead concreteParams.m → RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig) :
    DescriptorRead concreteParams.m :=
  DescriptorRead.ofSteps basePort baseCount fun L read =>
    ⟨basePort, baseCount,
      cappedPositionRead P read p N ζBits ηBits c margin precision K, rowStep L read,
      vecStep L read⟩

/-- **The built reads answer every position by `cappedPositionRead` of themselves.** -/
theorem cappedReads_position (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (rowStep :
      ℕ → DescriptorRead concreteParams.m → RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (r : RowCallData concreteParams.m) :
    let read := cappedReads P p N ζBits ηBits c margin precision K basePort baseCount rowStep
      vecStep
    read.position r = cappedPositionRead P read p N ζBits ηBits c margin precision K r :=
  DescriptorRead.ofSteps_position r fun _ _ h =>
    cappedPositionRead_congr p N ζBits ηBits c margin precision K r h

/-- Where the supplied vector digits at the clock of `v` read only the calls below that clock,
the built reads answer `v` by them, applied to the built reads. -/
theorem cappedReads_vector (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (rowStep :
      ℕ → DescriptorRead concreteParams.m → RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig) (v : VecCallData)
    (h : ∀ read read' : DescriptorRead concreteParams.m, read.EqBelow read' v.clock →
      vecStep v.clock read v = vecStep v.clock read' v) :
    let read := cappedReads P p N ζBits ηBits c margin precision K basePort baseCount rowStep
      vecStep
    read.vector v = vecStep v.clock read v :=
  DescriptorRead.ofSteps_vector v h

variable {N : ℕ} {B : HierarchyBase concreteParams}

/-- **The reads agree with a capped extension through its budget.** If the reads agree with a
port system below `M`, the extension keeps its ports below `M` and has the positions `cappedPos`
at `M`, and the reads answer the calls of clock `M` by `cappedPositionRead`, then the reads
agree with the extension at every clock up to `M`. -/
private theorem PortSystem.positionReadAgrees_succ {Q Q' : PortSystem P B N} {p : EstimatorParams}
    {ζBits ηBits c margin precision K M : ℕ}
    (read : DescriptorRead concreteParams.m) (hlow : Q.PositionReadAgrees M 1 read.position)
    (hsame : ∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m)
    (hM : ∀ τ σ x i, Q'.pos τ M σ x i =
      cappedPos read p N ζBits ηBits c margin precision K τ M σ x i)
    (hfix : ∀ r : RowCallData concreteParams.m, r.clock = M →
      read.position r = cappedPositionRead P read p N ζBits ηBits c margin precision K r) :
    Q'.PositionReadAgrees (M + 1) 1 read.position := by
  intro τ clock σ port x hclock
  rcases Nat.lt_or_ge clock M with hlt | hge
  · rw [hlow τ clock σ port x (by omega), hsame clock hlt]
  · obtain rfl : clock = M := by omega
    rw [hfix _ rfl, cappedPositionRead_ofTask, hM]

open Classical in
/-- **A capped extension with the positions computed from the reads.** A port system covering
below `M`, whose reads agree with it, extends to `M` by the positions `cappedPos` and covers the
rows of `M`. The extension is the capped view of the extension of
`PortSystem.exists_capAt_coversRowsAt`. -/
private theorem PortSystem.exists_cappedPos (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem P B N) {M ζBits ηBits c margin precision K : ℕ}
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt (estimates p B e₀) m)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hθ : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p B e₀ m).Shaped) {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q (estimates p B e₀) c M 1)
    (hprec : 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision)
    (hK : concreteParams.incomingCap ≤ K + 1)
    (htable : ∀ τ σ x y,
      taskTable p B (estimates p B e₀) M τ (taskFn p τ) σ x y =
        taskClamped p B (estimates p B e₀) M (c + 4 + margin) τ (taskFn p τ) σ x y) :
    ∃ Q' : PortSystem P B N, Q'.base = Q.base ∧
      (∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m) ∧
      (∀ τ σ x i, Q'.pos τ M σ x i =
        cappedPos read p N ζBits ηBits c margin precision K τ M σ x i) ∧
      Q'.CoversRowsAt (estimates p B e₀) M := by
  obtain ⟨Q₁, hbase₁, hsame, hports, -, hcov⟩ :=
    PortSystem.exists_capAt_coversRowsAt p e₀ Q hcover hcapN hline hθ hζ hη hE hread hprec hK
      htable
  refine ⟨Q₁.capAt M K _ _, hbase₁, fun m hm τ => ?_, fun τ σ x i => ?_, hcov⟩
  · funext σ
    simp only [PortSystem.capAt, Nat.ne_of_lt hm, false_and, ↓reduceIte, hsame m hm τ]
  · by_cases hcorr : τ.kind.isCorrection = true
    · simp only [PortSystem.capAt, hcorr, and_self, ↓reduceIte, PortSystem.capPos,
        PortSystem.inCount, hports, cappedPos]
    · rw [Bool.not_eq_true] at hcorr
      simp only [PortSystem.capAt, hcorr, Bool.false_eq_true, and_false, ↓reduceIte, hports,
        cappedPos]

open Classical in
/-- **One port system agreeing with reads built budget by budget.** Suppose the reads agree with
a port system `Q₀` on the base ports, their positions at every clock are `cappedPositionRead`,
and at each clock `M` their row and vector digits agree with every port system that covers
below `M`, has the positions `cappedPos` through `M`, and agrees with the reads below `M`. Then
the port system with the base ports of `Q₀` and the positions `cappedPos` covers every budget
and agrees with the reads at every budget. -/
theorem PortSystem.exists_cappedPos_readAgrees_of_rows (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q₀ : PortSystem P B N) {ζBits ηBits c margin precision K : ℕ}
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hθ : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (hprec : 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision)
    (hK : concreteParams.incomingCap ≤ K + 1)
    (htable : ∀ M τ σ x y,
      taskTable p B (estimates p B e₀) M τ (taskFn p τ) σ x y =
        taskClamped p B (estimates p B e₀) M (c + 4 + margin) τ (taskFn p τ) σ x y)
    (read : DescriptorRead concreteParams.m) (h₀ : read.Agrees Q₀ (estimates p B e₀) c 0 1)
    (hfix : ∀ r, read.position r =
      cappedPositionRead P read p N ζBits ηBits c margin precision K r)
    (hrows : ∀ M (Q : PortSystem P B N), Q.base = Q₀.base →
      (∀ k < M, Q.CoversRowsAt (estimates p B e₀) k) →
      (∀ k ≤ M, ∀ τ, Q.pos τ k = cappedPos read p N ζBits ηBits c margin precision K τ k) →
      read.Agrees Q (estimates p B e₀) c M 1 →
      (∀ τ σ (port : Fin N) (x : ZMod P), (2 : ℝ) ^ c * streamVal (fun t =>
        (read.row ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val t).val) = Q.val
        (estimates p B e₀) τ M σ x port) ∧
      ∀ v σ (x : ZMod P),
        (streamVal fun t => (read.vector ⟨.ofTask v, M, ofEnv σ⟩ x.val t).val) =
          (estimates p B e₀ M).vec v σ x) :
    ∃ Q : PortSystem P B N, Q.base = Q₀.base ∧
      (∀ M τ, Q.pos τ M = cappedPos read p N ζBits ηBits c margin precision K τ M) ∧
      ∀ M, Q.CoversRowsAt (estimates p B e₀) M ∧ read.Agrees Q (estimates p B e₀) c M 1 := by
  have stage (M : ℕ) : ∃ Q : PortSystem P B N, Q.base = Q₀.base ∧
      (∀ k < M, Q.CoversRowsAt (estimates p B e₀) k) ∧
      (∀ k < M, ∀ τ, Q.pos τ k = cappedPos read p N ζBits ηBits c margin precision K τ k) ∧
      read.Agrees Q (estimates p B e₀) c M 1 := by
    induction M with
    | zero =>
      exact ⟨Q₀, rfl, fun k hk => absurd hk (Nat.not_lt_zero k),
        fun k hk => absurd hk (Nat.not_lt_zero k), h₀⟩
    | succ M ih =>
      obtain ⟨Q, hQb, hcov, hpos, hagree⟩ := ih
      obtain ⟨Q', hb', hsame, hM, hcovM⟩ := PortSystem.exists_cappedPos p e₀ Q
        (fun hk => hcov _ hk) hcapN hline hθ hζ hη hE hagree hprec hK (htable M)
      have hb'' : Q'.base = Q₀.base := hb'.trans hQb
      have hcov' (k : ℕ) (hk : k < M) : Q'.CoversRowsAt (estimates p B e₀) k := fun τ σ x y hy => by
        rw [hsame k hk τ]
        exact hcov k hk τ σ x y hy
      have hpos' (k : ℕ) (hk : k ≤ M) (τ : RowTask P concreteParams) :
          Q'.pos τ k = cappedPos read p N ζBits ηBits c margin precision K τ k := by
        rcases hk.lt_or_eq with hk | rfl
        · rw [hsame k hk τ, hpos k hk τ]
        · funext σ x i
          exact hM τ σ x i
      have hagree' : read.Agrees Q' (estimates p B e₀) c M 1 :=
        hagree.of_pos_eq hb' fun k hk τ => hsame k (by omega) τ
      obtain ⟨hrow, hvec⟩ := hrows M Q' hb'' hcov' hpos' hagree'
      refine ⟨Q', hb'', fun k hk => ?_, fun k hk τ => hpos' k (by omega) τ, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hcov' k hk
        · exact hcovM
      refine ⟨hagree'.basePort, hagree'.baseCount_le, hagree'.stage,
        PortSystem.positionReadAgrees_succ read hagree.position hsame hM fun r _ => hfix r,
        fun τ clock σ port x hclock => ?_, fun v clock σ x hclock => ?_⟩
      · rcases Nat.lt_or_ge clock M with hlt | hge
        · exact hagree'.row τ clock σ port x (by omega)
        · obtain rfl : clock = M := by omega
          exact hrow τ σ port x
      · rcases Nat.lt_or_ge clock M with hlt | hge
        · exact hagree'.vector v clock σ x (by omega)
        · obtain rfl : clock = M := by omega
          exact hvec v σ x
  choose Qs hQb hcov hpos hagree using stage
  refine ⟨{ pos τ k σ := cappedPos read p N ζBits ηBits c margin precision K τ k σ
            base := Q₀.base
            pos_inj := fun τ m σ x q q' y h h' => ?_
            base_inj := Q₀.base_inj
            base_cover := Q₀.base_cover }, rfl, fun M τ => rfl, fun M => ⟨?_, ?_⟩⟩
  · rw [← hpos (m + 1) m (Nat.lt_succ_self m) τ] at h h'
    exact (Qs (m + 1)).pos_inj τ m σ x q q' y h h'
  · intro τ σ x y hy
    obtain ⟨q, hq⟩ := hcov (M + 1) M (Nat.lt_succ_self M) τ σ x y hy
    exact ⟨q, (hpos (M + 1) M (Nat.lt_succ_self M) τ ▸ hq :)⟩
  · exact (hagree M).of_pos_eq (hQb M).symm fun k hk τ => (hpos M k (by omega) τ).symm

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
