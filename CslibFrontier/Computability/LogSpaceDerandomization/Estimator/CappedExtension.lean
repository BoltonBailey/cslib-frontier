/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedPorts
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedRowDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorRow

/-!
# Capped extension of a port system by one budget

The ports of a row at budget `M` are the final positions of its clamped row, computed from the
earlier reads: the candidates are the encoded endpoints `Desc.encodedEndpoint` of the numbered
descriptors, and the increments are the digits `DescriptorRead.incrementDigits`. The exposure
test of the capped view `PortSystem.capAt` reads finite prefixes of the first signal and of the
padded rank of the final clamped row, from the coordinate and default digits computed alongside.

When the earlier reads agree with a port system covering below `M`, these digits represent the
final clamped row, their prefixes approximate it within `θ / 10000` at the stream precision, and
the port system extends to `M` by the final positions such that capping its correction rows
preserves coverage.

## Main definitions

* `encodedCandidateRow`: the candidates of a row from the encoded endpoints.
* `encodedIncrement`, `encodedGroupDigits`: the increments and the clamped row before a group,
  computed from the reads.
* `encodedRowDigits`: the digits of the final clamped row computed from the reads.
* `encodedPos`, `encodedStreams`: its final positions and its coordinate and default streams.
* `encodedEntry`, `encodedRank`: the stream-prefix approximations of the first signal and the
  padded rank read by the exposure test.

## Main results

* `DescriptorRead.Agrees.mono`: agreement below a lower budget at a larger slack.
* `encodedStreams_value`: the streams represent the final clamped row and its default.
* `encodedStreams_inputs`: the final positions list the clamped row, and the streams are
  normalised.
* `encodedStreams_approx`: the prefixes read by the exposure test approximate the first signal
  and the padded rank of the clamped row.
* `PortSystem.exists_capAt_coversRowsAt`: a port system covering below a budget extends by the
  final positions at that budget, and capping the correction rows of the extension preserves
  coverage.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

section Definitions

variable {P : ℕ} [NeZero P]

/-- A row's candidates enumerated by the encoded endpoints of the numbered descriptors, computed
from the base ports and position reads of `read`, with no retained candidate. It carries no mask
or increment invariant: only its enumeration is read, by `ClampedRowDigits.iterate`. -/
@[expose] noncomputable def encodedCandidateRow (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
    (x : ZMod P) : CandidateRow (Finset.univ : Finset (ZMod P)) fun _ _ _ => 0 where
  terms j := descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)
  term j e := ((Desc.ofNat concreteParams.m N (dyadicSlack (groups M) j) e).encodedEndpoint
    read.basePort p (.ofTask τ) concreteParams.k N M (dyadicSlack (groups M) j) P (ofEnv σ)
    read.position x.val).map Nat.cast
  keep _ _ := false
  mem _ _ _ _ _ := Finset.mem_univ _
  cover _ _ _ := rfl

/-- The increment digits of the groups of a task, computed from the reads: the digits
`DescriptorRead.incrementDigits` at the values of the cursor and of the candidate. -/
@[expose] noncomputable def encodedIncrement (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (x : ZMod P) : ℕ → ZMod P → Fin 2 → ℕ → Dig :=
  fun j y ν => read.incrementDigits p (.ofTask τ) concreteParams.k N M P ζBits c margin (ofEnv σ)
    x.val j y.val ν

/-- **The digits of the clamped row of a task before the group `j`, computed from the reads**:
the digits of `ClampedRowDigits.iterate` before `j`, on the candidates of `encodedCandidateRow`
and the increments `encodedIncrement`, with clamp exponent `c + 4 + margin`. They describe the
clamped row for `j ≤ groups M`. -/
@[expose] noncomputable def encodedGroupDigits (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (x : ZMod P) (j : ℕ) : ClampedRowDigits (ZMod P) :=
  ClampedRowDigits.iterate (encodedCandidateRow read p N τ M σ x) concreteParams.K
    (c + 4 + margin) ηBits M (encodedIncrement read p N ζBits c margin τ M σ x) j

/-- **The digits of the final clamped row of a task, computed from the reads**: those of
`encodedGroupDigits` after the last group. -/
@[expose] noncomputable def encodedRowDigits (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (x : ZMod P) : ClampedRowDigits (ZMod P) :=
  encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (groups M)

/-- The final positions of a row at budget `M`, computed from the reads. -/
@[expose] noncomputable def encodedPos (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (x : ZMod P) : ℕ → Option (ZMod P) :=
  (encodedRowDigits read p N ζBits ηBits c margin τ M σ x).position

/-- The coordinate and default streams of the final clamped row of a task, computed from the
reads. -/
@[expose] noncomputable def encodedStreams (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (x : ZMod P) : RetentionInputDigits (ZMod P) :=
  let final := encodedRowDigits read p N ζBits ηBits c margin τ M σ x
  ⟨final.coordinate, final.defaultDigit⟩

/-- The approximation of the clamped first signal from `x` to `z` read by the exposure test:
the prefix through `precision` of the coordinate stream computed from the reads, in the last
clamp unit. -/
@[expose] noncomputable def encodedEntry (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision : ℕ) (τ : RowTask P concreteParams)
    (M : ℕ) (σ : Environment P 3) (x z : ZMod P) : ℝ :=
  (2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun j =>
    ((encodedStreams read p N ζBits ηBits c margin τ M σ x).entry z 0 j).val) precision

/-- The approximation of the padded rank of the clamped row at `x` read by the exposure test:
the prefix through `precision` of the final rank stream computed from the reads, in the last
clamp unit. -/
@[expose] noncomputable def encodedRank (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision : ℕ) (τ : RowTask P concreteParams)
    (M : ℕ) (σ : Environment P 3) (x : ZMod P) : ℝ :=
  (2 : ℝ) ^ (c + 4 + margin + 3) * streamPrefix (fun j =>
    ((encodedStreams read p N ζBits ηBits c margin τ M σ x).finalRankDigits
      (encodedPos read p N ζBits ηBits c margin τ M σ x) concreteParams.K
      (compatibleCapacity concreteParams.K 1 0) j).val) precision

end Definitions

namespace DescriptorRead.Agrees

variable {P N : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {read : DescriptorRead HP.m}
  {Q : PortSystem P B N} {c M d : ℕ}

/-- Agreement below a budget at a slack gives agreement below every lower budget at every larger
slack. -/
theorem mono {M' d' : ℕ} (h : read.Agrees Q E c M d) (hM : M' ≤ M) (hd : d ≤ d') :
    read.Agrees Q E c M' d' where
  basePort := h.basePort
  baseCount_le := h.baseCount_le
  stage := h.stage
  position τ clock σ port z hclock := h.position τ clock σ port z (by omega)
  row τ clock σ port x hclock := h.row τ clock σ port x (by omega)
  vector τ clock σ x hclock := h.vector τ clock σ x (by omega)

end DescriptorRead.Agrees

variable {P : ℕ} [Fact P.Prime] {N : ℕ} [NeZero N] {B : HierarchyBase concreteParams}
  {E : ℕ → Estimates P concreteParams}

/-- **The encoded candidates are the endpoints of the port system** when the reads agree with
it. -/
private theorem encodedCandidateRow_term (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M c : ℕ} (σ : Environment P 3) (x : ZMod P)
    {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M 1) :
    (encodedCandidateRow read p N τ M σ x).term = descPos Q p τ M σ x := by
  funext j e
  have agree := hread.mono le_rfl (dyadicSlack_pos (groups M) j)
  change Option.map Nat.cast (Desc.encodedEndpoint _ read.basePort p _ _ N M _ P _
    read.position x.val) = descPos Q p τ M σ x j e
  have hid : (Nat.cast ∘ ZMod.val : ZMod P → ZMod P) = id := funext ZMod.natCast_zmod_val
  rw [Desc.encodedEndpoint_eq_pos Q agree.basePort _ p τ agree.position σ x, Option.map_map, hid,
    Option.map_id]
  rfl

/-- With agreeing reads, the digits of the final clamped row are those of
`ClampedRowDigits.iterate` on the candidates of the port system. -/
private theorem encodedRowDigits_eq (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ}
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m) (σ : Environment P 3) (x : ZMod P)
    {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M 1) :
    encodedRowDigits read p N ζBits ηBits c margin τ M σ x =
      ClampedRowDigits.iterate (descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false)
        concreteParams.K (c + 4 + margin) ηBits M
        (encodedIncrement read p N ζBits c margin τ M σ x) (groups M) := by
  unfold encodedRowDigits encodedGroupDigits
  rw [ClampedRowDigits.iterate_congr (encodedCandidateRow read p N τ M σ x)
    (descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false) rfl
    (encodedCandidateRow_term Q p τ σ x hread)]

/-- **The streams computed from the reads represent the final clamped row** and its default, in
the unit `2 ^ (c + 7 + margin)` of the last group, when the reads agree with the port system.
The coordinate stream of every endpoint is exact, listed or not. -/
theorem encodedStreams_value (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ} (σ : Environment P 3)
    (x : ZMod P) (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M 1) :
    let s := encodedStreams read p N ζBits ηBits c margin τ M σ x
    let state := taskClampedState p B E M (c + 4 + margin) τ σ x
    let U : ℝ := 2 ^ (c + 4 + margin + 3)
    (∀ z ν, U * streamVal (fun t => (s.entry z ν t).val) = state.row z ν) ∧
      U * streamVal (fun t => (s.oldDefault t).val) = state.defaultValue := by
  intro s state U
  let X := descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false
  let inc := encodedIncrement read p N ζBits c margin τ M σ x
  have hs : s = ⟨(ClampedRowDigits.iterate X concreteParams.K (c + 4 + margin) ηBits M inc
      (groups M)).coordinate, (ClampedRowDigits.iterate X concreteParams.K (c + 4 + margin)
      ηBits M inc (groups M)).defaultDigit⟩ := by
    change (⟨_, _⟩ : RetentionInputDigits (ZMod P)) = _
    rw [encodedRowDigits_eq Q p τ hcover σ x hread]
  have hζ0 : 0 < p.ζ := by
    rw [hζ]
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hΔ k (hk : k < groups M) y ν := abs_taskRowIncrement_le_clampRange
    (B := B) (E := E) (p := p) (M := M) hb hζ0.le hζ1 hE τ σ x y hk ν
  have hinc k (hk : k < groups M) y ν := descriptorDigits_increment Q p τ σ x y ν hcover hk
    hline hb hζ hE (hread.mono le_rfl (dyadicSlack_pos _ k))
  obtain ⟨-, -, hdefault, hentry⟩ := ClampedRowDigits.iterate_spec X concreteParams.K _ ηBits M
    inc (NormalizedRow.rank_pos concreteParams) hΔ hinc (groups M) le_rfl
  have hunit : clampRange (c + 4 + margin) M (groups M - 1) = U := clampRange_last _ M
  rw [hunit] at hdefault hentry
  rw [hs]
  refine ⟨fun z ν => ?_, ?_⟩
  · have h := hentry z ν
    rw [← hη] at h
    exact h
  · rw [← hη] at hdefault
    exact hdefault

/-- With agreeing reads, the final positions computed from the reads are the final retained
positions of the candidates of the port system, with the retention bits generated by
`ClampedRowDigits.candidateRow`, and these bits pass the tests of every group. -/
private theorem encodedPos_eq (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ} (σ : Environment P 3)
    (x : ZMod P) (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M 1) :
    let X := descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false
    let inc := encodedIncrement read p N ζBits c margin τ M σ x
    let keep := (ClampedRowDigits.candidateRow X concreteParams.K (c + 4 + margin) ηBits M
      inc).keep
    (∀ j < groups M, (descriptorCandidateRow Q p τ M hcover σ x keep).Tests
      (compatibleCapacity concreteParams.K (groups M)) (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange (c + 4 + margin) M) j) ∧
    encodedPos read p N ζBits ηBits c margin τ M σ x =
      (descriptorCandidateRow Q p τ M hcover σ x keep).pos
        (compatibleCapacity concreteParams.K (groups M)) (groups M) := by
  intro X inc keep
  have hζ0 : 0 < p.ζ := by
    rw [hζ]
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hy : descriptorCandidateRow Q p τ M hcover σ x keep =
      ClampedRowDigits.candidateRow X concreteParams.K (c + 4 + margin) ηBits M inc :=
    (ClampedRowDigits.candidateRow_eq X concreteParams.K _ ηBits M inc).symm
  rw [hy]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hη]
    have hΔ k (hk : k < groups M) y ν := abs_taskRowIncrement_le_clampRange
      (B := B) (E := E) (p := p) (M := M) hb hζ0.le hζ1 hE τ σ x y hk ν
    have hinc k (hk : k < groups M) y ν := descriptorDigits_increment Q p τ σ x y ν hcover hk
      hline hb hζ hE (hread.mono le_rfl (dyadicSlack_pos _ k))
    exact (ClampedRowDigits.iterate_spec X concreteParams.K _ ηBits M inc
      (NormalizedRow.rank_pos concreteParams) hΔ hinc (groups M) le_rfl).1 j hj
  · unfold encodedPos
    rw [encodedRowDigits_eq Q p τ hcover σ x hread]
    exact ClampedRowDigits.iterate_position X concreteParams.K _ ηBits M inc (groups M)

open Classical in
/-- **The streams computed from the reads are valid inputs of the row output digits.** The
final positions list the final clamped row with its nonnegative default, and every stream is
normalised. With `encodedStreams_value`, these are the premises of the row output and rank
digits. -/
theorem encodedStreams_inputs (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ} (σ : Environment P 3)
    (x : ZMod P) (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M 1) :
    let s := encodedStreams read p N ζBits ηBits c margin τ M σ x
    let state := taskClampedState p B E M (c + 4 + margin) τ σ x
    PosList {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z} state.defaultValue
        state.row (compatibleCapacity concreteParams.K 1 0)
        (encodedPos read p N ζBits ηBits c margin τ M σ x) ∧ 0 ≤ state.defaultValue ∧
      (∀ z ν, |streamVal (fun t => (s.entry z ν t).val)| ≤ 1) ∧
      |streamVal (fun t => (s.oldDefault t).val)| ≤ 1 := by
  intro s state
  let U : ℝ := 2 ^ (c + 4 + margin + 3)
  have hU : (0 : ℝ) < U := by positivity
  obtain ⟨hrow, hdefault⟩ :=
    encodedStreams_value Q p τ σ x hcover hline hb hζ hη hE hread
  obtain ⟨htests, hpos⟩ := encodedPos_eq Q p τ σ x hcover hline hb hζ hη hE hread
  have listed := descriptorCandidateRow_final_posList Q p τ hcover σ x _ _ htests
  rw [← hpos] at listed
  have hR (j : ℕ) : 0 ≤ clampRange (c + 4 + margin) M j := by
    unfold clampRange
    positivity
  have dz : 0 ≤ state.defaultValue :=
    clampedIterate_default_nonneg le_rfl fun j _ => hR j
  have finalGroup : groups M - 1 + 1 = groups M := by
    change Nat.log 2 M + 1 - 1 + 1 = Nat.log 2 M + 1
    omega
  have coordinateBound (z : ZMod P) (ν : Fin 2) : |state.row z ν| ≤ U := by
    dsimp only [state, taskClampedState, clampedState]
    rw [← finalGroup]
    exact (abs_clampedIterate_le ⟨0, 0⟩ _ (hR _) z ν).trans_eq (clampRange_last _ M)
  have defaultBound : state.defaultValue ≤ U := by
    dsimp only [state, taskClampedState, clampedState]
    rw [← finalGroup]
    exact (clampedIterate_default_le ⟨0, 0⟩ _).trans_eq (clampRange_last _ M)
  exact ⟨listed, dz, fun z ν => abs_le_one_of_mul_eq hU (hrow z ν) (coordinateBound z ν),
    abs_le_one_of_mul_eq hU hdefault ((abs_of_nonneg dz).trans_le defaultBound)⟩

open Classical in
/-- **The exposure test reads approximations of the clamped row.** At the stream precision,
the prefixes of the first signal and of the final rank, padded with the default, computed from
the reads are within `θ / 10000` of the first signal and padded rank of the final clamped row.
These are the approximation premises of `PortSystem.coversRowsAt_capAt`. -/
theorem encodedStreams_approx (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M ζBits ηBits c margin : ℕ} (σ : Environment P 3)
    (x : ZMod P) (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M 1) {precision : ℕ}
    (hprec : 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision) :
    let s := encodedStreams read p N ζBits ηBits c margin τ M σ x
    let state := taskClampedState p B E M (c + 4 + margin) τ σ x
    let U : ℝ := 2 ^ (c + 4 + margin + 3)
    (∀ y, |state.row y 0 - U * streamPrefix (fun j => (s.entry y 0 j).val) precision| ≤
      concreteParams.θ / 10000) ∧
    |firstRank {z | τ.frame.Y (copyBase P concreteParams) τ.frame.a σ z} concreteParams.K
        state.defaultValue state.row -
      U * streamPrefix (fun j => (s.finalRankDigits
        (encodedPos read p N ζBits ηBits c margin τ M σ x) concreteParams.K
        (compatibleCapacity concreteParams.K 1 0) j).val) precision| ≤
      concreteParams.θ / 10000 := by
  intro s state U
  have hU : (0 : ℝ) < U := by positivity
  obtain ⟨hrow, hdefault⟩ :=
    encodedStreams_value Q p τ σ x hcover hline hb hζ hη hE hread
  have near (d : ℕ → Dig) :=
    abs_mul_streamVal_sub_mul_streamPrefix_le (isSignedStream_val d) hU.le hprec
  refine ⟨fun y => ?_, ?_⟩
  · rw [← hrow y 0]
    exact near _
  · obtain ⟨listed, dz, hnorm, hzNorm⟩ :=
      encodedStreams_inputs Q p τ σ x hcover hline hb hζ hη hE hread
    have rankValue := (s.finalRankDigits_spec (K := concreteParams.K) listed
      (NormalizedRow.rank_pos concreteParams) hU.le dz (fun _ _ y _ => le_of_abs_le (hnorm y 0))
      (fun _ _ y _ => hrow y 0) hzNorm hdefault).2
    rw [← rankValue]
    exact near _

omit [NeZero N] in
open Classical in
/-- **A capped extension by one budget.** A port system covering below `M`, whose earlier reads
agree with it, extends to `M` by the final positions `encodedPos` of each row computed from the
reads, cut at the capacity and the source mask. The extension covers the rows of budget `M`,
and so does the extension with its correction rows at `M` replaced by their capped view
`PortSystem.capAt`, with column cap `K` at least `incomingCap - 1` and the stream prefixes at
`precision` as approximations of the first signal and padded rank. -/
theorem PortSystem.exists_capAt_coversRowsAt (p : EstimatorParams) (e₀ : ZMod P → ℝ)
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
    (hK : concreteParams.incomingCap ≤ K + 1) :
    let E := estimates p B e₀
    let b := c + 4 + margin
    let cap := compatibleCapacity concreteParams.K 1 0
    let pos := encodedPos read p N ζBits ηBits c margin
    let entry τ := encodedEntry read p N ζBits ηBits c margin precision τ M
    let rank τ := encodedRank read p N ζBits ηBits c margin precision τ M
    (∀ τ σ x y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y) →
    ∃ Q' : PortSystem P B N, Q'.base = Q.base ∧
      (∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m) ∧ (∀ τ σ x i, Q'.pos τ M σ x i =
        if τ.frame.X (copyBase P concreteParams) σ x ∧ i.val < cap then pos τ M σ x i.val
        else none) ∧
      Q'.CoversRowsAt (estimates p B e₀) M ∧ (Q'.capAt M K entry rank).CoversRowsAt
      (estimates p B e₀) M := by
  intro E b cap pos entry rank htable
  have : NeZero N := ⟨((Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)).trans_le hcapN).ne'⟩
  have hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin) :=
    by linarith [concreteParams.θ_pos]
  have hζ0 : 0 < p.ζ := by
    rw [hζ]
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let keep (τ : RowTask P concreteParams) (σ : Environment P 3) (x : ZMod P) :=
    (ClampedRowDigits.candidateRow (descriptorCandidateRow Q p τ M hcover σ x fun _ _ => false)
      concreteParams.K b ηBits M (encodedIncrement read p N ζBits c margin τ M σ x)).keep
  have hpos τ σ x := encodedPos_eq Q p τ σ x hcover hline hb hζ hη hE hread
  obtain ⟨Q', hbase', hsame, hcov, hports⟩ := PortSystem.exists_at_of_retained p e₀ Q hcover
    hcapN b keep (fun τ σ x _ => htable τ σ x) fun τ σ x _ => (hpos τ σ x).1
  refine ⟨Q', hbase', hsame, fun τ σ x i => (hports τ σ x i).trans ?_, hcov, ?_⟩
  · simp only [pos]
    rw [(hpos τ σ x).2]
  exact PortSystem.coversRowsAt_capAt p b hθ hζ0 hζ1 hE (fun τ σ _ => htable τ σ)
    (fun τ σ _ x _ y => (encodedStreams_approx Q p τ σ x hcover hline hb hζ hη hE hread
      hprec).1 y)
    (fun τ σ _ x _ => (encodedStreams_approx Q p τ σ x hcover hline hb hζ hη hE hread
      hprec).2) hK hcov

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
