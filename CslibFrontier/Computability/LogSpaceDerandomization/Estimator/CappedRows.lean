/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowEstimateDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TaskOutputDigits

/-!
# Row digits computed from the reads

A row port at budget `M` is answered from the reads below `M`. Its position is `cappedPos`. The
estimate request at that position is checked, and an accepted request evaluates the row output
on the streams of the clamped row computed from the reads. A narrow task multiplies it by the
incoming gate and by the terminal multiplier. The gate comes from saturated counts of rounded
auxiliary scores of the clamped rows of all sources. The multiplier comes from the detector
reads at the previous budget.

These digits are defined here from the reads alone. Suppose the reads agree below `M` with a
port system that covers below `M` and has the positions `cappedPos` at `M`. Then the digits
represent the port value at `M`. The row reads of `cappedReads` can therefore be built with
these digits, and only the vector reads remain to be supplied.

## Main definitions

* `cappedRowDigits`: the digits of a port at budget `M`, from the reads.
* `cappedRowRead`: the same digits on stored calls and natural-number cursors.

## Main results

* `cappedRowDigits_congr`: the digits at budget `M` read only the calls below `M`.
* `cappedReads_row`: reads built with `cappedRowRead` answer every row call by it.
* `cappedRowDigits_value`: under agreement below `M`, the digits represent the port value.
* `PortSystem.exists_cappedPos_readAgrees_of_vectors`: if the vector reads at each clock are
  correct once the positions and lower answers are, one port system with the positions
  `cappedPos` covers every budget. It agrees at every budget with the reads built from
  `cappedRowRead`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime]

open Classical in
/-- The digits of port `port` of a row at budget `M` and cursor `x`, computed from the reads.
A port without a position `cappedPos` reads zero. Otherwise the estimate request at the position
`y` selects one of two outputs, in the port unit `2 ^ c`. The first is the row output on the
streams `encodedStreams` of the clamped row. For a narrow task, it is that output times the
incoming gate and the terminal multiplier. The gate counts the sources whose rounded auxiliary
score, computed from the same streams, falls into each bucket, saturated at the incoming cap.
The multiplier reads the terminal detectors of the call at cursor `y`. -/
@[expose] noncomputable def cappedRowDigits (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    ℕ → Dig :=
  (cappedPos read p N ζBits ηBits c margin precision K τ M σ x port).elim
    (fun _ => zeroDig) fun y =>
    let s := c + 4 + margin + 3
    let output (z : ZMod P) (expr : NumExpr RowOutputInput) :=
      (encodedStreams read p N ζBits ηBits c margin τ M σ z).rowOutputDigits expr
        (encodedPos read p N ζBits ηBits c margin τ M σ z) concreteParams.K
        (compatibleCapacity concreteParams.K 1 0) (some y)
    let sources : Finset (ZMod P) := {z | τ.frame.X (copyBase P concreteParams) σ z}
    let count (t q : ℕ) := min concreteParams.incomingCap
      #{z ∈ sources | scoreWord (output z (unitRowExpr s .auxiliary)) t = q}
    let operand : NarrowOutputInput → ℕ → Dig
      | .row => output x ((RowTaskData.ofTask τ).outputExpr s c ζBits concreteParams.k)
      | .gate => columnGateFromRankDigits (scoreBucketRankDigit count concreteParams.incomingCap)
      | .multiplier => (⟨.ofTask τ, M, ofEnv σ, port.val⟩ : RowCallData concreteParams.m)
          |>.columnMultiplierDigits concreteParams.k fun v => read.vector v y.val
    fun t => rowEstimateDigit
      ((RowTaskData.ofTask τ).estimateRequest P concreteParams.k p.A M (ofEnv σ) y.val t) operand

/-- **The row digits at budget `M` read only the calls below `M`.** The positions and streams
read only lower calls. The multiplier reads the previous budget, which exists whenever the
estimate request is accepted. -/
theorem cappedRowDigits_congr {read read' : DescriptorRead concreteParams.m} {M : ℕ}
    (h : read.EqBelow read' M) (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedRowDigits read p N ζBits ηBits c margin precision K τ M σ port x =
      cappedRowDigits read' p N ζBits ηBits c margin precision K τ M σ port x := by
  have streams : encodedStreams read p N ζBits ηBits c margin τ M σ =
      encodedStreams read' p N ζBits ηBits c margin τ M σ := by
    funext x
    simp only [encodedStreams, encodedRowDigits_congr h]
  have pos : encodedPos read p N ζBits ηBits c margin τ M σ =
      encodedPos read' p N ζBits ηBits c margin τ M σ := by
    funext x
    simp only [encodedPos, encodedRowDigits_congr h]
  unfold cappedRowDigits
  rw [cappedPos_congr h, streams, pos]
  generalize cappedPos read' p N ζBits ηBits c margin precision K τ M σ x port = q
  cases q with
  | none => rw [Option.elim_none, Option.elim_none]
  | some y =>
    rw [Option.elim_some, Option.elim_some]
    funext t
    rw [RowTaskData.estimateRequest_ofTask]
    split
    · next hopen =>
      have hM : 0 < M := (Nat.zero_le _).trans_lt hopen.1
      congr 1
      funext i
      cases i
      · dsimp only
      · dsimp only
      · dsimp only
        refine RowCallData.columnMultiplierDigits_congr _ _ fun l => ?_
        rw [RowCallData.terminalDetectorCall_ofTask,
          h.vector ⟨_, M - 1, _⟩ (Nat.sub_lt hM Nat.one_pos)]
    · rw [rowEstimateDigit_none, rowEstimateDigit_none]

variable (P) in
/-- The digits `cappedRowDigits` on a stored call, at the call's own clock and a natural-number
cursor. A call that stores an invalid frame or a port of at least `N` reads zero. -/
@[expose] noncomputable def cappedRowRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (z : ℕ) : ℕ → Dig :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t ∧
      r.port < N then
    cappedRowDigits read p N ζBits ηBits c margin precision K (r.task.toTask h.1 h.2.1) r.clock
      (toEnv P r.environment) ⟨r.port, h.2.2⟩ z
  else fun _ => zeroDig

/-- On the stored call of a task, environment, port and cursor, the read digits are
`cappedRowDigits`. -/
theorem cappedRowRead_ofTask (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
    {N : ℕ} (ζBits ηBits c margin precision K : ℕ) (τ : RowTask P concreteParams) (M : ℕ)
    (σ : Environment P 3) (port : Fin N) (x : ZMod P) :
    cappedRowRead P read p N ζBits ηBits c margin precision K
        ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val =
      cappedRowDigits read p N ζBits ηBits c margin precision K τ M σ port x := by
  rw [cappedRowRead,
    dite_eq_left_of_eq_true (eq_true ⟨τ.frame.ne, τ.frame.usage_le, port.isLt⟩)]
  simp only [RowTaskData.toTask_ofTask, toEnv_ofEnv, ZMod.natCast_zmod_val]

/-- The read digits of a call read only the calls below its clock. -/
theorem cappedRowRead_congr {read read' : DescriptorRead concreteParams.m}
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (h : read.EqBelow read' r.clock) :
    cappedRowRead P read p N ζBits ηBits c margin precision K r =
      cappedRowRead P read' p N ζBits ηBits c margin precision K r := by
  funext z
  simp only [cappedRowRead, cappedRowDigits_congr h]

/-- **Reads built with the row digits `cappedRowRead` answer every row call by `cappedRowRead`
of themselves.** -/
theorem cappedReads_row (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (r : RowCallData concreteParams.m) :
    let read := cappedReads P p N ζBits ηBits c margin precision K basePort baseCount
      (fun _ read => cappedRowRead P read p N ζBits ηBits c margin precision K) vecStep
    read.row r = cappedRowRead P read p N ζBits ηBits c margin precision K r :=
  DescriptorRead.ofSteps_row r fun _ _ h =>
    cappedRowRead_congr p N ζBits ηBits c margin precision K r h

variable {N : ℕ} {B : HierarchyBase concreteParams}

open Classical in
/-- **The row digits represent the port value.** Suppose the reads agree below `M` with a port
system that covers below `M` and has the positions `cappedPos` at `M`. Then the digits of every
port at `M` represent its value in the port unit `2 ^ c`. The row output is evaluated on the
clamped rows, in the stream unit `2 ^ (c + 7 + margin)`, and these are the tables at `M` by
`htable`. -/
theorem cappedRowDigits_value (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem P B N) {M ζBits ηBits c margin precision K : ℕ}
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt (estimates p B e₀) m)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hθ : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (read : DescriptorRead concreteParams.m) (hread : read.Agrees Q (estimates p B e₀) c M 1)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (port : Fin N) (x : ZMod P)
    (htable : ∀ y, taskTable p B (estimates p B e₀) M τ (taskFn p τ) σ x y =
      taskClamped p B (estimates p B e₀) M (c + 4 + margin) τ (taskFn p τ) σ x y)
    (hpos : Q.pos τ M σ x port = cappedPos read p N ζBits ηBits c margin precision K τ M σ x port) :
    (2 : ℝ) ^ c * streamVal (fun t =>
      (cappedRowDigits read p N ζBits ηBits c margin precision K τ M σ port x t).val) =
      Q.val (estimates p B e₀) τ M σ x port := by
  have : NeZero N := ⟨fun h => (h ▸ port).elim0⟩
  have hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin) :=
    by linarith [concreteParams.θ_pos]
  obtain ⟨-, -, hk, hQ⟩ := caps_le_of_lineCap_le hline
  have hrounds : concreteParams.k + 2 ≤ 2 ^ (c + 4 + margin + 3) :=
    hk.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hζ0 : 0 < p.ζ := by
    rw [hζ]
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have inputs (z : ZMod P) :=
    encodedStreams_inputs Q p τ σ z hcover hline hb hζ hη hE hread
  have values (z : ZMod P) :=
    encodedStreams_value Q p τ σ z hcover hline hb hζ hη hE hread
  rw [PortSystem.val, hpos]
  unfold cappedRowDigits
  cases cappedPos read p N ζBits ηBits c margin precision K τ M σ x port with
  | none => simp [streamVal, zeroDig]
  | some y =>
    dsimp only [Option.elim]
    rw [estimates_row_eq]
    obtain ⟨hlist, dz, hnorm, hzNorm⟩ := inputs x
    obtain ⟨hw, hz⟩ := values x
    have output := (encodedStreams read p N ζBits ηBits c margin τ M σ x).taskOutputDigits_value
      τ p (c + 4 + margin + 3) c ζBits hlist (NormalizedRow.rank_pos concreteParams) dz
      (fun _ _ y _ => (abs_le.mp (hnorm y 0)).2) (fun _ _ y _ => hw y 0) hzNorm hz hζ hrounds hQ
      y (hnorm y) (hw y)
    refine rowEstimateDigit_value p τ M c σ x y _ (fun _ => output.2.trans (htable y).symm)
      (fun _ _ => output.1) (fun _ _ => ?_) (fun enabled _ => ?_)
    · refine taskGateDigits_value p M (c + 4 + margin) τ σ y hθ hζ0.le hζ1 hE _ _
        (fun _ _ _ _ => rfl) fun z _ => ?_
      obtain ⟨hlist, dz, hnorm, hzNorm⟩ := inputs z
      obtain ⟨hw, hz⟩ := values z
      exact (encodedStreams read p N ζBits ηBits c margin τ M σ z).unitRowDigits_value
        (c + 4 + margin + 3) .auxiliary hlist (NormalizedRow.rank_pos concreteParams) dz
        (fun _ _ y _ => (abs_le.mp (hnorm y 0)).2) (fun _ _ y _ => hw y 0) hzNorm hz y
        (hnorm y 0) (hw y 0)
    · have hM : 0 < M := (Nat.zero_le _).trans_lt enabled.1
      refine RowCallData.columnMultiplierDigits_value τ M port.val σ y
        (fun v => read.vector v y.val) (hE (M - 1)) fun _ _ i _ => ?_
      rw [RowCallData.terminalDetectorCall_ofTask]
      exact hread.vector _ (M - 1) σ y (by omega)

open Classical in
/-- **One port system agreeing with reads whose rows are computed from the reads.** This
assumes that the reads answer each clock's vectors correctly once their positions and lower
answers are right. Consider reads built with the positions `cappedPositionRead` and the row
digits `cappedRowRead`, agreeing with `Q₀` on the base ports. Suppose that at each clock `M`
their vectors agree with every port system that covers below `M`, has the positions
`cappedPos` through `M`, and agrees with the reads below `M`. Then the port system with the
positions `cappedPos` covers every budget and agrees with the reads at every budget. -/
theorem PortSystem.exists_cappedPos_readAgrees_of_vectors (p : EstimatorParams)
    (e₀ : ZMod P → ℝ) (Q₀ : PortSystem P B N)
    {ζBits ηBits c margin precision K : ℕ}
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
    (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ)
    (vecStep : ℕ → DescriptorRead concreteParams.m → VecCallData → ℕ → ℕ → Dig)
    (read : DescriptorRead concreteParams.m)
    (hread : read = cappedReads P p N ζBits ηBits c margin precision K basePort baseCount
      (fun _ read => cappedRowRead P read p N ζBits ηBits c margin precision K) vecStep)
    (h₀ : read.Agrees Q₀ (estimates p B e₀) c 0 1)
    (hvecs : ∀ M (Q : PortSystem P B N), Q.base = Q₀.base →
      (∀ k < M, Q.CoversRowsAt (estimates p B e₀) k) →
      (∀ k ≤ M, ∀ τ, Q.pos τ k = cappedPos read p N ζBits ηBits c margin precision K τ k) →
      read.Agrees Q (estimates p B e₀) c M 1 →
      ∀ v σ (x : ZMod P),
        (streamVal fun t => (read.vector ⟨.ofTask v, M, ofEnv σ⟩ x.val t).val) =
          (estimates p B e₀ M).vec v σ x) :
    ∃ Q : PortSystem P B N, Q.base = Q₀.base ∧
      (∀ M τ, Q.pos τ M = cappedPos read p N ζBits ηBits c margin precision K τ M) ∧
      ∀ M, Q.CoversRowsAt (estimates p B e₀) M ∧ read.Agrees Q (estimates p B e₀) c M 1 := by
  subst hread
  refine PortSystem.exists_cappedPos_readAgrees_of_rows p e₀ Q₀ hcapN hline hθ hζ hη hE
    hprec hK htable _ h₀
    (cappedReads_position p N ζBits ηBits c margin precision K basePort baseCount _ vecStep)
    fun M Q hQb hcov hpos hagree => ⟨fun τ σ port x => ?_, hvecs M Q hQb hcov hpos hagree⟩
  rw [cappedReads_row, cappedRowRead_ofTask]
  exact cappedRowDigits_value p e₀ Q (fun hk => hcov _ hk) hline hθ hζ hη hE _ hagree τ σ port x
    (htable M τ σ x) (by rw [hpos M le_rfl τ])

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
