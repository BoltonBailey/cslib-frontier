/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedRows
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorLineDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MidpointRewardDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorEstimateDigits

/-!
# Vector digits computed from the reads

A vector call at budget `M` is answered from the reads below `M`. The guarded estimate request
selects the base reward, zero, or the clamped prefix of the vector's lines at the budgets below
`M`, in the unit `2 ^ (c + r)`. A reward line is a midpoint or parent line read at the parent of
the cursor. A detector line is the rank of the scores of the sources of the score frame, from
saturated counts of the rounded scores, and zero when the score row is closed. The score of a
source is the score function of its clamped row, evaluated on the streams `encodedStreams`
computed from the reads, as for the gates of `cappedRowDigits`.

These digits are defined from the reads below `M` alone. If the reads agree below `M` with a
port system that covers below `M`, the digits represent the vector at `M`. With the row digits
`cappedRowRead`, the reads built budget by budget therefore agree at every budget with one port
system whose positions are `cappedPos`.

## Main definitions

* `cappedLineDigit`: the digits of a line of a vector at a budget, from the reads.
* `cappedVecRead`: the digits of a stored vector call, from the reads below its clock.

## Main results

* `cappedVecRead_value`: under agreement below `M`, the digits represent the vector at `M`.
* `PortSystem.exists_cappedPos_readAgrees`: the reads built from `cappedPositionRead`,
  `cappedRowRead` and `cappedVecRead` agree at every budget with one port system whose positions
  are `cappedPos` and which covers every budget.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime]

open Classical in
/-- The digits of line `i` of the vector task `v` at budget `b`, environment `σ` and cursor `x`,
in the unit `2 ^ (c + r)`, computed from the reads at clock `b`. A detector line is zero when its
score row is closed at `b`, and otherwise the rank of the scores of the sources of the score
frame, from saturated counts of their rounded scores. The score of a source `z` is the score
function at `x` of the clamped score row from `z`, on the streams `encodedStreams`. A reward line
is the midpoint line or, delayed into the common unit, the parent line, as selected by the line
number. -/
@[expose] noncomputable def cappedLineDigit (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin r : ℕ) (v : VecTask P) (b : ℕ)
    (σ : Environment P 3) (x : ZMod P) (i : ℕ) : ℕ → Dig :=
  let w : VecCallData := ⟨.ofTask v, b, ofEnv σ⟩
  match v.kind with
  | .detector d =>
    let τ := v.score (HP := concreteParams) d
    let score (z : ZMod P) : ℕ → Dig :=
      (encodedStreams read p N ζBits ηBits c margin τ b σ z).rowOutputDigits
        (unitRowExpr (c + 4 + margin + 3) .score)
        (encodedPos read p N ζBits ηBits c margin τ b σ z) concreteParams.K
        (compatibleCapacity concreteParams.K 1 0) (some x)
    let sources : Finset (ZMod P) := {z | v.scoreFrame.X (copyBase P concreteParams) σ z}
    let count (t q : ℕ) := min concreteParams.J #{z ∈ sources | scoreWord (score z) t = q}
    if Open p.A b τ.rank v.scoreFrame.a v.scoreFrame.u then
      delayDigits (c + r) (scoreBucketRankDigit count concreteParams.J)
    else fun _ => zeroDig
  | .reward =>
    let q := VecKind.reward.lineAt concreteParams.m i
    if q.1 then
      w.midpointRewardDigit P concreteParams.k N r q.2 read.position read.row read.vector x.val
    else delayDigits (c + r) (w.parentRewardDigit P concreteParams.k q.2 read.vector x.val)

variable (P) in
/-- The digits of a stored vector call at a natural-number cursor `z`, computed from the reads
below the call's clock. The guarded estimate request selects the base digits `base z`, zero, or
the clamped prefix of the lines `cappedLineDigit` in the unit `2 ^ (c + r)`. The lines read the
reads restricted to the clocks below the call's clock. -/
@[expose] noncomputable def cappedVecRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin r : ℕ) (base : ℕ → ℕ → Dig) (w : VecCallData)
    (z : ℕ) : ℕ → Dig :=
  let low := read.splice
    ⟨fun _ _ => none, fun _ _ => 0, fun _ _ => none, fun _ _ _ => zeroDig, fun _ _ _ => zeroDig⟩
    w.clock
  let v : VecTask P := ⟨w.task.role, w.task.u, w.task.ss.map (↑), w.task.stage, w.task.kind⟩
  w.vectorEstimateDigit P concreteParams.m concreteParams.k p.A p.walk (c + r) z (base z)
    fun i line => cappedLineDigit low p N ζBits ηBits c margin r v line.clock
      (toEnv P line.environment) z i

/-- **The vector digits at clock `M` read only the calls below `M`.** -/
private theorem cappedVecRead_congr {read read' : DescriptorRead concreteParams.m}
    (p : EstimatorParams) (N ζBits ηBits c margin r : ℕ) (base : ℕ → ℕ → Dig) (w : VecCallData)
    (h : read.EqBelow read' w.clock) :
    cappedVecRead P read p N ζBits ηBits c margin r base w =
      cappedVecRead P read' p N ζBits ηBits c margin r base w := by
  unfold cappedVecRead
  rw [DescriptorRead.splice_eq_of_eqBelow h]

variable {N : ℕ} {B : HierarchyBase concreteParams}

open Classical in
/-- A line of a vector task over shaped estimates is bounded by `K` table entries: a midpoint
line sums at most `K` nonzero entries of its correction row. -/
private theorem abs_line_le (E : Estimates P concreteParams) (hE : E.Shaped) (v : VecTask P)
    (q : Bool × Fin (concreteParams.m + 1)) (σ : Environment P 3) (x : ZMod P) :
    |v.line E.row E.vec (v.weights E.vec) q σ x| ≤
      concreteParams.K * tableCap concreteParams := by
  have hcap : (0 : ℝ) ≤ tableCap concreteParams := zero_le_one.trans one_le_tableCap
  have hK : (1 : ℝ) ≤ concreteParams.K :=
    Nat.one_le_cast.mpr (FourthRootHierarchyParams.NormalizedRow.rank_pos concreteParams)
  have hone : (1 : ℝ) ≤ concreteParams.K * tableCap concreteParams :=
    one_le_mul_of_one_le_of_one_le hK one_le_tableCap
  have hwa {w a X : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc 0 X) : |w * a| ≤ X :=
    (abs_of_nonneg (mul_nonneg hw.1 ha.1)).trans_le ((mul_le_of_le_one_left ha.1 hw.2).trans ha.2)
  rw [VecTask.line]
  split
  · rw [abs_of_nonneg kthLargest_nonneg]
    exact (kthLargest_le hcap fun z _ => ((hE.row _).mem σ z x).2).trans
      (le_mul_of_one_le_left hcap hK)
  · split_ifs with hs hq
    · have h := productTable_mem (l := v.stage - 1) (K := concreteParams.K)
        (Z := (v.corrFrame q.2).Y (copyBase P concreteParams) (v.stage - 1))
        (F := E.row (v.corr q.2)) (B := fun σ z _ => E.vec v.next σ z) (C' := 1)
        (hE.row _).mem (fun σ z _ => hE.vec v.next σ z) (hE.row _).row σ
        (HierarchyBase.parent concreteParams x) x
      rw [mul_one] at h
      exact hwa (detectorWeight_mem _ _ _) h
    · exact (hwa (detectorWeight_mem _ _ _) (hE.vec _ σ _)).trans hone
    · simpa using hone.trans' zero_le_one

open Classical in
/-- **The line digits represent the line.** If the reads agree below `M` with a port system
that covers below `M`, the digits of each line at a budget `b < M` represent the line of the
estimates at `b`, in the unit `2 ^ (c + r)`. A detector's scores are evaluated on the clamped
score rows computed from the reads, which `hθ` fits into the clamp unit. A midpoint line sums
`N ≤ 2 ^ r` ports. -/
private theorem cappedLineDigit_value [NeZero N] (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem P B N) {M b ζBits ηBits c margin r : ℕ} (hb : b < M)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt (estimates p B e₀) m)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hθ : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p B e₀ m).Shaped) (hN : N ≤ 2 ^ r)
    (read : DescriptorRead concreteParams.m) (hread : read.Agrees Q (estimates p B e₀) c M 1)
    (v : VecTask P) (σ : Environment P 3) (x : ZMod P) (i : ℕ) :
    let E := estimates p B e₀ b
    (2 : ℝ) ^ (c + r) * streamVal (fun t =>
      (cappedLineDigit read p N ζBits ηBits c margin r v b σ x i t).val) =
      v.line E.row E.vec (v.weights E.vec) (v.kind.lineAt concreteParams.m i) σ x := by
  dsimp only
  have hdelay (s : ℕ → Dig) :
      (2 : ℝ) ^ (c + r) * streamVal (fun t => (delayDigits (c + r) s t).val) =
        streamVal (fun t => (s t).val) := by
    rw [streamVal_delayDigits, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  unfold cappedLineDigit
  cases hk : v.kind with
  | detector d =>
    dsimp only
    by_cases hopen : Open p.A b (v.score (HP := concreteParams) d).rank v.scoreFrame.a
      v.scoreFrame.u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hopen), hdelay, estimates_row_eq]
      refine detectorBucketRankDigit_value B p (estimates p B e₀) b d v σ x hk _ _ _
        (fun _ _ _ _ => rfl) fun z _ => ?_
      have hreads := hread.mono hb.le le_rfl
      have hcov : ∀ {m}, m < b → Q.CoversRowsAt (estimates p B e₀) m :=
        fun hm => hcover (hm.trans hb)
      have hbb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
          (2 : ℝ) ^ (c + 4 + margin) := by
        linarith [concreteParams.θ_pos]
      obtain ⟨hlist, dz, hnorm, hzNorm⟩ :=
        encodedStreams_inputs Q p (v.score d) σ z hcov hline hbb hζ hη hE hreads
      obtain ⟨hw, hz⟩ := encodedStreams_value Q p (v.score d) σ z hcov hline hbb hζ hη hE hreads
      exact (RetentionInputDigits.unitRowDigits_value _ (c + 4 + margin + 3) .score hlist
        (NormalizedRow.rank_pos concreteParams) dz (fun _ _ y _ => (abs_le.mp (hnorm y 0)).2)
        (fun _ _ y _ => hw y 0) hzNorm hz x (hnorm x 0) (hw x 0)).trans
        (rowEst_score_eq_clamped p B _ b (c + 4 + margin) d v σ z x hopen hθ hE).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hopen), estimates_row_eq,
        detectorLine_eq_zero_of_closed B p _ b d v σ x _ hk hopen]
      simp [streamVal, zeroDig]
  | reward =>
    dsimp only
    generalize VecKind.reward.lineAt concreteParams.m i = q
    rcases q with ⟨_ | _, j⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, hdelay]
      exact VecCallData.parentRewardDigit_value _ v b σ x j read.vector hk (hE b)
        fun _ w => hread.vector w b σ _ hb
    · simp only [↓reduceIte]
      refine VecCallData.midpointRewardDigit_value Q v b c r σ x j hk (hcover hb) (hE b) hN
        (tableCap_le_lineCap.trans hline) read.position read.row read.vector
        (fun _ port => ?_) (fun _ port => ?_) fun _ w z => hread.vector w b σ z hb
      all_goals rw [VecCallData.correctionCall_ofTask]
      · exact hread.position _ b σ port _ hb
      · exact hread.row _ b σ port _ hb

open Classical in
/-- **The vector digits represent the vector.** If the reads agree below `M` with a port system
that covers below `M`, and the base digits represent the initial reward `e₀`, the digits of
every vector call at `M` represent the vector of the estimates at `M`. The lines use the unit
`2 ^ (c + r)`, which bounds every line since `K ≤ N ≤ 2 ^ r` and `tableCap ≤ lineCap ≤ 2 ^ c`.
The detector scores are evaluated on clamped rows as in `cappedLineDigit_value`. -/
theorem cappedVecRead_value (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem P B N) {M ζBits ηBits c margin r : ℕ}
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt (estimates p B e₀) m)
    (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hθ : concreteParams.θ + 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N) (hN : N ≤ 2 ^ r)
    (base : ℕ → ℕ → Dig) (hbase : ∀ x : ZMod P, (streamVal fun t => (base x.val t).val) = e₀ x)
    (read : DescriptorRead concreteParams.m) (hread : read.Agrees Q (estimates p B e₀) c M 1)
    (v : VecTask P)
    (σ : Environment P 3) (x : ZMod P) :
    (streamVal fun t => (cappedVecRead P read p N ζBits ηBits c margin r base
      ⟨.ofTask v, M, ofEnv σ⟩ x.val t).val) = (estimates p B e₀ M).vec v σ x := by
  have : NeZero N := ⟨((Nat.two_pow_pos _).trans_le ((compatibleCapacity_bounds _ 1 0).2.trans
    hcapN)).ne'⟩
  let E' : ℕ → Estimates P concreteParams :=
    fun m => if m < M then estimates p B e₀ m else ⟨0, 0⟩
  have hv : (⟨(VecTaskData.ofTask v).role, (VecTaskData.ofTask v).u,
      (VecTaskData.ofTask v).ss.map (↑), (VecTaskData.ofTask v).stage,
      (VecTaskData.ofTask v).kind⟩ : VecTask P) = v := by
    cases v
    simp [VecTaskData.ofTask, Function.comp_def]
  have hKr : (concreteParams.K : ℝ) * tableCap concreteParams ≤ (2 : ℝ) ^ (c + r) := by
    rw [pow_add, mul_comm ((2 : ℝ) ^ c)]
    exact mul_le_mul (by exact_mod_cast ((compatibleCapacity_bounds _ 1 0).1.trans hcapN).trans hN)
      (tableCap_le_lineCap.trans hline) (zero_le_one.trans one_le_tableCap) (by positivity)
  have hvec : (estimates p B e₀ M).vec v σ x = vecEst p e₀ E' M v σ x := by
    rw [estimates_eq]
    rfl
  rw [hvec]
  unfold cappedVecRead
  simp only [hv, ZMod.natCast_zmod_val]
  refine vectorEstimateDigit_value p E' e₀ v M (c + r) σ x (base x.val) _ (fun _ => hbase x)
    (fun _ i b hbM env => ?_) fun _ i b hbM env => ?_
  · simpa only [E', hbM, ↓reduceIte, toEnv_ofEnv] using cappedLineDigit_value p e₀ Q hbM hcover
      hline hθ hζ hη hE hN _ hread.splice v env x i.val
  · simpa only [E', hbM, ↓reduceIte] using (abs_line_le _ (hE b) v _ env x).trans hKr

open Classical in
/-- **One port system agreeing with the reads built from the reads.** Consider the reads built
budget by budget with the positions `cappedPositionRead`, the row digits `cappedRowRead` and the
vector digits `cappedVecRead`, agreeing with `Q₀` on the base ports. They agree at every budget
with a port system whose positions are `cappedPos`, which covers every budget. The vector lines
use the unit `2 ^ (c + r)` with `N ≤ 2 ^ r`, and the base digits represent the initial reward
`e₀`. -/
theorem PortSystem.exists_cappedPos_readAgrees (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q₀ : PortSystem P B N) {ζBits ηBits c margin precision K r : ℕ}
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N) (hN : N ≤ 2 ^ r)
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
    (basePort : ℕ → ℕ → Option ℕ) (baseCount : ℕ → ℕ → ℕ) (base : ℕ → ℕ → Dig)
    (hbase : ∀ x : ZMod P, (streamVal fun t => (base x.val t).val) = e₀ x)
    (read : DescriptorRead concreteParams.m)
    (hread : read = cappedReads P p N ζBits ηBits c margin precision K basePort baseCount
      (fun _ read => cappedRowRead P read p N ζBits ηBits c margin precision K)
      (fun _ read => cappedVecRead P read p N ζBits ηBits c margin r base))
    (h₀ : read.Agrees Q₀ (estimates p B e₀) c 0 1) :
    ∃ Q : PortSystem P B N, Q.base = Q₀.base ∧
      (∀ M τ, Q.pos τ M = cappedPos read p N ζBits ηBits c margin precision K τ M) ∧
      ∀ M, Q.CoversRowsAt (estimates p B e₀) M ∧ read.Agrees Q (estimates p B e₀) c M 1 := by
  refine PortSystem.exists_cappedPos_readAgrees_of_vectors p e₀ Q₀ hcapN hline hθ hζ hη hE
    hprec hK htable basePort baseCount _ read hread h₀
    fun M Q _ hcov _ hagree v σ x => ?_
  subst hread
  rw [cappedReads_vector p N ζBits ηBits c margin precision K basePort baseCount _ _ _
    fun _ _ h => cappedVecRead_congr p N ζBits ηBits c margin r base _ h]
  exact cappedVecRead_value p e₀ Q (fun hk => hcov _ hk) hline hθ hζ hη hE hcapN hN base
    hbase _ hagree v σ x

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
