/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BasePorts
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedVectors
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Decision
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Induction

/-!
# The start estimate from the reads built budget by budget

The reads of an input are built budget by budget: positions, row digits and vector digits at each
budget are computed from the reads below it (`cappedPositionRead`, `cappedRowRead`,
`cappedVecRead`), over the outgoing ports `PairedTimeLayerFamily.outPortNat` of the input. The
vector digits at the start task, the estimator budget and the primary copy of the start vertex
represent the start estimate exactly, for every environment. A prefix of seven digits is
therefore within `1 / 8` of it.

The constants of the reads (`ReaderParams`) depend only on the hierarchy parameters, and constants
meeting the precision conditions exist (`ReaderParams.exists_valid`).

This is the mathematical content of an evaluator. What remains for
`PairedTimeLayerFamily.EvaluatorInLogSpace`, through `EvaluatorInLogSpace.of_approx`, is that the
digit prefix is computed by a machine in logarithmic space.

## Main definitions

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ReaderParams`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ReaderParams.Valid`: the
  constants of the reads and their precision conditions.
* `Cslib.Complexity.PairedTimeLayerFamily.rewardDigits`: the digits of the reward of an input.
* `Cslib.Complexity.PairedTimeLayerFamily.idealReads`: the reads of an input built budget by
  budget.
* `Cslib.Complexity.PairedTimeLayerFamily.idealStartDigits`: their digits of the start estimate.

## Main results

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ReaderParams.exists_valid`: valid
  constants exist.
* `Cslib.Complexity.PairedTimeLayerFamily.streamVal_rewardDigits`: the reward digits represent
  the reward.
* `Cslib.Complexity.PairedTimeLayerFamily.streamVal_idealStartDigits`: the digits represent the
  start estimate.
* `Cslib.Complexity.PairedTimeLayerFamily.abs_idealStartPrefix_sub_startEstimate_lt`: a prefix of
  seven digits is within `1 / 8` of the start estimate.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression NormalizedMoments

/-- The constants of the reads built budget by budget. They do not depend on the input. -/
structure ReaderParams where
  /-- The row digits use the unit `2 ^ c`. -/
  c : ℕ
  /-- The rows are clamped at the exponent `c + 4 + margin`. -/
  margin : ℕ
  /-- The bits of precision of the compressed rows. -/
  precision : ℕ
  /-- The bound on the columns of a capped row, up to one. -/
  K : ℕ
  /-- The number of ports of a row. -/
  N : ℕ
  /-- The vector lines use the unit `2 ^ (c + r)`. -/
  r : ℕ

/-- The precision conditions on the constants of the reads. They concern the hierarchy
parameters `concreteParams` only. -/
structure ReaderParams.Valid (q : ReaderParams) : Prop where
  /-- There are enough ports for the capped rows. -/
  capacity : compatibleCapacity concreteParams.K 1 0 ≤ q.N
  /-- The sum of the ports of a row fits into the vector unit. -/
  ports : q.N ≤ 2 ^ q.r
  /-- The lines fit into the row unit. -/
  line : lineCap concreteParams ≤ (2 : ℝ) ^ q.c
  /-- The clamping range covers the increments and the saturation threshold of the decoders. -/
  clamp : max 1 (max concreteParams.toHierarchyParams.atomCap (max (entryCap concreteParams) 16)) +
      2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
    (2 : ℝ) ^ (q.c + 4 + q.margin)
  /-- The precision of the compressed rows resolves the clamped range. -/
  precision : 6 * (2 : ℝ) ^ (q.c + 4 + q.margin + 3) ≤
    concreteParams.θ / 10000 * 2 ^ q.precision
  /-- The column bound covers the columns of a row. -/
  columns : concreteParams.incomingCap ≤ q.K + 1

namespace ReaderParams

/-- **Valid constants of the reads exist.** -/
theorem exists_valid : ∃ q : ReaderParams, q.Valid := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (lineCap concreteParams) one_lt_two
  obtain ⟨margin, hmargin⟩ := pow_unbounded_of_one_lt
    (max 1 (max concreteParams.toHierarchyParams.atomCap (max (entryCap concreteParams) 16)) +
      2 * (scaleCount concreteParams + 1) * lineCap concreteParams) one_lt_two
  have hθ : 0 < concreteParams.θ / 10000 := by
    have := concreteParams.θ_pos
    positivity
  obtain ⟨precision, hprec⟩ := pow_unbounded_of_one_lt
    (6 * (2 : ℝ) ^ (c + 4 + margin + 3) / (concreteParams.θ / 10000)) one_lt_two
  have hcm : (2 : ℝ) ^ margin ≤ 2 ^ (c + 4 + margin) :=
    pow_le_pow_right₀ one_le_two (by omega)
  refine ⟨⟨c, margin, precision, concreteParams.incomingCap,
    compatibleCapacity concreteParams.K 1 0, compatibleCapacity concreteParams.K 1 0⟩,
    le_rfl, Nat.lt_two_pow_self.le, hc.le, (hmargin.trans_le hcm).le, ?_, Nat.le_succ _⟩
  rw [div_lt_iff₀ hθ] at hprec
  change 6 * (2 : ℝ) ^ (c + 4 + margin + 3) ≤ concreteParams.θ / 10000 * 2 ^ precision
  linarith

end ReaderParams

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix Cslib.LogSpaceDerandomization Cslib.Probability
  Cslib.LogSpaceDerandomization.HierarchyParams
      Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.SignedDigitStream NormalizedMoments
  Cslib.RowCompression

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)

/-- The digits of the reward of an input at a cursor `z`: the unit bit `unitBitDigit 0` if the
input accepts from `z`, and zero digits otherwise. -/
@[expose] def rewardDigits (a : α) (z t : ℕ) : Dig :=
  if F.acceptBool a z = true then unitBitDigit 0 t else zeroDig

/-- The reward digits represent the reward on the field. -/
theorem streamVal_rewardDigits {P : ℕ} (a : α) (y : ZMod P) :
    (streamVal fun t => (F.rewardDigits a y.val t).val) = F.fieldReward P a y := by
  unfold fieldReward
  cases h : F.acceptBool a y.val
  · simp [rewardDigits, h, zeroDig, streamVal]
  · simp [rewardDigits, h, streamVal_unitBitDigit]

variable (q : ReaderParams) (s : StartParams)

/-- The reads of an input built budget by budget, with the constants `q` and the estimator
parameters of `s`: the base ports `outPortNat` with their counts `outCount`, positions
`cappedPositionRead`, row digits `cappedRowRead` and vector digits `cappedVecRead` with the reward
digits `rewardDigits`, each computed from the reads below its budget. -/
@[expose] noncomputable def idealReads (a : α) : DescriptorRead concreteParams.m :=
  cappedReads (F.modulus s a) (s.toParams (F.logSize a)) q.N s.ζBits s.ηBits q.c q.margin
    q.precision q.K (fun u p => (F.outPortNat a u p).map Prod.fst) (F.outCount a)
    (fun _ read => cappedRowRead (F.modulus s a) read (s.toParams (F.logSize a)) q.N s.ζBits
      s.ηBits q.c q.margin q.precision q.K)
    (fun _ read => cappedVecRead (F.modulus s a) read (s.toParams (F.logSize a)) q.N s.ζBits
      s.ηBits q.c q.margin q.r (F.rewardDigits a))

/-- The digits that the reads of an input give for the start task at the estimator budget, an
environment and the primary copy of the start vertex. -/
@[expose] noncomputable def idealStartDigits (a : α) (σ : Environment (F.modulus s a) 3) :
    ℕ → Dig :=
  (F.idealReads q s a).vector
    ⟨.ofTask (startTask (F.modulus s a) (F.logSize a)), 8 * s.budget * F.logSize a, ofEnv σ⟩
    (F.startCopy concreteParams a)

variable {F q s}

/-- A valid number of ports is at least two, the number of outgoing ports of a vertex. -/
private theorem two_le_N (hq : q.Valid) : 2 ≤ q.N := by
  refine le_trans ?_ hq.capacity
  have hK := NormalizedRow.rank_pos concreteParams
  unfold compatibleCapacity
  nlinarith [Nat.one_le_two_pow (n := 64 * dyadicSlack 1 0)]

open Classical in
/-- **The reads represent the start estimate.** For valid constants of the reads and of the
estimator, the digits that the reads built budget by budget give at the start task, the estimator
budget and the primary copy of the start vertex represent the start estimate, in every
environment. -/
theorem streamVal_idealStartDigits (hq : q.Valid) (hs : s.Valid concreteParams) (a : α)
    (σ : Environment (F.modulus s a) 3) :
    (streamVal fun t => (F.idealStartDigits q s a σ t).val) =
      F.startEstimate concreteParams s a σ := by
  let P := F.modulus s a
  let L := F.logSize a
  let p := s.toParams L
  let B := F.hierarchyBase concreteParams a
  let E := estimates p B (F.fieldReward P a)
  have hN := two_le_N hq
  obtain ⟨h0, -, -⟩ := hs L P B (F.three_le_logSize a) (F.dim_le_two_pow a) (lt_modulus a)
    (modulus_le a)
  have hdim : F.dim a ≤ P := by simpa [B, HierarchyBase.size, hierarchyBase] using h0
  have hζ0 : 0 < p.ζ := by
    change 0 < ((2 : ℝ) ^ s.ζBits)⁻¹
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    change ((2 : ℝ) ^ s.ζBits)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have he (y : ZMod P) : F.fieldReward P a y ∈ Set.Icc 0 1 := by
    unfold fieldReward
    cases F.acceptBool a y.val <;> simp
  have hE (m : ℕ) := shaped_estimates (B := B) hζ0 he m
  let Q₀ : PortSystem P B q.N :=
    { pos := fun _ _ _ _ _ => none
      base := fun x i => F.basePort a P x i.val
      pos_inj := by simp
      base_inj := fun _ _ _ _ h h' => Fin.ext (basePort_inj hdim h h')
      base_cover := fun _ _ h => by
        obtain ⟨i, hi, h⟩ := basePort_cover h0 h
        exact ⟨⟨i, by omega⟩, h⟩ }
  have hcount : (F.idealReads q s a).baseCount = F.outCount a := by
    simp only [idealReads, cappedReads, DescriptorRead.ofSteps_baseCount]
  have h₀ : (F.idealReads q s a).Agrees Q₀ E q.c 0 1 :=
    { basePort := fun x i => by
        simp only [Q₀, idealReads, cappedReads, DescriptorRead.ofSteps_basePort, basePort,
          Option.map_map]
        cases h : F.outPortNat a x.val i.val with
        | none => rfl
        | some vq =>
          obtain ⟨-, -, hv, -⟩ := F.bounds_of_outPortNat_eq_some a h
          exact congrArg some (ZMod.val_natCast_of_lt (hv.trans_le hdim))
      baseCount_le := fun x i => hcount ▸ F.outCount_le_two a x.val i.val
      stage := fun x i y h => hcount ▸ stage_basePort h0 h
      position := fun _ _ _ _ _ h => absurd h (Nat.not_le_of_gt (Nat.succ_pos _))
      row := fun _ _ _ _ _ h => absurd h (Nat.not_le_of_gt (Nat.succ_pos _))
      vector := fun _ _ _ _ h => absurd h (Nat.not_le_of_gt (Nat.succ_pos _)) }
  have hθ : concreteParams.θ ≤
      max 1 (max concreteParams.toHierarchyParams.atomCap (max (entryCap concreteParams) 16)) :=
    concreteParams.θ_lt_θ₂.le.trans ((le_max_right _ _).trans
      (concreteParams.toHierarchyParams.atomCap_gt.le.trans
        ((le_max_left _ _).trans (le_max_right _ _))))
  have htable (M : ℕ) (τ : RowTask P concreteParams) (σ : Environment P 3) (x y : ZMod P) :=
    taskTable_eq_taskClamped_of_le (B := B) (M := M)
      ((add_le_add_left (le_max_right _ _) _).trans hq.clamp) hζ0 hζ1 hE τ σ x y
  obtain ⟨Q, -, -, hQ⟩ := PortSystem.exists_cappedPos_readAgrees p (F.fieldReward P a) Q₀
    hq.capacity hq.ports hq.line (by linarith [hq.clamp]) rfl rfl hE hq.precision hq.columns
    htable _ _ (F.rewardDigits a) (F.streamVal_rewardDigits a) (F.idealReads q s a) rfl h₀
  have h := (hQ (8 * s.budget * L + 1)).2.vector (startTask P L) (8 * s.budget * L) σ
    (F.startCopy concreteParams a : ZMod P) le_rfl
  rw [ZMod.val_cast_of_lt (three_quarters_startEstimate (F := F) hs a).1] at h
  exact h

/-- **A digit prefix approximates the start estimate.** For valid constants, the first seven
digits that the reads give for the start estimate are within `1 / 8` of it, in every
environment. This is the approximation that `EvaluatorInLogSpace.of_approx` takes, with the
approximation `fun ⟨a, σ⟩ (j : Fin 7) => F.idealStartDigits q s a σ j`. -/
theorem abs_idealStartPrefix_sub_startEstimate_lt (hq : q.Valid) (hs : s.Valid concreteParams)
    (a : α) (σ : Environment (F.modulus s a) 3) :
    |∑ j : Fin 7, ((F.idealStartDigits q s a σ j).val : ℝ) / 2 ^ (j : ℕ) -
      F.startEstimate concreteParams s a σ| < 1 / 8 := by
  have h := abs_streamVal_sub_streamPrefix_le (isSignedStream_val (F.idealStartDigits q s a σ)) 6
  rw [streamVal_idealStartDigits hq hs, abs_sub_comm] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => ((F.idealStartDigits q s a σ j).val : ℝ) / 2 ^ j)]
  exact h.trans_lt (by norm_num)

end Cslib.Complexity.PairedTimeLayerFamily
