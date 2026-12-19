/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFixed.SubroutineWrap
public import CslibFrontier.DataStructure.WordRAM.Randomized.ObliviousSequence
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Fixed-Capacity Four-Russians Elimination for `Randomized.ObliviousSequenceImpl`

Compiles fixed-capacity randomized oblivious sequence data structures
(`Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl`) over `MixedOpFamily` operations
into plain `Basis.standard` implementations with lookup tables hidden in `[base, base + tabW)`,
assuming mid-operation memory confinement (`OblivInitAvoid`, `OblivStepsAvoid`). All subroutine
wrapping, lowering contexts, allocation/setup prefix certificates, and bank-environment wiring reuse
`Common.lean` and
`CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFixed.SubroutineWrap`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.ExecStepsAvoid`,
  `Cslib.DataStructure.WordRAM.FourRussians.OblivInitAvoid`,
  `Cslib.DataStructure.WordRAM.FourRussians.OblivStepsAvoid`: mid-operation store avoidance
  outside `[lo, hi)` for `Randomized.ObliviousSequenceImpl`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.elimMixed_obliviousSequence`,
  `Cslib.DataStructure.WordRAM.FourRussians.elimFriendly_space_obliviousSequence`,
  `Cslib.DataStructure.WordRAM.FourRussians.elimFriendly_fullWord_obliviousSequence`: table
  elimination theorems for general `(Lc, Lf)`, `O((max M 1) ^ δ)` space-efficient (`Lc = 0`), and
  full-word (`L = w`) regimes.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.Probability
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open scoped ENNReal

universe u v z

/-! ## §1. Fixed-Capacity `Randomized.ObliviousSequenceImpl` Elimination -/

/-- `Randomized.ExecStepsBy` specialized to step-level write avoidance outside `[lo, hi)`. -/
abbrev ExecStepsAvoid {B : Basis} {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (lo hi w base space : ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → PMF (SeqOutcome Latent S.Result (Data r_ds)) →
      PMF (SeqOutcome Latent S.Result (Data r_ds)) → ℝ≥0∞ → Prop :=
  Randomized.ExecStepsBy (ExecCodeDistAvoid lo hi w) P S Latent w base space encode decode

/-- Mid-operation write-avoidance invariant for fixed-capacity initialization `P.initSetup`. -/
@[expose] def OblivInitAvoid {B : Basis} {r_ds k_init w base : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {S : ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ} (lo hi : ℕ)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params) : Prop :=
  ∀ {x₁ : Data r_ds},
    x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
    ∃ ν₀ : PMF (LatentState C.Latent (Data r_ds)),
      ExecCodeDistAvoid lo hi w P.initSetup x₁ (ν₀.map LatentState.data)
        C.setupTime ∧
      C.initInv ν₀ ∧
      ∀ t ∈ ν₀.support,
        t.data.Bounded w ∧ t.data.regs P.frontierReg = base + C.space ∧
        Modifies (Block.mk base C.space).footprint x₁.mem t.data.mem

/-- Mid-operation write-avoidance invariant for fixed-capacity operation sequences `P.code`. -/
@[expose] def OblivStepsAvoid {B : Basis} {r_ds k_init w base : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {S : ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ} (lo hi : ℕ)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params) : Prop :=
  C.HasStepsBy (ExecStepsAvoid P S C.Latent lo hi w base C.space C.encode C.decode)

private def embSeqFixed {Latent : Type z} {Op : Type u} {Result : Op → Type v} {r nAux : ℕ}
    (aux : Fin nAux → ℕ) (t : SeqOutcome Latent Result (Data r)) :
    SeqOutcome Latent Result (Data (r + nAux)) :=
  ⟨t.latent, embedData aux t.data, t.transcript⟩

private def projSeqFixed {Latent : Type z} {Op : Type u} {Result : Op → Type v} {r nAux : ℕ}
    (t : SeqOutcome Latent Result (Data (r + nAux))) : SeqOutcome Latent Result (Data r) :=
  ⟨t.latent, t.data.comap (Fin.castAdd nAux), t.transcript⟩

private def embStepFixed {Latent : Type z} {α : Type v} {r nAux : ℕ}
    (aux : Fin nAux → ℕ) (q : StepOutcome Latent α (Data r)) :
    StepOutcome Latent α (Data (r + nAux)) :=
  ⟨q.latent, embedData aux q.data, q.result⟩

private theorem fixed_prepare_embedData {B B' : Basis} {r_ds k_init k' nAux : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init}
    {P' : Cslib.WordRAM.SubroutineCode B' (r_ds + nAux) k'}
    (hin : P'.input = Fin.addCases P.input (fun _ => false))
    {Op : Type u} (encode : Op → Fin r_ds → ℕ) (aux : Fin nAux → ℕ) (o : Op) (d : Data r_ds) :
    P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o (embedData aux d) =
      embedData aux (P.prepare encode o d) := by
  ext reg
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) reg
    · simp only [SubroutineCode.prepare, Data.prepare, hin, embedData, Fin.addCases_left,
        Fin.append_left]
    · simp only [SubroutineCode.prepare, Data.prepare, hin, embedData, Fin.addCases_right,
        Bool.false_eq_true, ↓reduceIte, Fin.append_right]
  · rfl

private theorem fixed_step_lower {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedSubCode hmS L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z} {w base Lc Lf space space' : ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (base + space')) (hle : L.B.tableWords Lc Lf + space ≤ space')
    {o : S.Op} {ν : PMF (SeqOutcome Latent S.Result (Data r_ds))}
    {μ_step : SeqOutcome Latent S.Result (Data r_ds) →
      PMF (StepOutcome Latent (S.Result o) (Data r_ds))}
    {T_step : SeqOutcome Latent S.Result (Data r_ds) → ℝ≥0∞}
    (hrep : ∀ t ∈ ν.support, (L.B.bank base w Lc Lf).Rep t.data.mem)
    (hstep : ∀ t ∈ ν.support,
      t.data.Bounded w ∧ (∀ i, P.input i = true → Fits w (encode o i)) ∧
      (P.prepare encode o t.data).Bounded w ∧
      ExecCodeDistAvoid base (base + L.B.tableWords Lc Lf) w (capMixedCode Lc Lf P.code)
        (P.prepare encode o t.data) ((μ_step t).map StepOutcome.data) (T_step t) ∧
      ∀ q ∈ (μ_step t).support,
        q.data.Bounded w ∧ decode o q.data.regs = some q.result ∧
        Modifies (Block.mk (base + L.B.tableWords Lc Lf) space).footprint t.data.mem q.data.mem) :
    let aux := subAuxRegs L.B mScr base space' w Lc Lf
    (∀ t' ∈ (ν.map (embSeqFixed aux)).support,
      t'.data.Bounded w ∧
      (∀ i, P'.input i = true → Fits w (Fin.addCases (encode o) (fun _ => 0) i)) ∧
      (P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o t'.data).Bounded w ∧
      ExecCodeDist w P'.code
        (P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o t'.data)
        (((μ_step (projSeqFixed t')).map (embStepFixed aux)).map StepOutcome.data)
        ((max 1 (K₀ + nScr) : ℕ) * T_step (projSeqFixed t')) ∧
      ∀ q' ∈ ((μ_step (projSeqFixed t')).map (embStepFixed aux)).support,
        q'.data.Bounded w ∧ decode o (q'.data.regs ∘ Fin.castAdd _) = some q'.result ∧
        Modifies (Block.mk base space').footprint t'.data.mem q'.data.mem) ∧
    ∀ t' ∈ (ν.bind fun t => (μ_step t).map (t.appendStep o)).support,
      (L.B.bank base w Lc Lf).Rep t'.data.mem := by
  intro aux
  refine ⟨fun t' ht' => ?_, fun t' ht' => ?_⟩
  · supp_cases ht' with ⟨t, ht, rfl⟩
    obtain ⟨hbd, hfi, hpbd, hdist, hq⟩ := hstep t ht
    obtain ⟨hcd, _⟩ := compileMixedSubCode_execCodeDistAvoid L hmS haw hok hflc hflf hfsp
      (x := P.prepare encode o t.data) (hrep t ht) hpbd hdist
    have hpr :
        P'.prepare (fun o => Fin.addCases (encode o) (fun _ => 0)) o (embedData aux t.data) =
          embedData aux (P.prepare encode o t.data) :=
      fixed_prepare_embedData hin_eq encode aux o t.data
    refine ⟨subAuxRegs_bounded hok hflc hflf hfsp hbd,
      Fin.addCases (fun i hi => by
          simpa only [Fin.addCases_left] using hfi i (by
            simpa only [hin_eq, Fin.addCases_left] using hi))
        (fun _ hi => by simp only [hin_eq, Fin.addCases_right, Bool.false_eq_true] at hi),
      hpr ▸ subAuxRegs_bounded hok hflc hflf hfsp hpbd,
      by simpa only [hc_eq, embSeqFixed, hpr, projSeqFixed, comap_embedData, PMF.map_comp,
           Function.comp_def, embStepFixed] using hcd,
      fun q' hq' => ?_⟩
    supp_cases hq' with ⟨q, hq0, rfl⟩
    obtain ⟨hqbd, hqdec, hqmod⟩ := hq q (by simpa only [PMF.mem_support_iff, ne_eq, projSeqFixed,
      embSeqFixed, comap_embedData] using hq0)
    exact ⟨subAuxRegs_bounded hok hflc hflf hfsp hqbd,
      by simpa only [embStepFixed, embedData, Function.comp_def, Fin.append_left] using hqdec,
      fun a ha => hqmod a fun hfa => ha (aux_mem_footprint_sub hle hfa)⟩
  · supp_cases ht' with ⟨t, ht, q, hq0, rfl⟩
    obtain ⟨_, _, _, _, hqall⟩ := hstep t ht
    obtain ⟨_, _, hqmod⟩ := hqall q hq0
    exact bank_rep_preserves_outside (hrep t ht) fun a h1 h2 =>
      hqmod a (by
        simp only [Block.mem_footprint, Block.Owns]
        omega)

private theorem execStepsAvoid_lower {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedSubCode hmS L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {Latent : Type z} {w base Lc Lf space space' : ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (base + space')) (hle : L.B.tableWords Lc Lf + space ≤ space')
    {ops : List S.Op} {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecStepsAvoid (capSubroutine Lc Lf P) S Latent base (base + L.B.tableWords Lc Lf)
      w (base + L.B.tableWords Lc Lf) space encode decode ops ν ν_final T_ops)
    (hrep : ∀ t ∈ ν.support, (L.B.bank base w Lc Lf).Rep t.data.mem) :
    let aux := subAuxRegs L.B mScr base space' w Lc Lf
    Randomized.ExecSteps P' S Latent w base space'
      (fun o => Fin.addCases (encode o) (fun _ => 0))
      (fun o regs => decode o (regs ∘ Fin.castAdd (subAuxCount qTab mScr)))
      ops (ν.map (embSeqFixed aux)) (ν_final.map (embSeqFixed aux))
      ((max 1 (K₀ + nScr) : ℕ) * T_ops) := by
  intro aux
  induction h with
  | nil ν =>
    rw [mul_zero]
    exact .nil _
  | @cons o os ν ν_fin μ_step T_step T_rest hstep _ ih =>
    obtain ⟨hstep', hrep'⟩ :=
      fixed_step_lower L mScr hmS P P' hin_eq hc_eq haw hok hflc hflf hfsp hle hrep hstep
    have hbind : ((ν.map (embSeqFixed aux)).bind fun t' =>
          ((μ_step (projSeqFixed t')).map (embStepFixed aux)).map (t'.appendStep o)) =
        (ν.bind fun t => (μ_step t).map (t.appendStep o)).map (embSeqFixed aux) := by
      rw [PMF.bind_map, PMF.map_bind]
      exact congrArg (ν.bind ·) (funext fun t => by
        simp only [PMF.map_comp, Function.comp_def, projSeqFixed, embSeqFixed, embStepFixed,
          comap_embedData, SeedCoupled.SeqOutcome.appendStep])
    have hcost : (∑' t', (ν.map (embSeqFixed aux)) t' *
          ((max 1 (K₀ + nScr) : ℕ) * T_step (projSeqFixed t'))) +
          (max 1 (K₀ + nScr) : ℕ) * T_rest =
        (max 1 (K₀ + nScr) : ℕ) * ((∑' t, ν t * T_step t) + T_rest) := by
      rw [Cslib.Probability.PMF.tsum_map_mul]
      have h_sum : (∑' a, ν a *
            ((max 1 (K₀ + nScr) : ℕ) * T_step (projSeqFixed (embSeqFixed aux a)))) =
          (max 1 (K₀ + nScr) : ℕ) * ∑' t, ν t * T_step t := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun ⟨_, _, _⟩ => by
          simp only [projSeqFixed, embSeqFixed, comap_embedData, mul_left_comm]
      rw [h_sum, ← mul_add]
    exact hcost ▸ Randomized.ExecSteps.cons hstep' (hbind ▸ ih hrep')

private theorem oblFixedImpl_bounded {qTab mScr r_ds w base space' Lc Lf : ℕ}
    {B : BankSpec qTab} {Latent : Type z}
    {C_initInv : PMF (LatentState Latent (Data r_ds)) → Prop}
    (C_bd : ∀ {ν₀}, C_initInv ν₀ → ∀ t ∈ ν₀.support, t.data.Bounded w)
    (hok : (B.bank base w Lc Lf).Ok w) (hflf : Fits w Lf) (hfit_sp' : Fits w (base + space'))
    {ν₀' : PMF (LatentState Latent (Data (r_ds + subAuxCount qTab mScr)))}
    (hinv' : Fits w Lc ∧ ∃ ν_ds, C_initInv ν_ds ∧
      (∀ t ∈ ν_ds.support, (B.bank base w Lc Lf).Rep t.data.mem) ∧
      ν₀' = ν_ds.map fun t =>
        ⟨t.latent, embedData (subAuxRegs B mScr base space' w Lc Lf) t.data⟩)
    {t' : LatentState Latent (Data (r_ds + subAuxCount qTab mScr))} (ht' : t' ∈ ν₀'.support) :
    t'.data.Bounded w := by
  rcases hinv' with ⟨hflc, ν_ds, hinv, _, rfl⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨t, ht, rfl⟩
  exact subAuxRegs_bounded hok hflc hflf hfit_sp' (C_bd hinv t ht)

private theorem oblFixedImpl_steps_exec {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedSubCode hmS L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {w base Lc Lf space' : ℕ}
    {params : Fin k_init → ℕ}
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capSubroutine Lc Lf P) S w
      (base + L.B.tableWords Lc Lf) params)
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflf : Fits w Lf)
    (hfit_sp' : Fits w (base + space')) (hle : L.B.tableWords Lc Lf + C.space ≤ space')
    (hsteps_av : OblivStepsAvoid base (base + L.B.tableWords Lc Lf) C)
    {ops : List S.Op} {ν₀' : PMF (LatentState C.Latent (Data (r_ds + subAuxCount qTab mScr)))}
    (hval : S.ValidOpSeq ops)
    (hinv' : Fits w Lc ∧ ∃ ν_ds, C.initInv ν_ds ∧
      (∀ t ∈ ν_ds.support, (L.B.bank base w Lc Lf).Rep t.data.mem) ∧
      ν₀' = ν_ds.map fun t =>
        ⟨t.latent, embedData (subAuxRegs L.B mScr base space' w Lc Lf) t.data⟩) :
    ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (Data (r_ds + subAuxCount qTab mScr))))
      (T_ops : ℝ≥0∞),
      Randomized.ExecSteps P' S C.Latent w base space'
        (fun o => Fin.addCases (C.encode o) (fun _ => 0))
        (fun o regs => C.decode o (regs ∘ Fin.castAdd (subAuxCount qTab mScr)))
        ops (ν₀'.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ ((max 1 (K₀ + nScr) * C.initPotential : ℕ) : ℝ≥0∞) +
        ((ops.map fun o => max 1 (K₀ + nScr) * C.charge o).sum : ℝ≥0∞) := by
  let aux := subAuxRegs L.B mScr base space' w Lc Lf
  let K := max 1 (K₀ + nScr)
  rcases hinv' with ⟨hflc, ν_ds, hinv, hrep, rfl⟩
  obtain ⟨ν_fin, T_ops, hst, hcon, hbd⟩ := hsteps_av ops ν_ds hval hinv
  have hst' := execStepsAvoid_lower L mScr hmS P P' hin_eq hc_eq haw hok hflc hflf
    hfit_sp' hle hst fun t ht => by
      rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨t₀, ht₀, rfl⟩
      exact hrep t₀ ht₀
  change Randomized.ExecSteps P' S C.Latent w base space' _ _ ops _
    (ν_fin.map (embSeqFixed aux)) _ at hst'
  refine ⟨ν_fin.map (embSeqFixed aux), K * T_ops, ?_,
    by simpa only [PMF.map_comp, Function.comp_def, embSeqFixed] using hcon,
    (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq ?_⟩
  · simpa only [PMF.map_comp, Function.comp_def, embSeqFixed, SeqOutcome.ofLatentState] using hst'
  · simp only [mul_add, Nat.cast_mul, List.sum_map_mul_left, K]

private def oblFixedImpl {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hfr_eq : P'.frontierReg = subFrontierReg r_ds qTab mScr)
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr) (hcur_eq : P'.curReg = Fin.castAdd _ P.curReg)
    (hzero_eq : P'.zeroReg = Fin.castAdd _ P.zeroReg) (hone_eq : P'.oneReg = Fin.castAdd _ P.oneReg)
    (hinc_eq : P'.incCur = Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg)
      (Fin.castAdd _ P.oneReg))
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedSubCode hmS L.emitOp P.code)
    {S : ObliviousSequenceSpec.{u, v}} {w base Lc Lf spanTime' : ℕ} {setupTime' : ℝ≥0∞}
    {params : Fin k_init → ℕ} {params' : Fin k' → ℕ}
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capSubroutine Lc Lf P) S w
      (base + L.B.tableWords Lc Lf) params)
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w)
    (hflf : Fits w Lf)
    (hfit_sp' : Fits w (base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))))
    (hpar_nc : ∀ j, P'.initParams j ∉ [P'.curReg, P'.zeroReg, P'.oneReg])
    (hspan' : ∀ {x : Data (r_ds + subAuxCount qTab mScr)},
      x.Bounded w → x.regs P'.frontierReg = base → (∀ j, x.regs (P'.initParams j) = params' j) →
      ∃ x₁, ExecWithin w P'.allocSpan x x₁ spanTime' ∧ x₁.mem = x.mem ∧
        x₁.regs P'.baseReg = base ∧
        x₁.regs P'.frontierReg = base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) ∧
        ∀ j, x₁.regs (P'.initParams j) = params' j)
    (hsetup' : ∀ {x₁ : Data (r_ds + subAuxCount qTab mScr)},
      x₁.Bounded w → x₁.regs P'.baseReg = base →
      x₁.regs P'.frontierReg = base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) →
      (∀ j, x₁.regs (P'.initParams j) = params' j) →
      (∀ a ∈ (Block.mk base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))).footprint,
        x₁.mem a = 0) →
      ∃ ν₀ : PMF (LatentState C.Latent (Data (r_ds + subAuxCount qTab mScr))),
        ExecCodeDist w P'.initSetup x₁ (ν₀.map LatentState.data) setupTime' ∧
        (Fits w Lc ∧ ∃ ν_ds, C.initInv ν_ds ∧
          (∀ t ∈ ν_ds.support, (L.B.bank base w Lc Lf).Rep t.data.mem) ∧
          ν₀ = ν_ds.map fun t => ⟨t.latent, embedData (subAuxRegs L.B mScr base
            (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) w Lc Lf) t.data⟩) ∧
        ∀ t ∈ ν₀.support, t.data.Bounded w ∧
          t.data.regs P'.frontierReg =
            base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) ∧
          Modifies
            (Block.mk base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))).footprint
            x₁.mem t.data.mem)
    (hsteps_av : OblivStepsAvoid base (base + L.B.tableWords Lc Lf) C) :
    Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base params' :=
  let rAux := subAuxCount qTab mScr
  let space' := L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)
  let aux := subAuxRegs L.B mScr base space' w Lc Lf
  let K := max 1 (K₀ + nScr)
  { Latent := C.Latent, space := space', spanTime := spanTime', setupTime := setupTime'
    initPotential := K * C.initPotential, charge := fun o => K * C.charge o
    initInv := fun ν₀' => Fits w Lc ∧ ∃ ν_ds, C.initInv ν_ds ∧
      (∀ t ∈ ν_ds.support, (L.B.bank base w Lc Lf).Rep t.data.mem) ∧
      ν₀' = ν_ds.map fun t => ⟨t.latent, embedData aux t.data⟩
    encode := fun o => Fin.addCases (C.encode o) (fun _ => 0)
    decode := fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)
    bounded := fun hinv _ ht' =>
      oblFixedImpl_bounded C.bounded hok hflf hfit_sp' hinv ht'
    clear_nodup := hcur_eq ▸ hzero_eq ▸ hone_eq ▸ hb_eq ▸ hfr_eq ▸
      sub_clear_nodup C.clear_nodup
    params_not_clear := hpar_nc
    incCur_eval := sub_incCur_eval P.curReg P.oneReg hinc_eq hcur_eq hone_eq
    span_exec := hspan'
    setup_exec := hsetup'
    steps_exec := fun _ _ hval hinv => oblFixedImpl_steps_exec L mScr hmS P P' hin_eq hc_eq C
      haw hok hflf hfit_sp' (Nat.add_le_add_left (le_max_left _ _) _) hsteps_av hval hinv }

private theorem fixed_obl_setup {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    {P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {S : ObliviousSequenceSpec.{u, v}} {w base Lc Lf space' prefTime : ℕ}
    {params : Fin k_init → ℕ}
    {C : Randomized.ObliviousSequenceImpl.{u, v, z} (capSubroutine Lc Lf P) S w
      (base + L.B.tableWords Lc Lf) params}
    (hsp : space' = L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfit_sp : Fits w (base + space'))
    {prefCode : Code .standard (r_ds + subAuxCount qTab mScr)}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hpref : ∃ y₄, ExecWithin w prefCode x₁
        (embedData (subAuxRegs L.B mScr base space' w Lc Lf) y₄) prefTime ∧
      (L.B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + L.B.tableWords Lc Lf + C.space ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + L.B.tableWords Lc Lf) C.space).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem y₄.mem)
    (hinit : OblivInitAvoid base (base + L.B.tableWords Lc Lf) C) :
    ∃ ν₀ : PMF (LatentState C.Latent (Data (r_ds + subAuxCount qTab mScr))),
      ExecCodeDist w (.seq prefCode (compileMixedSubCode hmS L.emitOp P.initSetup))
        x₁ (ν₀.map LatentState.data) (prefTime + max 1 (K₀ + nScr) * C.setupTime) ∧
      (Fits w Lc ∧ ∃ ν_ds, C.initInv ν_ds ∧
        (∀ t ∈ ν_ds.support, (L.B.bank base w Lc Lf).Rep t.data.mem) ∧
        ν₀ = ν_ds.map fun t =>
          ⟨t.latent, embedData (subAuxRegs L.B mScr base space' w Lc Lf) t.data⟩) ∧
      ∀ t ∈ ν₀.support, t.data.Bounded w ∧
        t.data.regs (subFrontierReg r_ds qTab mScr) = base + space' ∧
        Modifies (Block.mk base space').footprint x₁.mem t.data.mem := by
  let aux := subAuxRegs L.B mScr base space' w Lc Lf
  obtain ⟨y₄, hy₄, hrep₄, hbd₄, hy₄b, hy₄f, hy₄p, hzy₄, hmod₄⟩ := hpref
  obtain ⟨ν_ds, hcd_ds, hinv_ds, hp_ds⟩ := hinit hbd₄ hy₄b hy₄f hy₄p hzy₄
  obtain ⟨hcd_lift, _⟩ := compileMixedSubCode_execCodeDistAvoid L hmS haw hok hflc hflf hfit_sp
    (x := y₄) hrep₄ hbd₄ hcd_ds
  refine ⟨ν_ds.map fun t => ⟨t.latent, embedData aux t.data⟩, ?_,
    ⟨hflc, ν_ds, hinv_ds, fun t ht => by
      obtain ⟨_, _, hpmod⟩ := hp_ds t ht
      exact bank_rep_preserves_outside hrep₄ fun a h1 h2 =>
        hpmod a (by
          simp only [Block.mem_footprint, Block.Owns]
          omega),
      rfl⟩,
    fun t' ht' => ?_⟩
  · have hseq := (ExecCodeDist.of_execWithin hy₄).seq_pure hcd_lift
    simpa only [PMF.map_comp, Function.comp_def] using hseq
  · rcases (PMF.mem_support_map_iff _ _ _).mp ht' with ⟨t, ht, rfl⟩
    obtain ⟨htb, _, htm⟩ := hp_ds t ht
    refine ⟨subAuxRegs_bounded hok hflc hflf hfit_sp htb, subFrontier_embedRegs aux t.data,
      fun a ha => (htm a fun hf => ha (aux_mem_footprint_sub
        (hsp ▸ Nat.add_le_add_left (le_max_left _ _) _) hf)).trans (hmod₄ a ha)⟩

/-- Eliminate `MixedOpFamily` operations from a fixed-capacity
`Randomized.ObliviousSequenceImpl` whose `allocSpan` uses only standard ops, whose `initParams`
avoid `frontierReg`, and whose init/step memory writes satisfy `OblivInitAvoid` and
`OblivStepsAvoid` outside `[base, base + tabW Lc Lf)`, adding parameters `(Lc, Lf, w)`. -/
theorem elimMixed_obliviousSequence (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capSubroutine Lc Lf P) S w
          (base + tabW Lc Lf) params),
        max (aMax * Lf) wMin ≤ w →
        Fits w (base + C.space + extra Lc Lf) →
        OblivInitAvoid base (base + tabW Lc Lf) C →
        OblivStepsAvoid base (base + tabW Lc Lf) C →
        ∃ C' : Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base
            (Fin.append params ![Lc, Lf, w]),
          C'.Latent = C.Latent ∧ C'.space ≤ C.space + extra Lc Lf ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build Lc Lf + K_span ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    hnw1, hnw2, hnw3, hbd, hbounds⟩ := exists_mixed_lower_ctx F P hε
  obtain ⟨hpf, hpi⟩ := wrap_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), C_bd,
    bankSpanTime qTab + 9, L.B.tableWords, L.B.extraWords,
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 4,
    wrapSubroutine L.B mScr hmB hmS L.emitOp P,
    hpf, hpi, rfl, rfl, hnw1, hnw2, hnw3, hbd, fun C haw' hfit hinit hsteps => ?_⟩
  obtain ⟨haw, hw0, hprog, hflf, _, hfit_sp, hok⟩ := mixed_setup_ok hbounds haw' hfit
  let C' := oblFixedImpl L mScr hmS P (wrapSubroutine L.B mScr hmB hmS L.emitOp P)
    rfl rfl rfl rfl rfl rfl rfl rfl C haw hok hflf hfit_sp
    (sub_params_not_clear_wrap C.params_not_clear)
    (sub_span_exec_wrap L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
    (fun {x₁} hx₁ hb hfr hpar hz => fixed_obl_setup L mScr hmS rfl haw hok
      (fits_lc_of_wrapPar hx₁ hpar) hflf hfit_sp
      (mixed_wrap_initPrefix L hmB hmS P halloc hpar_fr hw0 hprog hfit_sp
        hx₁ hb hfr hpar hz C.span_exec) hinit)
    hsteps
  exact ⟨C', rfl, by
      dsimp only [C', oblFixedImpl, BankSpec.extraWords]
      omega,
    by
      dsimp only [C', oblFixedImpl]
      omega,
    by
      dsimp only [C', oblFixedImpl]
      exact rand_setup_time_le (by omega),
    rfl, fun _ => rfl, rfl, rfl⟩

/-- Space-efficient `L = Lf` (`Lc = 0`) fixed-capacity specialization: when `L ≤ logWidth Cw M`,
extra space and build time are `≤ C_bd * (max M 1) ^ δ` (`Cw = 0` gives `logWidth 0 M = 0`),
while the execution clause lifts any confined `capSubroutine 0 L P` implementation under
`max (aMax * L) wMin ≤ w` and `Fits w (base + C.space + extra L)`. -/
theorem elimFriendly_space_obliviousSequence (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w base L : ℕ} {params : Fin k_init → ℕ}
        (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capSubroutine 0 L P) S w
          (base + tabW L) params),
        max (aMax * L) wMin ≤ w → Fits w (base + C.space + extra L) →
        OblivInitAvoid base (base + tabW L) C → OblivStepsAvoid base (base + tabW L) C →
        ∃ C' : Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base
            (Fin.append params ![0, L, w]),
          C'.Latent = C.Latent ∧ C'.space ≤ C.space + extra L ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build L + K_span ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C₀, K_span, tabW, extra, build, P', hpf, hpi, hpin, hpout,
    hnw1, hnw2, hnw3, hbd, helim⟩ := elimMixed_obliviousSequence F P halloc hpar_fr
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  exact ⟨rAux, aMax, wMin, K, 3 * C₀, K_span, tabW 0, extra 0, build 0, P',
    hpf, hpi, hpin, hpout, hnw1, hnw2, hnw3, fun L => (hbd 0 L).1,
    fun {L M} hL_log => let ⟨_, he, hb⟩ := hbd 0 L
      ⟨bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using he),
        bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using hb)⟩,
    fun C haw hfit hinit hsteps => helim C haw hfit hinit hsteps⟩

/-- Full-word `L = w` specialization under `FullWordFriendly`, keeping unchanged parameters
`params : Fin k_init → ℕ` via `Op.width`, assuming standard `allocSpan`, `initParams` disjoint from
`frontierReg`, and table-avoiding writes (`OblivInitAvoid`, `OblivStepsAvoid`). At a fixed width,
`wMin ≤ w` and `Fits w (base + C.space + extra w)` are the two numerical guards of the execution
clause, while `w ≤ logWidth Cw M` guards the preceding `O((max M 1) ^ δ)` space/build bounds
(`Cw = 0` gives `logWidth 0 M = 0`). -/
theorem elimFriendly_fullWord_obliviousSequence (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {S : ObliviousSequenceSpec.{u, v}} {w base : ℕ} {params : Fin k_init → ℕ}
        (C : Randomized.ObliviousSequenceImpl.{u, v, z} (capSubroutine 0 w P) S w
          (base + tabW w) params),
        wMin ≤ w → Fits w (base + C.space + extra w) →
        OblivInitAvoid base (base + tabW w) C → OblivStepsAvoid base (base + tabW w) C →
        ∃ C' : Randomized.ObliviousSequenceImpl.{u, v, z} P' S w base params,
          C'.Latent = C.Latent ∧ C'.space ≤ C.space + extra w ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build w + K_span ∧
          C'.initPotential = K * C.initPotential ∧ (∀ o, C'.charge o = K * C.charge o) ∧
          C'.encode = (fun o => Fin.addCases (C.encode o) (fun _ => 0)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hmS, hnw, htab, hbd_log, hbounds⟩ :=
    exists_fw_lower_ctx F hfull P Cw hδ
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, bankSpanTime qTab + 9,
    L.B.tableWords 0, L.B.extraWords 0,
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 4,
    wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P,
    (wrap_fw_initParams_props L.B hmB hmS (emitOp := L.emitOp) P).1,
    (wrap_fw_initParams_props L.B hmB hmS (emitOp := L.emitOp) P).2,
    rfl, rfl, hnw, htab, hbd_log, ?_⟩
  intro S w base params C hwm hfit hinit hsteps
  obtain ⟨hw0', hw0, hprog, _, hfit_sp, hok⟩ := fw_setup_ok hbounds hwm hfit
  let C' := oblFixedImpl L mScr hmS P (wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P)
    rfl rfl rfl rfl rfl rfl rfl rfl C
    (max_le (one_mul w).le hw0') hok Nat.lt_two_pow_self hfit_sp
    (sub_params_not_clear_fw C.params_not_clear)
    (sub_span_exec_fw L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
    (fun {x₁} hx₁ hb hfr hpar hz => by
      obtain ⟨x0, y₄, hx0, hm0, hy₄, hrep, hbd', hyb, hyf, hyp, hzy, hmod⟩ := fw_initPrefix_core L.B
        hmB hmS L.emitOp P halloc hpar_fr hw0 hprog hfit_sp hx₁ hb hfr hpar hz C.span_exec
      obtain ⟨ν₀, hdist, hinv, hp⟩ := fixed_obl_setup L mScr hmS rfl (max_le (one_mul w).le hw0')
        hok (fits_zero w) Nat.lt_two_pow_self hfit_sp
        ⟨y₄, hy₄, hrep, hbd', hyb, hyf, hyp, hzy, hmod⟩ hinit
      exact ⟨ν₀, (ExecCodeDist.of_execWithin hx0).seq_pure hdist, hinv, fun t ht => by
        obtain ⟨h1, h2, h3⟩ := hp t ht
        exact ⟨h1, h2, fun a ha => (h3 a ha).trans (congrFun hm0 a)⟩⟩)
    hsteps
  exact ⟨C', rfl, by
      dsimp only [C', oblFixedImpl, BankSpec.extraWords]
      omega,
    by
      dsimp only [C', oblFixedImpl]
      omega,
    by
      dsimp only [C', oblFixedImpl]
      rw [← add_assoc, ← Nat.cast_add]
      exact rand_setup_time_le (by omega),
    rfl, fun _ => rfl, rfl, rfl⟩

section NonVacuity

private abbrev ovSpec : ObliviousSequenceSpec.{0, 0} where
  Op := Unit
  Result _ := ℕ
  ValidOpSeq _ := True
  Contract ops ν := ν = PMF.pure (ops.map fun o => ⟨o, 2⟩)

private def ovProg :
    Cslib.WordRAM.SubroutineCode (popcountFamily.toBasis .standard none none) 6 0 where
  allocSpan := .op (.copy 4 5)
  initSetup := .skip
  code := .seq (.op (.const 2 3))
    (.seq (.op (.const 0 5))
      (.op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 0 ![2, 0])))
  frontierReg := 5
  baseReg := 4
  initParams := Fin.elim0
  curReg := 1
  zeroReg := 2
  oneReg := 3
  incCur := Op.alu (.inl (.bin .add)) 1 ![1, 3]
  input _ := false
  output := 0

private theorem ov_clear_nodup :
    [(capSubroutine 0 3 ovProg).curReg, (capSubroutine 0 3 ovProg).zeroReg,
      (capSubroutine 0 3 ovProg).oneReg, (capSubroutine 0 3 ovProg).baseReg,
      (capSubroutine 0 3 ovProg).frontierReg].Nodup := by
  simp only [capSubroutine, ovProg]
  decide

private theorem ov_incCur_eval (w : ℕ) {x : Data 6}
    (h1 : x.regs (capSubroutine 0 3 ovProg).oneReg = 1)
    (hf : Fits w (x.regs (capSubroutine 0 3 ovProg).curReg + 1)) :
    (capSubroutine 0 3 ovProg).incCur.eval w x =
      some (x.set (capSubroutine 0 3 ovProg).curReg
        (x.regs (capSubroutine 0 3 ovProg).curReg + 1)) := by
  have h1' : x.regs 3 = 1 := h1
  have hf' : x.regs 1 + 1 < 2 ^ w := hf
  dsimp only [capSubroutine, ovProg]
  exact show (Op.alu (B := .standard) (.bin .add) 1 ![1, 3]).eval w x = _ from by
    simp only [Op.eval, StandardOp.eval, BinOp.eval, StandardOp.arity, Fin.isValue,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1',
      Data.put, Fits, Option.bind_eq_bind, Option.bind_some, hf', ↓reduceIte]

private theorem ov_step_exec {lo hi w : ℕ} (hw : 6 ≤ w) (d : Data 6) :
    let d' := ((d.set 2 3).set 0 5).set 0 2
    ExecCodeDistAvoid lo hi w (capSubroutine 0 3 ovProg).code d (PMF.pure d') 3 ∧
      d'.regs 0 = 2 := by
  intro d'
  have h03 : ((d.set 2 3).set 0 5).regs 2 = 3 := by
    simp only [Data.set_regs]
    update_simp
  have t1 := TraceExec.op (B := popcountFamily.toBasis .standard (some 0) (some 3))
    (w := w) (o := capMixedOp (F := popcountFamily) (B := .standard) 0 3 (.const 2 3))
    (x := d) (y := d.set 2 3) (by
      simp only [Op.eval]
      exact Data.put_of_fits (by fits))
  have t2 := TraceExec.op (B := popcountFamily.toBasis .standard (some 0) (some 3))
    (w := w) (o := capMixedOp (F := popcountFamily) (B := .standard) 0 3 (.const 0 5))
    (x := d.set 2 3) (y := (d.set 2 3).set 0 5) (by
      simp only [Op.eval]
      exact Data.put_of_fits (by fits))
  have t3 := TraceExec.op (B := popcountFamily.toBasis .standard (some 0) (some 3))
    (w := w) (o := capMixedOp (F := popcountFamily) (B := .standard) 0 3
      (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 0 ![2, 0]))
    (x := (d.set 2 3).set 0 5) (y := d') (by
      dsimp only [Op.eval]
      refine Option.bind_eq_some_iff.mpr
        ⟨2, ?_, Data.put_of_fits (by fits)⟩
      dsimp only [MixedOpFamily.toBasis, extendBitOps, Basis.interp, popcountFamily]
      have h5 : ((d.set 2 3).set 0 5).regs 0 = 5 := by
        simp only [Data.set_regs, Function.update_self]
      simp only [Fin.isValue, Function.comp_apply, Matrix.cons_val_zero, h03,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h5]
      rw [dite_eq_left_of_eq_true (by decide)]
      have hpc : ∀ (k₁ : ℕ) (x₁ : Fin (2 ^ k₁)), k₁ = 3 → x₁.val = 5 →
          Fin.addCases Fin.elim0 ![popcountBitOp] ⟨0, Nat.zero_lt_one⟩ k₁ x₁ = 2 := by
        rintro _ ⟨_, _⟩ rfl rfl
        simp only [Fin.addCases, Nat.not_lt_zero, ↓reduceDIte, Fin.eq_zero, Matrix.cons_val_zero]
        exact (by decide : popcountBitOp 3 ⟨5, by decide⟩ = 2)
      exact congrArg some (hpc _ _ h03 h5))
  refine ⟨?_, by simp only [d', Data.set_regs, Function.update_self]⟩
  simpa only [capSubroutine, ovProg, capMixedCode, Cslib.Program.Code.map, Code.op, Code.seq,
    Sum.elim, Function.comp_def, Sum.map, Nat.reduceAdd, Nat.cast_ofNat] using
    ExecCodeDistAvoid.of_traceExec (TraceExec.seq t1 (TraceExec.seq t2 t3)) fun a ha => by
      simp only [Probe.writes_append, Op.probes, capMixedOp, Probe.writes, Finset.mem_union,
        Finset.notMem_empty, or_self] at ha

private theorem ov_steps_avoid {lo hi w base : ℕ} (hw : 6 ≤ w) (ops : List Unit)
    (d₀ : Data 6) (hd₀ : d₀.Bounded w) (tr : List (Sigma ovSpec.Result)) :
    ∃ ν_final : PMF (SeqOutcome PUnit ovSpec.Result (Data 6)),
      ExecStepsAvoid (capSubroutine 0 3 ovProg) ovSpec PUnit lo hi w base 0
        (fun _ _ => 0) (fun _ regs => some (regs 0)) ops
        (PMF.pure ⟨⟨⟩, d₀, tr⟩) ν_final (3 * ops.length : ℕ) ∧
      ν_final.map SeqOutcome.transcript =
        PMF.pure (tr ++ ops.map fun o => ⟨o, 2⟩) := by
  induction ops generalizing d₀ tr with
  | nil =>
    refine ⟨PMF.pure ⟨⟨⟩, d₀, tr⟩, ?_, by simp only [PMF.pure_map, List.map_nil, List.append_nil]⟩
    rw [List.length_nil, Nat.mul_zero, Nat.cast_zero]
    exact .nil _
  | cons o os ih =>
    let d' := ((d₀.set 2 3).set 0 5).set 0 2
    have hd'b : d'.Bounded w :=
      ((hd₀.set (by fits)).set (by fits)).set (by fits)
    obtain ⟨hed, hd'0⟩ := ov_step_exec (lo := lo) (hi := hi) hw d₀
    have hprep : (capSubroutine 0 3 ovProg).prepare (fun _ _ => 0) o d₀ = d₀ :=
      Data.ext (funext fun i => by simp only [SubroutineCode.prepare, Data.prepare, capSubroutine,
        ovProg, Bool.false_eq_true, ↓reduceIte]) rfl
    obtain ⟨ν_fin, hst, hcon⟩ := ih d' hd'b (tr ++ [(⟨o, 2⟩ : Sigma ovSpec.Result)])
    have hcost : (∑' t, (PMF.pure (⟨⟨⟩, d₀, tr⟩ : SeqOutcome PUnit ovSpec.Result (Data 6))) t *
          (3 : ℝ≥0∞)) + ((3 * os.length : ℕ) : ℝ≥0∞) =
        ((3 * (o :: os).length : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      norm_cast
      simp only [List.length_cons, Nat.mul_succ, Nat.add_comm]
    refine ⟨ν_fin, hcost ▸ Randomized.ExecStepsBy.cons
      (μ_step := fun _ => PMF.pure (⟨⟨⟩, d', 2⟩ : StepOutcome PUnit (ovSpec.Result o) (Data 6)))
      (T_step := fun _ => 3) (fun t ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        refine ⟨hd₀, fun _ hi => by
            simp only [capSubroutine, ovProg, Bool.false_eq_true] at hi,
          hprep.symm ▸ hd₀, by
            rw [hprep]
            simpa only [PMF.pure_map] using hed, fun q hq => by
            rw [PMF.mem_support_pure_iff] at hq
            subst hq
            exact ⟨hd'b, congrArg some hd'0, fun _ _ => rfl⟩⟩)
      (by
        simpa only [PMF.pure_bind, PMF.pure_map, SeedCoupled.SeqOutcome.appendStep] using hst),
      by simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hcon⟩

private theorem ov_bounded {w : ℕ} {ν : PMF (LatentState PUnit (Data 6))}
    (hinv : ∃ x₁ : Data 6, x₁.Bounded w ∧ ν = PMF.pure ⟨⟨⟩, x₁⟩)
    {t : LatentState PUnit (Data 6)} (ht : t ∈ ν.support) : t.data.Bounded w := by
  rcases hinv with ⟨_, hx₁, rfl⟩
  rw [PMF.mem_support_pure_iff] at ht
  exact ht ▸ hx₁

private theorem ov_span_exec {w base : ℕ} {x : Data 6}
    (hfr : x.regs (capSubroutine 0 3 ovProg).frontierReg = base) :
    ∃ x₁, ExecWithin w (capSubroutine 0 3 ovProg).allocSpan x x₁ 1 ∧ x₁.mem = x.mem ∧
      x₁.regs (capSubroutine 0 3 ovProg).baseReg = base ∧
      x₁.regs (capSubroutine 0 3 ovProg).frontierReg = base + 0 ∧
      ∀ j, x₁.regs ((capSubroutine 0 3 ovProg).initParams j) = Fin.elim0 j := by
  have hfr5 : x.regs 5 = base := hfr
  refine ⟨x.set 4 base, ExecWithin.op (by simp only [Op.eval, capMixedOp, hfr5]),
    rfl, by simp only [capSubroutine, ovProg, Data.set_regs, Function.update_self],
    by
      simp only [capSubroutine, ovProg, Data.set_regs]
      update_simp
      rw [hfr5, Nat.add_zero], fun j => j.elim0⟩

private theorem ov_init_avoid {lo hi w base : ℕ} {x₁ : Data 6} (hx₁ : x₁.Bounded w)
    (hfr : x₁.regs (capSubroutine 0 3 ovProg).frontierReg = base + 0) :
    ∃ ν₀ : PMF (LatentState PUnit (Data 6)),
      ExecCodeDistAvoid lo hi w (capSubroutine 0 3 ovProg).initSetup x₁
        (ν₀.map LatentState.data) 0 ∧
      (∃ x : Data 6, x.Bounded w ∧ ν₀ = PMF.pure ⟨⟨⟩, x⟩) ∧
      ∀ t ∈ ν₀.support, t.data.Bounded w ∧
        t.data.regs (capSubroutine 0 3 ovProg).frontierReg = base + 0 ∧
        Modifies (Block.mk base 0).footprint x₁.mem t.data.mem :=
  ⟨PMF.pure ⟨⟨⟩, x₁⟩,
    by simpa only [capSubroutine, ovProg, capMixedCode, Cslib.Program.Code.map, PMF.pure_map,
      Nat.cast_zero] using
      ExecCodeDistAvoid.of_traceExec (lo := lo) (hi := hi) TraceExec.skip
        (fun _ ha => by simp only [Probe.writes, Finset.notMem_empty] at ha),
    ⟨x₁, hx₁, rfl⟩, fun t ht => by
      rw [PMF.mem_support_pure_iff] at ht
      exact ht ▸ ⟨hx₁, hfr, fun _ _ => rfl⟩⟩

private theorem ov_steps_avoid_top {lo hi w base : ℕ} (hw : 6 ≤ w)
    (ops : List Unit) (ν₀ : PMF (LatentState PUnit (Data 6)))
    (hinv : ∃ x₁ : Data 6, x₁.Bounded w ∧ ν₀ = PMF.pure ⟨⟨⟩, x₁⟩) :
    ∃ (ν_final : PMF (SeqOutcome PUnit ovSpec.Result (Data 6))) (T_ops : ℝ≥0∞),
      ExecStepsAvoid (capSubroutine 0 3 ovProg) ovSpec PUnit lo hi w base 0
        (fun _ _ => 0) (fun _ regs => some (regs 0)) ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      ovSpec.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ ((0 : ℕ) : ℝ≥0∞) + ((ops.map fun _ : Unit => (3 : ℕ)).sum : ℝ≥0∞) := by
  rcases hinv with ⟨x₁, hx₁, rfl⟩
  obtain ⟨ν_fin, hst, hcon⟩ := ov_steps_avoid (lo := lo) (hi := hi) hw ops x₁ hx₁ []
  exact ⟨ν_fin, (3 * ops.length : ℕ), by
    simpa only [PMF.pure_map, SeedCoupled.SeqOutcome.ofLatentState] using hst,
    by simpa only [List.nil_append] using hcon,
    by simp only [CharP.cast_eq_zero, List.map_const', List.sum_replicate, smul_eq_mul, zero_add,
      Nat.mul_comm, le_rfl]⟩

private noncomputable def ovImpl (w base tabW : ℕ) (hw : 6 ≤ w) :
    Randomized.ObliviousSequenceImpl.{0, 0, 0} (capSubroutine 0 3 ovProg) ovSpec w
      (base + tabW) Fin.elim0 where
  Latent := PUnit
  space := 0
  spanTime := 1
  setupTime := 0
  initPotential := 0
  charge _ := 3
  initInv ν := ∃ x₁ : Data 6, x₁.Bounded w ∧ ν = PMF.pure ⟨⟨⟩, x₁⟩
  encode _ _ := 0
  decode _ regs := some (regs 0)
  bounded hinv _ ht := ov_bounded hinv ht
  clear_nodup := ov_clear_nodup
  params_not_clear j := j.elim0
  incCur_eval h1 hf := ov_incCur_eval w h1 hf
  span_exec _ hfr _ := ov_span_exec hfr
  setup_exec hx₁ _ hfr _ _ :=
    let ⟨ν₀, hed, hinv, hp⟩ := ov_init_avoid (lo := 0) (hi := 0) hx₁ hfr
    ⟨ν₀, hed.toExecCodeDist, hinv, hp⟩
  steps_exec ops ν₀ _ hinv :=
    let ⟨ν_fin, T_ops, hst, hcon, hbd⟩ :=
      ov_steps_avoid_top (lo := 0) (hi := 0) hw ops ν₀ hinv
    ⟨ν_fin, T_ops, hst.mono_step ExecCodeDistAvoid.toExecCodeDist, hcon, hbd⟩

private example : ∃ (rAux w K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
    (P' : Cslib.WordRAM.SubroutineCode .standard (6 + rAux) 3),
    ¬P'.code.ReadsWidth ∧ P'.output = Fin.castAdd rAux 0 ∧ (∀ L, tabW L ≤ extra L) ∧
    ((extra 3 : ℕ) : ℝ) ≤ (C_bd : ℝ) * (8 : ℝ) ^ (1 / 2 : ℝ) ∧
    ((build 3 : ℕ) : ℝ) ≤ (C_bd : ℝ) * (8 : ℝ) ^ (1 / 2 : ℝ) ∧
    ∃ C' : Randomized.ObliviousSequenceImpl.{0, 0, 0} P' ovSpec w 0
        (Fin.append Fin.elim0 ![0, 3, w]),
      C'.Latent = PUnit ∧ C'.space ≤ extra 3 ∧ C'.spanTime ≤ 1 + K_span ∧
      C'.setupTime ≤ (K : ℝ≥0∞) * 0 + 1 + build 3 + K_span ∧
      ∀ o, C'.charge o = 3 * K := by
  obtain ⟨rAux, aMax, wMin, K, C_bd, K_span, tabW, extra, build, P', _, _, _, hpout, _, _, hnw3,
    htab, hbd_log, helim⟩ :=
    elimFriendly_space_obliviousSequence.{0, 0, 0} popcountFamily ovProg
      (by simp only [ovProg, Fin.isValue, Code.AllOps, Op.IsStandard])
      (fun j => j.elim0) 1 (by norm_num : (0 : ℝ) < 1 / 2)
  let w := max (max 6 wMin) (max (aMax * 3) (extra 3 + 1))
  have hw6 : 6 ≤ w := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlog : 3 ≤ logWidth 1 8 := by decide
  obtain ⟨hex, hbd⟩ := hbd_log hlog
  have hfit_ex : Fits w (0 + 0 + extra 3) := by
    have : extra 3 + 1 ≤ w := le_trans (le_max_right _ _) (le_max_right _ _)
    fits
  let C := ovImpl w 0 (tabW 3) hw6
  obtain ⟨C', hlat, hsp, hsn, hsu, _, hch, _, _⟩ := helim C (by omega) hfit_ex
    (fun hx₁ _ hfr _ _ => ov_init_avoid hx₁ hfr)
    (fun ops ν₀ _ hinv => ov_steps_avoid_top hw6 ops ν₀ hinv)
  exact ⟨rAux, w, K, C_bd, K_span, tabW, extra, build, P',
    hnw3 (by simp only [MixedOpFamily.toBasis, extendBitOps, StandardOp.arity, Fin.isValue,
      ovProg, Code.ReadsWidth, Op.ReadsWidth, or_self, not_false_eq_true]),
    hpout, htab,
    by simpa only [Nat.cast_ofNat, max_eq_left (by norm_num : (1 : ℝ) ≤ 8)] using hex,
    by simpa only [Nat.cast_ofNat, max_eq_left (by norm_num : (1 : ℝ) ≤ 8)] using hbd,
    C', hlat, by simpa only [C, ovImpl, zero_add] using hsp, hsn,
    by simpa only [C, ovImpl, Nat.cast_one] using hsu,
    fun o => by simp only [hch o, C, ovImpl, Nat.mul_comm]⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
