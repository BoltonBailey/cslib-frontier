/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Stage1
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Two-Stage Rindal–Schoppmann VOLE-Based OPPRF: Clean Hybrid and TV Correctness

Establishes the Stage-2 lazy random-oracle clean hybrid coupling
(`rsOpprf_realReceiver_answer_closeTo_clean`) and pure statistical total-variation output
correctness (`rsOpprf_correct_closeTo`) for the two-stage Rindal–Schoppmann VOLE-based OPPRF
defined in `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic`, holding over any finite
commutative ring `F` and arbitrary column count `C`.

The clean-hybrid distributions (`rsOpprfCleanHybridFixed`, `rsOpprfCleanHybrid`) are proof-internal
artifacts exposed specifically to support the cross-module proof split into
`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann`.

## Main definitions

* `Cslib.Crypto.Protocols.OPPRF.rsOpprfCleanHybridFixed`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfCleanHybrid`: clean-hybrid joint receiver-view, output, and
  `RandomOracle.Cache` distributions with unconditioned independent uniform VOLE, OPRF, table, and
  fresh output randomness (shared with `CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann`).

## Main results

* `Cslib.Crypto.Protocols.OPPRF.rsOpprf_realReceiver_answer_closeTo_clean`: `rsOpprfCorrectBound`
  closeness between `rsOpprfRealReceiver` (with list cache viewed via `RandomOracle.ofList`) and
  `rsOpprfCleanHybrid`.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprf_correct_closeTo`: pure statistical TV output correctness of
  `rsOpprfRealOutputs` against `rsOpprfFunctionality` within `rsOpprfCorrectBound`.
-/

public section

namespace Cslib.Crypto.Protocols.OPPRF

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE
open Cslib.Crypto.Protocols.VOLE.PSI Cslib.Probability
open scoped ENNReal NNReal

section CleanHybrid

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg : ℕ}

/-- Fixed-seed, fixed-VOLE clean hybrid over `RandomOracle.Cache` with independent uniform OPRF,
table, and fresh output randomness. -/
@[expose] noncomputable def rsOpprfCleanHybridPoint
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (seedBase : SeedBase) (seedProg : SeedProg) (u v : Fin mBase → F) (delta : F) :
    PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :=
  (PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
    (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
      (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
          (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
            (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
              let outR := rsOpprfIdealOut sIn rIn fresh
              let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v
                seedBase seedProg T oprfR
              let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase
                seedProg hValR hValS_unm oprfS_unm T
              let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
              let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
              ((⟨rIn, (u, v), seedBase, seedProg, some T⟩, (PUnit.unit, outR)),
                RandomOracle.ofList (patch ++ uf ++ up ++ okv))

/-- Fixed-seed clean hybrid over `RandomOracle.Cache` with independent uniform VOLE, OPRF, table,
and fresh output randomness. -/
@[expose] noncomputable def rsOpprfCleanHybridFixed
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (seedBase : SeedBase) (seedProg : SeedProg) :
    PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :=
  (PMF.uniformOfFintype (Fin mBase → F)).bind fun u =>
    (PMF.uniformOfFintype (Fin mBase → F)).bind fun v =>
      (PMF.uniformOfFintype F).bind fun delta =>
        rsOpprfCleanHybridPoint baseOkvs progOkvs sIn rIn seedBase seedProg u v delta

/-- Clean hybrid over `RandomOracle.Cache` sampling `(seedBase, seedProg)` from the OKVS seed
distributions. -/
@[expose] noncomputable def rsOpprfCleanHybrid
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :=
  baseOkvs.seedDist.bind fun seedBase =>
    progOkvs.seedDist.bind fun seedProg =>
      rsOpprfCleanHybridFixed baseOkvs progOkvs sIn rIn seedBase seedProg

/-- Fixed-VOLE clean hybrid over `RandomOracle.Cache` sampling `(seedBase, seedProg)` from the OKVS
seed distributions for fixed VOLE sender vectors `(u, v)` and receiver key `delta`. -/
@[expose] noncomputable def rsOpprfCleanHybridOfVole
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (u v : Fin mBase → F) (delta : F) :
    PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :=
  baseOkvs.seedDist.bind fun seedBase =>
    progOkvs.seedDist.bind fun seedProg =>
      rsOpprfCleanHybridPoint baseOkvs progOkvs sIn rIn seedBase seedProg u v delta

omit [DecidableEq K] [DecidableEq F] in
private noncomputable def stage2RecvProg
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (u v : Fin mBase → F) (seedBase : SeedBase) (seedProg : SeedProg)
    (oprfR : Fin nR → F) (oprfS : Fin nS → F) :
    ProbOracleComp (fun _ : RsOpprfQuery K F => F)
      (RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit × (Fin nR → Fin C → F))) := do
  let psS ← (rsOpprfPrgExpandQueries C oprfS).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let padS := rsOpprfExtractPads C oprfS psS
  let cosetMask ← ProbOracleComp.sample (ProbComp.uniform (Fin C → Fin mProg → F))
  let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
    (fun col i => sIn.vals i col + padS i col) cosetMask
  let psR ← (rsOpprfPrgExpandQueries C oprfR).mapM
    fun q => ProbOracleComp.query (spec := fun _ : RsOpprfQuery K F => F) q
  let padR := rsOpprfExtractPads C oprfR psR
  let outR : Fin nR → Fin C → F := fun j =>
    (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
  return (⟨rIn, (u, v), seedBase, seedProg, progTable⟩, (PUnit.unit, outR))

/-! ### 1. Stage-2 pad reindexing and coset relabeling -/

omit [CommRing F] [Fintype F] [DecidableEq F] in
private def padIdxToFun (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    Fin nR ⊕ RsOpprfUnmS sIn rIn → Fin nS ⊕ {j : Fin nR // rsOpprfMatchR sIn rIn j = none}
  | .inl j => match h : rsOpprfMatchR sIn rIn j with
    | some i => .inl i
    | none => .inr ⟨j, h⟩
  | .inr i => .inl i.val

omit [CommRing F] [Fintype F] [DecidableEq F] in
private def padIdxInvFun (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    Fin nS ⊕ {j : Fin nR // rsOpprfMatchR sIn rIn j = none} → Fin nR ⊕ RsOpprfUnmS sIn rIn
  | .inl i => match h : rsOpprfMatchS sIn rIn i with
    | some j => .inl j
    | none => .inr ⟨i, h⟩
  | .inr j => .inl j.val

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem padIdx_left_inv (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (x : Fin nR ⊕ RsOpprfUnmS sIn rIn) :
    padIdxInvFun sIn rIn (padIdxToFun sIn rIn x) = x := by
  rcases x with j | ⟨i, hi⟩
  · cases h : rsOpprfMatchR sIn rIn j with
    | none =>
      have h1 : padIdxToFun sIn rIn (.inl j) = .inr ⟨j, h⟩ := by
        dsimp only [padIdxToFun]; split <;> simp_all
      rw [h1]; rfl
    | some i =>
      have h1 : padIdxToFun sIn rIn (.inl j) = .inl i := by
        dsimp only [padIdxToFun]; split <;> simp_all
      have hms := (rsOpprfMatchS_eq_some_iff hrInj i j).mpr
        ((rsOpprfMatchR_eq_some_iff hsInj j i).mp h).symm
      rw [h1]; dsimp only [padIdxInvFun]; split <;> simp_all
  · dsimp only [padIdxToFun, padIdxInvFun]
    split
    · next j h => rw [hi] at h; cases h
    · rfl

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem padIdx_right_inv (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (y : Fin nS ⊕ {j : Fin nR // rsOpprfMatchR sIn rIn j = none}) :
    padIdxToFun sIn rIn (padIdxInvFun sIn rIn y) = y := by
  rcases y with i | ⟨j, hj⟩
  · cases h : rsOpprfMatchS sIn rIn i with
    | none =>
      have h1 : padIdxInvFun sIn rIn (.inl i) = .inr ⟨i, h⟩ := by
        dsimp only [padIdxInvFun]; split <;> simp_all
      rw [h1]; rfl
    | some j =>
      have h1 : padIdxInvFun sIn rIn (.inl i) = .inl j := by
        dsimp only [padIdxInvFun]; split <;> simp_all
      have hmr := (rsOpprfMatchR_eq_some_iff hsInj j i).mpr
        ((rsOpprfMatchS_eq_some_iff hrInj i j).mp h).symm
      rw [h1]; dsimp only [padIdxToFun]; split <;> simp_all
  · dsimp only [padIdxToFun, padIdxInvFun]
    split
    · next i h => rw [hj] at h; cases h
    · rfl

omit [CommRing F] [Fintype F] [DecidableEq F] in
private def padIdxEquiv (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    (Fin nR ⊕ RsOpprfUnmS sIn rIn) ≃ (Fin nS ⊕ {j : Fin nR // rsOpprfMatchR sIn rIn j = none}) where
  toFun := padIdxToFun sIn rIn
  invFun := padIdxInvFun sIn rIn
  left_inv := padIdx_left_inv sIn rIn hsInj hrInj
  right_inv := padIdx_right_inv sIn rIn hsInj hrInj

omit [DecidableEq F] in
private theorem rsOpprf_stage2_reindex
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    let UnmR := {j : Fin nR // rsOpprfMatchR sIn rIn j = none}
    ((PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun padR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → Fin C → F)).bind fun padS_unm =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
          let padS : Fin nS → Fin C → F := fun i =>
            match h : rsOpprfMatchS sIn rIn i with | some j => padR j | none => padS_unm ⟨i, h⟩
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin C → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          (progTable, outR, padR, padS_unm)) =
    ((PMF.uniformOfFintype (Fin nS → Fin C → F)).bind fun padS =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        (progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask, padS)).bind fun tp =>
      (PMF.uniformOfFintype (UnmR → Fin C → F)).map fun padR_unm =>
        let padR : Fin nR → Fin C → F := fun j =>
          match h : rsOpprfMatchR sIn rIn j with | some i => tp.2 i | none => padR_unm ⟨j, h⟩
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg tp.1 (padR j) (rIn j)).getD 0
        (tp.1, outR, padR, fun i : RsOpprfUnmS sIn rIn => tp.2 i.val) := by
  intro UnmR
  let eIdx := padIdxEquiv sIn rIn hsInj hrInj
  let ePad : ((Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F)) ≃
      ((Fin nS → Fin C → F) × (UnmR → Fin C → F)) :=
    (Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) (Fin C → F)).symm.trans
      ((Equiv.arrowCongr eIdx (Equiv.refl (Fin C → F))).trans
        (Equiv.sumArrowEquivProdArrow (Fin nS) UnmR (Fin C → F)))
  simp only [pmf_norm, Function.comp_def]
  have hprod := PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _)
    (fun p : (Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F) =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let padS : Fin nS → Fin C → F := fun i =>
          match h : rsOpprfMatchS sIn rIn i with | some j => p.1 j | none => p.2 ⟨i, h⟩
        let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg progTable (p.1 j) (rIn j)).getD 0
        (progTable, outR, p.1, p.2))
  simp only [Equiv.refl_apply] at hprod
  rw [hprod]
  have hswap : ∀ padS : Fin nS → Fin C → F,
      ((PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
        (PMF.uniformOfFintype (UnmR → Fin C → F)).map fun padR_unm =>
          let padR : Fin nR → Fin C → F := fun j =>
            match h : rsOpprfMatchR sIn rIn j with | some i => padS i | none => padR_unm ⟨j, h⟩
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin C → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          (progTable, outR, padR, fun i : RsOpprfUnmS sIn rIn => padS i.val)) =
      (PMF.uniformOfFintype (UnmR → Fin C → F)).bind fun padR_unm =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
          let padR : Fin nR → Fin C → F := fun j =>
            match h : rsOpprfMatchR sIn rIn j with | some i => padS i | none => padR_unm ⟨j, h⟩
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin C → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          (progTable, outR, padR, fun i : RsOpprfUnmS sIn rIn => padS i.val) := fun _ => by
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  simp_rw [hswap]
  have hprod2 := PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _)
    (fun q : (Fin nS → Fin C → F) × (UnmR → Fin C → F) =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let padR : Fin nR → Fin C → F := fun j =>
          match h : rsOpprfMatchR sIn rIn j with | some i => q.1 i | none => q.2 ⟨j, h⟩
        let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + q.1 i col) cosetMask
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
        (progTable, outR, padR, fun i : RsOpprfUnmS sIn rIn => q.1 i.val))
  simp only [Equiv.refl_apply] at hprod2
  rw [hprod2]
  relabel_uniform ePad with p
  refine congrArg (PMF.map · _) (funext fun cosetMask => ?_)
  have hps : ∀ i, (match h : rsOpprfMatchS sIn rIn i with
      | some j => p.1 j | none => p.2 ⟨i, h⟩) = (ePad p).1 i := fun i => by
    simp only [ePad, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Function.comp_def,
      eIdx, padIdxEquiv, padIdxInvFun]
    split <;> rfl
  have hpr : ∀ j, (match h : rsOpprfMatchR sIn rIn j with
      | some i => (ePad p).1 i | none => (ePad p).2 ⟨j, h⟩) = p.1 j := fun j => by
    simp only [ePad, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Function.comp_def,
      eIdx, padIdxEquiv, padIdxInvFun]
    split
    · next i h =>
      have hms := (rsOpprfMatchS_eq_some_iff hrInj i j).mpr
        ((rsOpprfMatchR_eq_some_iff hsInj j i).mp h).symm
      split <;> simp_all
    · rfl
  have hpu : (fun i : RsOpprfUnmS sIn rIn => (ePad p).1 i.val) = p.2 := by
    funext i
    simp only [ePad, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Function.comp_def,
      eIdx, padIdxEquiv, padIdxInvFun]
    split
    · next j hj => exact absurd (i.property.symm.trans hj) (by simp)
    · rfl
  simp only [hps, hpr, hpu]

omit [DecidableEq F] in
private theorem rsOpprf_stage2_sub_fresh_unm
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (T : Fin C → Fin mProg → F) :
    let UnmR := {j : Fin nR // rsOpprfMatchR sIn rIn j = none}
    ((PMF.uniformOfFintype (UnmR → Fin C → F)).map fun padR_unm =>
      let padR : Fin nR → Fin C → F := fun j =>
        match h : rsOpprfMatchR sIn rIn j with
        | some i => fun col =>
            (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i) - sIn.vals i col
        | none => padR_unm ⟨j, h⟩
      let outR : Fin nR → Fin C → F := fun j =>
        (opprfEval progOkvs seedProg (some T) (padR j) (rIn j)).getD 0
      (some T, outR, padR, fun i : RsOpprfUnmS sIn rIn => fun col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col)) =
    (PMF.uniformOfFintype (UnmR → Fin C → F)).map fun freshU =>
      let outR : Fin nR → Fin C → F := fun j =>
        match h : rsOpprfMatchR sIn rIn j with
        | some i => sIn.vals i
        | none => freshU ⟨j, h⟩
      let padR : Fin nR → Fin C → F := fun j col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) - outR j col
      (some T, outR, padR, fun i : RsOpprfUnmS sIn rIn => fun col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col) := by
  intro UnmR
  let eSub : (UnmR → Fin C → F) ≃ (UnmR → Fin C → F) :=
    Equiv.piCongrRight fun j => Equiv.piCongrRight fun col =>
      Equiv.subLeft ((progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j.val))
  relabel_uniform eSub with padR_unm
  have hout : (fun j : Fin nR => (opprfEval progOkvs seedProg (some T)
      (match h : rsOpprfMatchR sIn rIn j with
        | some i => fun col =>
            (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i) - sIn.vals i col
        | none => padR_unm ⟨j, h⟩) (rIn j)).getD 0) =
      fun j => match h : rsOpprfMatchR sIn rIn j with
        | some i => sIn.vals i
        | none => eSub padR_unm ⟨j, h⟩ := by
    funext j
    split
    · next i h =>
      funext col
      simp only [opprfEval, Option.map_some, Option.getD_some]
      rw [(rsOpprfMatchR_eq_some_iff hsInj j i).mp h]
      exact sub_sub_cancel _ _
    · funext col
      simp only [opprfEval, Option.map_some, Option.getD_some, eSub, Equiv.piCongrRight_apply,
        Pi.map_apply, Equiv.subLeft_apply]
  have hpr : (fun j : Fin nR => match h : rsOpprfMatchR sIn rIn j with
      | some i => fun col =>
          (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i) - sIn.vals i col
      | none => padR_unm ⟨j, h⟩) =
      fun j col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) -
        (match h : rsOpprfMatchR sIn rIn j with
          | some i => sIn.vals i | none => eSub padR_unm ⟨j, h⟩) col := by
    funext j
    split
    · next i h =>
      have hrhs : (match h : rsOpprfMatchR sIn rIn j with
          | some i => sIn.vals i | none => eSub padR_unm ⟨j, h⟩) = sIn.vals i := by
        split <;> simp_all
      funext col
      rw [hrhs, (rsOpprfMatchR_eq_some_iff hsInj j i).mp h]
    · next h =>
      have hrhs : (match h : rsOpprfMatchR sIn rIn j with
          | some i => sIn.vals i | none => eSub padR_unm ⟨j, h⟩) = eSub padR_unm ⟨j, h⟩ := by
        split <;> simp_all
      funext col
      rw [hrhs]
      simp only [eSub, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.subLeft_apply,
        sub_sub_cancel]
  simp only [hout, hpr]

omit [DecidableEq F] in
private theorem rsOpprf_stage2_sub_fresh
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (T : Fin C → Fin mProg → F) :
    let UnmR := {j : Fin nR // rsOpprfMatchR sIn rIn j = none}
    ((PMF.uniformOfFintype (UnmR → Fin C → F)).map fun padR_unm =>
      let padR : Fin nR → Fin C → F := fun j =>
        match h : rsOpprfMatchR sIn rIn j with
        | some i => fun col =>
            (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i) - sIn.vals i col
        | none => padR_unm ⟨j, h⟩
      let outR : Fin nR → Fin C → F := fun j =>
        (opprfEval progOkvs seedProg (some T) (padR j) (rIn j)).getD 0
      (some T, outR, padR, fun i : RsOpprfUnmS sIn rIn => fun col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col)) =
    (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
      let outR := rsOpprfIdealOut sIn rIn fresh
      let padR : Fin nR → Fin C → F := fun j col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) - outR j col
      (some T, outR, padR, fun i : RsOpprfUnmS sIn rIn => fun col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col) := by
  intro UnmR
  rw [rsOpprf_stage2_sub_fresh_unm progOkvs seedProg sIn rIn hsInj T]
  have hproj : (PMF.uniformOfFintype (Fin nR → Fin C → F)).map
      (fun fresh (j : UnmR) => fresh j.val) = PMF.uniformOfFintype (UnmR → Fin C → F) :=
    PMF.uniformOfFintype_pi_map_comp_embedding (Function.Embedding.subtype _)
  rw [← hproj, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun fresh => ?_)
  have hout_eq : ∀ j : Fin nR, (match h : rsOpprfMatchR sIn rIn j with
      | some i => sIn.vals i | none => fresh j) = rsOpprfIdealOut sIn rIn fresh j := fun j => by
    simp only [rsOpprfIdealOut]
    cases rsOpprfMatchR sIn rIn j <;> rfl
  simp only [Function.comp_def, hout_eq]

omit [DecidableEq F] in
private theorem rsOpprf_stage2_coset_relabel
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome) :
    ((PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun padR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → Fin C → F)).bind fun padS_unm =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
          let padS : Fin nS → Fin C → F := fun i =>
            match h : rsOpprfMatchS sIn rIn i with | some j => padR j | none => padS_unm ⟨i, h⟩
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin C → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          (progTable, outR, padR, padS_unm)) =
    (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
      (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
        let outR := rsOpprfIdealOut sIn rIn fresh
        let padR : Fin nR → Fin C → F := fun j col =>
          (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) - outR j col
        let padS_unm : RsOpprfUnmS sIn rIn → Fin C → F := fun i col =>
          (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col
        (some T, outR, padR, padS_unm) := by
  rw [rsOpprf_stage2_reindex progOkvs seedProg sIn rIn hsInj hrInj,
    progOkvs.cosetEncodeMat_joint_uniform seedProg sIn.keys sIn.vals hokP, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun T => ?_)
  exact rsOpprf_stage2_sub_fresh progOkvs seedProg sIn rIn hsInj T

/-! ### 2. Stage-2 equivalence for `C ≤ 1` and `1 < C` -/

omit [CommRing F] [Fintype F] in
private theorem cache_rearrange_le_one
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (uR : Fin nR → F) (uS : RsOpprfUnmS sIn rIn → F)
    (valR : Fin nR → F) (valS : RsOpprfUnmS sIn rIn → F)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    let l1 := (List.finRange nR).map fun j => (RsOpprfQuery.okvsVal (rIn j), hValR j)
    let l2 := (List.finRange nR).map fun j => (RsOpprfQuery.finalize (rIn j) (uR j), valR j)
    let l3 := (rsOpprfUnmSList sIn rIn).map fun i =>
      (RsOpprfQuery.okvsVal (sIn.keys i.val), hValS_unm i)
    let l4 := (rsOpprfUnmSList sIn rIn).map fun i =>
      (RsOpprfQuery.finalize (sIn.keys i.val) (uS i), valS i)
    RandomOracle.ofList (l4 ++ l3 ++ l2 ++ l1) =
      RandomOracle.ofList (l2 ++ l4 ++ [] ++ (l1 ++ l3)) := by
  intro l1 l2 l3 l4
  refine RandomOracle.ofList_eq_of_mem_iff ?_ ?_
  · intro a b ha hb heq
    simp only [l1, l2, l3, l4, List.append_nil, List.mem_append, List.mem_map] at ha hb
    rcases ha with ((⟨j₁, _, rfl⟩ | ⟨i₁, _, rfl⟩) | (⟨j₁, _, rfl⟩ | ⟨i₁, _, rfl⟩)) <;>
      rcases hb with ((⟨j₂, _, rfl⟩ | ⟨i₂, _, rfl⟩) | (⟨j₂, _, rfl⟩ | ⟨i₂, _, rfl⟩)) <;>
      try cases heq
    · obtain rfl := hrInj (RsOpprfQuery.finalize.inj heq).1
      rfl
    · exact absurd (RsOpprfQuery.finalize.inj heq).1
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₂.val).mp i₂.property j₁)
    · exact absurd (RsOpprfQuery.finalize.inj heq).1.symm
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₁.val).mp i₁.property j₂)
    · obtain rfl := Subtype.ext (hsInj (RsOpprfQuery.finalize.inj heq).1)
      rfl
    · obtain rfl := hrInj (RsOpprfQuery.okvsVal.inj heq)
      rfl
    · exact absurd (RsOpprfQuery.okvsVal.inj heq)
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₂.val).mp i₂.property j₁)
    · exact absurd (RsOpprfQuery.okvsVal.inj heq).symm
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₁.val).mp i₁.property j₂)
    · obtain rfl := Subtype.ext (hsInj (RsOpprfQuery.okvsVal.inj heq))
      rfl
  · intro p
    simp only [List.append_nil, List.mem_append]
    tauto

private theorem rsOpprf_stage2_eq_one
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F 1 nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    let c := voleSample u v delta
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        let oprfS : Fin nS → F := fun i =>
          match h : rsOpprfMatchS sIn rIn i with | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
        let padS := rsOpprfExtractPads 1 oprfS []
        let padR := rsOpprfExtractPads 1 oprfR []
        (PMF.uniformOfFintype (Fin 1 → Fin mProg → F)).map fun cosetMask =>
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin 1 → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
            RandomOracle.ofList
              (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
                oprfS_unm))) =
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        (PMF.uniformOfFintype (Fin 1 → Fin mProg → F)).bind fun T =>
          (PMF.uniformOfFintype (Fin nR → Fin 1 → F)).map fun fresh =>
            let outR := rsOpprfIdealOut sIn rIn fresh
            let patch := rsOpprfReceiverPatch 1 baseOkvs progOkvs rIn outR v seedBase
              seedProg T oprfR
            let uf := rsOpprfUnmFinList 1 baseOkvs progOkvs sIn rIn v delta seedBase seedProg
              hValR hValS_unm oprfS_unm T
            let up := rsOpprfUnmPrgList 1 progOkvs sIn rIn seedProg oprfS_unm T
            let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
            ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg (some T), (PUnit.unit, outR)),
              RandomOracle.ofList (patch ++ uf ++ up ++ okv))) := by
  intro c
  let eR : (Fin nR → F) ≃ (Fin nR → Fin 1 → F) :=
    Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) F).symm
  let eS : (RsOpprfUnmS sIn rIn → F) ≃ (RsOpprfUnmS sIn rIn → Fin 1 → F) :=
    Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) F).symm
  have hlhs :
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
          let oprfS : Fin nS → F := fun i =>
            match h : rsOpprfMatchS sIn rIn i with
            | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
          let padS := rsOpprfExtractPads 1 oprfS []
          let padR := rsOpprfExtractPads 1 oprfR []
          (PMF.uniformOfFintype (Fin 1 → Fin mProg → F)).map fun cosetMask =>
            let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
              (fun col i => sIn.vals i col + padS i col) cosetMask
            let outR : Fin nR → Fin 1 → F := fun j =>
              (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
            ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
              RandomOracle.ofList
                (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
                  oprfS_unm))) =
      ((PMF.uniformOfFintype (Fin nR → Fin 1 → F)).bind fun padR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → Fin 1 → F)).bind fun padS_unm =>
          (PMF.uniformOfFintype (Fin 1 → Fin mProg → F)).map fun cosetMask =>
            let padS : Fin nS → Fin 1 → F := fun i =>
              match h : rsOpprfMatchS sIn rIn i with
              | some j => padR j | none => padS_unm ⟨i, h⟩
            let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
              (fun col i => sIn.vals i col + padS i col) cosetMask
            let outR : Fin nR → Fin 1 → F := fun j =>
              (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
            (progTable, outR, padR, padS_unm)).map fun (progTable, outR, padR, padS_unm) =>
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
          RandomOracle.ofList
            (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR
              (fun j => padR j 0) hValS_unm (fun i => padS_unm i 0))) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    relabel_uniform eR with oprfR
    relabel_uniform eS with oprfS_unm
    refine congrArg (PMF.map · _) (funext fun cosetMask => ?_)
    have hps : rsOpprfExtractPads 1 (fun i => match h : rsOpprfMatchS sIn rIn i with
        | some j => oprfR j | none => oprfS_unm ⟨i, h⟩) [] =
        fun i => match h : rsOpprfMatchS sIn rIn i with
          | some j => eR oprfR j | none => eS oprfS_unm ⟨i, h⟩ := by
      funext i col
      fin_cases col
      simp only [rsOpprfExtractPads, le_refl, ↓reduceIte]
      split <;> rfl
    have hpr : rsOpprfExtractPads 1 oprfR [] = eR oprfR := by
      funext j col
      fin_cases col
      rfl
    simp [hps, hpr, eR, eS]
  rw [hlhs, rsOpprf_stage2_coset_relabel progOkvs seedProg sIn rIn hsInj hrInj hokP]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  symm
  simp only [rsOpprfReceiverPatch, rsOpprfUnmFinList, rsOpprfUnmPrgList, rsOpprfOkvsValList,
    le_refl, ↓reduceIte, show (0 : ℕ) < 1 from Nat.zero_lt_one, ↓reduceDIte]
  rw [PMF.bind_const, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun T => congrArg (PMF.map · _) (funext fun fresh => ?_))
  congr 1
  dsimp only [rsOpprfStage1CacheList, receiverOPRF, voleSample, c]
  exact (cache_rearrange_le_one sIn rIn hsInj hrInj _ _ _ _ hValR hValS_unm).symm

private theorem rsOpprf_stage2_eq_zero
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F 0 nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    let c := voleSample u v delta
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        let oprfS : Fin nS → F := fun i =>
          match h : rsOpprfMatchS sIn rIn i with | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
        let padS := rsOpprfExtractPads 0 oprfS []
        let padR := rsOpprfExtractPads 0 oprfR []
        (PMF.uniformOfFintype (Fin 0 → Fin mProg → F)).map fun cosetMask =>
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin 0 → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
            RandomOracle.ofList
              (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
                oprfS_unm))) =
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        (PMF.uniformOfFintype (Fin 0 → Fin mProg → F)).bind fun T =>
          (PMF.uniformOfFintype (Fin nR → Fin 0 → F)).map fun fresh =>
            let outR := rsOpprfIdealOut sIn rIn fresh
            let patch := rsOpprfReceiverPatch 0 baseOkvs progOkvs rIn outR v seedBase
              seedProg T oprfR
            let uf := rsOpprfUnmFinList 0 baseOkvs progOkvs sIn rIn v delta seedBase seedProg
              hValR hValS_unm oprfS_unm T
            let up := rsOpprfUnmPrgList 0 progOkvs sIn rIn seedProg oprfS_unm T
            let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
            ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg (some T), (PUnit.unit, outR)),
              RandomOracle.ofList (patch ++ uf ++ up ++ okv))) := by
  intro c
  have hT0 : ∀ T : Fin 0 → Fin mProg → F, T = Fin.elim0 := fun _ => funext fun i => Fin.elim0 i
  have hF0 : ∀ fresh : Fin nR → Fin 0 → F, fresh = fun _ => Fin.elim0 :=
    fun _ => funext fun _ => funext fun i => Fin.elim0 i
  refine congrArg (PMF.bind _) (funext fun oprfR =>
    congrArg (PMF.bind _) (funext fun oprfS_unm => ?_))
  have hu1 : PMF.uniformOfFintype (Fin 0 → Fin mProg → F) = PMF.pure Fin.elim0 := by
    ext x
    rw [hT0 x, PMF.uniformOfFintype_apply, PMF.pure_apply_self]
    simp
  have hu2 : PMF.uniformOfFintype (Fin nR → Fin 0 → F) = PMF.pure (fun _ => Fin.elim0) := by
    ext x
    rw [hF0 x, PMF.uniformOfFintype_apply, PMF.pure_apply_self]
    simp
  rw [hu1, hu2, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
  have hct : progOkvs.cosetEncodeMat seedProg sIn.keys
      (fun col i => sIn.vals i col + rsOpprfExtractPads 0 (fun i =>
        match h : rsOpprfMatchS sIn rIn i with
        | some j => oprfR j | none => oprfS_unm ⟨i, h⟩) [] i col) Fin.elim0 =
      some Fin.elim0 := by
    simp only [SeededLinearOKVS.cosetEncodeMat, hokP, ↓reduceDIte]
    exact congrArg some (funext fun i => Fin.elim0 i)
  have hout0 : (fun j : Fin nR => (opprfEval progOkvs seedProg (some Fin.elim0)
      (rsOpprfExtractPads 0 oprfR [] j) (rIn j)).getD 0) =
      rsOpprfIdealOut sIn rIn (fun _ => Fin.elim0) :=
    funext fun _ => funext fun i => Fin.elim0 i
  dsimp only
  rw [hct, hout0]
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  dsimp only [rsOpprfStage1CacheList, rsOpprfReceiverPatch, rsOpprfUnmFinList, rsOpprfUnmPrgList,
    rsOpprfOkvsValList, receiverOPRF, voleSample, c]
  simp only [Nat.zero_le, lt_irrefl, ↓reduceIte, ↓reduceDIte]
  exact cache_rearrange_le_one sIn rIn hsInj hrInj _ _ oprfR oprfS_unm hValR hValS_unm

private theorem rsOpprf_stage2_le_one
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (hC : C ≤ 1) (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    let c := voleSample u v delta
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        let oprfS : Fin nS → F := fun i =>
          match h : rsOpprfMatchS sIn rIn i with | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
        let padS := rsOpprfExtractPads C oprfS []
        let padR := rsOpprfExtractPads C oprfR []
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin C → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
            RandomOracle.ofList
              (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
                oprfS_unm))) =
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
          (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
            let outR := rsOpprfIdealOut sIn rIn fresh
            let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
              seedProg T oprfR
            let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg
              hValR hValS_unm oprfS_unm T
            let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
            let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
            ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg (some T), (PUnit.unit, outR)),
              RandomOracle.ofList (patch ++ uf ++ up ++ okv))) := by
  by_cases hpos : 0 < C
  · obtain rfl : C = 1 := by omega
    exact rsOpprf_stage2_eq_one baseOkvs progOkvs sIn rIn hsInj hrInj u v delta seedBase seedProg
      hokP hValR hValS_unm
  · obtain rfl : C = 0 := by omega
    exact rsOpprf_stage2_eq_zero baseOkvs progOkvs sIn rIn hsInj hrInj u v delta seedBase seedProg
      hokP hValR hValS_unm

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem prg_idxList_nodup_all (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    let idxList : List ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) :=
      ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).flatMap fun x =>
        (List.finRange C).map fun col => (x, col)
    idxList.Nodup ∧ ∀ p : (Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C, p ∈ idxList := by
  intro idxList
  have hndOuter :
      ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange nR).map Sum.inl_injective,
      (rsOpprfUnmSList_nodup sIn rIn).map Sum.inr_injective, fun a ha b hb h => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases h
  refine ⟨hndOuter.product (List.nodup_finRange C), fun ⟨x, col⟩ => ?_⟩
  refine List.mem_product.mpr ⟨?_, List.mem_finRange col⟩
  rcases x with j | i
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, mem_rsOpprfUnmSList sIn rIn i, rfl⟩)

omit [Fintype F] in
private theorem cache_rearrange_gt_one
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (hC : ¬ C ≤ 1) (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (hinj : Function.Injective (Sum.elim oprfR oprfS_unm))
    (T : Fin C → Fin mProg → F) (fresh : Fin nR → Fin C → F) :
    let c := voleSample u v delta
    let idxList : List ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) :=
      ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).flatMap fun x =>
        (List.finRange C).map fun col => (x, col)
    let qPrg : (Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C → RsOpprfQuery K F :=
      fun p => RsOpprfQuery.prgExpand (Sum.elim oprfR oprfS_unm p.1) p.2.val
    let ePrg : (((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F) ≃
        ((Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F)) :=
      (Equiv.curry _ _ _).trans
        (Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) (Fin C → F))
    let outR := rsOpprfIdealOut sIn rIn fresh
    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
    let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR
      hValS_unm oprfS_unm T
    let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
    let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
    RandomOracle.ofList ((idxList.map fun p => (qPrg p, ePrg.symm
      (fun j col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) - outR j col,
       fun i col => (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) -
         sIn.vals i.val col) p)) ++
      rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm oprfS_unm) =
    RandomOracle.ofList (patch ++ uf ++ up ++ okv) := by
  intro c idxList qPrg ePrg outR patch uf up okv
  have hidx_all := (prg_idxList_nodup_all sIn rIn).2
  refine RandomOracle.ofList_eq_of_mem_iff ?_ ?_
  · intro a b ha hb heq
    simp only [patch, uf, up, okv, rsOpprfReceiverPatch, rsOpprfUnmFinList, rsOpprfUnmPrgList,
      rsOpprfOkvsValList, hC, ↓reduceIte, List.mem_append, List.mem_map, List.mem_flatMap] at ha hb
    rcases ha with
      ((((⟨j₁, _, rfl⟩ | ⟨j₁, _, c₁, _, rfl⟩) | ⟨i₁, _, rfl⟩) | ⟨i₁, _, c₁, _, rfl⟩) |
        (⟨j₁, _, rfl⟩ | ⟨i₁, _, rfl⟩)) <;>
      rcases hb with
        ((((⟨j₂, _, rfl⟩ | ⟨j₂, _, c₂, _, rfl⟩) | ⟨i₂, _, rfl⟩) | ⟨i₂, _, c₂, _, rfl⟩) |
          (⟨j₂, _, rfl⟩ | ⟨i₂, _, rfl⟩)) <;>
      try cases heq
    · obtain rfl := hrInj (RsOpprfQuery.finalize.inj heq).1
      rfl
    · exact absurd (RsOpprfQuery.finalize.inj heq).1
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₂.val).mp i₂.property j₁)
    · obtain ⟨h1, h2⟩ := RsOpprfQuery.prgExpand.inj heq
      obtain rfl := Sum.inl.inj (hinj (a₁ := Sum.inl j₁) (a₂ := Sum.inl j₂) h1)
      obtain rfl := Fin.ext h2
      rfl
    · obtain ⟨h1, _⟩ := RsOpprfQuery.prgExpand.inj heq
      exact absurd (hinj (a₁ := Sum.inl j₁) (a₂ := Sum.inr i₂) h1) (by simp)
    · exact absurd (RsOpprfQuery.finalize.inj heq).1.symm
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₁.val).mp i₁.property j₂)
    · obtain rfl := Subtype.ext (hsInj (RsOpprfQuery.finalize.inj heq).1)
      rfl
    · obtain ⟨h1, _⟩ := RsOpprfQuery.prgExpand.inj heq
      exact absurd (hinj (a₁ := Sum.inr i₁) (a₂ := Sum.inl j₂) h1) (by simp)
    · obtain ⟨h1, h2⟩ := RsOpprfQuery.prgExpand.inj heq
      obtain rfl := Sum.inr.inj (hinj (a₁ := Sum.inr i₁) (a₂ := Sum.inr i₂) h1)
      obtain rfl := Fin.ext h2
      rfl
    · obtain rfl := hrInj (RsOpprfQuery.okvsVal.inj heq)
      rfl
    · exact absurd (RsOpprfQuery.okvsVal.inj heq)
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₂.val).mp i₂.property j₁)
    · exact absurd (RsOpprfQuery.okvsVal.inj heq).symm
        ((rsOpprfMatchS_eq_none_iff sIn rIn i₁.val).mp i₁.property j₂)
    · obtain rfl := Subtype.ext (hsInj (RsOpprfQuery.okvsVal.inj heq))
      rfl
  · intro p
    simp only [patch, uf, up, okv, rsOpprfStage1CacheList, rsOpprfReceiverPatch, rsOpprfUnmFinList,
      rsOpprfUnmPrgList, rsOpprfOkvsValList, c, receiverOPRF, voleSample, hC, ↓reduceIte, qPrg,
      ePrg, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro (⟨⟨x, col⟩, _, rfl⟩ | (((h4 | h3) | h2) | h1))
      · rcases x with j | i
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            ⟨j, List.mem_finRange j, col, List.mem_finRange col, rfl⟩)))
        · exact Or.inl (Or.inr ⟨i, mem_rsOpprfUnmSList sIn rIn i, col, List.mem_finRange col, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr h4))
      · exact Or.inr (Or.inr h3)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h2)))
      · exact Or.inr (Or.inl h1)
    · rintro ((((h2 | ⟨j, _, col, _, rfl⟩) | h4) | ⟨i, _, col, _, rfl⟩) | (h1 | h3))
      · exact Or.inr (Or.inl (Or.inr h2))
      · exact Or.inl ⟨(.inl j, col), hidx_all _, rfl⟩
      · exact Or.inr (Or.inl (Or.inl (Or.inl h4)))
      · exact Or.inl ⟨(.inr i, col), hidx_all _, rfl⟩
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl (Or.inl (Or.inr h3)))

private theorem stage2_gt_one_comm
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (u v : Fin mBase → F) (seedBase : SeedBase) (seedProg : SeedProg)
    (oprfR : Fin nR → F) (oprfS : Fin nS → F)
    (c4 : RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    ((RandomOracle.answerList dist (rsOpprfPrgExpandQueries C oprfS) c4).bind fun c5 =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun cosetMask =>
        (RandomOracle.answerList dist (rsOpprfPrgExpandQueries C oprfR) c5).bind fun c6 =>
          let padS := rsOpprfExtractPads C oprfS
            ((rsOpprfPrgExpandQueries C oprfS).map fun q => (c5 q).getD 0)
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let padR := rsOpprfExtractPads C oprfR
            ((rsOpprfPrgExpandQueries C oprfR).map fun q => (c6 q).getD 0)
          let outR : Fin nR → Fin C → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          PMF.pure ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable,
            (PUnit.unit, outR)), c6)) =
    (RandomOracle.answerList dist
        (rsOpprfPrgExpandQueries C oprfS ++ rsOpprfPrgExpandQueries C oprfR) c4).bind fun c6 =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let padS := rsOpprfExtractPads C oprfS
          ((rsOpprfPrgExpandQueries C oprfS).map fun q => (c6 q).getD 0)
        let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask
        let padR := rsOpprfExtractPads C oprfR
          ((rsOpprfPrgExpandQueries C oprfR).map fun q => (c6 q).getD 0)
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
          c6) := by
  intro dist
  rw [RandomOracle.answerList_append, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun c5 hc5 => ?_
  obtain ⟨_, hdom5⟩ := RandomOracle.mem_support_answerList dist _ c4 hc5
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun c6 hc6 => ?_
  obtain ⟨hkeep6, _⟩ := RandomOracle.mem_support_answerList dist _ c5 hc6
  have hmap_eq : (rsOpprfPrgExpandQueries C oprfS).map (fun q => (c5 q).getD 0) =
      (rsOpprfPrgExpandQueries C oprfS).map (fun q => (c6 q).getD 0) := by
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hdom5 q hq)
    rw [hd, hkeep6 q d hd]
  rw [hmap_eq]

private theorem stage2_gt_one_answerList_congr
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hC : ¬ C ≤ 1)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (c4 : RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    let oprfS : Fin nS → F := fun i =>
      match h : rsOpprfMatchS sIn rIn i with | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
    let idxList : List ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) :=
      ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).flatMap fun x =>
        (List.finRange C).map fun col => (x, col)
    let qPrg : (Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C → RsOpprfQuery K F :=
      fun p => RsOpprfQuery.prgExpand (Sum.elim oprfR oprfS_unm p.1) p.2.val
    RandomOracle.answerList dist
        (rsOpprfPrgExpandQueries C oprfS ++ rsOpprfPrgExpandQueries C oprfR) c4 =
      RandomOracle.answerList dist (idxList.map qPrg) c4 := by
  intro dist oprfS idxList qPrg
  have hidx_all := (prg_idxList_nodup_all sIn rIn).2
  refine RandomOracle.answerList_congr_fresh dist fun q _ => ?_
  simp only [rsOpprfPrgExpandQueries, hC, ↓reduceIte, List.mem_append, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro (⟨i, _, col, _, rfl⟩ | ⟨j, _, col, _, rfl⟩)
    · cases hms : rsOpprfMatchS sIn rIn i with
      | some j =>
        exact ⟨(.inl j, col), hidx_all _, by
          simp only [qPrg, Sum.elim_inl, oprfS]; split <;> simp_all⟩
      | none =>
        exact ⟨(.inr ⟨i, hms⟩, col), hidx_all _, by
          simp only [qPrg, Sum.elim_inr, oprfS]; split <;> simp_all⟩
    · exact ⟨(.inl j, col), hidx_all _, rfl⟩
  · rintro ⟨⟨x, col⟩, _, rfl⟩
    rcases x with j | i
    · exact Or.inr ⟨j, List.mem_finRange j, col, List.mem_finRange col, rfl⟩
    · exact Or.inl ⟨i.val, List.mem_finRange i.val, col, List.mem_finRange col, by
        simp only [qPrg, Sum.elim_inr, oprfS]
        split
        · next j hj => exact absurd (i.property.symm.trans hj) (by simp)
        · rfl⟩

private theorem stage2_gt_one_relabel_pads
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hC : ¬ C ≤ 1)
    (u v : Fin mBase → F) (seedBase : SeedBase) (seedProg : SeedProg)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (hinj : Function.Injective (Sum.elim oprfR oprfS_unm))
    (c4 : RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :
    let oprfS : Fin nS → F := fun i =>
      match h : rsOpprfMatchS sIn rIn i with | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
    let idxList : List ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) :=
      ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).flatMap fun x =>
        (List.finRange C).map fun col => (x, col)
    let qPrg : (Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C → RsOpprfQuery K F :=
      fun p => RsOpprfQuery.prgExpand (Sum.elim oprfR oprfS_unm p.1) p.2.val
    let ePrg : (((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F) ≃
        ((Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F)) :=
      (Equiv.curry _ _ _).trans
        (Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) (Fin C → F))
    ((PMF.uniformOfFintype (((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F)).bind fun vals =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let c6 : RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
          fun x => ((idxList.map fun p => (qPrg p, vals p)).lookup x).or (c4 x)
        let padS := rsOpprfExtractPads C oprfS
          ((rsOpprfPrgExpandQueries C oprfS).map fun q => (c6 q).getD 0)
        let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask
        let padR := rsOpprfExtractPads C oprfR
          ((rsOpprfPrgExpandQueries C oprfR).map fun q => (c6 q).getD 0)
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
          c6)) =
    ((PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun padR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → Fin C → F)).bind fun padS_unm =>
        (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
          let padS : Fin nS → Fin C → F := fun i =>
            match h : rsOpprfMatchS sIn rIn i with
            | some j => padR j | none => padS_unm ⟨i, h⟩
          let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
            (fun col i => sIn.vals i col + padS i col) cosetMask
          let outR : Fin nR → Fin C → F := fun j =>
            (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
          (progTable, outR, padR, padS_unm)).map fun (progTable, outR, padR, padS_unm) =>
      let c6 : RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
        fun x => ((idxList.map fun p => (qPrg p, ePrg.symm (padR, padS_unm) p)).lookup x).or (c4 x)
      ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable,
        (PUnit.unit, outR)), c6) := by
  intro oprfS idxList qPrg ePrg
  obtain ⟨hidx_nd, hidx_all⟩ := prg_idxList_nodup_all sIn rIn
  have hqPrg_inj : Function.Injective qPrg := fun a b h => by
    have ⟨h1, h2⟩ := RsOpprfQuery.prgExpand.inj h
    exact Prod.ext (hinj h1) (Fin.ext h2)
  have hnd : ∀ vals : ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F,
      ((idxList.map fun p => (qPrg p, vals p)).map Prod.fst).Nodup := fun _ => by
    simpa only [idxList, List.map_map, Function.comp_def] using hidx_nd.map hqPrg_inj
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  symm
  refine (PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _)
    (fun p : (Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F) =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let padS : Fin nS → Fin C → F := fun i =>
          match h : rsOpprfMatchS sIn rIn i with
          | some j => p.1 j | none => p.2 ⟨i, h⟩
        let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg progTable (p.1 j) (rIn j)).getD 0
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
          fun x => ((idxList.map fun q => (qPrg q, ePrg.symm p q)).lookup x).or (c4 x)))).trans ?_
  symm
  relabel_uniform ePrg with vals
  refine congrArg (PMF.map · _) (funext fun cosetMask => ?_)
  have hps : rsOpprfExtractPads C oprfS ((rsOpprfPrgExpandQueries C oprfS).map fun q =>
      (((idxList.map fun p => (qPrg p, vals p)).lookup q).or (c4 q)).getD 0) =
      fun i => match h : rsOpprfMatchS sIn rIn i with
        | some j => (ePrg vals).1 j | none => (ePrg vals).2 ⟨i, h⟩ := by
    funext i
    split
    · next j hms =>
      funext col
      simp only [rsOpprfExtractPads, hC, ↓reduceIte,
        rsOpprf_getD_map_prgExpandQueries C oprfS _ hC i col]
      have hl := (List.lookup_eq_some_iff_mem (hnd vals)).mpr
        (List.mem_map.mpr ⟨(.inl j, col), hidx_all (.inl j, col), rfl⟩)
      have hos : oprfS i = oprfR j := by dsimp only [oprfS]; split <;> simp_all
      rw [hos, show RsOpprfQuery.prgExpand (K := K) (oprfR j) col.val = qPrg (.inl j, col) from rfl,
        hl]
      rfl
    · next hms =>
      funext col
      simp only [rsOpprfExtractPads, hC, ↓reduceIte,
        rsOpprf_getD_map_prgExpandQueries C oprfS _ hC i col]
      have hl := (List.lookup_eq_some_iff_mem (hnd vals)).mpr
        (List.mem_map.mpr ⟨(.inr ⟨i, hms⟩, col), hidx_all (.inr ⟨i, hms⟩, col), rfl⟩)
      have hos : oprfS i = oprfS_unm ⟨i, hms⟩ := by dsimp only [oprfS]; split <;> simp_all
      rw [hos, show RsOpprfQuery.prgExpand (K := K) (oprfS_unm ⟨i, hms⟩) col.val =
        qPrg (.inr ⟨i, hms⟩, col) from rfl, hl]
      rfl
  have hpr : rsOpprfExtractPads C oprfR ((rsOpprfPrgExpandQueries C oprfR).map fun q =>
      (((idxList.map fun p => (qPrg p, vals p)).lookup q).or (c4 q)).getD 0) = (ePrg vals).1 := by
    funext j col
    simp only [rsOpprfExtractPads, hC, ↓reduceIte,
      rsOpprf_getD_map_prgExpandQueries C oprfR _ hC j col]
    have hl := (List.lookup_eq_some_iff_mem (hnd vals)).mpr
      (List.mem_map.mpr ⟨(.inl j, col), hidx_all (.inl j, col), rfl⟩)
    rw [show RsOpprfQuery.prgExpand (K := K) (oprfR j) col.val = qPrg (.inl j, col) from rfl, hl]
    rfl
  simp only [hps, hpr, Equiv.symm_apply_apply]

private theorem rsOpprf_stage2_gt_one_of_inj
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (hC : ¬ C ≤ 1) (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (hinj : Function.Injective (Sum.elim oprfR oprfS_unm)) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    let c := voleSample u v delta
    let oprfS : Fin nS → F := fun i =>
      match h : rsOpprfMatchS sIn rIn i with | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
    let c4 := RandomOracle.ofList
      (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm oprfS_unm)
    ProbOracleComp.runWith (RandomOracle.answer dist)
      (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg oprfR oprfS) c4 =
    (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
      (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
        let outR := rsOpprfIdealOut sIn rIn fresh
        let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
        let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR
          hValS_unm oprfS_unm T
        let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
        let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg (some T), (PUnit.unit, outR)),
          RandomOracle.ofList (patch ++ uf ++ up ++ okv)) := by
  intro dist c oprfS c4
  simp only [stage2RecvProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
    RandomOracle.runWith_answer_mapM_query dist (0 : F), PMF.bind_map, Function.comp_def]
  rw [stage2_gt_one_comm progOkvs sIn rIn u v seedBase seedProg oprfR oprfS c4,
    stage2_gt_one_answerList_congr sIn rIn hC oprfR oprfS_unm c4]
  let idxList : List ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) :=
    ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).flatMap fun x =>
      (List.finRange C).map fun col => (x, col)
  obtain ⟨hidx_nd, hidx_all⟩ := prg_idxList_nodup_all sIn rIn
  let qPrg : (Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C → RsOpprfQuery K F :=
    fun p => RsOpprfQuery.prgExpand (Sum.elim oprfR oprfS_unm p.1) p.2.val
  have hqPrg_inj : Function.Injective qPrg := fun a b h => by
    have ⟨h1, h2⟩ := RsOpprfQuery.prgExpand.inj h
    exact Prod.ext (hinj h1) (Fin.ext h2)
  have hc4_none : ∀ p, c4 (qPrg p) = none := fun p => by
    refine List.lookup_eq_none_iff.mpr fun kv hkv => ?_
    simp only [rsOpprfStage1CacheList, List.mem_append, List.mem_map] at hkv
    rcases hkv with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
      simp [qPrg]
  rw [RandomOracle.answerList_fresh_nodup_map idxList hidx_nd hidx_all qPrg hqPrg_inj c4 hc4_none,
    PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [stage2_gt_one_relabel_pads progOkvs sIn rIn hC u v seedBase seedProg oprfR oprfS_unm hinj c4,
    rsOpprf_stage2_coset_relabel progOkvs seedProg sIn rIn hsInj hrInj hokP]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun T => congrArg (PMF.map · _) (funext fun fresh => ?_))
  congr 1
  let ePrg : (((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F) ≃
      ((Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F)) :=
    (Equiv.curry _ _ _).trans
      (Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) (Fin C → F))
  have hc6_list : (fun x => ((idxList.map fun p => (qPrg p, ePrg.symm
      (fun j col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) -
          rsOpprfIdealOut sIn rIn fresh j col,
       fun i col => (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) -
          sIn.vals i.val col) p)).lookup x).or (c4 x)) =
      RandomOracle.ofList ((idxList.map fun p => (qPrg p, ePrg.symm
        (fun j col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) -
            rsOpprfIdealOut sIn rIn fresh j col,
         fun i col => (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) -
            sIn.vals i.val col) p)) ++
        rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm oprfS_unm) := by
    funext x
    simp only [c4, RandomOracle.ofList, List.lookup_append]
  rw [hc6_list]
  exact cache_rearrange_gt_one baseOkvs progOkvs sIn rIn hsInj hrInj hC u v delta seedBase
    seedProg hValR hValS_unm oprfR oprfS_unm hinj T fresh

/-! ### 3. Main clean-hybrid coupling and pure TV correctness -/

private theorem real_coreProg_stage1_split
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokB : (baseOkvs.detEncode seedBase rIn 0).isSome) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    ((ProbOracleComp.runWith (RandomOracle.answer dist)
      (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample u v delta) seedBase seedProg)
      (fun _ => none)).map fun r =>
        ((RsOpprfReceiverView.mk rIn r.1.vole.senderView r.1.seedBase r.1.seedProg
          r.1.progTable, (PUnit.unit, r.1.outR)), r.2)) =
    (PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
        (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
          (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
            let oprfS : Fin nS → F := fun i =>
              match h : rsOpprfMatchS sIn rIn i with
              | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
            ProbOracleComp.runWith (RandomOracle.answer dist)
              (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg oprfR oprfS)
              (RandomOracle.ofList
                (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR
                  oprfR hValS_unm oprfS_unm)) := by
  intro dist
  rw [← PMF.bind_pure_comp, rsOpprfCoreProg, ProbOracleComp.runWith_bind, PMF.bind_bind]
  refine (rsOpprf_eval_stage1_answer baseOkvs sIn rIn hsInj hrInj (voleSample u v delta)
    (valid_voleSample u v delta) seedBase hokB
    (fun st cache =>
      (ProbOracleComp.runWith (RandomOracle.answer dist)
        (rsOpprfStage2Prog C progOkvs sIn rIn (voleSample u v delta) seedBase seedProg
          st.maskedBase st.oprfR st.oprfS) cache).bind
        (PMF.pure ∘ fun r =>
          ((RsOpprfReceiverView.mk rIn r.1.vole.senderView r.1.seedBase r.1.seedProg
            r.1.progTable, (PUnit.unit, r.1.outR)), r.2)))).trans ?_
  refine congrArg (PMF.bind _) (funext fun hValR => ?_)
  pmf_swap with hValS_unm oprfR oprfS_unm
  have hms : ((baseOkvs.detEncode seedBase rIn hValR).map
      (voleReceiverMessage (voleSample u v delta))).isSome = true := by
    rw [Option.isSome_map, (baseOkvs.detEncode_isSome_indep seedBase rIn hValR).mpr hokB]
  simp only [rsOpprfStage2Prog, stage2RecvProg, hms, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def]
  rfl

omit [CommRing F] [DecidableEq F] in
private theorem stage2_gt_one_not_inj_bound [Nonempty F]
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    (PMF.uniformOfFintype ((Fin nR → F) × (RsOpprfUnmS sIn rIn → F))).toOuterMeasure
      {p | ¬ Function.Injective (Sum.elim p.1 p.2)} ≤
    (((nR + nS).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let eSum := Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) F
  have hmap : (PMF.uniformOfFintype (Fin nR ⊕ RsOpprfUnmS sIn rIn → F)).map eSum =
      PMF.uniformOfFintype ((Fin nR → F) × (RsOpprfUnmS sIn rIn → F)) :=
    PMF.uniformOfFintype_map_equiv eSum
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  have hpre : eSum ⁻¹' {p | ¬ Function.Injective (Sum.elim p.1 p.2)} =
      {f | ¬ Function.Injective f} := by
    ext f
    change (¬ Function.Injective (Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr))) ↔
      ¬ Function.Injective f
    rw [Sum.elim_comp_inl_inr]
  rw [hpre]
  refine (PMF.toOuterMeasure_not_injective_uniformOfFintype_le
    (Fin nR ⊕ RsOpprfUnmS sIn rIn) F).trans ?_
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 ?_)) _
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_left ((Fintype.card_subtype_le _).trans (by simp)) nR

private theorem realReceiver_stage2_gt_one_closeTo
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (hC : ¬ C ≤ 1) (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    CloseTo
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
          let oprfS : Fin nS → F := fun i =>
            match h : rsOpprfMatchS sIn rIn i with
            | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
          ProbOracleComp.runWith (RandomOracle.answer dist)
            (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg oprfR oprfS)
            (RandomOracle.ofList
              (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR oprfR
                hValS_unm oprfS_unm)))
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
          (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
            (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
              let outR := rsOpprfIdealOut sIn rIn fresh
              let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase
                seedProg T oprfR
              let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg
                hValR hValS_unm oprfS_unm T
              let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
              let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
              ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg (some T), (PUnit.unit, outR)),
                RandomOracle.ofList (patch ++ uf ++ up ++ okv)))
      ((((nR + nS).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  intro dist
  let fL : (Fin nR → F) × (RsOpprfUnmS sIn rIn → F) → _ := fun p =>
    let oprfS : Fin nS → F := fun i =>
      match h : rsOpprfMatchS sIn rIn i with
      | some j => p.1 j | none => p.2 ⟨i, h⟩
    ProbOracleComp.runWith (RandomOracle.answer dist)
      (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg p.1 oprfS)
      (RandomOracle.ofList
        (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR p.1
          hValS_unm p.2))
  let fR : (Fin nR → F) × (RsOpprfUnmS sIn rIn → F) → _ := fun p =>
    (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
      (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
        let outR := rsOpprfIdealOut sIn rIn fresh
        let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T p.1
        let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR
          hValS_unm p.2 T
        let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg p.2 T
        let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg (some T), (PUnit.unit, outR)),
          RandomOracle.ofList (patch ++ uf ++ up ++ okv))
  change CloseTo ((PMF.uniformOfFintype _).bind fun oprfR =>
      (PMF.uniformOfFintype _).bind fun oprfS_unm => fL (oprfR, oprfS_unm))
    ((PMF.uniformOfFintype _).bind fun oprfR =>
      (PMF.uniformOfFintype _).bind fun oprfS_unm => fR (oprfR, oprfS_unm)) _
  have hL := PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) fL
  have hR := PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) fR
  simp only [Equiv.refl_apply] at hL hR
  rw [hL, hR]
  refine (CloseTo.bind_of_bad (PMF.uniformOfFintype _)
    {p | ¬ Function.Injective (Sum.elim p.1 p.2)} (δ := 0) fun p _ hp => ?_).mono
    (by simpa only [add_zero] using stage2_gt_one_not_inj_bound sIn rIn)
  rw [show fL p = fR p from rsOpprf_stage2_gt_one_of_inj baseOkvs progOkvs sIn rIn hsInj hrInj
    hC u v delta seedBase seedProg hokP hValR hValS_unm p.1 p.2 (not_not.mp hp)]
  exact CloseTo.refl _

/-- Fixed-VOLE clean-hybrid coupling: for arbitrary fixed `(u, v, delta)`, running
`rsOpprfCoreProg` on `voleSample u v delta` with list cache viewed via `RandomOracle.ofList` is
`rsOpprfCorrectBound`-close to `rsOpprfCleanHybridOfVole`. -/
theorem rsOpprf_realReceiver_ofVole_closeTo_clean
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (u v : Fin mBase → F) (delta : F) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    CloseTo
      (baseOkvs.seedDist.bind fun seedBase =>
        progOkvs.seedDist.bind fun seedProg =>
          (ProbOracleComp.runWith (Cslib.memoize dist)
            (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample u v delta)
              seedBase seedProg) []).map fun r =>
            ((⟨rIn, r.1.vole.senderView, r.1.seedBase, r.1.seedProg, r.1.progTable⟩,
              (PUnit.unit, r.1.outR)), RandomOracle.ofList r.2))
      (rsOpprfCleanHybridOfVole baseOkvs progOkvs sIn rIn u v delta)
      (rsOpprfCorrectBound C baseOkvs progOkvs) := by
  intro dist
  rw [rsOpprfCleanHybridOfVole, rsOpprfCorrectBound, add_assoc]
  refine baseOkvs.closeTo_seedDist_bind_le_failBound rIn hrInj _ _ _ fun seedBase hokB => ?_
  refine progOkvs.closeTo_seedDist_bind_le_failBound sIn.keys hsInj _ _ _ fun seedProg hokP => ?_
  rw [rsOpprfCleanHybridPoint]
  have hba :
      ((ProbOracleComp.runWith (Cslib.memoize dist)
        (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample u v delta) seedBase seedProg)
        []).map fun r =>
          ((RsOpprfReceiverView.mk rIn r.1.vole.senderView r.1.seedBase r.1.seedProg
            r.1.progTable, (PUnit.unit, r.1.outR)), RandomOracle.ofList r.2)) =
      (ProbOracleComp.runWith (RandomOracle.answer dist)
        (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample u v delta) seedBase seedProg)
        (fun _ => none)).map fun r =>
          ((RsOpprfReceiverView.mk rIn r.1.vole.senderView r.1.seedBase r.1.seedProg
            r.1.progTable, (PUnit.unit, r.1.outR)), r.2) := by
    rw [← PMF.bind_pure_comp]
    simpa only [RandomOracle.ofList_nil, ← PMF.bind_pure_comp, Function.comp_def] using
      RandomOracle.runWith_memoize_bind_answer dist
        (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample u v delta) seedBase seedProg) []
        (fun a ca => PMF.pure ((RsOpprfReceiverView.mk rIn a.vole.senderView a.seedBase a.seedProg
          a.progTable, (PUnit.unit, a.outR)), ca))
  rw [hba, real_coreProg_stage1_split baseOkvs progOkvs sIn rIn hsInj hrInj u v delta seedBase
    seedProg hokB]
  peel_binds hValR hValS_unm
  by_cases hC : C ≤ 1
  · simp only [hC, ↓reduceIte, Nat.cast_zero, ENNReal.zero_div]
    simp only [stage2RecvProg, rsOpprfPrgExpandQueries, hC, ↓reduceIte, List.mapM_nil,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbComp.eval_uniform, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    have hzero := rsOpprf_stage2_le_one baseOkvs progOkvs sIn rIn hsInj hrInj hC u v delta
      seedBase seedProg hokP hValR hValS_unm
    simp only [← PMF.bind_pure_comp, Function.comp_def] at hzero
    rw [hzero]
    exact CloseTo.refl _
  · simp only [hC, ↓reduceIte]
    exact realReceiver_stage2_gt_one_closeTo baseOkvs progOkvs sIn rIn hsInj hrInj hC u v delta
      seedBase seedProg hokP hValR hValS_unm

/-- `rsOpprfRealReceiver` (with association-list cache viewed via `RandomOracle.ofList`) is
`rsOpprfCorrectBound`-close to `rsOpprfCleanHybrid`. -/
theorem rsOpprf_realReceiver_answer_closeTo_clean
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    CloseTo
      ((rsOpprfRealReceiver C baseOkvs progOkvs sIn rIn).map
        fun r => (r.1, RandomOracle.ofList r.2))
      (rsOpprfCleanHybrid baseOkvs progOkvs sIn rIn)
      (rsOpprfCorrectBound C baseOkvs progOkvs) := by
  have hlhs : ((rsOpprfRealReceiver C baseOkvs progOkvs sIn rIn).map
      fun r => (r.1, RandomOracle.ofList r.2)) =
      (PMF.uniformOfFintype (Fin mBase → F)).bind fun u =>
        (PMF.uniformOfFintype (Fin mBase → F)).bind fun v =>
          (PMF.uniformOfFintype F).bind fun delta =>
            baseOkvs.seedDist.bind fun seedBase =>
              progOkvs.seedDist.bind fun seedProg =>
                (ProbOracleComp.runWith
                  (Cslib.memoize fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F)
                  (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample u v delta)
                    seedBase seedProg) []).map fun r =>
                  ((⟨rIn, r.1.vole.senderView, r.1.seedBase, r.1.seedProg, r.1.progTable⟩,
                    (PUnit.unit, r.1.outR)), RandomOracle.ofList r.2) := by
    simp only [rsOpprfRealReceiver, rsOpprfRealJoint, voleIdealDist, pmf_norm, Function.comp_def]
  have hrhs : rsOpprfCleanHybrid baseOkvs progOkvs sIn rIn =
      (PMF.uniformOfFintype (Fin mBase → F)).bind fun u =>
        (PMF.uniformOfFintype (Fin mBase → F)).bind fun v =>
          (PMF.uniformOfFintype F).bind fun delta =>
            rsOpprfCleanHybridOfVole baseOkvs progOkvs sIn rIn u v delta := by
    simp only [rsOpprfCleanHybrid, rsOpprfCleanHybridFixed, rsOpprfCleanHybridOfVole]
    pmf_swap
  rw [hlhs, hrhs]
  peel_binds u v delta
  exact rsOpprf_realReceiver_ofVole_closeTo_clean baseOkvs progOkvs sIn rIn hsInj hrInj u v delta

/-- Pure statistical TV output correctness of two-stage RS-OPPRF: over any finite commutative ring
`F`, for injective `sIn.keys` and `rIn`, the real protocol outputs `(PUnit.unit, outR)` are
`rsOpprfCorrectBound`-close in total variation to `rsOpprfFunctionality`. -/
theorem rsOpprf_correct_closeTo
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    CloseTo
      (rsOpprfRealOutputs C baseOkvs progOkvs sIn rIn)
      ((ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁))
      (rsOpprfCorrectBound C baseOkvs progOkvs) := by
  have hclean := (rsOpprf_realReceiver_answer_closeTo_clean baseOkvs progOkvs sIn rIn
    hsInj hrInj).map fun r => r.1.2
  have hlhs : ((rsOpprfRealReceiver C baseOkvs progOkvs sIn rIn).map
      fun r => (r.1, RandomOracle.ofList r.2)).map (fun r => r.1.2) =
      rsOpprfRealOutputs C baseOkvs progOkvs sIn rIn := by
    simp [rsOpprfRealReceiver, rsOpprfRealOutputs, PMF.map_comp, Function.comp_def]
  have hrhs : (rsOpprfCleanHybrid baseOkvs progOkvs sIn rIn).map (fun r => r.1.2) =
      (ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁) := by
    simp only [rsOpprfCleanHybrid, rsOpprfCleanHybridFixed, rsOpprfCleanHybridPoint,
      rsOpprfFunctionality, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_const]
    rw [← PMF.bind_pure_comp]
    rfl
  rwa [hlhs, hrhs] at hclean

end CleanHybrid

end Cslib.Crypto.Protocols.OPPRF
