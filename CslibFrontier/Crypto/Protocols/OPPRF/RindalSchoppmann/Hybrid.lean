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
private abbrev RsOpprfUnmR (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) : Type :=
  {j : Fin nR // rsOpprfMatchR sIn rIn j = none}

omit [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] in
private def mergeMatch {A B α : Type} (m : A → Option B) (f : B → α)
    (g : {a : A // m a = none} → α) (a : A) : α :=
  match h : m a with
  | some b => f b
  | none => g ⟨a, h⟩

omit [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] in
@[local simp] private theorem mergeMatch_of_some {A B α : Type} {m : A → Option B} {f : B → α}
    {g : {a : A // m a = none} → α} {a : A} {b : B} (h : m a = some b) :
    mergeMatch m f g a = f b := by
  dsimp only [mergeMatch]
  split <;> simp_all

omit [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] in
@[local simp] private theorem mergeMatch_of_none {A B α : Type} {m : A → Option B} {f : B → α}
    {g : {a : A // m a = none} → α} {a : A} (h : m a = none) :
    mergeMatch m f g a = g ⟨a, h⟩ := by
  dsimp only [mergeMatch]
  split <;> simp_all

omit [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] in
@[local simp] private theorem mergeMatch_subtype {A B α : Type} {m : A → Option B} {f : B → α}
    {g : {a : A // m a = none} → α} (a : {a : A // m a = none}) :
    mergeMatch m f g a.val = g a :=
  mergeMatch_of_none a.property

omit [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] in
private def matchSumMap {A B : Type} (m : A → Option B) (m' : B → Option A) :
    A ⊕ {b : B // m' b = none} → B ⊕ {a : A // m a = none}
  | .inl a => match h : m a with | some b => .inl b | none => .inr ⟨a, h⟩
  | .inr b => .inl b.val

omit [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] in
private theorem matchSumMap_left_inv {A B : Type} (m : A → Option B) (m' : B → Option A)
    (hm : ∀ a b, m a = some b → m' b = some a) (x : A ⊕ {b : B // m' b = none}) :
    matchSumMap m' m (matchSumMap m m' x) = x := by
  rcases x with a | ⟨b, hb⟩
  · rw [matchSumMap]
    split
    · next b h =>
      have h' := hm a b h
      rw [matchSumMap]
      split <;> simp_all
    · rfl
  · rw [matchSumMap, matchSumMap]
    split <;> simp_all

omit [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F] in
private theorem sum_elim_matchSumMap_inl {A B α : Type} (m : A → Option B) (m' : B → Option A)
    (f : B → α) (g : {a : A // m a = none} → α) (a : A) :
    Sum.elim f g (matchSumMap m m' (.inl a)) = mergeMatch m f g a := by
  simp only [matchSumMap, mergeMatch]
  split <;> rfl

omit [CommRing F] [Fintype F] [DecidableEq F] in
private def padIdxEquiv (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    (Fin nR ⊕ RsOpprfUnmS sIn rIn) ≃ (Fin nS ⊕ RsOpprfUnmR sIn rIn) :=
  have hm : ∀ j i, rsOpprfMatchR sIn rIn j = some i ↔ rsOpprfMatchS sIn rIn i = some j := fun j i =>
    (rsOpprfMatchR_eq_some_iff hsInj j i).trans <|
      eq_comm.trans (rsOpprfMatchS_eq_some_iff hrInj i j).symm
  { toFun := matchSumMap (rsOpprfMatchR sIn rIn) (rsOpprfMatchS sIn rIn)
    invFun := matchSumMap (rsOpprfMatchS sIn rIn) (rsOpprfMatchR sIn rIn)
    left_inv := matchSumMap_left_inv _ _ fun j i => (hm j i).mp
    right_inv := matchSumMap_left_inv _ _ fun i j => (hm j i).mpr }

omit [DecidableEq F] in
private noncomputable def stage2PadDist
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    PMF (Option (Fin C → Fin mProg → F) × (Fin nR → Fin C → F) ×
      (Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F)) :=
  (PMF.uniformOfFintype (Fin nR → Fin C → F)).bind fun padR =>
    (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → Fin C → F)).bind fun padS_unm =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let padS := mergeMatch (rsOpprfMatchS sIn rIn) padR padS_unm
        let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
        (progTable, outR, padR, padS_unm)

omit [DecidableEq F] in
private theorem rsOpprf_stage2_reindex
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn) :
    stage2PadDist progOkvs seedProg sIn rIn =
    ((PMF.uniformOfFintype (Fin nS → Fin C → F)).bind fun padS =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        (progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask, padS)).bind fun tp =>
      (PMF.uniformOfFintype (RsOpprfUnmR sIn rIn → Fin C → F)).map fun padR_unm =>
        let padR := mergeMatch (rsOpprfMatchR sIn rIn) tp.2 padR_unm
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg tp.1 (padR j) (rIn j)).getD 0
        (tp.1, outR, padR, fun i : RsOpprfUnmS sIn rIn => tp.2 i.val) := by
  let eIdx := padIdxEquiv sIn rIn hsInj hrInj
  let ePad : ((Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F)) ≃
      ((Fin nS → Fin C → F) × (RsOpprfUnmR sIn rIn → Fin C → F)) :=
    (Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) (Fin C → F)).symm.trans
      ((Equiv.arrowCongr eIdx (Equiv.refl (Fin C → F))).trans
        (Equiv.sumArrowEquivProdArrow (Fin nS) (RsOpprfUnmR sIn rIn) (Fin C → F)))
  simp only [stage2PadDist, pmf_norm]
  conv_rhs =>
    enter [2, padS]
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
  relabel_uniform ePad with p
  refine congrArg (PMF.map · _) (funext fun cosetMask => ?_)
  have hps : mergeMatch (rsOpprfMatchS sIn rIn) p.1 p.2 = (ePad p).1 := funext fun i =>
    (sum_elim_matchSumMap_inl (rsOpprfMatchS sIn rIn) (rsOpprfMatchR sIn rIn) p.1 p.2 i).symm
  have hpr : mergeMatch (rsOpprfMatchR sIn rIn) (ePad p).1 (ePad p).2 = p.1 := funext fun j => by
    rw [← sum_elim_matchSumMap_inl (rsOpprfMatchR sIn rIn) (rsOpprfMatchS sIn rIn),
      show Sum.elim (ePad p).1 (ePad p).2 = Sum.elim p.1 p.2 ∘ eIdx.symm from
        Sum.elim_comp_inl_inr (Sum.elim p.1 p.2 ∘ eIdx.symm)]
    exact congrArg (Sum.elim p.1 p.2) (eIdx.symm_apply_apply (.inl j))
  have hpu : (fun i : RsOpprfUnmS sIn rIn => (ePad p).1 i.val) = p.2 := funext fun i =>
    congrArg (Sum.elim p.1 p.2) (eIdx.symm_apply_apply (.inr i))
  simp only [hps, hpr, hpu]

omit [DecidableEq F] in
private theorem rsOpprf_stage2_sub_fresh_unm
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (T : Fin C → Fin mProg → F) :
    ((PMF.uniformOfFintype (RsOpprfUnmR sIn rIn → Fin C → F)).map fun padR_unm =>
      let padR := mergeMatch (rsOpprfMatchR sIn rIn)
        (fun i col => (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i) - sIn.vals i col)
        padR_unm
      let outR : Fin nR → Fin C → F := fun j =>
        (opprfEval progOkvs seedProg (some T) (padR j) (rIn j)).getD 0
      (some T, outR, padR, fun i : RsOpprfUnmS sIn rIn => fun col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col)) =
    (PMF.uniformOfFintype (RsOpprfUnmR sIn rIn → Fin C → F)).map fun freshU =>
      let outR := mergeMatch (rsOpprfMatchR sIn rIn) sIn.vals freshU
      let padR : Fin nR → Fin C → F := fun j col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) - outR j col
      (some T, outR, padR, fun i : RsOpprfUnmS sIn rIn => fun col =>
        (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col) := by
  let eSub : (RsOpprfUnmR sIn rIn → Fin C → F) ≃ (RsOpprfUnmR sIn rIn → Fin C → F) :=
    Equiv.piCongrRight fun j => Equiv.piCongrRight fun col =>
      Equiv.subLeft ((progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j.val))
  relabel_uniform eSub with padR_unm
  have hpr : mergeMatch (rsOpprfMatchR sIn rIn)
      (fun i col => (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i) - sIn.vals i col)
      padR_unm = fun j col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) -
        mergeMatch (rsOpprfMatchR sIn rIn) sIn.vals (eSub padR_unm) j col := by
    funext j col
    cases h : rsOpprfMatchR sIn rIn j with
    | some i => simp [h, (rsOpprfMatchR_eq_some_iff hsInj j i).mp h]
    | none => simp [h, eSub]
  have hout : (fun j : Fin nR => (opprfEval progOkvs seedProg (some T)
      (fun col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) -
        mergeMatch (rsOpprfMatchR sIn rIn) sIn.vals (eSub padR_unm) j col) (rIn j)).getD 0) =
      mergeMatch (rsOpprfMatchR sIn rIn) sIn.vals (eSub padR_unm) := by
    funext j col
    simp [opprfEval]
  simp only [hpr, hout]

omit [DecidableEq F] in
private theorem rsOpprf_stage2_sub_fresh
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (T : Fin C → Fin mProg → F) :
    ((PMF.uniformOfFintype (RsOpprfUnmR sIn rIn → Fin C → F)).map fun padR_unm =>
      let padR := mergeMatch (rsOpprfMatchR sIn rIn)
        (fun i col => (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i) - sIn.vals i col)
        padR_unm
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
  rw [rsOpprf_stage2_sub_fresh_unm progOkvs seedProg sIn rIn hsInj T,
    ← PMF.uniformOfFintype_pi_map_comp_embedding (Function.Embedding.subtype _), PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun fresh => ?_)
  have hout :
      mergeMatch (rsOpprfMatchR sIn rIn) sIn.vals (fun j : RsOpprfUnmR sIn rIn => fresh j.val) =
      rsOpprfIdealOut sIn rIn fresh := funext fun j => by
    cases h : rsOpprfMatchR sIn rIn j <;> simp [rsOpprfIdealOut, h]
  simp only [Function.comp_def, Function.Embedding.coe_subtype, hout]

omit [DecidableEq F] in
private theorem rsOpprf_stage2_coset_relabel
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg) (seedProg : SeedProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome) :
    stage2PadDist progOkvs seedProg sIn rIn =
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
  exact congrArg (PMF.bind _) (funext (rsOpprf_stage2_sub_fresh progOkvs seedProg sIn rIn hsInj))

/-! ### 2. Stage-2 equivalence for `C ≤ 1` and `1 < C` -/

private noncomputable def stage2CleanPoint
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F) :
    PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :=
  (PMF.uniformOfFintype (Fin C → Fin mProg → F)).bind fun T =>
    (PMF.uniformOfFintype (Fin nR → Fin C → F)).map fun fresh =>
      let outR := rsOpprfIdealOut sIn rIn fresh
      let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
      let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR
        hValS_unm oprfS_unm T
      let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
      let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
      ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg (some T), (PUnit.unit, outR)),
        RandomOracle.ofList (patch ++ uf ++ up ++ okv))

private noncomputable def stage2LeOneDist
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    PMF ((RsOpprfReceiverView K F SeedBase SeedProg C nR mBase mProg ×
        (PUnit.{1} × (Fin nR → Fin C → F))) ×
      RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :=
  let c := voleSample u v delta
  (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
    (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
      let oprfS := mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm
      let padS := rsOpprfExtractPads C oprfS []
      let padR := rsOpprfExtractPads C oprfR []
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let progTable := progOkvs.cosetEncodeMat seedProg sIn.keys
          (fun col i => sIn.vals i col + padS i col) cosetMask
        let outR : Fin nR → Fin C → F := fun j =>
          (opprfEval progOkvs seedProg progTable (padR j) (rIn j)).getD 0
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
          RandomOracle.ofList
            (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm oprfS_unm))

omit [CommRing F] [Fintype F] in
private theorem cache_ofList_rearrange
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (uR : Fin nR → F) (uS : RsOpprfUnmS sIn rIn → F)
    (valR : Fin nR → F) (valS : RsOpprfUnmS sIn rIn → F)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F)
    (lPrg lPrgR lPrgS : List (RsOpprfQuery K F × F))
    (hPrg_ctor : ∀ e ∈ lPrg, ∃ k col, e.1 = RsOpprfQuery.prgExpand k col)
    (hPrg_uniq : ∀ a ∈ lPrg, ∀ b ∈ lPrg, a.1 = b.1 → a = b)
    (hPrg_mem : ∀ p, p ∈ lPrg ↔ p ∈ lPrgR ∨ p ∈ lPrgS) :
    let l1 := (List.finRange nR).map fun j => (RsOpprfQuery.okvsVal (rIn j), hValR j)
    let l2 := (List.finRange nR).map fun j => (RsOpprfQuery.finalize (rIn j) (uR j), valR j)
    let l3 := (rsOpprfUnmSList sIn rIn).map fun i =>
      (RsOpprfQuery.okvsVal (sIn.keys i.val), hValS_unm i)
    let l4 := (rsOpprfUnmSList sIn rIn).map fun i =>
      (RsOpprfQuery.finalize (sIn.keys i.val) (uS i), valS i)
    RandomOracle.ofList (lPrg ++ (l4 ++ l3 ++ l2 ++ l1)) =
      RandomOracle.ofList ((l2 ++ lPrgR) ++ l4 ++ lPrgS ++ (l1 ++ l3)) := by
  intro l1 l2 l3 l4
  refine (RandomOracle.ofList_eq_of_mem_iff ?_ ?_).symm
  · intro a b ha hb heq
    have hdisj : ∀ (i : RsOpprfUnmS sIn rIn) (j : Fin nR), rIn j ≠ sIn.keys i.val :=
      fun i => (rsOpprfMatchS_eq_none_iff sIn rIn i.val).mp i.property
    simp only [l1, l2, l3, l4, List.mem_append, List.mem_map] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact congrArg Prod.snd (hPrg_uniq a ha b hb heq)
    · obtain ⟨_, _, h⟩ := hPrg_ctor a ha
      rcases hb with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
        exact absurd (h.symm.trans heq) (by simp)
    · obtain ⟨_, _, h⟩ := hPrg_ctor b hb
      rcases ha with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
        exact absurd (heq.trans h) (by simp)
    · rcases ha with (((⟨i₁, _, rfl⟩ | ⟨i₁, _, rfl⟩) | ⟨j₁, _, rfl⟩) | ⟨j₁, _, rfl⟩) <;>
        rcases hb with (((⟨i₂, _, rfl⟩ | ⟨i₂, _, rfl⟩) | ⟨j₂, _, rfl⟩) | ⟨j₂, _, rfl⟩) <;>
        try cases heq
      · exact Subtype.ext (hsInj (RsOpprfQuery.finalize.inj heq).1) ▸ rfl
      · exact absurd (RsOpprfQuery.finalize.inj heq).1.symm (hdisj i₁ j₂)
      · exact Subtype.ext (hsInj (RsOpprfQuery.okvsVal.inj heq)) ▸ rfl
      · exact absurd (RsOpprfQuery.okvsVal.inj heq).symm (hdisj i₁ j₂)
      · exact absurd (RsOpprfQuery.finalize.inj heq).1 (hdisj i₂ j₁)
      · exact hrInj (RsOpprfQuery.finalize.inj heq).1 ▸ rfl
      · exact absurd (RsOpprfQuery.okvsVal.inj heq) (hdisj i₂ j₁)
      · exact hrInj (RsOpprfQuery.okvsVal.inj heq) ▸ rfl
  · intro p
    simp only [List.mem_append, hPrg_mem]
    tauto

private theorem rsOpprf_stage2_eq_one
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F 1 nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    stage2LeOneDist baseOkvs progOkvs sIn rIn u v delta seedBase seedProg hValR hValS_unm =
    (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        stage2CleanPoint baseOkvs progOkvs sIn rIn u v delta seedBase seedProg
          hValR hValS_unm oprfR oprfS_unm := by
  let eR : (Fin nR → F) ≃ (Fin nR → Fin 1 → F) :=
    Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) F).symm
  let eS : (RsOpprfUnmS sIn rIn → F) ≃ (RsOpprfUnmS sIn rIn → Fin 1 → F) :=
    Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) F).symm
  have hlhs :
      stage2LeOneDist baseOkvs progOkvs sIn rIn u v delta seedBase seedProg hValR hValS_unm =
      (stage2PadDist progOkvs seedProg sIn rIn).map fun (progTable, outR, padR, padS_unm) =>
        ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable, (PUnit.unit, outR)),
          RandomOracle.ofList
            (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR
              (fun j => padR j 0) hValS_unm (fun i => padS_unm i 0))) := by
    simp only [stage2LeOneDist, stage2PadDist, pmf_norm]
    relabel_uniform eR with oprfR
    relabel_uniform eS with oprfS_unm
    refine congrArg (PMF.map · _) (funext fun cosetMask => ?_)
    have hps : rsOpprfExtractPads 1 (mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm) [] =
        mergeMatch (rsOpprfMatchS sIn rIn) (eR oprfR) (eS oprfS_unm) := by
      funext i col
      cases h : rsOpprfMatchS sIn rIn i <;> simp [rsOpprfExtractPads, h, eR, eS]
    have hpr : rsOpprfExtractPads 1 oprfR [] = eR oprfR := funext fun _ => funext fun _ => rfl
    simp [hps, hpr, eR, eS]
  rw [hlhs, rsOpprf_stage2_coset_relabel progOkvs seedProg sIn rIn hsInj hrInj hokP]
  simp only [stage2CleanPoint, pmf_norm, rsOpprfReceiverPatch, rsOpprfUnmFinList,
    rsOpprfUnmPrgList, rsOpprfOkvsValList, le_refl, ↓reduceIte,
    show (0 : ℕ) < 1 from Nat.zero_lt_one, ↓reduceDIte, Fin.mk_zero, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun T => congrArg (PMF.map · _) (funext fun fresh => ?_))
  congr 1
  simpa only [rsOpprfStage1CacheList, receiverOPRF, voleSample, List.nil_append,
      List.append_nil] using
    cache_ofList_rearrange sIn rIn hsInj hrInj _ _ _ _ hValR hValS_unm [] [] []
      (by simp) (by simp) (by simp)

private theorem rsOpprf_stage2_eq_zero
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F 0 nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    stage2LeOneDist baseOkvs progOkvs sIn rIn u v delta seedBase seedProg hValR hValS_unm =
    (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        stage2CleanPoint baseOkvs progOkvs sIn rIn u v delta seedBase seedProg
          hValR hValS_unm oprfR oprfS_unm := by
  simp only [stage2LeOneDist, stage2CleanPoint]
  pmf_swap with oprfR oprfS_unm T
  rw [← PMF.bind_pure_comp]
  drop_uniform ← with fresh
  refine congrArg PMF.pure (Prod.ext (Prod.ext ?_ (Prod.ext rfl (Subsingleton.elim _ _))) ?_)
  · simp only [SeededLinearOKVS.cosetEncodeMat, hokP, ↓reduceDIte]
    exact congrArg _ (congrArg some (Subsingleton.elim _ _))
  · simpa only [rsOpprfStage1CacheList, rsOpprfReceiverPatch, rsOpprfUnmFinList,
      rsOpprfUnmPrgList, rsOpprfOkvsValList, receiverOPRF, voleSample, Nat.zero_le, lt_irrefl,
      ↓reduceIte, ↓reduceDIte, List.nil_append, List.append_nil] using
      cache_ofList_rearrange sIn rIn hsInj hrInj _ _ oprfR oprfS_unm hValR hValS_unm [] [] []
        (by simp) (by simp) (by simp)

private theorem rsOpprf_stage2_le_one
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (hC : C ≤ 1) (u v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hokP : (progOkvs.detEncode seedProg sIn.keys 0).isSome)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    stage2LeOneDist baseOkvs progOkvs sIn rIn u v delta seedBase seedProg hValR hValS_unm =
    (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
        stage2CleanPoint baseOkvs progOkvs sIn rIn u v delta seedBase seedProg
          hValR hValS_unm oprfR oprfS_unm := by
  by_cases hpos : 0 < C
  · obtain rfl : C = 1 := by omega
    exact rsOpprf_stage2_eq_one baseOkvs progOkvs sIn rIn hsInj hrInj u v delta seedBase seedProg
      hokP hValR hValS_unm
  · obtain rfl : C = 0 := by omega
    exact rsOpprf_stage2_eq_zero baseOkvs progOkvs sIn rIn hsInj hrInj u v delta seedBase seedProg
      hokP hValR hValS_unm

omit [CommRing F] [Fintype F] [DecidableEq F] in
private def prgIdxList (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    List ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) :=
  ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).flatMap fun x =>
    (List.finRange C).map fun col => (x, col)

omit [CommRing F] [Fintype F] [DecidableEq F] in
private def prgQuery {sIn : RsOpprfSenderInput K F C nS} {rIn : Fin nR → K}
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F) :
    (Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C → RsOpprfQuery K F :=
  fun p => RsOpprfQuery.prgExpand (Sum.elim oprfR oprfS_unm p.1) p.2.val

omit [CommRing F] [Fintype F] [DecidableEq F] in
private def prgPadEquiv (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    (((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F) ≃
      ((Fin nR → Fin C → F) × (RsOpprfUnmS sIn rIn → Fin C → F)) :=
  (Equiv.curry _ _ _).trans
    (Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) (Fin C → F))

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem prgQuery_injective {sIn : RsOpprfSenderInput K F C nS} {rIn : Fin nR → K}
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (hinj : Function.Injective (Sum.elim oprfR oprfS_unm)) :
    Function.Injective (prgQuery (C := C) oprfR oprfS_unm) := fun _ _ h => by
  have ⟨h1, h2⟩ := RsOpprfQuery.prgExpand.inj h
  exact Prod.ext (hinj h1) (Fin.ext h2)

omit [CommRing F] [Fintype F] [DecidableEq F] in
private theorem prg_idxList_nodup_all (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    (prgIdxList sIn rIn).Nodup ∧ ∀ p : (Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C,
      p ∈ prgIdxList sIn rIn := by
  have hndOuter :
      ((List.finRange nR).map Sum.inl ++ (rsOpprfUnmSList sIn rIn).map Sum.inr).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange nR).map Sum.inl_injective,
      (rsOpprfUnmSList_nodup sIn rIn).map Sum.inr_injective, fun a ha b hb h => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases h
  refine ⟨hndOuter.product (List.nodup_finRange C), fun ⟨x, col⟩ =>
    List.mem_product.mpr ⟨?_, List.mem_finRange col⟩⟩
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
    let outR := rsOpprfIdealOut sIn rIn fresh
    let patch := rsOpprfReceiverPatch C baseOkvs progOkvs rIn outR v seedBase seedProg T oprfR
    let uf := rsOpprfUnmFinList C baseOkvs progOkvs sIn rIn v delta seedBase seedProg hValR
      hValS_unm oprfS_unm T
    let up := rsOpprfUnmPrgList C progOkvs sIn rIn seedProg oprfS_unm T
    let okv := rsOpprfOkvsValList sIn rIn hValR hValS_unm
    RandomOracle.ofList (((prgIdxList sIn rIn).map fun p => (prgQuery oprfR oprfS_unm p,
      (prgPadEquiv sIn rIn).symm
        (fun j col => (progOkvs.okvsOfSeed seedProg).decode (T col) (rIn j) - outR j col,
         fun i col => (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) -
           sIn.vals i.val col) p)) ++
      rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR oprfR
        hValS_unm oprfS_unm) =
    RandomOracle.ofList (patch ++ uf ++ up ++ okv) := by
  dsimp only [rsOpprfStage1CacheList, rsOpprfReceiverPatch, rsOpprfUnmFinList, rsOpprfUnmPrgList,
    rsOpprfOkvsValList, receiverOPRF, voleSample]
  simp only [hC, ↓reduceIte]
  refine cache_ofList_rearrange sIn rIn hsInj hrInj _ _ _ _ hValR hValS_unm _ _ _ ?_ ?_ ?_
  · intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    exact ⟨_, _, rfl⟩
  · intro a ha b hb heq
    obtain ⟨p₁, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p₂, _, rfl⟩ := List.mem_map.mp hb
    exact prgQuery_injective oprfR oprfS_unm hinj heq ▸ rfl
  · intro p
    have hidx_all := (prg_idxList_nodup_all sIn rIn).2
    simp only [prgQuery, prgPadEquiv, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨⟨j | i, col⟩, _, rfl⟩
      · exact Or.inl ⟨j, List.mem_finRange j, col, List.mem_finRange col, rfl⟩
      · exact Or.inr ⟨i, mem_rsOpprfUnmSList sIn rIn i, col, List.mem_finRange col, rfl⟩
    · rintro (⟨j, _, col, _, rfl⟩ | ⟨i, _, col, _, rfl⟩)
      · exact ⟨(.inl j, col), hidx_all _, rfl⟩
      · exact ⟨(.inr i, col), hidx_all _, rfl⟩

private theorem stage2_gt_one_answerList_congr
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hC : ¬ C ≤ 1)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (c4 : RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    RandomOracle.answerList dist
        (rsOpprfPrgExpandQueries C (mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm) ++
          rsOpprfPrgExpandQueries C oprfR) c4 =
      RandomOracle.answerList dist ((prgIdxList sIn rIn).map (prgQuery oprfR oprfS_unm)) c4 := by
  intro dist
  have hidx_all := (prg_idxList_nodup_all sIn rIn).2
  refine RandomOracle.answerList_congr_fresh dist fun q _ => ?_
  simp only [rsOpprfPrgExpandQueries, hC, ↓reduceIte, List.mem_append, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro (⟨i, _, col, _, rfl⟩ | ⟨j, _, col, _, rfl⟩)
    · cases hms : rsOpprfMatchS sIn rIn i with
      | some j => exact ⟨(.inl j, col), hidx_all _, by simp [prgQuery, hms]⟩
      | none => exact ⟨(.inr ⟨i, hms⟩, col), hidx_all _, by simp [prgQuery, hms]⟩
    · exact ⟨(.inl j, col), hidx_all _, rfl⟩
  · rintro ⟨⟨j | i, col⟩, _, rfl⟩
    · exact Or.inr ⟨j, List.mem_finRange j, col, List.mem_finRange col, rfl⟩
    · exact Or.inl ⟨i.val, List.mem_finRange i.val, col, List.mem_finRange col, by simp [prgQuery]⟩

private theorem stage2_gt_one_relabel_pads
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (hC : ¬ C ≤ 1)
    (u v : Fin mBase → F) (seedBase : SeedBase) (seedProg : SeedProg)
    (oprfR : Fin nR → F) (oprfS_unm : RsOpprfUnmS sIn rIn → F)
    (hinj : Function.Injective (Sum.elim oprfR oprfS_unm))
    (c4 : RandomOracle.Cache fun _ : RsOpprfQuery K F => F) :
    let oprfS := mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm
    ((PMF.uniformOfFintype (((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F)).bind fun vals =>
      (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
        let c6 : RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
          fun x => (((prgIdxList sIn rIn).map fun p => (prgQuery oprfR oprfS_unm p, vals p)).lookup
            x).or (c4 x)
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
    (stage2PadDist progOkvs seedProg sIn rIn).map fun (progTable, outR, padR, padS_unm) =>
      let c6 : RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
        fun x => (((prgIdxList sIn rIn).map fun p =>
          (prgQuery oprfR oprfS_unm p, (prgPadEquiv sIn rIn).symm (padR, padS_unm) p)).lookup x).or
            (c4 x)
      ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable,
        (PUnit.unit, outR)), c6) := by
  intro oprfS
  obtain ⟨hidx_nd, hidx_all⟩ := prg_idxList_nodup_all sIn rIn
  have hnd : ∀ vals : ((Fin nR ⊕ RsOpprfUnmS sIn rIn) × Fin C) → F,
      (((prgIdxList sIn rIn).map fun p => (prgQuery oprfR oprfS_unm p, vals p)).map
        Prod.fst).Nodup := fun _ => by
    simpa only [List.map_map, Function.comp_def] using
      hidx_nd.map (prgQuery_injective oprfR oprfS_unm hinj)
  simp only [stage2PadDist, pmf_norm]
  relabel_uniform (prgPadEquiv sIn rIn) with vals
  refine congrArg (PMF.map · _) (funext fun cosetMask => ?_)
  let c6 : RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
    fun x => (((prgIdxList sIn rIn).map fun p => (prgQuery oprfR oprfS_unm p, vals p)).lookup x).or
      (c4 x)
  have hlookup : ∀ (x : Fin nR ⊕ RsOpprfUnmS sIn rIn) (col : Fin C),
      (c6 (prgQuery oprfR oprfS_unm (x, col))).getD 0 = vals (x, col) := fun x col => by
    dsimp only [c6]
    rw [(List.lookup_eq_some_iff_mem (hnd vals)).mpr
      (List.mem_map.mpr ⟨(x, col), hidx_all (x, col), rfl⟩)]
    rfl
  have hps : rsOpprfExtractPads C oprfS
      ((rsOpprfPrgExpandQueries C oprfS).map fun q => (c6 q).getD 0) =
      mergeMatch (rsOpprfMatchS sIn rIn) (prgPadEquiv sIn rIn vals).1
        (prgPadEquiv sIn rIn vals).2 := by
    funext i col
    simp only [rsOpprfExtractPads, hC, ↓reduceIte,
      rsOpprf_getD_map_prgExpandQueries C oprfS _ hC i col]
    cases hms : rsOpprfMatchS sIn rIn i with
    | some j =>
      rw [show oprfS i = oprfR j from mergeMatch_of_some hms, mergeMatch_of_some hms]
      exact hlookup (.inl j) col
    | none =>
      rw [show oprfS i = oprfS_unm ⟨i, hms⟩ from mergeMatch_of_none hms, mergeMatch_of_none hms]
      exact hlookup (.inr ⟨i, hms⟩) col
  have hpr : rsOpprfExtractPads C oprfR
      ((rsOpprfPrgExpandQueries C oprfR).map fun q => (c6 q).getD 0) =
      (prgPadEquiv sIn rIn vals).1 := by
    funext j col
    simp only [rsOpprfExtractPads, hC, ↓reduceIte,
      rsOpprf_getD_map_prgExpandQueries C oprfR _ hC j col]
    exact hlookup (.inl j) col
  simp only [show (fun q => ((((prgIdxList sIn rIn).map fun p =>
      (prgQuery oprfR oprfS_unm p, vals p)).lookup q).or (c4 q)).getD 0) =
      fun q => (c6 q).getD 0 from rfl, hps, hpr, Prod.mk.eta, Equiv.symm_apply_apply]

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
    let oprfS := mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm
    let c4 := RandomOracle.ofList (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta)
      seedBase hValR oprfR hValS_unm oprfS_unm)
    ProbOracleComp.runWith (RandomOracle.answer dist)
      (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg oprfR oprfS) c4 =
    stage2CleanPoint baseOkvs progOkvs sIn rIn u v delta seedBase seedProg
      hValR hValS_unm oprfR oprfS_unm := by
  intro dist oprfS c4
  simp only [stage2RecvProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
    RandomOracle.runWith_answer_mapM_query dist (0 : F), PMF.bind_map, Function.comp_def]
  have hcomm := RandomOracle.answerList_bind_map_getD_comm dist (0 : F)
    (rsOpprfPrgExpandQueries C oprfS) (rsOpprfPrgExpandQueries C oprfR) c4
    (fun psS => (PMF.uniformOfFintype (Fin C → Fin mProg → F)).map fun cosetMask =>
      progOkvs.cosetEncodeMat seedProg sIn.keys
        (fun col i => sIn.vals i col + rsOpprfExtractPads C oprfS psS i col) cosetMask)
    (fun progTable c6 => PMF.pure ((RsOpprfReceiverView.mk rIn (u, v) seedBase seedProg progTable,
      (PUnit.unit, fun j => (opprfEval progOkvs seedProg progTable
        (rsOpprfExtractPads C oprfR
          ((rsOpprfPrgExpandQueries C oprfR).map fun q => (c6 q).getD 0) j)
        (rIn j)).getD 0)), c6))
  simp only [PMF.bind_map, Function.comp_def] at hcomm
  conv_rhs at hcomm =>
    enter [2, c6]
    tactic => exact PMF.bind_pure_comp _ _
  rw [hcomm, stage2_gt_one_answerList_congr sIn rIn hC oprfR oprfS_unm c4]
  obtain ⟨hidx_nd, hidx_all⟩ := prg_idxList_nodup_all sIn rIn
  have hc4_none : ∀ p, c4 (prgQuery oprfR oprfS_unm p) = none := fun p => by
    refine List.lookup_eq_none_iff.mpr fun kv hkv => ?_
    simp only [rsOpprfStage1CacheList, List.mem_append, List.mem_map] at hkv
    rcases hkv with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
      simp [prgQuery]
  rw [RandomOracle.answerList_fresh_nodup_map (prgIdxList sIn rIn) hidx_nd hidx_all
      (prgQuery oprfR oprfS_unm) (prgQuery_injective oprfR oprfS_unm hinj) c4 hc4_none,
    PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [stage2_gt_one_relabel_pads progOkvs sIn rIn hC u v seedBase seedProg oprfR oprfS_unm hinj c4,
    rsOpprf_stage2_coset_relabel progOkvs seedProg sIn rIn hsInj hrInj hokP]
  simp only [stage2CleanPoint, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun T => congrArg (PMF.map · _) (funext fun fresh => ?_))
  congr 1
  refine Eq.trans ?_ (cache_rearrange_gt_one baseOkvs progOkvs sIn rIn hsInj hrInj hC u v delta
    seedBase seedProg hValR hValS_unm oprfR oprfS_unm hinj T fresh)
  exact funext fun x => by simp only [c4, RandomOracle.ofList, List.lookup_append]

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
            ProbOracleComp.runWith (RandomOracle.answer dist)
              (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg oprfR
                (mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm))
              (RandomOracle.ofList
                (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR
                  oprfR hValS_unm oprfS_unm)) := by
  intro dist
  rw [← PMF.bind_pure_comp, rsOpprfCoreProg, ProbOracleComp.runWith_bind, PMF.bind_bind]
  refine (rsOpprf_eval_stage1_answer baseOkvs sIn rIn hsInj hrInj _ (valid_voleSample u v delta)
    seedBase hokB (fun st cache => (ProbOracleComp.runWith _
      (rsOpprfStage2Prog C progOkvs sIn rIn _ seedBase seedProg st.maskedBase st.oprfR st.oprfS)
      cache).bind _)).trans ?_
  pmf_swap with hValR hValS_unm oprfR oprfS_unm
  have hms : ((baseOkvs.detEncode seedBase rIn hValR).map
      (voleReceiverMessage (voleSample u v delta))).isSome = true :=
    (Option.isSome_map ..).trans ((baseOkvs.detEncode_isSome_indep seedBase rIn hValR).mpr hokB)
  dsimp only
  refine Eq.trans (congrArg (fun f => (ProbOracleComp.runWith _
      (rsOpprfStage2Prog _ _ _ _ _ _ _ _ _ f) _).bind _)
      (a₂ := mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm) (funext fun i => ?_)) ?_
  · split <;> simp_all
  simp only [rsOpprfStage2Prog, stage2RecvProg, hms, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
  rfl

omit [CommRing F] [DecidableEq F] in
private theorem stage2_gt_one_not_inj_bound [Nonempty F]
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    (PMF.uniformOfFintype ((Fin nR → F) × (RsOpprfUnmS sIn rIn → F))).toOuterMeasure
      {p | ¬ Function.Injective (Sum.elim p.1 p.2)} ≤
    (((nR + nS).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let eSum := Equiv.sumArrowEquivProdArrow (Fin nR) (RsOpprfUnmS sIn rIn) F
  rw [← PMF.uniformOfFintype_map_equiv eSum, PMF.toOuterMeasure_map_apply]
  have hpre : eSum ⁻¹' {p | ¬ Function.Injective (Sum.elim p.1 p.2)} =
      {f | ¬ Function.Injective f} := by
    ext f
    change (¬ Function.Injective (Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr))) ↔ ¬ Function.Injective f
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
          ProbOracleComp.runWith (RandomOracle.answer dist)
            (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg oprfR
              (mergeMatch (rsOpprfMatchS sIn rIn) oprfR oprfS_unm))
            (RandomOracle.ofList
              (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR oprfR
                hValS_unm oprfS_unm)))
      ((PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
          stage2CleanPoint baseOkvs progOkvs sIn rIn u v delta seedBase seedProg
            hValR hValS_unm oprfR oprfS_unm)
      ((((nR + nS).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  intro dist
  let fL : (Fin nR → F) × (RsOpprfUnmS sIn rIn → F) → _ := fun p =>
    ProbOracleComp.runWith (RandomOracle.answer dist)
      (stage2RecvProg progOkvs sIn rIn u v seedBase seedProg p.1
        (mergeMatch (rsOpprfMatchS sIn rIn) p.1 p.2))
      (RandomOracle.ofList
        (rsOpprfStage1CacheList baseOkvs sIn rIn (voleSample u v delta) seedBase hValR p.1
          hValS_unm p.2))
  let fR : (Fin nR → F) × (RsOpprfUnmS sIn rIn → F) → _ := fun p =>
    stage2CleanPoint baseOkvs progOkvs sIn rIn u v delta seedBase seedProg hValR hValS_unm p.1 p.2
  rw [show ((PMF.uniformOfFintype _).bind fun oprfR =>
        (PMF.uniformOfFintype _).bind fun oprfS_unm => fL (oprfR, oprfS_unm)) =
      (PMF.uniformOfFintype _).bind fL by
    simpa only [Equiv.refl_apply] using PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) fL,
    show ((PMF.uniformOfFintype _).bind fun oprfR =>
        (PMF.uniformOfFintype _).bind fun oprfS_unm => fR (oprfR, oprfS_unm)) =
      (PMF.uniformOfFintype _).bind fR by
    simpa only [Equiv.refl_apply] using PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) fR]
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
  have hba := RandomOracle.runWith_memoize_bind_answer dist
    (rsOpprfCoreProg C baseOkvs progOkvs sIn rIn (voleSample u v delta) seedBase seedProg) []
    (fun a ca => PMF.pure ((RsOpprfReceiverView.mk rIn a.vole.senderView a.seedBase a.seedProg
      a.progTable, (PUnit.unit, a.outR)), ca))
  simp only [RandomOracle.ofList_nil] at hba
  rw [← PMF.bind_pure_comp, show ((_ : PMF _).bind (PMF.pure ∘ _)) = _ from hba,
    show ((_ : PMF _).bind fun r => PMF.pure _) = (_ : PMF _).map _ from PMF.bind_pure_comp _ _,
    real_coreProg_stage1_split baseOkvs progOkvs sIn rIn hsInj hrInj u v delta seedBase
      seedProg hokB]
  peel_binds hValR hValS_unm
  by_cases hC : C ≤ 1
  · simp only [hC, ↓reduceIte, Nat.cast_zero, ENNReal.zero_div]
    simp only [stage2RecvProg, rsOpprfPrgExpandQueries, hC, ↓reduceIte, List.mapM_nil,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbComp.eval_uniform, pmf_norm]
    have hzero := rsOpprf_stage2_le_one baseOkvs progOkvs sIn rIn hsInj hrInj hC u v delta
      seedBase seedProg hokP hValR hValS_unm
    simp only [stage2LeOneDist, stage2CleanPoint, ← PMF.bind_pure_comp, Function.comp_def] at hzero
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
  simp only [rsOpprfRealReceiver, rsOpprfRealJoint, voleIdealDist, rsOpprfCleanHybrid,
    rsOpprfCleanHybridFixed, pmf_norm]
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
    simp [rsOpprfRealReceiver, rsOpprfRealOutputs, pmf_norm]
  have hrhs : (rsOpprfCleanHybrid baseOkvs progOkvs sIn rIn).map (fun r => r.1.2) =
      (ProbComp.eval (rsOpprfFunctionality C nS nR sIn rIn)).map fun r => (r.out₀, r.out₁) := by
    simp only [rsOpprfCleanHybrid, rsOpprfCleanHybridFixed, rsOpprfCleanHybridPoint,
      rsOpprfFunctionality, ProbComp.eval_uniform, pmf_norm, PMF.bind_const]
    rw [← PMF.bind_pure_comp]
    rfl
  rwa [hlhs, hrhs] at hclean

end CleanHybrid

end Cslib.Crypto.Protocols.OPPRF
