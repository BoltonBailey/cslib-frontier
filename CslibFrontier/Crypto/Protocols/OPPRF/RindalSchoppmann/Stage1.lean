/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Two-Stage Rindal–Schoppmann VOLE-Based OPPRF: Stage-1 Evaluation and Cache Helpers

Provides index-matching helpers (`rsOpprfMatchS`, `RsOpprfUnmS`), clean-hybrid cache-list
constructors, and the exact Stage-1 lazy random-oracle evaluation lemma
(`rsOpprf_eval_stage1_answer`) for the two-stage Rindal–Schoppmann VOLE-based OPPRF defined in
`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Basic`.

The clean-hybrid cache-list definitions (`rsOpprfStage1CacheList`, `rsOpprfUnmFinList`,
`rsOpprfUnmPrgList`, `rsOpprfOkvsValList`) are proof-internal artifacts exposed specifically to
support the cross-module proof split into
`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann.Hybrid` and
`CslibFrontier.Crypto.Protocols.OPPRF.RindalSchoppmann`.

## Main definitions

* `Cslib.Crypto.Protocols.OPPRF.rsOpprfMatchS`, `Cslib.Crypto.Protocols.OPPRF.RsOpprfUnmS`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfUnmSList`: sender key-matching map and duplicate-free
  enumeration of unmatched sender indices.
* `Cslib.Crypto.Protocols.OPPRF.rsOpprfStage1CacheList`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfUnmFinList`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfUnmPrgList`,
  `Cslib.Crypto.Protocols.OPPRF.rsOpprfOkvsValList`: Stage-1 and clean-hybrid cache lists shared
  across the proof modules.

## Main results

* `Cslib.Crypto.Protocols.OPPRF.rsOpprf_eval_stage1_answer`: exact Stage-1 lazy random-oracle
  evaluation reducing `rsOpprfStage1Prog` to four independent uniform draws and
  `RandomOracle.ofList (rsOpprfStage1CacheList ...)`.
-/

public section

namespace Cslib.Crypto.Protocols.OPPRF

open Cslib Cslib.Crypto Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE
open Cslib.Crypto.Protocols.VOLE.PSI Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Index matching and PRG query-list indexing -/

section Helpers

variable {K F SeedBase SeedProg : Type}

/-- Index of the unique receiver query matching `sIn.keys i`, if any. -/
@[expose] def rsOpprfMatchS [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (i : Fin nS) : Option (Fin nR) :=
  (List.finRange nR).find? fun j => decide (rIn j = sIn.keys i)

/-- Subtype of sender indices whose programmed key does not appear in `rIn`. -/
abbrev RsOpprfUnmS [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) : Type :=
  {i : Fin nS // rsOpprfMatchS sIn rIn i = none}

/-- Canonical duplicate-free enumeration of all unmatched sender indices `RsOpprfUnmS sIn rIn`. -/
@[expose] def rsOpprfUnmSList [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) : List (RsOpprfUnmS sIn rIn) :=
  (List.finRange nS).filterMap fun i =>
    match h : rsOpprfMatchS sIn rIn i with
    | some _ => none
    | none => some ⟨i, h⟩

/-- `rsOpprfUnmSList` has no duplicate entries. -/
theorem rsOpprfUnmSList_nodup [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) :
    (rsOpprfUnmSList sIn rIn).Nodup := by
  refine List.Nodup.filterMap ?_ (List.nodup_finRange nS)
  intro a b c ha hb
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  exact congrArg Subtype.val ((Option.some.inj ha).trans (Option.some.inj hb).symm)

/-- Every unmatched sender index appears in `rsOpprfUnmSList`. -/
theorem mem_rsOpprfUnmSList [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (i : RsOpprfUnmS sIn rIn) :
    i ∈ rsOpprfUnmSList sIn rIn := by
  rw [rsOpprfUnmSList, List.mem_filterMap]
  refine ⟨i.val, List.mem_finRange i.val, ?_⟩
  split
  · next h => rw [i.property] at h; cases h
  · rfl

private theorem find?_finRange_eq_some_iff [DecidableEq K] {n : ℕ} {f : Fin n → K}
    (hf : Function.Injective f) (x : K) (i : Fin n) :
    ((List.finRange n).find? fun k => decide (f k = x)) = some i ↔ f i = x := by
  constructor
  · intro h
    exact of_decide_eq_true (by simpa using List.find?_some h)
  · intro heq
    cases hfind : (List.finRange n).find? fun k => decide (f k = x) with
    | none =>
      have h := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simp [heq] at h
    | some i' =>
      have h1 : f i' = x := of_decide_eq_true (by simpa using List.find?_some hfind)
      exact congrArg some (hf (h1.trans heq.symm))

/-- Characterization of `rsOpprfMatchR = some i` under injective sender keys. -/
theorem rsOpprfMatchR_eq_some_iff [DecidableEq K] {C nS nR : ℕ}
    {sIn : RsOpprfSenderInput K F C nS} {rIn : Fin nR → K}
    (hsInj : Function.Injective sIn.keys) (j : Fin nR) (i : Fin nS) :
    rsOpprfMatchR sIn rIn j = some i ↔ sIn.keys i = rIn j :=
  find?_finRange_eq_some_iff hsInj (rIn j) i

/-- Characterization of `rsOpprfMatchS = some j` under injective receiver keys. -/
theorem rsOpprfMatchS_eq_some_iff [DecidableEq K] {C nS nR : ℕ}
    {sIn : RsOpprfSenderInput K F C nS} {rIn : Fin nR → K}
    (hrInj : Function.Injective rIn) (i : Fin nS) (j : Fin nR) :
    rsOpprfMatchS sIn rIn i = some j ↔ rIn j = sIn.keys i :=
  find?_finRange_eq_some_iff hrInj (sIn.keys i) j

/-- Characterization of `rsOpprfMatchS = none` as disjointness from `rIn`. -/
theorem rsOpprfMatchS_eq_none_iff [DecidableEq K] {C nS nR : ℕ}
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (i : Fin nS) :
    rsOpprfMatchS sIn rIn i = none ↔ ∀ j : Fin nR, rIn j ≠ sIn.keys i := by
  simp [rsOpprfMatchS, List.find?_eq_none]

/-- Indexing a mapped `rsOpprfPrgExpandQueries` list at `(i, col)` recovers the query image. -/
theorem rsOpprf_getD_map_prgExpandQueries [Zero F] (C : ℕ) {n : ℕ} (oprfs : Fin n → F)
    (f : RsOpprfQuery K F → F) (hC : ¬ C ≤ 1) (i : Fin n) (col : Fin C) :
    ((rsOpprfPrgExpandQueries (K := K) C oprfs).map f).getD (i.val * C + col.val) 0 =
      f (RsOpprfQuery.prgExpand (oprfs i) col.val) := by
  simp only [rsOpprfPrgExpandQueries, hC, ↓reduceIte, List.map_flatMap, List.map_map,
    Function.comp_def]
  simp only [← List.ofFn_eq_map]
  exact List.getD_flatMap_ofFn (fun i' col' => f (RsOpprfQuery.prgExpand (oprfs i') col'.val))
    0 i col

end Helpers

/-! ### 2. Clean-hybrid cache lists and Stage-1 lazy random-oracle evaluation -/

section Stage1

variable {K F SeedBase SeedProg : Type} [DecidableEq K] [CommRing F] [Fintype F] [DecidableEq F]
  {C nS nR mBase mProg : ℕ}

/-- Four-segment Stage-1 random-oracle cache list `(l4 ++ l3 ++ l2 ++ l1)` for receiver and
unmatched sender `.okvsVal` and `.finalize` queries. -/
@[expose] def rsOpprfStage1CacheList (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) (hValS_unm oprfS_unm : RsOpprfUnmS sIn rIn → F) :
    List (RsOpprfQuery K F × F) :=
  let P_base := (baseOkvs.detEncode seedBase rIn hValR).getD 0
  let l1 := (List.finRange nR).map fun j => (RsOpprfQuery.okvsVal (rIn j), hValR j)
  let l2 := (List.finRange nR).map fun j =>
    (RsOpprfQuery.finalize (rIn j) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j)),
      oprfR j)
  let l3 := (rsOpprfUnmSList sIn rIn).map fun i =>
    (RsOpprfQuery.okvsVal (sIn.keys i.val), hValS_unm i)
  let l4 := (rsOpprfUnmSList sIn rIn).map fun i =>
    (RsOpprfQuery.finalize (sIn.keys i.val)
      ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys i.val) +
        c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) - hValS_unm i)),
      oprfS_unm i)
  l4 ++ l3 ++ l2 ++ l1

/-- Unmatched sender `.finalize` cache entries in the clean hybrid. -/
@[expose] def rsOpprfUnmFinList (C : ℕ) (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (v : Fin mBase → F) (delta : F) (seedBase : SeedBase) (seedProg : SeedProg)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F)
    (oprfS_unm : RsOpprfUnmS sIn rIn → F) (T : Fin C → Fin mProg → F) :
    List (RsOpprfQuery K F × F) :=
  let P_base := (baseOkvs.detEncode seedBase rIn hValR).getD 0
  (rsOpprfUnmSList sIn rIn).map fun i =>
    let uS := (baseOkvs.okvsOfSeed seedBase).decode v (sIn.keys i.val) +
      delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) - hValS_unm i)
    let val := if C ≤ 1 then
      if hpos : 0 < C then
        (progOkvs.okvsOfSeed seedProg).decode (T ⟨0, hpos⟩) (sIn.keys i.val) -
          sIn.vals i.val ⟨0, hpos⟩
      else oprfS_unm i
    else oprfS_unm i
    (RsOpprfQuery.finalize (sIn.keys i.val) uS, val)

/-- Unmatched sender `.prgExpand` cache entries in the clean hybrid (`[]` when `C ≤ 1`). -/
@[expose] def rsOpprfUnmPrgList (C : ℕ) (progOkvs : SeededLinearOKVS K F SeedProg nS mProg)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K) (seedProg : SeedProg)
    (oprfS_unm : RsOpprfUnmS sIn rIn → F) (T : Fin C → Fin mProg → F) :
    List (RsOpprfQuery K F × F) :=
  if C ≤ 1 then []
  else (rsOpprfUnmSList sIn rIn).flatMap fun i =>
    (List.finRange C).map fun col =>
      (RsOpprfQuery.prgExpand (oprfS_unm i) col.val,
        (progOkvs.okvsOfSeed seedProg).decode (T col) (sIn.keys i.val) - sIn.vals i.val col)

/-- Stage-1 `.okvsVal` cache entries across receiver keys and unmatched sender keys. -/
@[expose] def rsOpprfOkvsValList (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hValR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    List (RsOpprfQuery K F × F) :=
  ((List.finRange nR).map fun j => (RsOpprfQuery.okvsVal (rIn j), hValR j)) ++
    (rsOpprfUnmSList sIn rIn).map fun i => (RsOpprfQuery.okvsVal (sIn.keys i.val), hValS_unm i)

omit [DecidableEq K] [Fintype F] [DecidableEq F] in
private theorem rsOpprf_sender_uS_eq (O : LinearOKVS K F mBase)
    {c : VOLECorrelation F mBase} (hc : c.Valid) (P_base : Fin mBase → F) (k : K) (hVal : F) :
    O.decode (voleSenderKey c (voleReceiverMessage c P_base)) k - c.delta * hVal =
      O.decode c.v k + c.delta * (O.decode P_base k - hVal) := by
  rw [voleSenderKey_eq hc P_base, O.decode_add, O.decode_smul]
  ring

omit [Fintype F] [DecidableEq F] in
private theorem rsOpprf_sender_matched_uS_eq
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    {sIn : RsOpprfSenderInput K F C nS} {rIn : Fin nR → K}
    (hrInj : Function.Injective rIn) {c : VOLECorrelation F mBase} (hc : c.Valid)
    (seedBase : SeedBase) (hValR : Fin nR → F) {P_base : Fin mBase → F}
    (hP_base : baseOkvs.detEncode seedBase rIn hValR = some P_base)
    {i : Fin nS} {j : Fin nR} (hms : rsOpprfMatchS sIn rIn i = some j) :
    (baseOkvs.okvsOfSeed seedBase).decode
        (voleSenderKey c (voleReceiverMessage c P_base)) (sIn.keys i) - c.delta * hValR j =
      receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j) := by
  have hkj := (rsOpprfMatchS_eq_some_iff hrInj i j).mp hms
  have hdec := baseOkvs.detEncode_correct seedBase rIn hValR P_base hP_base j
  rw [rsOpprf_sender_uS_eq _ hc P_base, ← hkj, hdec, sub_self, mul_zero, add_zero, receiverOPRF]

omit [Fintype F] in
private def stage1RecvCache (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (rIn : Fin nR → K) (c : VOLECorrelation F mBase) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) : RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
  fun x =>
    (((List.finRange nR).map fun k =>
      (RsOpprfQuery.finalize (rIn k) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn k)),
        oprfR k)).lookup x).or
      ((((List.finRange nR).map fun k => (RsOpprfQuery.okvsVal (rIn k), hValR k)).lookup x).or
        none)

omit [Fintype F] in
private def stage1OkvsCache (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
  fun x =>
    (((rsOpprfUnmSList sIn rIn).map fun i =>
      (RsOpprfQuery.okvsVal (sIn.keys i.val), hValS_unm i)).lookup x).or
      (stage1RecvCache baseOkvs rIn c seedBase hValR oprfR x)

omit [CommRing F] [Fintype F] in
private theorem lookup_okvsVal_rIn {rIn : Fin nR → K} (hrInj : Function.Injective rIn)
    (hValR : Fin nR → F) (j : Fin nR) :
    ((List.finRange nR).map fun k => (RsOpprfQuery.okvsVal (F := F) (rIn k), hValR k)).lookup
      (RsOpprfQuery.okvsVal (rIn j)) = some (hValR j) := by
  have hnd : ((((List.finRange nR).map fun k =>
      (RsOpprfQuery.okvsVal (F := F) (rIn k), hValR k)).map Prod.fst)).Nodup := by
    simpa [List.map_map, Function.comp_def] using
      (List.nodup_finRange nR).map fun a b h => hrInj (RsOpprfQuery.okvsVal.inj h)
  exact (List.lookup_eq_some_iff_mem hnd).mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

omit [Fintype F] in
private theorem lookup_finalize_rIn (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    {rIn : Fin nR → K} (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase) (oprfR : Fin nR → F) (j : Fin nR) :
    ((List.finRange nR).map fun k =>
        (RsOpprfQuery.finalize (rIn k) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn k)),
          oprfR k)).lookup
      (RsOpprfQuery.finalize (rIn j) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j))) =
      some (oprfR j) := by
  have hnd : ((((List.finRange nR).map fun k =>
      (RsOpprfQuery.finalize (rIn k) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn k)),
        oprfR k)).map Prod.fst)).Nodup := by
    simpa [List.map_map, Function.comp_def] using
      (List.nodup_finRange nR).map fun a b h => hrInj (RsOpprfQuery.finalize.inj h).1
  exact (List.lookup_eq_some_iff_mem hnd).mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

omit [Fintype F] in
private theorem stage1RecvCache_okvsVal_rIn (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    {rIn : Fin nR → K} (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) (j : Fin nR) :
    stage1RecvCache baseOkvs rIn c seedBase hValR oprfR (RsOpprfQuery.okvsVal (rIn j)) =
      some (hValR j) := by
  have hnoneFin : ((List.finRange nR).map fun k =>
      (RsOpprfQuery.finalize (rIn k) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn k)),
        oprfR k)).lookup (RsOpprfQuery.okvsVal (rIn j)) = none :=
    List.lookup_eq_none_of_forall_ne fun p hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp
  simp [stage1RecvCache, hnoneFin, lookup_okvsVal_rIn hrInj hValR j]

omit [Fintype F] in
private theorem stage1OkvsCache_finalize_rIn (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) {rIn : Fin nR → K} (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) (j : Fin nR) :
    stage1OkvsCache baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
      (RsOpprfQuery.finalize (rIn j) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j))) =
      some (oprfR j) := by
  have hnone3 : ((rsOpprfUnmSList sIn rIn).map fun k =>
      (RsOpprfQuery.okvsVal (sIn.keys k.val), hValS_unm k)).lookup
      (RsOpprfQuery.finalize (rIn j)
        (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j))) = none :=
    List.lookup_eq_none_of_forall_ne fun p hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp
  simp [stage1OkvsCache, stage1RecvCache, hnone3,
    lookup_finalize_rIn baseOkvs hrInj c seedBase oprfR j]

private theorem eval_stage1_hsS_answer
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    let c2 := stage1RecvCache baseOkvs rIn c seedBase hValR oprfR
    RandomOracle.answerList dist
        ((List.finRange nS).map fun i => RsOpprfQuery.okvsVal (sIn.keys i)) c2 =
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).map fun hValS_unm =>
        stage1OkvsCache baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm := by
  intro dist c2
  have h3a : RandomOracle.answerList dist
      ((List.finRange nS).map fun i => RsOpprfQuery.okvsVal (sIn.keys i)) c2 =
      RandomOracle.answerList dist
        ((rsOpprfUnmSList sIn rIn).map fun i => RsOpprfQuery.okvsVal (sIn.keys i.val)) c2 := by
    refine RandomOracle.answerList_congr_fresh dist fun q hq => ?_
    constructor
    · intro hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      cases hms : rsOpprfMatchS sIn rIn i with
      | some j =>
        have hkj := (rsOpprfMatchS_eq_some_iff hrInj i j).mp hms
        have hsome : c2 (RsOpprfQuery.okvsVal (sIn.keys i)) = some (hValR j) := by
          rw [← hkj]
          exact stage1RecvCache_okvsVal_rIn baseOkvs hrInj c seedBase hValR oprfR j
        rw [hsome] at hq
        contradiction
      | none => exact List.mem_map.mpr ⟨⟨i, hms⟩, mem_rsOpprfUnmSList sIn rIn ⟨i, hms⟩, rfl⟩
    · intro hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨i.val, List.mem_finRange i.val, rfl⟩
  rw [h3a]
  refine RandomOracle.answerList_fresh_nodup_map (rsOpprfUnmSList sIn rIn)
    (rsOpprfUnmSList_nodup sIn rIn) (mem_rsOpprfUnmSList sIn rIn)
    (fun i : RsOpprfUnmS sIn rIn => RsOpprfQuery.okvsVal (F := F) (sIn.keys i.val))
    (fun a b h => Subtype.ext (hsInj (RsOpprfQuery.okvsVal.inj h))) c2 fun i => ?_
  have h1 : ((List.finRange nR).map fun k =>
      (RsOpprfQuery.finalize (rIn k) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn k)),
        oprfR k)).lookup (RsOpprfQuery.okvsVal (sIn.keys i.val)) = none :=
    List.lookup_eq_none_of_forall_ne fun p hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp
  have h2 : ((List.finRange nR).map fun k =>
      (RsOpprfQuery.okvsVal (F := F) (rIn k), hValR k)).lookup
      (RsOpprfQuery.okvsVal (sIn.keys i.val)) = none :=
    List.lookup_eq_none_of_forall_ne fun p hp => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact fun h => (rsOpprfMatchS_eq_none_iff sIn rIn i.val).mp i.property j
        (RsOpprfQuery.okvsVal.inj h)
  simp [c2, stage1RecvCache, h1, h2]

private theorem eval_stage1_osS_answer
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (hc : c.Valid) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) (P_base : Fin mBase → F)
    (hP_base : baseOkvs.detEncode seedBase rIn hValR = some P_base)
    (hValS_unm : RsOpprfUnmS sIn rIn → F) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    let c3 := stage1OkvsCache baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
    let hValS : Fin nS → F := fun i =>
      match h : rsOpprfMatchS sIn rIn i with | some j => hValR j | none => hValS_unm ⟨i, h⟩
    RandomOracle.answerList dist ((List.finRange nS).map fun i =>
      RsOpprfQuery.finalize (sIn.keys i)
        ((baseOkvs.okvsOfSeed seedBase).decode (voleSenderKey c (voleReceiverMessage c P_base))
          (sIn.keys i) - c.delta * hValS i)) c3 =
      (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).map fun oprfS_unm =>
        fun x => (((rsOpprfUnmSList sIn rIn).map fun i =>
          (RsOpprfQuery.finalize (sIn.keys i.val)
            ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys i.val) +
              c.delta *
                ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) - hValS_unm i)),
            oprfS_unm i)).lookup x).or (c3 x) := by
  intro dist c3 hValS
  have h4a : RandomOracle.answerList dist ((List.finRange nS).map fun i =>
      RsOpprfQuery.finalize (sIn.keys i)
        ((baseOkvs.okvsOfSeed seedBase).decode (voleSenderKey c (voleReceiverMessage c P_base))
          (sIn.keys i) - c.delta * hValS i)) c3 =
      RandomOracle.answerList dist ((rsOpprfUnmSList sIn rIn).map fun i =>
        RsOpprfQuery.finalize (sIn.keys i.val)
          ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys i.val) +
            c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) -
              hValS_unm i))) c3 := by
    refine RandomOracle.answerList_congr_fresh dist fun q hq => ?_
    constructor
    · intro hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      cases hms : rsOpprfMatchS sIn rIn i with
      | some j =>
        have hkj := (rsOpprfMatchS_eq_some_iff hrInj i j).mp hms
        have huEq := rsOpprf_sender_matched_uS_eq baseOkvs hrInj hc seedBase hValR hP_base hms
        have hsome : c3 (RsOpprfQuery.finalize (sIn.keys i)
            ((baseOkvs.okvsOfSeed seedBase).decode
              (voleSenderKey c (voleReceiverMessage c P_base)) (sIn.keys i) -
              c.delta * hValR j)) = some (oprfR j) := by
          rw [huEq, ← hkj]
          exact stage1OkvsCache_finalize_rIn baseOkvs sIn hrInj c seedBase hValR oprfR hValS_unm j
        have hvs : hValS i = hValR j := by
          dsimp only [hValS]; split <;> simp_all
        rw [hvs, hsome] at hq
        cases hq
      | none =>
        refine List.mem_map.mpr ⟨⟨i, hms⟩, mem_rsOpprfUnmSList sIn rIn ⟨i, hms⟩, ?_⟩
        have hvs : hValS i = hValS_unm ⟨i, hms⟩ := by
          dsimp only [hValS]; split <;> simp_all
        rw [hvs, rsOpprf_sender_uS_eq _ hc P_base]
    · intro hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      refine List.mem_map.mpr ⟨i.val, List.mem_finRange i.val, ?_⟩
      have hvs : hValS i.val = hValS_unm i := by
        dsimp only [hValS]
        split
        · next j hj => exact absurd (i.property.symm.trans hj) (by simp)
        · rfl
      rw [hvs, rsOpprf_sender_uS_eq _ hc P_base]
  rw [h4a]
  refine RandomOracle.answerList_fresh_nodup_map (rsOpprfUnmSList sIn rIn)
    (rsOpprfUnmSList_nodup sIn rIn) (mem_rsOpprfUnmSList sIn rIn)
    (fun i : RsOpprfUnmS sIn rIn => RsOpprfQuery.finalize (sIn.keys i.val)
      ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys i.val) +
        c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) - hValS_unm i)))
    (fun a b h => Subtype.ext (hsInj (RsOpprfQuery.finalize.inj h).1)) c3 fun i => ?_
  let q : RsOpprfQuery K F := RsOpprfQuery.finalize (sIn.keys i.val)
    ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys i.val) +
      c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) - hValS_unm i))
  have h1 : ((rsOpprfUnmSList sIn rIn).map fun k =>
      (RsOpprfQuery.okvsVal (F := F) (sIn.keys k.val), hValS_unm k)).lookup q = none :=
    List.lookup_eq_none_of_forall_ne fun p hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp [q]
  have h2 : ((List.finRange nR).map fun k =>
      (RsOpprfQuery.finalize (rIn k) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn k)),
        oprfR k)).lookup q = none :=
    List.lookup_eq_none_of_forall_ne fun p hp => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact fun h => (rsOpprfMatchS_eq_none_iff sIn rIn i.val).mp i.property j
        (RsOpprfQuery.finalize.inj h).1
  have h3 : ((List.finRange nR).map fun k =>
      (RsOpprfQuery.okvsVal (F := F) (rIn k), hValR k)).lookup q = none :=
    List.lookup_eq_none_of_forall_ne fun p hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp [q]
  simp [c3, stage1OkvsCache, stage1RecvCache, q, h1, h2, h3]

omit [Fintype F] in
private theorem eval_stage1_read_hsS
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) (hValS_unm : RsOpprfUnmS sIn rIn → F) (i : Fin nS) :
    let c3 := stage1OkvsCache baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
    (((List.finRange nS).map fun i' => RsOpprfQuery.okvsVal (F := F) (sIn.keys i')).map
      fun q => (c3 q).getD 0).getD i.val 0 =
    match h : rsOpprfMatchS sIn rIn i with
      | some j => hValR j | none => hValS_unm ⟨i, h⟩ := by
  intro c3
  rw [List.map_map, ← List.ofFn_eq_map, List.getD_ofFn]
  simp only [Function.comp_def]
  split
  · next j hms =>
    have hkj := (rsOpprfMatchS_eq_some_iff hrInj i j).mp hms
    have hnone3 : ((rsOpprfUnmSList sIn rIn).map fun k =>
        (RsOpprfQuery.okvsVal (F := F) (sIn.keys k.val), hValS_unm k)).lookup
        (RsOpprfQuery.okvsVal (sIn.keys i)) = none :=
      List.lookup_eq_none_of_forall_ne fun p hp => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        exact fun h => (rsOpprfMatchS_eq_none_iff sIn rIn k.val).mp k.property j
          (hkj.trans (RsOpprfQuery.okvsVal.inj h).symm)
    rw [← hkj] at hnone3 ⊢
    simp [c3, stage1OkvsCache, hnone3,
      stage1RecvCache_okvsVal_rIn baseOkvs hrInj c seedBase hValR oprfR j]
  · next hms =>
    have hnd3 : ((((rsOpprfUnmSList sIn rIn).map fun k =>
        (RsOpprfQuery.okvsVal (F := F) (sIn.keys k.val), hValS_unm k)).map Prod.fst)).Nodup := by
      simpa [List.map_map, Function.comp_def] using
        (rsOpprfUnmSList_nodup sIn rIn).map fun a b h =>
          Subtype.ext (hsInj (RsOpprfQuery.okvsVal.inj h))
    have hsome3 := (List.lookup_eq_some_iff_mem hnd3).mpr
      (List.mem_map.mpr ⟨⟨i, hms⟩, mem_rsOpprfUnmSList sIn rIn ⟨i, hms⟩, rfl⟩)
    simp [c3, stage1OkvsCache, hsome3]

omit [Fintype F] in
private theorem eval_stage1_read_osS
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (hc : c.Valid) (seedBase : SeedBase)
    (hValR oprfR : Fin nR → F) (P_base : Fin mBase → F)
    (hP_base : baseOkvs.detEncode seedBase rIn hValR = some P_base)
    (hValS_unm oprfS_unm : RsOpprfUnmS sIn rIn → F) :
    let c3 := stage1OkvsCache baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
    let c4 : RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) :=
      fun x => (((rsOpprfUnmSList sIn rIn).map fun i => (RsOpprfQuery.finalize (sIn.keys i.val)
        ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys i.val) +
          c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) - hValS_unm i)),
        oprfS_unm i)).lookup x).or (c3 x)
    (fun i : Fin nS =>
      (((List.finRange nS).map fun i' => RsOpprfQuery.finalize (sIn.keys i')
        ((baseOkvs.okvsOfSeed seedBase).decode (voleSenderKey c (voleReceiverMessage c P_base))
          (sIn.keys i') - c.delta * (match h : rsOpprfMatchS sIn rIn i' with
            | some j => hValR j | none => hValS_unm ⟨i', h⟩))).map
        fun q => (c4 q).getD 0).getD i.val 0) =
      fun i => match h : rsOpprfMatchS sIn rIn i with
        | some j => oprfR j | none => oprfS_unm ⟨i, h⟩ := by
  intro c3 c4
  funext i
  rw [List.map_map, ← List.ofFn_eq_map, List.getD_ofFn]
  dsimp only [Function.comp_def]
  split
  · next j hms =>
    split
    · next j' hms' =>
      have hj : j' = j := (Option.some.inj hms').symm
      subst hj
      have hkj := (rsOpprfMatchS_eq_some_iff hrInj i j').mp hms
      have huEq := rsOpprf_sender_matched_uS_eq baseOkvs hrInj hc seedBase hValR hP_base hms
      have hnone4 : ((rsOpprfUnmSList sIn rIn).map fun k => (RsOpprfQuery.finalize (sIn.keys k.val)
          ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys k.val) +
            c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys k.val) -
              hValS_unm k)),
          oprfS_unm k)).lookup (RsOpprfQuery.finalize (rIn j')
            (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j'))) = none :=
        List.lookup_eq_none_of_forall_ne fun p hp => by
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
          exact fun h => (rsOpprfMatchS_eq_none_iff sIn rIn k.val).mp k.property j'
            (RsOpprfQuery.finalize.inj h).1.symm
      rw [huEq, ← hkj]
      simp [c4, c3, hnone4,
        stage1OkvsCache_finalize_rIn baseOkvs sIn hrInj c seedBase hValR oprfR hValS_unm j']
    · next hms' => nomatch hms'
  · next hms =>
    split
    · next j' hms' => nomatch hms'
    · have hnd4 : ((((rsOpprfUnmSList sIn rIn).map fun k =>
          (RsOpprfQuery.finalize (sIn.keys k.val)
            ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys k.val) +
              c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys k.val) -
                hValS_unm k)),
            oprfS_unm k)).map Prod.fst)).Nodup := by
        simpa [List.map_map, Function.comp_def] using
          (rsOpprfUnmSList_nodup sIn rIn).map fun a b h =>
            Subtype.ext (hsInj (RsOpprfQuery.finalize.inj h).1)
      have hsome4 := (List.lookup_eq_some_iff_mem hnd4).mpr
        (List.mem_map.mpr ⟨⟨i, hms⟩, mem_rsOpprfUnmSList sIn rIn ⟨i, hms⟩, rfl⟩)
      simp [c4, rsOpprf_sender_uS_eq _ hc P_base, hsome4]

/-- Exact Stage-1 lazy random-oracle evaluation under a valid VOLE correlation `c` and succeeding
base OKVS seed `seedBase`: answering `rsOpprfStage1Prog` reduces to four independent uniform draws
and the four-segment cache `RandomOracle.ofList (rsOpprfStage1CacheList ...)`. -/
theorem rsOpprf_eval_stage1_answer
    (baseOkvs : SeededLinearOKVS K F SeedBase nR mBase)
    (sIn : RsOpprfSenderInput K F C nS) (rIn : Fin nR → K)
    (hsInj : Function.Injective sIn.keys) (hrInj : Function.Injective rIn)
    (c : VOLECorrelation F mBase) (hc : c.Valid) (seedBase : SeedBase)
    (hokB : (baseOkvs.detEncode seedBase rIn 0).isSome) {β : Type}
    (k : RsOpprfStage1Out F nS nR mBase →
      RandomOracle.Cache (fun _ : RsOpprfQuery K F => F) → PMF β) :
    let dist := fun _ : RsOpprfQuery K F => PMF.uniformOfFintype F
    ((ProbOracleComp.runWith (RandomOracle.answer dist)
      (rsOpprfStage1Prog baseOkvs sIn rIn c seedBase) (fun _ => none)).bind fun r => k r.1 r.2) =
    ((PMF.uniformOfFintype (Fin nR → F)).bind fun hValR =>
      (PMF.uniformOfFintype (Fin nR → F)).bind fun oprfR =>
        (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun hValS_unm =>
          (PMF.uniformOfFintype (RsOpprfUnmS sIn rIn → F)).bind fun oprfS_unm =>
            let encBase := baseOkvs.detEncode seedBase rIn hValR
            let hValS : Fin nS → F := fun i =>
              match h : rsOpprfMatchS sIn rIn i with
              | some j => hValR j | none => hValS_unm ⟨i, h⟩
            let oprfS : Fin nS → F := fun i =>
              match h : rsOpprfMatchS sIn rIn i with
              | some j => oprfR j | none => oprfS_unm ⟨i, h⟩
            k ⟨hValR, encBase, encBase.map (voleReceiverMessage c), oprfR, hValS, oprfS⟩
              (RandomOracle.ofList
                (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm
                  oprfS_unm))) := by
  intro dist
  simp only [rsOpprfStage1Prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    RandomOracle.runWith_answer_mapM_query dist (0 : F), pmf_norm, Function.comp_def]
  rw [RandomOracle.answerList_fresh_fin_inj
    (fun j : Fin nR => RsOpprfQuery.okvsVal (F := F) (rIn j))
    (fun a b h => hrInj (RsOpprfQuery.okvsVal.inj h)) (fun _ => none) (fun _ => rfl), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun hValR => ?_)
  dsimp only [Function.comp_def]
  have hread1 : (fun j : Fin nR =>
      (((List.finRange nR).map fun j' => RsOpprfQuery.okvsVal (F := F) (rIn j')).map
        fun q => ((((List.finRange nR).map fun k => (RsOpprfQuery.okvsVal (rIn k), hValR k)).lookup
          q).or none).getD 0).getD j.val 0) = hValR := by
    funext j
    rw [List.map_map, ← List.ofFn_eq_map, List.getD_ofFn]
    simp [lookup_okvsVal_rIn hrInj hValR j]
  rw [hread1]
  obtain ⟨P_base, hP_base⟩ := Option.isSome_iff_exists.mp
    ((baseOkvs.detEncode_isSome_indep seedBase rIn hValR).mpr hokB)
  have hnoneFin : ∀ j : Fin nR,
      (((List.finRange nR).map fun k => (RsOpprfQuery.okvsVal (rIn k), hValR k)).lookup
        (RsOpprfQuery.finalize (rIn j)
          (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j)))).or none = none := fun j => by
    have h := List.lookup_eq_none_of_forall_ne (l := (List.finRange nR).map fun k =>
        (RsOpprfQuery.okvsVal (rIn k), hValR k))
      (k := RsOpprfQuery.finalize (rIn j) (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j)))
      fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp
    simp [h]
  rw [RandomOracle.answerList_fresh_fin_inj
    (fun j : Fin nR => RsOpprfQuery.finalize (rIn j)
      (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j)))
    (fun a b h => hrInj (RsOpprfQuery.finalize.inj h).1) _ hnoneFin, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun oprfR => ?_)
  dsimp only [Function.comp_def]
  have hread2 : (fun j : Fin nR =>
      (((List.finRange nR).map fun j' => RsOpprfQuery.finalize (rIn j')
        (receiverOPRF (baseOkvs.okvsOfSeed seedBase) c (rIn j'))).map
        fun q => (stage1RecvCache baseOkvs rIn c seedBase hValR oprfR q).getD 0).getD j.val 0) =
      oprfR := by
    funext j
    rw [List.map_map, ← List.ofFn_eq_map, List.getD_ofFn]
    simp [stage1RecvCache, lookup_finalize_rIn baseOkvs hrInj c seedBase oprfR j]
  dsimp only [stage1RecvCache] at hread2
  rw [hread2]
  change (RandomOracle.answerList dist
      ((List.finRange nS).map fun i => RsOpprfQuery.okvsVal (sIn.keys i))
      (stage1RecvCache baseOkvs rIn c seedBase hValR oprfR)).bind _ = _
  rw [eval_stage1_hsS_answer baseOkvs sIn rIn hsInj hrInj c seedBase hValR oprfR, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun hValS_unm => ?_)
  dsimp only [Function.comp_def]
  simp_rw [eval_stage1_read_hsS baseOkvs sIn rIn hsInj hrInj c seedBase hValR oprfR hValS_unm]
  rw [hP_base]
  simp only [Option.map_some]
  have hosS := eval_stage1_osS_answer baseOkvs sIn rIn hsInj hrInj c hc seedBase hValR oprfR P_base
    hP_base hValS_unm
  dsimp only [dist]
  rw [hosS, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun oprfS_unm => ?_)
  dsimp only [Function.comp_def]
  rw [eval_stage1_read_osS baseOkvs sIn rIn hsInj hrInj c hc seedBase hValR oprfR P_base hP_base
    hValS_unm oprfS_unm]
  have hc4_eq : (fun x => (((rsOpprfUnmSList sIn rIn).map fun i =>
        (RsOpprfQuery.finalize (sIn.keys i.val)
          ((baseOkvs.okvsOfSeed seedBase).decode c.v (sIn.keys i.val) +
            c.delta * ((baseOkvs.okvsOfSeed seedBase).decode P_base (sIn.keys i.val) -
              hValS_unm i)),
          oprfS_unm i)).lookup x).or
        (stage1OkvsCache baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm x)) =
      RandomOracle.ofList
        (rsOpprfStage1CacheList baseOkvs sIn rIn c seedBase hValR oprfR hValS_unm oprfS_unm) := by
    funext x
    simp only [rsOpprfStage1CacheList, hP_base, Option.getD_some, stage1OkvsCache, stage1RecvCache,
      RandomOracle.ofList, List.lookup_append, Option.or_none, Option.or_assoc]
  rw [hc4_eq]

end Stage1

end Cslib.Crypto.Protocols.OPPRF
