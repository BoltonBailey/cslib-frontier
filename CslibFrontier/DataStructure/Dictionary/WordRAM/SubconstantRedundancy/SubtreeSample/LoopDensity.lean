/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.ForLoop
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Schedule
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Coordinate-Routing Recurrences, Value Slices, and Truncated PMF Density Bridges

Pure mathematical and probabilistic bridges for subtree seed resampling toward `#5349`
([LiLiangYuZhou2024], Section 5.5, Algorithm 4,
[arXiv:2310.20536v1](https://arxiv.org/html/2310.20536v1#S5)):

1. **Coordinate-routing recurrences (`§1`)**: proves `quotAt_succ_val_eq`,
   `routeStep_coord_vals`, and canonical width bounds `canonical_quot_and_xR_bounds`.
2. **Monotone value slices (`§2`)**: defines `sliceCut` and `spliceSlicePerm`, proving endpoint
   characterization `lt_sliceCut_iff`, monotonicity, and local slice-permutation action lemmas.
3. **Good-seed envelope & partial subtree densities (`§3`)**: equates
   `PMF.uniformOfFinset (goodNodeSeeds P ℓ s)` with `evalWith (P.goodSeedLaw hcr) (queryGoodOrArb)`,
   defines `replaceSeedRow`, `partialSubtreeDensity`, and `subtreeSeedDensity`, and proves the
   base, support-goodness, and outer-step PMF identities.
4. **Idealized truncated distribution bridges (`§4`)**: connects `subtreeSeedDensity` and
   root-by-root `foldStepPMF` sweeps directly to `TreeSchedule.initIdealTrunc` and
   `TreeSchedule.stepIdealTrunc`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.sliceCut`,
  `spliceSlicePerm`: monotone array slice endpoints and local slice permutations.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.replaceSeedRow`,
  `primSetZero`, `partialSubtreeDensity`, `subtreeSeedDensity`: row-replacement operator, root
  primitive-ID set, and closed-form joint PMF densities over `P.InSubtree lvl0 u₀`.

## Main results

* `quotAt_succ_val_eq`, `routeStep_coord_vals`, `canonical_quot_and_xR_bounds`: routing coordinate
  recurrences and `ValidRegime` width bounds.
* `lt_sliceCut_iff`, `sliceCut_le_and_lt_iff`, `spliceSlicePerm_apply_of_mem`,
  `spliceSlicePerm_apply_of_not_mem`, `spliceSlicePerm_symm_apply_of_not_mem`: monotone
  slice-partition and local slice-permutation action laws.
* `uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb`, `partialSubtreeDensity_base`,
  `isGoodNodeSeed_of_partialSubtreeDensity_ne_zero`, `partialSubtreeDensity_step`:
  single-node and subtree density laws.
* `evalWith_initIdealTrunc_toFull_apply`, `evalWith_stepIdealTrunc_subtree_apply`,
  `evalWith_stepIdealTrunc_toFull_apply`, `stepIdealTrunc_toFull_eq_initIdealTrunc_of_root_bad`,
  `eq_evalWith_stepIdealTrunc_of_subtreeSeedDensity`, `foldRootSubtrees_eq_initIdealTrunc`:
  exact PMF equivalences to `TreeSchedule.initIdealTrunc` and `TreeSchedule.stepIdealTrunc`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM
open Cslib.OracleComp
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

/-! ## Section 1: Coordinate-Routing Identities and Canonical Width Bounds -/

/-- Quotient value recurrence at level `m + 1 ≤ depth`: `xR` at `m = 0`, and
`quotAt m * 2 ^ remBits m + xR` at `m ≥ 1`. -/
theorem quotAt_succ_val_eq (P : TreeSchedule) (seeds : P.SeedAssignment) {m : ℕ}
    (hm : m + 1 ≤ P.depth) (x : Fin P.paddedUniv) :
    let (_, _, xR) := seeds.primCoordAt (m + 1) hm x
    (seeds.quotAt (m + 1) (Nat.succ_pos m) hm x).val =
      if hpos : 0 < m then
        (seeds.quotAt m hpos (by omega) x).val * 2 ^ P.remBits m + xR.val
      else
        xR.val := by
  cases m with
  | zero =>
    rcases hpc : seeds.primCoordAt (0 + 1) hm x with ⟨_, _, xR⟩
    dsimp only
    rw [dite_eq_right (Nat.lt_irrefl 0)]
    dsimp only [TreeSchedule.SeedAssignment.quotAt]
    rw [seeds.levelCoordEquiv_one, seeds.levelOneCoordEquiv_apply,
      seeds.primOneToCoordOneEquiv_apply,
      ← seeds.primCoordAt_one (Nat.one_le_of_lt P.two_le_depth) x, hpc]
    rfl
  | succ k =>
    rcases hpc : seeds.primCoordAt (k + 1 + 1) hm x with ⟨u', id', xR⟩
    dsimp only
    rw [dite_eq_left (Nat.succ_pos k)]
    have hlt_k : k + 1 < P.depth := Nat.lt_of_succ_le hm
    dsimp only [TreeSchedule.SeedAssignment.quotAt]
    rw [seeds.levelCoordEquiv_succ (Nat.succ_pos k) hlt_k, Equiv.trans_apply,
      seeds.stepCoordEquiv_apply]
    dsimp only
    rw [TreeSchedule.SeedAssignment.val_quotMergeEquiv, Nat.shiftLeft_eq,
      ← seeds.primCoordAt_succ_succ hm x, hpc]
    congr 1
    exact (seeds.primSuccToIdRemEquiv_apply (Nat.succ_pos k) hlt_k (u', id', xR)).2.2

/-- Inner routing coordinate recurrence (`m + 1 < P.depth`), matching `routeNodeSlice_spec`. -/
theorem routeStep_coord_vals (P : TreeSchedule) (seeds : P.SeedAssignment)
    {m : ℕ} (hlt : m + 1 < P.depth) (u : Fin (P.numNodes (m + 1)))
    (x : Fin P.paddedUniv) (hnx : seeds.nodeAt (m + 1) hlt.le x = u) :
    let p := (seeds.primCoordAt (m + 1) hlt.le x).2
    let idS := P.idSeedOfNodeSeed (seeds.seed (m + 1) hlt.le u)
    let rS := P.routerSeedOfNodeSeed hlt (seeds.seed (m + 1) hlt.le u)
    let idVal :=
      (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1)) idS p).val
    let hiB := idVal / 2 ^ P.branchBits (m + 1)
    let z : Fin (P.routerRightUniv (m + 1)) := ⟨hiB, by
      simpa only [Nat.shiftRight_eq_div_pow] using
        StepCoordProg.stepCoord_xR_lt (Nat.succ_pos m) hlt
          (FeistelPerm.idCompressorHead (P.idBits (m + 1)) (P.idCompRightUniv (m + 1)) idS p)⟩
    let bktVal := (idVal % 2 ^ P.branchBits (m + 1)) ^^^ (P.routerRound (m + 1) rS z).val
    let (_, primL, primR) := seeds.primCoordAt (m + 2) hlt x
    (seeds.nodeAt (m + 2) hlt x).val = u.val * 2 ^ P.branchBits (m + 1) + bktVal ∧
    primL.val = hiB % 2 ^ P.idBits (m + 2) ∧
    primR.val = hiB / 2 ^ P.idBits (m + 2) := by
  intro p idS rS idVal hiB z bktVal
  have hsL : P.branchBits (m + 1) ≤ P.idBits (m + 1) := by
    have := P.idBits_step_le (m + 1) (Nat.succ_pos m) hlt
    omega
  have hru : P.routerRightUniv (m + 1) = 2 ^ (P.idBits (m + 1) - P.branchBits (m + 1)) := by
    dsimp only [TreeSchedule.routerRightUniv]
    rw [ite_eq_right (Nat.succ_ne_zero m)]
  have h1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hc_fst := seeds.levelCoordEquiv_node h1 hlt.le x
  have hid_eq := seeds.idAt_succ_eq_idCompressorHead hlt.le x
  rw [hnx] at hc_fst hid_eq
  have hp_next : seeds.primCoordAt (m + 2) hlt x =
      seeds.routeIdToPrimEquiv h1 hlt (u, seeds.idAt (m + 1) h1 hlt.le x) := by
    rw [seeds.primCoordAt_succ_succ hlt x, hc_fst]
    rfl
  have hid_val : (seeds.idAt (m + 1) h1 hlt.le x).val = idVal := by rw [hid_eq]
  have hbd_fst : (FeistelPerm.bitDomainEquiv hsL (seeds.idAt (m + 1) h1 hlt.le x)).1.val =
      idVal % 2 ^ P.branchBits (m + 1) := by
    dsimp only [FeistelPerm.bitDomainEquiv]
    simp only [Equiv.trans_apply, FeistelPerm.val_mixedDomainEquiv_fst,
      FeistelQuotient.keyLow, finCongr_apply, Fin.val_cast, hid_val]
  have hbd_snd : (FeistelPerm.bitDomainEquiv hsL (seeds.idAt (m + 1) h1 hlt.le x)).2.val = hiB := by
    dsimp only [FeistelPerm.bitDomainEquiv]
    simp only [Equiv.trans_apply, FeistelPerm.val_mixedDomainEquiv_snd,
      FeistelQuotient.keyQuotient, finCongr_apply, Fin.val_cast, hid_val]
    rfl
  have hz_eq : finCongr hru.symm
      (FeistelPerm.bitDomainEquiv hsL (seeds.idAt (m + 1) h1 hlt.le x)).2 = z :=
    Fin.ext hbd_snd
  obtain ⟨hpL, hpR⟩ :=
    hp_next ▸ seeds.routeIdToPrimEquiv_snd h1 hlt (u, seeds.idAt (m + 1) h1 hlt.le x)
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, hid_val] at hpL hpR
  refine ⟨?_, hpL, hpR⟩
  dsimp only [TreeSchedule.SeedAssignment.nodeAt]
  rw [hp_next, seeds.routeIdToPrimEquiv_fst h1 hlt hsL hru.symm, P.val_childNodeEquiv,
    Nat.shiftLeft_eq, hz_eq, FeistelPerm.val_feistelHead, hbd_fst]

/-- Canonical width bounds for `quotAt` and `idCompRightUniv` across `1 ≤ j ≤ depth`. -/
theorem canonical_quot_and_xR_bounds {U V n R p_min q_min p_max q_max w j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h1 : 1 ≤ j) (hj : j ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    (∀ q : Fin (P.quotUniv j), q.val < 2 ^ descFieldBits P ∧ Fits w q.val) ∧
    (∀ r : Fin (P.idCompRightUniv j), r.val < 2 ^ descFieldBits P ∧ Fits w r.val) := by
  intro P
  obtain ⟨_, hfbw⟩ := canonical_descFieldBits_bounds h hU
  have hpow_fbw : 2 ^ descFieldBits P ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hfbw
  have hU_fb : U ≤ 2 ^ descFieldBits P := by
    dsimp only [descFieldBits, P]
    rw [canonicalSchedule_univ h]
    exact Nat.le_pow_clog Nat.one_lt_two U
  have hq2 : 2 * P.quotUniv j < U := Ops.two_mul_quotUniv_lt_univ h h1 hj
  have hq_bd : ∀ q : Fin (P.quotUniv j), q.val < 2 ^ descFieldBits P ∧ Fits w q.val := fun q => by
    have hq_lt : q.val < P.quotUniv j := q.isLt
    have hltU : q.val < U := by omega
    exact ⟨hltU.trans_le hU_fb, hltU.trans_le hU⟩
  refine ⟨hq_bd, fun r => ?_⟩
  rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
  · have hru1 : P.idCompRightUniv 1 = P.quotUniv 1 := by
      dsimp only [TreeSchedule.idCompRightUniv]
      rw [ite_eq_left le_rfl]
      rfl
    exact hq_bd (finCongr hru1 r)
  · have hrem := canonical_remBits_le_descFieldBits h (by omega : 1 ≤ j - 1) (by omega)
    have hru : P.idCompRightUniv j = 2 ^ P.remBits (j - 1) := by
      dsimp only [TreeSchedule.idCompRightUniv]
      rw [ite_eq_right (by omega)]
    have hr_lt : r.val < 2 ^ P.remBits (j - 1) := by
      have := r.isLt
      omega
    have hlt_fb : r.val < 2 ^ descFieldBits P :=
      hr_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hrem)
    exact ⟨hlt_fb, hlt_fb.trans_le hpow_fbw⟩

/-! ## Section 2: Monotone Value Slices and Local Slice Permutations -/

/-- Cutoff index `#{k : Fin len | f k < v}` partitioning a monotone array `f : Fin len → ℕ` into
contiguous value slices `[sliceCut f v, sliceCut f (v + 1))`. -/
@[expose] def sliceCut {len : ℕ} (f : Fin len → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin len => f k < v).card

/-- `sliceCut f v` is bounded above by the array length `len`. -/
theorem sliceCut_le_len {len : ℕ} (f : Fin len → ℕ) (v : ℕ) : sliceCut f v ≤ len :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin len)

/-- On a monotone array `f`, index `k` lies strictly below `sliceCut f v` iff `f k < v`. -/
theorem lt_sliceCut_iff {len : ℕ} {f : Fin len → ℕ}
    (hmono : ∀ i j : Fin len, i.val ≤ j.val → f i ≤ f j) (k : Fin len) (v : ℕ) :
    k.val < sliceCut f v ↔ f k < v := by
  constructor
  · intro hlt
    by_contra hge
    have hsub : (Finset.univ.filter fun i : Fin len => f i < v) ⊆ Finset.Iio k := fun i hi => by
      have hfi := (Finset.mem_filter.mp hi).2
      refine Finset.mem_Iio.mpr (Fin.lt_def.mpr ?_)
      by_contra hik
      exact absurd (hmono k i (by omega)) (by omega)
    exact (not_le_of_gt hlt) ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio k))
  · intro hfk
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun i : Fin len => f i < v := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (hmono i k (Fin.le_def.mp (Finset.mem_Iic.mp hi))).trans_lt hfk⟩
    exact (Fin.card_Iic k).symm.trans_le (Finset.card_le_card hsub)

/-- On a monotone array `f`, index `k` lies in `[sliceCut f v, sliceCut f (v + 1))` iff
`f k = v`. -/
theorem sliceCut_le_and_lt_iff {len : ℕ} {f : Fin len → ℕ}
    (hmono : ∀ i j : Fin len, i.val ≤ j.val → f i ≤ f j) (k : Fin len) (v : ℕ) :
    (sliceCut f v ≤ k.val ∧ k.val < sliceCut f (v + 1)) ↔ f k = v := by
  rw [← Nat.not_lt, lt_sliceCut_iff hmono k v, lt_sliceCut_iff hmono k (v + 1)]
  omega

/-- `sliceCut f` is monotone in the cutoff threshold `v`. -/
theorem sliceCut_mono {len : ℕ} (f : Fin len → ℕ) {v₁ v₂ : ℕ} (h : v₁ ≤ v₂) :
    sliceCut f v₁ ≤ sliceCut f v₂ :=
  Finset.card_le_card fun _ hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le h⟩

/-- `sliceCut f v = 0` when all entries satisfy `v ≤ f k`. -/
theorem sliceCut_eq_zero_of_all_ge {len : ℕ} {f : Fin len → ℕ} {v : ℕ}
    (hge : ∀ k : Fin len, v ≤ f k) : sliceCut f v = 0 := by
  dsimp only [sliceCut]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  have := hge k
  omega

/-- `sliceCut f v = len` when all entries satisfy `f k < v`. -/
theorem sliceCut_eq_len_of_all_lt {len : ℕ} {f : Fin len → ℕ} {v : ℕ}
    (hlt : ∀ k : Fin len, f k < v) : sliceCut f v = len := by
  dsimp only [sliceCut]
  have heq : (Finset.univ.filter fun k : Fin len => f k < v) = Finset.univ :=
    Finset.filter_true_of_mem fun k _ => hlt k
  rw [heq, Finset.card_fin]

/-- Extend a local slice permutation `π : Equiv.Perm (Fin lenR)` onto `[lo, lo + lenR)` inside
`Fin len`, fixing all indices outside `[lo, lo + lenR)`. -/
@[expose] def spliceSlicePerm {len : ℕ} (lo lenR : ℕ) (h : lo + lenR ≤ len)
    (π : Equiv.Perm (Fin lenR)) : Equiv.Perm (Fin len) where
  toFun k :=
    if hk : lo ≤ k.val ∧ k.val < lo + lenR then
      ⟨lo + (π ⟨k.val - lo, by omega⟩).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (π _).isLt _) h⟩
    else k
  invFun k :=
    if hk : lo ≤ k.val ∧ k.val < lo + lenR then
      ⟨lo + (π.symm ⟨k.val - lo, by omega⟩).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (π.symm _).isLt _) h⟩
    else k
  left_inv k := by
    dsimp only
    by_cases hk : lo ≤ k.val ∧ k.val < lo + lenR
    · rw [dite_eq_left hk,
        dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (π _).isLt _⟩]
      ext
      dsimp only
      rw [show (⟨lo + (π ⟨k.val - lo, by omega⟩).val - lo, by omega⟩ : Fin lenR) =
          π ⟨k.val - lo, by omega⟩ from Fin.ext (Nat.add_sub_cancel_left _ _),
        Equiv.symm_apply_apply]
      exact Nat.add_sub_cancel' hk.1
    · rw [dite_eq_right hk, dite_eq_right hk]
  right_inv k := by
    dsimp only
    by_cases hk : lo ≤ k.val ∧ k.val < lo + lenR
    · rw [dite_eq_left hk,
        dite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (π.symm _).isLt _⟩]
      ext
      dsimp only
      rw [show (⟨lo + (π.symm ⟨k.val - lo, by omega⟩).val - lo, by omega⟩ : Fin lenR) =
          π.symm ⟨k.val - lo, by omega⟩ from Fin.ext (Nat.add_sub_cancel_left _ _),
        Equiv.apply_symm_apply]
      exact Nat.add_sub_cancel' hk.1
    · rw [dite_eq_right hk, dite_eq_right hk]

/-- Inside `[lo, lo + lenR)`, `spliceSlicePerm lo lenR h π` acts via `π` shifted by `lo`. -/
theorem spliceSlicePerm_apply_of_mem {len : ℕ} (lo lenR : ℕ) (h : lo + lenR ≤ len)
    (π : Equiv.Perm (Fin lenR)) {k : Fin len} (hk : lo ≤ k.val ∧ k.val < lo + lenR) :
    (spliceSlicePerm lo lenR h π k).val = lo + (π ⟨k.val - lo, by omega⟩).val := by
  dsimp only [spliceSlicePerm, Equiv.coe_fn_mk]
  rw [dite_eq_left hk]

/-- Outside `[lo, lo + lenR)`, `spliceSlicePerm lo lenR h π` fixes `k`. -/
theorem spliceSlicePerm_apply_of_not_mem {len : ℕ} (lo lenR : ℕ) (h : lo + lenR ≤ len)
    (π : Equiv.Perm (Fin lenR)) {k : Fin len} (hk : ¬ (lo ≤ k.val ∧ k.val < lo + lenR)) :
    spliceSlicePerm lo lenR h π k = k := by
  dsimp only [spliceSlicePerm, Equiv.coe_fn_mk]
  exact dite_eq_right hk

/-- Outside `[lo, lo + lenR)`, `(spliceSlicePerm lo lenR h π).symm` fixes `k`. -/
theorem spliceSlicePerm_symm_apply_of_not_mem {len : ℕ} (lo lenR : ℕ) (h : lo + lenR ≤ len)
    (π : Equiv.Perm (Fin lenR)) {k : Fin len} (hk : ¬ (lo ≤ k.val ∧ k.val < lo + lenR)) :
    (spliceSlicePerm lo lenR h π).symm k = k := by
  dsimp only [spliceSlicePerm, Equiv.coe_fn_symm_mk]
  exact dite_eq_right hk

/-! ## Section 3: Good-Seed Envelope and Partial/Full Subtree Densities -/

open Classical in
/-- `PMF.uniformOfFinset (goodNodeSeeds P ℓ s)` is identically equal to
`OracleComp.evalWith (P.goodSeedLaw hcr) (P.queryGoodOrArb ℓ hℓ s)` whenever
`hb : P.validPrimBounds ℓ s`. -/
theorem uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb {P : TreeSchedule}
    (hcr : P.ConcentrationReady) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    {s : Finset (P.PrimId ℓ)} (hb : P.validPrimBounds ℓ s)
    (hE : (goodNodeSeeds P ℓ s).Nonempty) :
    Cslib.Probability.PMF.uniformOfFinset (goodNodeSeeds P ℓ s) hE =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (P.queryGoodOrArb ℓ hℓ s) := by
  have : Nonempty (P.goodSeedSpec ⟨ℓ, hℓ, s, hb⟩) :=
    ⟨⟨hE.choose, (Finset.mem_filter.mp hE.choose_spec).2⟩⟩
  ext a
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  dsimp only [TreeSchedule.queryGoodOrArb]
  rw [dite_eq_left hb, Cslib.OracleComp.evalWith_bind, PMF.bind_apply]
  by_cases ha : a ∈ goodNodeSeeds P ℓ s
  · have hg : P.IsGoodNodeSeed ℓ a s := (Finset.mem_filter.mp ha).2
    rw [ite_eq_left ha, tsum_eq_single (⟨a, hg⟩ : P.goodSeedSpec ⟨ℓ, hℓ, s, hb⟩)]
    · rw [Cslib.OracleComp.evalWith_query, Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
        ite_eq_left rfl, mul_one, P.goodSeedLaw_apply hcr]
      rfl
    · intro r hr
      have hne : a ≠ r.val := fun he => hr (Subtype.ext he.symm)
      simp only [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne, mul_zero]
  · rw [ite_eq_right ha]
    have hall0 : ∀ r : P.goodSeedSpec ⟨ℓ, hℓ, s, hb⟩,
        Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
            (Cslib.OracleComp.query (spec := P.goodSeedSpec) ⟨ℓ, hℓ, s, hb⟩) r *
          Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) (pure r.val) a = 0 := fun r => by
      have hne : a ≠ r.val :=
        fun he => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, he ▸ r.property⟩)
      simp only [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne, mul_zero]
    simp only [hall0, tsum_zero]

/-- Replace level `j`'s entire seed row in `s : P.SeedAssignment`. -/
@[expose] def replaceSeedRow {P : TreeSchedule} (s : P.SeedAssignment) (j : ℕ)
    (row : Fin (P.numNodes j) → P.NodeSeed j) : P.SeedAssignment where
  seed i hi v := if he : i = j then he ▸ row (he ▸ v) else s.seed i hi v

/-- Reading `replaceSeedRow s j row` at level `j` returns `row`. -/
@[simp]
theorem replaceSeedRow_seed_self {P : TreeSchedule} (s : P.SeedAssignment)
    {j : ℕ} (hj : j ≤ P.depth) (row : Fin (P.numNodes j) → P.NodeSeed j)
    (v : Fin (P.numNodes j)) :
    (replaceSeedRow s j row).seed j hj v = row v := by
  dsimp only [replaceSeedRow]
  rw [dite_eq_left rfl]

/-- Reading `replaceSeedRow s j row` at any level `i ≠ j` leaves `s.seed i` unchanged. -/
theorem replaceSeedRow_seed_of_ne {P : TreeSchedule} (s : P.SeedAssignment)
    {i j : ℕ} (hi : i ≤ P.depth) (hne : i ≠ j)
    (row : Fin (P.numNodes j) → P.NodeSeed j) (v : Fin (P.numNodes i)) :
    (replaceSeedRow s j row).seed i hi v = s.seed i hi v := by
  dsimp only [replaceSeedRow]
  rw [dite_eq_right hne]

/-- Equivalence `g = replaceSeedRow s j row ↔ row = g.seed j hj` whenever `g` agrees with `s` off
level `j`. -/
theorem replaceSeedRow_ext_iff {P : TreeSchedule} {g s : P.SeedAssignment}
    {j : ℕ} (hj : j ≤ P.depth)
    (hoff : ∀ (i : ℕ) (hi : i ≤ P.depth) (v : Fin (P.numNodes i)), i ≠ j →
      g.seed i hi v = s.seed i hi v)
    (row : Fin (P.numNodes j) → P.NodeSeed j) :
    g = replaceSeedRow s j row ↔ row = g.seed j hj := by
  constructor
  · intro he
    funext v
    have hv := congrArg (fun x : P.SeedAssignment => x.seed j hj v) he
    simpa only [replaceSeedRow_seed_self] using hv.symm
  · intro hr
    subst hr
    ext i hi v
    by_cases hij : i = j
    · subst hij
      rw [replaceSeedRow_seed_self]
    · rw [replaceSeedRow_seed_of_ne _ hi hij, hoff i hi v hij]

open Classical in
/-- Closed-form joint probability mass of a partial subtree resample covering levels
`lvl0 .. j_end - 1` inside `InSubtree lvl0 u₀` and freezing all other node seeds to `seeds₀`.
Outside `P.validPrimBounds`, `P.queryGoodOrArb` falls back to `pure default`. -/
@[expose] noncomputable def partialSubtreeDensity (P : TreeSchedule)
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0)) (j_end : ℕ)
    (seeds₀ g : P.SeedAssignment) : ℝ≥0∞ :=
  if ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < j_end ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v then
    ∏ j ∈ Finset.Ico lvl0 j_end,
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree lvl0 u₀ j v),
        if hj : j ≤ P.depth then
          Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb j hj (g.primSetAt S j hj v)) (g.seed j hj v)
        else 1
  else 0

/-- Closed-form joint probability mass of resampling all nodes in `InSubtree lvl0 u₀` across
`lvl0 .. P.depth` from `goodSeedLaw hcr` while freezing off-subtree seeds to `seeds₀`. Outside
`P.validPrimBounds`, `P.queryGoodOrArb` falls back to `pure default`. -/
@[expose] noncomputable def subtreeSeedDensity (P : TreeSchedule)
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0)) (seeds₀ g : P.SeedAssignment) : ℝ≥0∞ :=
  partialSubtreeDensity P hcr S lvl0 u₀ (P.depth + 1) seeds₀ g

/-- Base case `j_end = lvl0`: `partialSubtreeDensity` equals the point mass `PMF.pure seeds₀`. -/
theorem partialSubtreeDensity_base (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (seeds₀ g : P.SeedAssignment) :
    partialSubtreeDensity P hcr S lvl0 u₀ lvl0 seeds₀ g = PMF.pure seeds₀ g := by
  classical
  dsimp only [partialSubtreeDensity]
  rw [Finset.Ico_self, Finset.prod_empty, PMF.pure_apply]
  by_cases heq : g = seeds₀
  · subst heq
    simp only [implies_true, ite_true]
  · have hno : ¬ ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
        ¬ (j < lvl0 ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v := by
      intro hall
      apply heq
      ext j hj v
      exact hall j hj v fun ⟨hlt, hle, _⟩ => by omega
    rw [ite_eq_right hno, ite_eq_right heq]

/-- Any `g` with nonzero `partialSubtreeDensity` agrees with `seeds₀` on all un-resampled nodes. -/
theorem partialSubtreeDensity_ne_zero_off {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {u₀ : Fin (P.numNodes lvl0)}
    {j_end : ℕ} {seeds₀ g : P.SeedAssignment}
    (hne : partialSubtreeDensity P hcr S lvl0 u₀ j_end seeds₀ g ≠ 0) :
    ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < j_end ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v := by
  classical
  by_contra hno
  dsimp only [partialSubtreeDensity] at hne
  rw [ite_eq_right hno] at hne
  exact hne rfl

/-- Every `g` with nonzero `partialSubtreeDensity` up to `j_end` satisfies `IsGoodNodeSeed` on all
resampled nodes `(i, v)` (`lvl0 ≤ i < j_end`, `P.InSubtree lvl0 u₀ i v`) whenever `seeds₀` is good
on strict ancestors `< lvl0` of `u₀`. -/
theorem isGoodNodeSeed_of_partialSubtreeDensity_ne_zero {P : TreeSchedule}
    (hcr : P.ConcentrationReady) {S : Finset (Fin P.paddedUniv)}
    (hS : P.nLow 0 ≤ S.card ∧ S.card ≤ P.nHigh 0)
    {lvl0 : ℕ} (hℓ₀ : lvl0 ≤ P.depth) {u₀ : Fin (P.numNodes lvl0)}
    {seeds₀ : P.SeedAssignment}
    (hanc₀ : ∀ (i : ℕ) (hi : i < lvl0),
      P.IsGoodNodeSeed i (seeds₀.seed i (hi.le.trans hℓ₀) (P.ancestorAt hi.le u₀))
        (seeds₀.primSetAt S i (hi.le.trans hℓ₀) (P.ancestorAt hi.le u₀)))
    {j_end : ℕ} {g : P.SeedAssignment}
    (hne : partialSubtreeDensity P hcr S lvl0 u₀ j_end seeds₀ g ≠ 0) :
    (∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < j_end ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v) ∧
    (∀ (i : ℕ) (hi : i ≤ P.depth), i < j_end → ∀ (v : Fin (P.numNodes i)),
      P.InSubtree lvl0 u₀ i v →
      P.IsGoodNodeSeed i (g.seed i hi v) (g.primSetAt S i hi v)) := by
  classical
  have hoff := partialSubtreeDensity_ne_zero_off hcr hne
  dsimp only [partialSubtreeDensity] at hne
  rw [ite_eq_left hoff] at hne
  refine ⟨hoff, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hlt v hsub
    have hfac_ne : Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb i hi (g.primSetAt S i hi v)) (g.seed i hi v) ≠ 0 := by
      intro hz
      apply hne
      refine Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hsub.1, hlt⟩) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub⟩) ?_
      rw [dite_eq_left hi]
      exact hz
    have hanc_g := TreeSchedule.SeedAssignment.ancestorsGood_of_subtree_and_base hi hsub
      (fun j hj w => hoff j (hj.le.trans (hsub.1.trans hi)) w fun ⟨_, hle, _⟩ => by omega)
      (fun j hj w hw => ih j hj (hj.le.trans hi) (hj.trans hlt) w hw)
      hanc₀
    exact TreeSchedule.isGoodNodeSeed_of_mem_supportWith_queryGoodOrArb hi
      (g.card_primSetAt_bounds_of_ancestorsGood hS hi v hanc_g)
      (Cslib.OracleComp.mem_support_of_mem_support_evalWith hfac_ne)

open Classical in
private theorem partialSubtreeDensity_prefix_congr {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (lvl0 j : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (g : P.SeedAssignment) (row : Fin (P.numNodes j) → P.NodeSeed j) :
    (∏ i ∈ Finset.Ico lvl0 j,
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree lvl0 u₀ i v),
        if hi : i ≤ P.depth then
          evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb i hi ((replaceSeedRow g j row).primSetAt S i hi v))
            ((replaceSeedRow g j row).seed i hi v)
        else 1) =
    ∏ i ∈ Finset.Ico lvl0 j,
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree lvl0 u₀ i v),
        if hi : i ≤ P.depth then
          evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb i hi (g.primSetAt S i hi v)) (g.seed i hi v)
        else 1 :=
  Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun v _ => by
    by_cases hid : i ≤ P.depth
    · rw [dite_eq_left hid, dite_eq_left hid,
        TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hid v fun m hm =>
          replaceSeedRow_seed_of_ne g (hm.le.trans hid)
            (hm.trans (Finset.mem_Ico.mp hi).2).ne row _,
        replaceSeedRow_seed_of_ne g hid (Finset.mem_Ico.mp hi).2.ne row v]
    · rw [dite_eq_right hid, dite_eq_right hid]

open Classical in
private theorem partialSubtreeDensity_row_prod_eq {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) {lvl0 j : ℕ} (h0j : lvl0 ≤ j) (hjd : j ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) (g : P.SeedAssignment) :
    (∏ r : Fin (subtreeCount P lvl0 j),
      evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb j hjd (g.primSetAt S j hjd
          ⟨subtreeBase P lvl0 u₀.val j + r.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
              (subtreeBase_add_count_le P h0j u₀)⟩))
        (g.seed j hjd ⟨subtreeBase P lvl0 u₀.val j + r.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
            (subtreeBase_add_count_le P h0j u₀)⟩)) =
    ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree lvl0 u₀ j v),
      evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb j hjd (g.primSetAt S j hjd v)) (g.seed j hjd v) :=
  Finset.prod_bij
    (fun r _ => ⟨subtreeBase P lvl0 u₀.val j + r.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (subtreeBase_add_count_le P h0j u₀)⟩)
    (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (inSubtree_iff_range P u₀ _).mpr ⟨h0j, Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun v hv => let ⟨_, hlo, hhi⟩ := (inSubtree_iff_range P u₀ v).mp (Finset.mem_filter.mp hv).2
      ⟨⟨v.val - subtreeBase P lvl0 u₀.val j, by omega⟩, Finset.mem_univ _,
        Fin.ext (Nat.add_sub_cancel' hlo)⟩)
    (fun _ _ => rfl)

private abbrev OffPartial {P : TreeSchedule} (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (j_end : ℕ) (seeds₀ g : P.SeedAssignment) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    ¬ (j < j_end ∧ P.InSubtree lvl0 u₀ j v) → g.seed j hj v = seeds₀.seed j hj v

open Classical in
private theorem partialSubtreeDensity_step_zero {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    {lvl0 j : ℕ} (h0j : lvl0 ≤ j) (hjd : j ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) (seeds₀ g : P.SeedAssignment)
    {μ_prev : PMF P.SeedAssignment}
    (hprev : ∀ s, μ_prev s = partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s)
    (hp0 : μ_prev (replaceSeedRow g j (seeds₀.seed j hjd)) = 0) :
    0 = partialSubtreeDensity P hcr S lvl0 u₀ (j + 1) seeds₀ g := by
  let s_cand := replaceSeedRow g j (seeds₀.seed j hjd)
  symm
  dsimp only [partialSubtreeDensity]
  by_cases hoff_next : OffPartial lvl0 u₀ (j + 1) seeds₀ g
  · have hoff_cand : OffPartial lvl0 u₀ j seeds₀ s_cand := fun i hi v hnot => by
      by_cases hij : i = j
      · subst hij
        exact replaceSeedRow_seed_self g hi _ v
      · exact (replaceSeedRow_seed_of_ne g hi hij _ v).trans
          (hoff_next i hi v fun ⟨hlt, hsub⟩ => hnot ⟨by omega, hsub⟩)
    have h0 : partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s_cand = 0 := hprev s_cand ▸ hp0
    dsimp only [partialSubtreeDensity] at h0
    rw [ite_eq_left hoff_cand] at h0
    rw [ite_eq_left hoff_next, Finset.prod_Ico_succ_top h0j,
      ← partialSubtreeDensity_prefix_congr hcr S lvl0 j u₀ g (seeds₀.seed j hjd), h0, zero_mul]
  · rw [ite_eq_right hoff_next]

open Classical in
/-- Single outer-level step (`j → j + 1`) for `partialSubtreeDensity`: binding `μ_prev` with a
row kernel updating `[subtreeBase P lvl0 u₀.val j, + subtreeCount P lvl0 j)` via `foldStepPMF`
of `queryGoodOrArb` advances `partialSubtreeDensity` from `j` to `j + 1`. -/
theorem partialSubtreeDensity_step {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    {lvl0 j : ℕ} (h0j : lvl0 ≤ j) (hjd : j ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) (seeds₀ : P.SeedAssignment)
    {μ_prev : PMF P.SeedAssignment}
    (hprev : ∀ s, μ_prev s = partialSubtreeDensity P hcr S lvl0 u₀ j seeds₀ s)
    (rowKernel : P.SeedAssignment → PMF P.SeedAssignment)
    (hkernel : ∀ s ∈ μ_prev.support,
      let p : Fin (P.numNodes j) → PMF (P.NodeSeed j) := fun v =>
        evalWith (P.goodSeedLaw hcr) (P.queryGoodOrArb j hjd (s.primSetAt S j hjd v))
      let baseJ := subtreeBase P lvl0 u₀.val j
      let subCnt := subtreeCount P lvl0 j
      rowKernel s =
        (foldStepPMF (fun r (f : Fin (P.numNodes j) → P.NodeSeed j) =>
          if hr : baseJ + r < P.numNodes j then
            (p ⟨baseJ + r, hr⟩).map fun a => Function.update f ⟨baseJ + r, hr⟩ a
          else PMF.pure f) 0 subCnt (s.seed j hjd)).map (replaceSeedRow s j))
    (g : P.SeedAssignment) :
    (μ_prev.bind rowKernel) g = partialSubtreeDensity P hcr S lvl0 u₀ (j + 1) seeds₀ g := by
  let s_cand := replaceSeedRow g j (seeds₀.seed j hjd)
  rw [Cslib.Probability.PMF.bind_apply_eq_of_unique μ_prev (a₀ := s_cand) fun s hmem hs_ne => by
    rw [hkernel s hmem]
    refine Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun row _ heq => hs_ne ?_
    ext i hi v
    by_cases hij : i = j
    · subst hij
      exact (partialSubtreeDensity_ne_zero_off hcr (ne_of_eq_of_ne (hprev s).symm hmem) i hjd v
        fun ⟨h, _⟩ => Nat.lt_irrefl i h).trans (replaceSeedRow_seed_self g hjd _ v).symm
    · rw [replaceSeedRow_seed_of_ne g hi hij,
        ← replaceSeedRow_seed_of_ne s hi hij row v, heq]]
  by_cases hmem : s_cand ∈ μ_prev.support
  · have hoff_cand :=
      partialSubtreeDensity_ne_zero_off hcr (ne_of_eq_of_ne (hprev s_cand).symm hmem)
    have hrep_inj := fun row => replaceSeedRow_ext_iff (g := g) (s := s_cand) hjd
      (fun i hi v hij => (replaceSeedRow_seed_of_ne g hi hij (seeds₀.seed j hjd) v).symm) row
    rw [hprev s_cand, hkernel s_cand hmem]
    dsimp only [partialSubtreeDensity]
    rw [ite_eq_left hoff_cand,
      Cslib.Probability.PMF.map_apply_eq_of_unique _ ((hrep_inj _).mpr rfl).symm
        (fun row _ he => (hrep_inj row).mp he.symm),
      show s_cand.seed j hjd = seeds₀.seed j hjd from
        funext fun v => replaceSeedRow_seed_self g hjd _ v,
      foldStepPMF_updateRange_apply
        (fun v => evalWith (P.goodSeedLaw hcr)
          (P.queryGoodOrArb j hjd (s_cand.primSetAt S j hjd v)))
        (subtreeBase P lvl0 u₀.val j) (subtreeCount P lvl0 j)
        (subtreeBase_add_count_le P h0j u₀)]
    have hout_iff :
        (∀ v : Fin (P.numNodes j),
          (v.val < subtreeBase P lvl0 u₀.val j ∨
            subtreeBase P lvl0 u₀.val j + subtreeCount P lvl0 j ≤ v.val) →
            g.seed j hjd v = seeds₀.seed j hjd v) ↔ OffPartial lvl0 u₀ (j + 1) seeds₀ g := by
      refine ⟨fun hout i hi v hnot => ?_, fun hnext v hv => hnext j hjd v fun ⟨_, hs⟩ => by
        have := (inSubtree_iff_range P u₀ v).mp hs
        omega⟩
      by_cases hij : i = j
      · subst hij
        exact hout v (by
          by_contra hmid
          exact hnot ⟨Nat.lt_succ_self i,
            (inSubtree_iff_range P u₀ v).mpr ⟨h0j, by omega, by omega⟩⟩)
      · exact (replaceSeedRow_seed_of_ne g hi hij _ _).symm.trans
          (hoff_cand i hi v fun ⟨hlt, hs⟩ => hnot ⟨by omega, hs⟩)
    by_cases hoff_next : OffPartial lvl0 u₀ (j + 1) seeds₀ g
    · rw [ite_eq_left (hout_iff.mpr hoff_next), ite_eq_left hoff_next, Finset.prod_Ico_succ_top h0j,
        ← partialSubtreeDensity_prefix_congr hcr S lvl0 j u₀ g (seeds₀.seed j hjd)]
      congr 1
      rw [Finset.prod_congr rfl fun v _ => dite_eq_left hjd,
        ← partialSubtreeDensity_row_prod_eq hcr S h0j hjd u₀ g]
      exact Finset.prod_congr rfl fun r _ => by
        rw [TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hjd _ fun i hi =>
          replaceSeedRow_seed_of_ne g (hi.le.trans hjd) hi.ne (seeds₀.seed j hjd) _]
    · rw [ite_eq_right (mt hout_iff.mp hoff_next), ite_eq_right hoff_next, mul_zero]
  · have hp0 : μ_prev s_cand = 0 := by rwa [← PMF.apply_eq_zero_iff] at hmem
    rw [hp0, zero_mul]
    exact partialSubtreeDensity_step_zero hcr S h0j hjd u₀ seeds₀ g hprev hp0

/-! ## Section 4: `initIdealTrunc` and `stepIdealTrunc` Probability Bridges -/

/-- Level-`0` seed-independent primitive-ID set at the root `(0, 0)`. -/
@[expose] noncomputable def primSetZero (P : TreeSchedule)
    (S : Finset (Fin P.paddedUniv)) : Finset (P.PrimId 0) :=
  S.image fun x => (P.paddedToPrimZeroEquiv x).2

/-- At level `0`, `seeds.primSetAt S 0 (Nat.zero_le _) u` equals `primSetZero P S`. -/
@[simp]
theorem primSetAt_zero (P : TreeSchedule) (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (u : Fin (P.numNodes 0)) :
    seeds.primSetAt S 0 (Nat.zero_le _) u = primSetZero P S := by
  dsimp only [TreeSchedule.SeedAssignment.primSetAt, primSetZero]
  rw [seeds.activeAt_zero]
  exact Finset.image_congr fun x _ => congrArg Prod.snd (seeds.primCoordAt_zero x)

open Classical in
private theorem evalWith_pi_map_extend_apply {P : TreeSchedule}
    (law : ∀ q, PMF (P.goodSeedSpec q))
    {m : ℕ} (hm : m ≤ P.depth) (anc : P.TruncSeeds m)
    (progs : Fin (P.numNodes m) → OracleComp P.goodSeedSpec (P.NodeSeed m))
    (ts : P.TruncSeeds (m + 1)) :
    evalWith law (anc.extend <$> pi progs) ts =
      if ts.restrict = anc then
        ∏ v : Fin (P.numNodes m), evalWith law (progs v) (ts.lastRow hm v)
      else 0 := by
  have heqv : ∀ row : Fin (P.numNodes m) → P.NodeSeed m,
      ts = anc.extend row ↔ ts.restrict = anc ∧ row = ts.lastRow hm := fun row => by
    constructor
    · rintro rfl
      exact ⟨anc.restrict_extend row, (anc.lastRow_extend hm row).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact (ts.extend_restrict_lastRow hm).symm
  rw [evalWith_map]
  by_cases hres : ts.restrict = anc
  · rw [ite_eq_left hres,
      Cslib.Probability.PMF.map_apply_eq_of_unique _ ((heqv _).mpr ⟨hres, rfl⟩).symm
        (fun row _ he => ((heqv row).mp he.symm).2),
      evalWith_pi_eq_piFin, Cslib.Probability.PMF.piFin_apply]
  · rw [ite_eq_right hres]
    exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _
      fun row _ he => hres ((heqv row).mp he.symm).1

open Classical in
private theorem evalWith_pi_map_step_apply {P : TreeSchedule}
    (law : ∀ q, PMF (P.goodSeedSpec q))
    {m : ℕ} (hm : m ≤ P.depth) (anc : P.TruncSeeds m)
    (mask' : 0 < m + 1 → Fin (P.numNodes m) → Bool)
    (progs : Fin (P.numNodes m) → OracleComp P.goodSeedSpec (P.NodeSeed m))
    (ts : P.TruncSeeds (m + 1)) (mask : 0 < m + 1 → Fin (P.numNodes m) → Bool) :
    evalWith law ((fun row => (⟨anc.extend row, mask'⟩ : P.StepTruncResult (m + 1))) <$>
          OracleComp.pi progs) ⟨ts, mask⟩ =
      if mask = mask' ∧ ts.restrict = anc then
        ∏ v : Fin (P.numNodes m), evalWith law (progs v) (ts.lastRow hm v)
      else 0 := by
  rw [show ((fun row => (⟨anc.extend row, mask'⟩ : P.StepTruncResult (m + 1))) <$> pi progs) =
      (fun s => (⟨s, mask'⟩ : P.StepTruncResult (m + 1))) <$> (anc.extend <$> pi progs) by
        rw [Functor.map_map], evalWith_map]
  by_cases hm' : mask = mask'
  · subst hm'
    rw [Cslib.Probability.PMF.map_apply_eq_of_unique _ rfl
        (fun _ _ he => congrArg TreeSchedule.StepTruncResult.seeds he),
      evalWith_pi_map_extend_apply law hm anc progs ts]
    by_cases hr : ts.restrict = anc
    · rw [ite_eq_left hr, ite_eq_left ⟨rfl, hr⟩]
    · rw [ite_eq_right hr, ite_eq_right fun h => hr h.2]
  · rw [ite_eq_right fun h => hm' h.1]
    exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ he =>
      hm' (congrArg TreeSchedule.StepTruncResult.rehashed he).symm

private theorem prod_queryGoodOrArb_restrict_eq {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (s : ∀ i, Finset (Fin (P.numNodes i))) {m : ℕ}
    (hm : m ≤ P.depth) (ts : P.TruncSeeds (m + 1)) :
    (∏ i ∈ Finset.range m,
      ∏ v ∈ s i,
        if hi : i ≤ P.depth then
          evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb i hi (ts.restrict.toFull.primSetAt S i hi v))
            (ts.restrict.toFull.seed i hi v)
        else 1) =
    ∏ i ∈ Finset.range m,
      ∏ v ∈ s i,
        if hi : i ≤ P.depth then
          evalWith (P.goodSeedLaw hcr)
            (P.queryGoodOrArb i hi (ts.toFull.primSetAt S i hi v)) (ts.toFull.seed i hi v)
        else 1 :=
  Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun v _ => by
    have him := Finset.mem_range.mp hi
    rw [dite_eq_left (him.le.trans hm), dite_eq_left (him.le.trans hm),
      ts.primSetAt_restrict_eq S him.le (him.le.trans hm) v,
      ts.restrict.toFull_seed him _, ts.toFull_seed (Nat.lt_succ_of_lt him) _]
    rfl

/-- Exact density of `initIdealTrunc L hL S` under `goodSeedLaw hcr`. -/
private theorem evalWith_initIdealTrunc_apply {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) :
    ∀ (L : ℕ) (hL : L ≤ P.depth + 1) (ts : P.TruncSeeds L),
      evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc L hL S) ts =
        ∏ j ∈ Finset.range L,
          ∏ v : Fin (P.numNodes j),
            if hj : j ≤ P.depth then
              evalWith (P.goodSeedLaw hcr)
                (P.queryGoodOrArb j hj (ts.toFull.primSetAt S j hj v))
                (ts.toFull.seed j hj v)
            else 1
  | 0, _, ts => by
    classical
    dsimp only [TreeSchedule.initIdealTrunc]
    rw [evalWith_pure, PMF.pure_apply, Finset.range_zero, Finset.prod_empty]
    exact ite_eq_left (TreeSchedule.TruncSeeds.ext
      (funext fun _ => funext fun h => absurd h (Nat.not_lt_zero _)))
  | m + 1, hL, ts => by
    classical
    have hm : m ≤ P.depth := Nat.le_of_succ_le_succ hL
    dsimp only [TreeSchedule.initIdealTrunc]
    rw [evalWith_bind, PMF.bind_apply,
      tsum_eq_single ts.restrict fun anc hne => by
        rw [evalWith_pi_map_extend_apply _ hm anc _ ts, ite_eq_right hne.symm, mul_zero],
      evalWith_initIdealTrunc_apply hcr S m (Nat.le_of_succ_le hL) ts.restrict,
      evalWith_pi_map_extend_apply _ hm ts.restrict _ ts, ite_eq_left rfl, Finset.prod_range_succ]
    refine congrArg₂ (· * ·) (prod_queryGoodOrArb_restrict_eq hcr S (fun _ => Finset.univ) hm ts) ?_
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [dite_eq_left hm, ts.primSetAt_restrict_eq S le_rfl hm v,
      ts.toFull_seed (Nat.lt_succ_self m) hm v]
    rfl

/-- Exact full-depth density of `initIdealTrunc (depth + 1) le_rfl S >>= pure ∘ toFull`. -/
theorem evalWith_initIdealTrunc_toFull_apply {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (g : P.SeedAssignment) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl S >>= fun ts => pure ts.toFull) g =
      ∏ j ∈ Finset.range (P.depth + 1),
        ∏ v : Fin (P.numNodes j),
          if hj : j ≤ P.depth then
            Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
              (P.queryGoodOrArb j hj (g.primSetAt S j hj v)) (g.seed j hj v)
          else 1 := by
  classical
  rw [Cslib.OracleComp.evalWith_bind, PMF.bind_apply,
    tsum_eq_single (P.truncOfSeeds (P.depth + 1) g) fun ts hne => by
      rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
        ite_eq_right (fun he => hne (by rw [he, TreeSchedule.truncOfSeeds_toFull])), mul_zero]]
  rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
    ite_eq_left (TreeSchedule.toFull_truncOfSeeds g).symm, mul_one,
    evalWith_initIdealTrunc_apply hcr S (P.depth + 1) le_rfl (P.truncOfSeeds (P.depth + 1) g)]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun v _ => ?_
  by_cases hj : j ≤ P.depth
  · rw [dite_eq_left hj, dite_eq_left hj, TreeSchedule.toFull_truncOfSeeds]
  · rw [dite_eq_right hj, dite_eq_right hj]

/-- Every node outside `P.InSubtree ℓ₀ u₀` whose strict ancestors `< ℓ₀` of `u₀` are good remains
good on `S'` whenever `S'` agrees with `S` off `u₀`. -/
theorem isGoodNodeSeed_off_subtree {P : TreeSchedule}
    {S S' : Finset (Fin P.paddedUniv)} {seeds₀ : P.SeedAssignment}
    (hpre : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (seeds₀.seed j hj w) (seeds₀.primSetAt S j hj w))
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hdiff : ∀ y, (y ∈ S' ↔ y ∈ S) ∨ seeds₀.nodeAt ℓ₀ hℓ₀ y = u₀)
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (seeds₀.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (seeds₀.primSetAt S' j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀)))
    {k : ℕ} (hk : k ≤ P.depth) (v : Fin (P.numNodes k)) (hnot : ¬ P.InSubtree ℓ₀ u₀ k v) :
    P.IsGoodNodeSeed k (seeds₀.seed k hk v) (seeds₀.primSetAt S' k hk v) := by
  by_cases hanc : ∃ hlt : k < ℓ₀, v = P.ancestorAt hlt.le u₀
  · obtain ⟨hlt, rfl⟩ := hanc
    exact hbelow k hlt
  · have hact : seeds₀.activeAt S' k hk v = seeds₀.activeAt S k hk v :=
      seeds₀.activeAt_eq_of_off_subtree_diff hℓ₀ hdiff hk v hnot fun hlt he => hanc ⟨hlt, he⟩
    dsimp only [TreeSchedule.SeedAssignment.primSetAt]
    rw [hact]
    exact hpre k hk v

private abbrev OffTrunc {P : TreeSchedule} (ℓ₀ : ℕ) (u₀ : Fin (P.numNodes ℓ₀))
    (seeds₀ : P.SeedAssignment) (L : ℕ) (ts : P.TruncSeeds L) : Prop :=
  ∀ (i : ℕ) (hi : i < L) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
    ¬ P.InSubtree ℓ₀ u₀ i v → ts.seed i hi hid v = seeds₀.seed i hid v

open Classical in
/-- Exact prefix density of `stepIdealTrunc L hL S' (truncOfSeeds L seeds₀)` for any `ℓ₀ ≤ depth`
when `(ℓ₀, u₀)` is bad on `S'` and every node outside `InSubtree ℓ₀ u₀` is good on `S'`. -/
theorem evalWith_stepIdealTrunc_subtree_apply {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S' : Finset (Fin P.paddedUniv)) (seeds₀ : P.SeedAssignment)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hbad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds₀.seed ℓ₀ hℓ₀ u₀) (seeds₀.primSetAt S' ℓ₀ hℓ₀ u₀))
    (hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v →
        P.IsGoodNodeSeed j (seeds₀.seed j hj v) (seeds₀.primSetAt S' j hj v)) :
    ∀ (L : ℕ) (hL : L ≤ P.depth + 1) (ts : P.TruncSeeds L)
      (mask : 0 < L → Fin (P.numNodes (L - 1)) → Bool),
      evalWith (P.goodSeedLaw hcr) (P.stepIdealTrunc L hL S' (P.truncOfSeeds L seeds₀)) ⟨ts, mask⟩ =
        if mask = (fun _ v => decide (P.InSubtree ℓ₀ u₀ (L - 1) v)) ∧
            ∀ (i : ℕ) (hi : i < L) (hid : i ≤ P.depth) (v : Fin (P.numNodes i)),
              ¬ P.InSubtree ℓ₀ u₀ i v → ts.seed i hi hid v = seeds₀.seed i hid v then
          ∏ i ∈ Finset.range L,
            ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes i) => P.InSubtree ℓ₀ u₀ i v),
              if hi : i ≤ P.depth then
                evalWith (P.goodSeedLaw hcr)
                  (P.queryGoodOrArb i hi (ts.toFull.primSetAt S' i hi v))
                  (ts.toFull.seed i hi v)
              else 1
        else 0
  | 0, _, ts, mask => by
    dsimp only [TreeSchedule.stepIdealTrunc]
    rw [evalWith_pure, PMF.pure_apply, Finset.range_zero, Finset.prod_empty]
    rw [ite_eq_left (TreeSchedule.StepTruncResult.ext (TreeSchedule.TruncSeeds.ext
      (funext fun _ => funext fun h => by omega)) (funext fun h => by omega)), ite_eq_left]
    exact ⟨funext fun h => by omega, fun _ hi => by omega⟩
  | m + 1, hL, ts, mask => by
    have hm : m ≤ P.depth := Nat.le_of_succ_le_succ hL
    let reh_m := fun (_ : 0 < m) w => decide (P.InSubtree ℓ₀ u₀ (m - 1) w)
    have hih := evalWith_stepIdealTrunc_subtree_apply hcr S' seeds₀ hℓ₀ u₀ hbad hoff m
      (Nat.le_of_succ_le hL)
    have htr : (P.truncOfSeeds (m + 1) seeds₀).restrict = P.truncOfSeeds m seeds₀ := rfl
    dsimp only [TreeSchedule.stepIdealTrunc]
    rw [htr, evalWith_bind, PMF.bind_apply,
      tsum_eq_single ⟨ts.restrict, reh_m⟩ fun ⟨rs, rm⟩ hne => by
        by_cases hm_eq : rm = reh_m
        · rw [evalWith_pi_map_step_apply _ hm _ _ _ ts mask,
            ite_eq_right fun h => hne (TreeSchedule.StepTruncResult.ext h.2.symm hm_eq), mul_zero]
        · rw [hih rs rm, ite_eq_right fun h => hm_eq h.1, zero_mul]]
    have hih0 := hih ts.restrict reh_m
    by_cases hprev_z : evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc m (Nat.le_of_succ_le hL) S' (P.truncOfSeeds m seeds₀))
        ⟨ts.restrict, reh_m⟩ = 0
    · rw [hprev_z, zero_mul, eq_comm]
      split_ifs with hcm1
      · rw [hih0, ite_eq_left ⟨rfl, fun i hi => hcm1.2 i (Nat.lt_succ_of_lt hi)⟩] at hprev_z
        rw [Finset.prod_range_succ, ← prod_queryGoodOrArb_restrict_eq hcr S' _ hm ts, hprev_z,
          zero_mul]
      · rfl
    · have hoff_m : OffTrunc ℓ₀ u₀ seeds₀ m ts.restrict := Classical.byContradiction fun hno =>
        hprev_z (hih0.trans (ite_eq_right fun h => hno h.2))
      rw [hih0, ite_eq_left ⟨rfl, hoff_m⟩, evalWith_pi_map_step_apply _ hm _ _ _ ts mask]
      simp only [TreeSchedule.stepIdealTrunc_need_eq hℓ₀ hbad hoff hm
        (P.truncOfSeeds (m + 1) seeds₀) (fun _ _ _ _ => rfl)
        (mem_support_of_mem_support_evalWith hprev_z) (fun _ _ => rfl), decide_eq_true_eq]
      by_cases hmask : mask = fun _ v => decide (P.InSubtree ℓ₀ u₀ m v)
      · rw [ite_eq_left ⟨hmask, trivial⟩]
        by_cases hlast : ∀ v : Fin (P.numNodes m), ¬ P.InSubtree ℓ₀ u₀ m v →
            ts.lastRow hm v = (P.truncOfSeeds (m + 1) seeds₀).lastRow hm v
        · rw [ite_eq_left ⟨hmask, fun i hi hid v hn => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hoff_m i hlt hid v hn
              · exact hlast v hn⟩, Finset.prod_range_succ,
            ← prod_queryGoodOrArb_restrict_eq hcr S' _ hm ts,
            ← Finset.prod_subset (Finset.filter_subset
                (fun v : Fin (P.numNodes m) => P.InSubtree ℓ₀ u₀ m v) Finset.univ)
              fun v _ hnv => by
              have hn := fun hs => hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs⟩)
              rw [ite_eq_right hn, evalWith_pure, PMF.pure_apply, ite_eq_left (hlast v hn)]]
          exact congrArg (_ * ·) (Finset.prod_congr rfl fun v hv => by
            rw [dite_eq_left hm, ite_eq_left (Finset.mem_filter.mp hv).2,
              ts.primSetAt_restrict_eq S' le_rfl hm v, ts.toFull_seed (Nat.lt_succ_self m) hm v,
              TreeSchedule.TruncSeeds.lastRow])
        · obtain ⟨v, hnv⟩ := not_forall.mp hlast
          obtain ⟨hn, hne⟩ := Classical.not_imp.mp hnv
          rw [ite_eq_right fun h => hne (h.2 m (Nat.lt_succ_self m) hm v hn),
            Finset.prod_eq_zero (Finset.mem_univ v) (by
              rw [ite_eq_right hn, evalWith_pure, PMF.pure_apply, ite_eq_right hne]), mul_zero]
      · rw [ite_eq_right fun h => hmask h.1, ite_eq_right fun h => hmask h.1, mul_zero]

open Classical in
/-- Full-depth pointwise density equivalence between `stepIdealTrunc` and `subtreeSeedDensity` for
any `ℓ₀ ≤ depth` when `(ℓ₀, u₀)` is bad on `S'` and all nodes outside `InSubtree ℓ₀ u₀` are good. -/
theorem evalWith_stepIdealTrunc_toFull_apply {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S' : Finset (Fin P.paddedUniv)) (seeds₀ : P.SeedAssignment)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hbad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds₀.seed ℓ₀ hℓ₀ u₀) (seeds₀.primSetAt S' ℓ₀ hℓ₀ u₀))
    (hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v →
        P.IsGoodNodeSeed j (seeds₀.seed j hj v) (seeds₀.primSetAt S' j hj v))
    (g : P.SeedAssignment) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc (P.depth + 1) le_rfl S' (P.truncOfSeeds (P.depth + 1) seeds₀) >>=
          fun res => pure res.seeds.toFull) g =
      subtreeSeedDensity P hcr S' ℓ₀ u₀ seeds₀ g := by
  have hgen := evalWith_stepIdealTrunc_subtree_apply hcr S' seeds₀ hℓ₀ u₀ hbad hoff
    (P.depth + 1) le_rfl
  rw [Cslib.OracleComp.evalWith_bind, PMF.bind_apply,
    tsum_eq_single ⟨P.truncOfSeeds (P.depth + 1) g, fun _ v => decide (P.InSubtree ℓ₀ u₀ P.depth v)⟩
      fun res hne => by
        by_cases hm : res.rehashed = fun _ v => decide (P.InSubtree ℓ₀ u₀ P.depth v)
        · have hne1 : res.seeds.toFull ≠ g := fun he =>
            hne (TreeSchedule.StepTruncResult.ext
              (by rw [← he, TreeSchedule.truncOfSeeds_toFull]) hm)
          rw [Cslib.OracleComp.evalWith_pure, PMF.pure_apply, ite_eq_right hne1.symm, mul_zero]
        · rw [hgen res.seeds res.rehashed, ite_eq_right (fun hc => hm hc.1), zero_mul],
    hgen _ _, Cslib.OracleComp.evalWith_pure, PMF.pure_apply,
    ite_eq_left (TreeSchedule.toFull_truncOfSeeds g).symm, mul_one]
  dsimp only [subtreeSeedDensity, partialSubtreeDensity]
  by_cases hoff_g : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ (j < P.depth + 1 ∧ P.InSubtree ℓ₀ u₀ j v) → g.seed j hj v = seeds₀.seed j hj v
  · rw [ite_eq_left hoff_g,
      ite_eq_left ⟨rfl, fun i _ hid v hn => hoff_g i hid v fun ⟨_, hs⟩ => hn hs⟩,
      ← Finset.prod_subset (Finset.subset_iff.mpr fun i hi =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)]
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
      by_cases hi : i ≤ P.depth
      · rw [dite_eq_left hi, dite_eq_left hi, TreeSchedule.toFull_truncOfSeeds]
      · rw [dite_eq_right hi, dite_eq_right hi]
    · intro i hi hni
      have hlt : i < ℓ₀ := by
        have := Finset.mem_range.mp hi
        by_contra hge
        exact hni (Finset.mem_Ico.mpr ⟨by omega, this⟩)
      rw [show (Finset.univ.filter fun v : Fin (P.numNodes i) => P.InSubtree ℓ₀ u₀ i v) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun v _ ⟨hle, _⟩ => by omega, Finset.prod_empty]
  · rw [ite_eq_right hoff_g, ite_eq_right fun hc => hoff_g fun j hj v hn =>
      hc.2 j (Nat.lt_succ_of_le hj) hj v fun hs => hn ⟨Nat.lt_succ_of_le hj, hs⟩]

open Classical in
/-- When root `(0, 0)` is bad on `S'`, `stepIdealTrunc` resamples the entire forest identically to
`initIdealTrunc` on `S'`. -/
theorem stepIdealTrunc_toFull_eq_initIdealTrunc_of_root_bad {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S' : Finset (Fin P.paddedUniv)) (seeds₀ : P.SeedAssignment)
    (hbad0 : ¬ P.IsGoodNodeSeed 0 (seeds₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      (primSetZero P S')) :
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc (P.depth + 1) le_rfl S' (P.truncOfSeeds (P.depth + 1) seeds₀) >>=
          fun res => pure res.seeds.toFull) =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl S' >>= fun ts => pure ts.toFull) := by
  let u₀ : Fin (P.numNodes 0) := ⟨0, P.numNodes_pos 0⟩
  have hin0 : ∀ j v, P.InSubtree 0 u₀ j v := fun j _ => ⟨Nat.zero_le j, Subsingleton.elim _ _⟩
  ext g
  rw [evalWith_stepIdealTrunc_toFull_apply hcr S' seeds₀ (Nat.zero_le _) u₀
      (by rwa [primSetAt_zero]) (fun j _ v hn => absurd (hin0 j v) hn) g,
    evalWith_initIdealTrunc_toFull_apply hcr S' g]
  dsimp only [subtreeSeedDensity, partialSubtreeDensity]
  rw [ite_eq_left (fun j hj v hn => absurd ⟨Nat.lt_succ_of_le hj, hin0 j v⟩ hn),
    Nat.Ico_zero_eq_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.filter_true_of_mem fun v _ => hin0 j v]

open Classical in
/-- **Localized subtree-resample distribution identity (`0 ≤ ℓ₀ ≤ depth`)**: when `seeds₀` is good
on `st.preSet`, `(ℓ₀, u₀)` (`u₀ = seeds₀.nodeAt ℓ₀ hℓ₀ st.key`) is the first bad node on
`st.postSet`, and `μ` has density `subtreeSeedDensity P hcr st.postSet ℓ₀ u₀ seeds₀`, `μ` equals
`evalWith (P.goodSeedLaw hcr) (P.stepIdealTrunc (P.depth + 1) le_rfl st.postSet
(P.truncOfSeeds (P.depth + 1) seeds₀) >>= fun res => pure res.seeds.toFull)`. -/
theorem eq_evalWith_stepIdealTrunc_of_subtreeSeedDensity {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (st : P.PaddedStep) (seeds₀ : P.SeedAssignment)
    (hpre : seeds₀.AllGoodSeeds st.preSet)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth)
    (hu₀_bad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds₀.seed ℓ₀ hℓ₀ (seeds₀.nodeAt ℓ₀ hℓ₀ st.key))
      (seeds₀.primSetAt st.postSet ℓ₀ hℓ₀ (seeds₀.nodeAt ℓ₀ hℓ₀ st.key)))
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j
        (seeds₀.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le (seeds₀.nodeAt ℓ₀ hℓ₀ st.key)))
        (seeds₀.primSetAt st.postSet j (hj.le.trans hℓ₀)
          (P.ancestorAt hj.le (seeds₀.nodeAt ℓ₀ hℓ₀ st.key))))
    {μ : PMF P.SeedAssignment}
    (hμ : ∀ g,
      μ g = subtreeSeedDensity P hcr st.postSet ℓ₀ (seeds₀.nodeAt ℓ₀ hℓ₀ st.key) seeds₀ g) :
    μ = Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.stepIdealTrunc (P.depth + 1) le_rfl st.postSet (P.truncOfSeeds (P.depth + 1) seeds₀) >>=
        fun res => pure res.seeds.toFull) := by
  ext g
  rw [hμ g, evalWith_stepIdealTrunc_toFull_apply hcr st.postSet seeds₀ hℓ₀ _ hu₀_bad
    (fun j hj v hn => isGoodNodeSeed_off_subtree hpre.2 hℓ₀ _
      (fun y => (st.diff_key y).imp_right fun hy => hy ▸ rfl) hbelow hj v hn) g]

open Classical in
private theorem prod_filter_inSubtree_one {P : TreeSchedule} {j : ℕ} (hj1 : 1 ≤ j)
    (f : Fin (P.numNodes j) → ℝ≥0∞) :
    (∏ u : Fin (P.numNodes 1),
      ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 u j v), f v) =
    ∏ v : Fin (P.numNodes j), f v := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := P.ancestorAt hj1) (fun _ _ => Finset.mem_univ _) f]
  exact Finset.prod_congr rfl fun u _ =>
    Finset.prod_congr (Finset.filter_congr fun v _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj1, h⟩⟩)
      fun _ _ => rfl

private abbrev OffFrom {P : TreeSchedule} (seeds_init : P.SeedAssignment) (k : ℕ)
    (x : P.SeedAssignment) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hj1 : 1 ≤ j),
    k ≤ (P.ancestorAt hj1 v).val → x.seed j hj v = seeds_init.seed j hj v

open Classical in
private noncomputable def rootSubtreePref {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (seeds_init : P.SeedAssignment)
    (k : ℕ) (x : P.SeedAssignment) : ℝ≥0∞ :=
  if OffFrom seeds_init k x then
    evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P S))
        (x.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩) *
      ∏ u ∈ Finset.univ.filter (fun u : Fin (P.numNodes 1) => u.val < k),
        ∏ j ∈ Finset.Ico 1 (P.depth + 1),
          ∏ v ∈ Finset.univ.filter (fun v : Fin (P.numNodes j) => P.InSubtree 1 u j v),
            if hj : j ≤ P.depth then
              evalWith (P.goodSeedLaw hcr)
                (P.queryGoodOrArb j hj (x.primSetAt S j hj v)) (x.seed j hj v)
            else 1
  else 0

open Classical in
private theorem foldRootSubtrees_pref {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (seeds_init : P.SeedAssignment)
    {μ₀ : PMF P.SeedAssignment}
    (hμ₀ : ∀ x : P.SeedAssignment, μ₀ x = rootSubtreePref hcr S seeds_init 0 x)
    (kern : ℕ → P.SeedAssignment → PMF P.SeedAssignment)
    (hkern : ∀ (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1) (s g : P.SeedAssignment),
      kern u₁ s g = subtreeSeedDensity P hcr S 1 ⟨u₁, hu₁⟩ s g) :
    ∀ k ≤ P.numNodes 1, ∀ x : P.SeedAssignment,
      (μ₀.bind (foldStepPMF kern 0 k)) x = rootSubtreePref hcr S seeds_init k x
  | 0, _, x => (congrArg (fun p : PMF _ => p x) (PMF.bind_pure μ₀)).trans (hμ₀ x)
  | k + 1, hk1, x => by
    let uk : Fin (P.numNodes 1) := ⟨k, hk1⟩
    let s_cand : P.SeedAssignment := ⟨fun j hj v =>
      if P.InSubtree 1 uk j v then seeds_init.seed j hj v else x.seed j hj v⟩
    have hih := foldRootSubtrees_pref hcr S seeds_init hμ₀ kern hkern k (Nat.le_of_succ_le hk1)
    rw [show foldStepPMF kern 0 (k + 1) = fun s₀ => (foldStepPMF kern 0 k s₀).bind (kern k) from
        funext fun s₀ => by simpa only [zero_add] using foldStepPMF_succ_right kern 0 k s₀,
      ← PMF.bind_bind,
      Cslib.Probability.PMF.bind_apply_eq_of_unique _ (a₀ := s_cand) fun s hs_supp hs_ne => by
        have h1 : OffFrom seeds_init k s := Classical.byContradiction fun hno =>
          hs_supp ((hih s).trans (ite_eq_right hno))
        rw [hkern k hk1 s x]
        dsimp only [subtreeSeedDensity, partialSubtreeDensity]
        refine ite_eq_right fun h2 => hs_ne ?_
        ext j hj v
        by_cases hs : P.InSubtree 1 uk j v
        · exact (h1 j hj v hs.1 (by rw [hs.2])).trans (ite_eq_left hs).symm
        · exact (h2 j hj v fun ⟨_, h⟩ => hs h).symm.trans (ite_eq_right hs).symm,
      hih s_cand, hkern k hk1 s_cand x]
    dsimp only [rootSubtreePref, subtreeSeedDensity, partialSubtreeDensity]
    have hoff_iff : OffFrom seeds_init k s_cand ↔ OffFrom seeds_init (k + 1) x :=
      ⟨fun h j hj v hj1 hge =>
        (ite_eq_right fun ⟨_, heq⟩ => Nat.ne_of_gt hge (congrArg Fin.val heq) :
          s_cand.seed j hj v = x.seed j hj v).symm.trans (h j hj v hj1 (Nat.le_of_succ_le hge)),
       fun h j hj v hj1 hge => by
        by_cases hsub : P.InSubtree 1 uk j v
        · exact ite_eq_left hsub
        · exact (ite_eq_right hsub).trans (h j hj v hj1
            (Nat.lt_of_le_of_ne hge fun he => hsub ⟨hj1, Fin.ext he.symm⟩))⟩
    by_cases hoff_next : OffFrom seeds_init (k + 1) x
    · have hfil : Finset.univ.filter (fun u : Fin (P.numNodes 1) => u.val < k + 1) =
          insert uk (Finset.univ.filter fun u : Fin (P.numNodes 1) => u.val < k) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, uk]
        omega
      rw [ite_eq_left (hoff_iff.mpr hoff_next), ite_eq_left hoff_next,
        ite_eq_left fun j hj v hnot =>
          (ite_eq_right fun hs => hnot ⟨Nat.lt_succ_of_le hj, hs⟩ : s_cand.seed j hj v = _).symm,
        show s_cand.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
            x.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ from
          ite_eq_right (t := seeds_init.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
            fun (h : P.InSubtree 1 uk 0 ⟨0, P.numNodes_pos 0⟩) => Nat.not_succ_le_zero 0 h.1,
        hfil, Finset.prod_insert (s := Finset.univ.filter fun u : Fin (P.numNodes 1) => u.val < k)
          (a := uk) (Finset.mem_filter.not.mpr fun h => Nat.lt_irrefl k h.2),
        mul_assoc, mul_comm (∏ u ∈ _, _)]
      refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun u hu =>
        Finset.prod_congr rfl fun j hj_mem => Finset.prod_congr rfl fun v hv => ?_))
      have hj : j ≤ P.depth := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj_mem).2
      have hne_anc : (P.ancestorAt (Finset.mem_filter.mp hv).2.1 v).val ≠ k :=
        Nat.ne_of_lt ((congrArg Fin.val (Finset.mem_filter.mp hv).2.2).trans_lt
          (Finset.mem_filter.mp hu).2)
      rw [dite_eq_left hj, dite_eq_left hj,
        show s_cand.seed j hj v = x.seed j hj v from
          ite_eq_right fun ⟨_, heq⟩ => hne_anc (congrArg Fin.val heq),
        TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S hj v fun m hm =>
          ite_eq_right fun ⟨h1m, ha⟩ => hne_anc (congrArg Fin.val
            ((P.ancestorAt_trans h1m hm.le v).symm.trans ha))]
    · rw [ite_eq_right (mt hoff_iff.mp hoff_next), ite_eq_right hoff_next, zero_mul]

open Classical in
/-- **Full-forest root-by-root folding identity (`InitOps` and `GlobalRehash`)**: sampling `seed 0`
from `queryGoodOrArb 0 _ (primSetZero P S)` and sequentially resampling each level-`1` root subtree
`u₁ = 0 .. P.numNodes 1 - 1` via `subtreeSeedDensity P hcr S 1 ⟨u₁, _⟩` yields the exact joint
distribution `evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc (depth + 1) le_rfl S >>=
pure ∘ toFull)`. -/
theorem foldRootSubtrees_eq_initIdealTrunc {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (S : Finset (Fin P.paddedUniv))
    (seeds_init : P.SeedAssignment)
    {μ₀ : PMF P.SeedAssignment}
    (hμ₀ : μ₀ = (evalWith (P.goodSeedLaw hcr)
      (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P S))).map
      fun g0 => replaceSeedRow seeds_init 0 fun _ => g0)
    (stepKernel : ℕ → P.SeedAssignment → PMF P.SeedAssignment)
    (hkern : ∀ (u₁ : ℕ) (hu₁ : u₁ < P.numNodes 1) (s g : P.SeedAssignment),
      stepKernel u₁ s g = subtreeSeedDensity P hcr S 1 ⟨u₁, hu₁⟩ s g) :
    μ₀.bind (foldStepPMF stepKernel 0 (P.numNodes 1)) =
      evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl S >>= fun ts => pure ts.toFull) := by
  have hμ₀_app : ∀ x : P.SeedAssignment, μ₀ x = rootSubtreePref hcr S seeds_init 0 x := fun x => by
    rw [hμ₀]
    dsimp only [rootSubtreePref]
    rw [Finset.filter_false_of_mem (fun _ _ => Nat.not_lt_zero _), Finset.prod_empty, mul_one]
    by_cases hoff : OffFrom seeds_init 0 x
    · have hrep := fun a => replaceSeedRow_ext_iff (g := x) (s := seeds_init) (Nat.zero_le _)
        (fun i hi v hi0 => hoff i hi v (Nat.pos_of_ne_zero hi0) (Nat.zero_le _)) (fun _ => a)
      rw [ite_eq_left hoff]
      exact Cslib.Probability.PMF.map_apply_eq_of_unique _
        ((hrep _).mpr (funext fun v =>
          congrArg (x.seed 0 (Nat.zero_le _)) (Subsingleton.elim _ v))).symm
        fun a _ he => congrFun ((hrep a).mp he.symm) ⟨0, P.numNodes_pos 0⟩
    · rw [ite_eq_right hoff]
      exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun a _ he =>
        hoff fun j hj v hj1 _ => by rw [← he, replaceSeedRow_seed_of_ne _ hj (by omega)]
  ext g
  rw [foldRootSubtrees_pref hcr S seeds_init hμ₀_app stepKernel hkern (P.numNodes 1) le_rfl g,
    evalWith_initIdealTrunc_toFull_apply hcr S g]
  dsimp only [rootSubtreePref]
  rw [ite_eq_left (fun _ _ v hj1 hge => absurd hge (not_le.mpr (P.ancestorAt hj1 v).isLt) :
      OffFrom seeds_init (P.numNodes 1) g),
    Finset.filter_true_of_mem fun u _ => u.isLt, Finset.prod_comm,
    Finset.prod_congr rfl fun j hj => prod_filter_inSubtree_one (Finset.mem_Ico.mp hj).1 _,
    ← Finset.prod_range_mul_prod_Ico _ (Nat.succ_le_succ (Nat.zero_le P.depth)),
    Finset.prod_range_one, Fintype.prod_subsingleton _ ⟨0, P.numNodes_pos 0⟩,
    dite_eq_left (Nat.zero_le _), primSetAt_zero]

/-! ## Section 5: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1)
      (hcr : (canonicalSchedule h).ConcentrationReady)
      (seeds₀ : (canonicalSchedule h).SeedAssignment),
      let P := canonicalSchedule h
      let S₀ := P.paddedDom P.initPaddedDict
      U ≤ 2 ^ w ∧
      (P.nLow 0 ≤ S₀.card ∧ S₀.card ≤ P.nHigh 0) ∧
      (∀ q : Fin (P.quotUniv 1), q.val < 2 ^ descFieldBits P ∧ Fits w q.val) ∧
      sliceCut (fun _ : Fin 2 => 0) 1 = 2 ∧
      (spliceSlicePerm (len := 4) 1 2 (by decide) (Equiv.swap 0 1) ⟨1, by decide⟩).val = 2 ∧
      spliceSlicePerm (len := 4) 1 2 (by decide) (Equiv.swap 0 1) ⟨0, by decide⟩ =
        ⟨0, by decide⟩ ∧
      partialSubtreeDensity P hcr S₀ 1 ⟨0, P.numNodes_pos 1⟩ 1 seeds₀ seeds₀ = 1 ∧
      evalWith (P.goodSeedLaw hcr)
          (P.initIdealTrunc (P.depth + 1) le_rfl S₀ >>= fun ts => pure ts.toFull) seeds₀ =
        ∏ j ∈ Finset.range (P.depth + 1),
          ∏ v : Fin (P.numNodes j),
            if hj : j ≤ P.depth then
              evalWith (P.goodSeedLaw hcr)
                (P.queryGoodOrArb j hj (seeds₀.primSetAt S₀ j hj v)) (seeds₀.seed j hj v)
            else 1 := by
  let L := thresholdLogN 1 1
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (Nat.pow_mul 2 L 2).symm.trans
      ((congrArg (2 ^ ·) (Nat.mul_comm L 2)).trans (pow_one (2 ^ (2 * L))).symm)
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  let seeds₀ : P.SeedAssignment := TreeSchedule.TruncSeeds.empty.toFull
  let S₀ := P.paddedDom P.initPaddedDict
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, hcr, seeds₀, le_rfl,
    ⟨P.matchesExternal_initPaddedDict.card_lo, P.matchesExternal_initPaddedDict.card_hi⟩,
    (canonical_quot_and_xR_bounds h le_rfl le_rfl (Nat.one_le_of_lt P.two_le_depth)).1,
    sliceCut_eq_len_of_all_lt fun _ => Nat.zero_lt_one, ?_, ?_, ?_,
    evalWith_initIdealTrunc_toFull_apply hcr S₀ seeds₀⟩
  · rw [spliceSlicePerm_apply_of_mem 1 2 (by decide) (Equiv.swap 0 1) ⟨by decide, by decide⟩]
    decide
  · exact spliceSlicePerm_apply_of_not_mem 1 2 (by decide) (Equiv.swap 0 1) (by decide)
  · rw [partialSubtreeDensity_base, PMF.pure_apply, ite_eq_left rfl]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
