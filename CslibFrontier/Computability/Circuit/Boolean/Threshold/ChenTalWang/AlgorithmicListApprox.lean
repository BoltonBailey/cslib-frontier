/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolyHashAlg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.CombinatorialLists
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.List.IterateFlatMap
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithmic low-degree list approximation step for `1hotSUM` (after Chen–Tal–Wang)

This module provides an **intermediate algorithmic step** toward `#16252`, implementing the
deterministic multi-tape Turing machine (`Turing.MultiTapeTM`) polynomial-collection builder and
subcube-advice procedure modeled after [Chen, Tal, Wang, Section 5.1, Lemma 5.1, pp. 12–15]
[ChenTalWang2026]; it is an intermediate library component feeding the CAPP estimator, not a
standalone registered cited endpoint:

1. **Polynomial-time parameter schedule and subcube advice** (`ctwK`, `ctwL`, `ctwR`, `ctwW`,
   `ctwSubcubeAdvice`): using a fixed rational exponent `p / q ∈ (0.99 ε, ε)`, computes the hash
   field multiplication table `fieldTable (ctwL n)` and the subcube advice vector `a(X, r)` in
   deterministic polynomial time on `MultiTapeTM` (`computableInPolyTime_ctwSubcubeAdvice`).
2. **Deterministic `O(2^(n^(1 - ε/6)))` collection builder** (`listApproxCollection`): runs a
   single `(K + 1) * (2 * w + 1)`-step `iterFlatMap` over tagged states to emit the entire
   polynomial collection `{P_{r, a}}` (`computableInO_listApproxCollection_box`,
   `eventually_collectionBox_le_two_pow`).
3. **Algorithmic list-approximation step** (`exists_algorithmic_oneHotSum_listApprox`): combines
   the `MultiTapeTM` runtime envelope, polynomial-time advice, seed/advice cardinality bounds,
   degree bound `≤ n^(1 - ε/6)`, and error bound `≤ 2^(-n^(ε/500))` on the emitted collection
   slices for every subcube of dimension `≤ n^(2 - ε/2)`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.ctwK`, `.ctwL`, `.ctwR`, `.ctwW`: `MultiTapeTM`-computable
  parameter schedule for rational exponent `p / q` (`ctwR` and `ctwW` are defined via `⌈n^(p/q)⌉₊`
  and certified in polynomial time via `unary_ceil_rpow` rather than Lean-executable).
* `Cslib.Circuits.Boolean.ChenTalWang.ctwSubcubeAdvice`: polynomial-time subcube advice `a(X, r)`.
* `Cslib.Circuits.Boolean.ChenTalWang.listApproxCollection`, `.encListApproxCollection`,
  `.collectionBoxN`: full collection builder, its binary encoding, and its box-size envelope.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_ctwSubcubeAdvice`: deterministic
  polynomial-time advice computation on `MultiTapeTM`.
* `Cslib.Circuits.Boolean.ChenTalWang.filter_listApproxCollection_eq`: exact agreement of each
  tagged slice of `listApproxCollection` with `listApproxPolyFor`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_listApproxCollection_box`: deterministic
  `MultiTapeTM` `linearPolyBox` certificate for `listApproxCollection`.
* `Cslib.Circuits.Boolean.ChenTalWang.eventually_ctwRW_bounds`: eventual two-sided growth bounds
  for `ctwR` and `ctwW`.
* `Cslib.Circuits.Boolean.ChenTalWang.eventually_collectionBox_le_two_pow`: eventual
  `2 ^ (n ^ (1 - ε / 6))` runtime upper bound for `collectionBoxN`.
* `Cslib.Circuits.Boolean.ChenTalWang.eventually_ctwSubcube_error_le`: eventual
  `2 ^ (-n ^ (ε / 500))` pointwise subcube failure-fraction bound for `listApproxPolyFor` with
  `ctwSubcubeAdvice`.
* `Cslib.Circuits.Boolean.ChenTalWang.exists_algorithmic_oneHotSum_listApprox`: intermediate
  algorithmic list-approximation step for `1hotSUM` after [ChenTalWang2026].

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Filter Cslib Cslib.BitString Cslib.BitString.PartialAssignment
open Cslib.BinaryField Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Computable parameter schedule and polynomial-time subcube advice -/

/-- Layer count `K(n) = 2 (⌊log₂ n⌋ + 1)` in the parameter schedule after [ChenTalWang2026]
(Section 5.1). -/
@[expose] def ctwK (n : ℕ) : ℕ := 2 * (Nat.log 2 n + 1)

/-- Binary-field degree `L(n) = 3 (⌊log₂ n⌋ + 1)` (`|F| = 2^L ≤ 8 n^3`). -/
@[expose] def ctwL (n : ℕ) : ℕ := 3 * (Nat.log 2 n + 1)

/-- Independence parameter `r(n) = max 1 ⌈n^(p / (200 q))⌉₊` for fixed rational `p / q`
(`MultiTapeTM`-computable in unary via `unary_ceil_rpow`). -/
@[expose] noncomputable def ctwR (p q n : ℕ) : ℕ := max 1 ⌈(n : ℝ) ^ ((p : ℝ) / (200 * q))⌉₊

/-- Half-window width `w(n) = max 3 (n / max 1 ⌈n^(p / (5 q))⌉₊)` (`≈ n^(1 - p/(5q))`,
`MultiTapeTM`-computable in unary via `unary_ceil_rpow`). -/
@[expose] noncomputable def ctwW (p q n : ℕ) : ℕ :=
  max 3 (n / max 1 ⌈(n : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊)

private theorem computableInPolyTime_ctwParams (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime ctwK encUnary encUnary ∧
    ComputableInPolyTime ctwL encUnary encUnary ∧
    ComputableInPolyTime (ctwR p q) encUnary encUnary ∧
    ComputableInPolyTime (ctwW p q) encUnary encUnary := by
  have hceil : ∀ k : ℕ, k ≠ 0 →
      ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / ((k : ℝ) * q))⌉₊)
        encUnary encUnary := fun k hk =>
    (unary_ceil_rpow p (k * q) (Nat.mul_ne_zero hk hq)).of_enc_eq fun _ => by
      congr 1; push_cast; rfl
  refine ⟨by unfold ctwK; polytime, by unfold ctwL; polytime, ?_, ?_⟩
  · have _ : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / (200 * q))⌉₊)
        encUnary encUnary := by simpa using hceil 200 (by decide)
    unfold ctwR
    polytime
  · have _ : ComputableInPolyTime (fun n : ℕ => ⌈(n : ℝ) ^ ((p : ℝ) / (5 * q))⌉₊)
        encUnary encUnary := by simpa using hceil 5 (by decide)
    unfold ctwW
    polytime

/-- Polynomial-time computability of `fieldTable (ctwL n)` in unary `n`. -/
theorem computableInPolyTime_ctwFieldTable :
    ComputableInPolyTime (fun n : ℕ => fieldTable (ctwL n)) encUnary encTable := by
  refine computableInPolyTime_fieldTable
    (computableInPolyTime_ctwParams 1 1 one_ne_zero).2.1
    (PolyBounded.mono (v := fun n => 8 * (n + 1) ^ 3) (by growth_poly) fun n => ?_)
  rw [ctwL, Nat.mul_comm, pow_mul]
  have hlt : 2 ^ (Nat.log 2 n + 1) ≤ 2 * (n + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · rw [pow_succ]
      have := Nat.pow_log_le_self 2 hn.ne'
      omega
  exact (Nat.pow_le_pow_left hlt 3).trans_eq (by ring)

/-- Compositional polynomial-time certificate for `ctwK`. -/
@[fun_prop]
theorem computableInPolyTime_ctwK' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => ctwK (f x)) encIn encUnary :=
  (computableInPolyTime_ctwParams 1 1 one_ne_zero).1.comp hf

/-- Compositional polynomial-time certificate for `ctwL`. -/
@[fun_prop]
theorem computableInPolyTime_ctwL' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => ctwL (f x)) encIn encUnary :=
  (computableInPolyTime_ctwParams 1 1 one_ne_zero).2.1.comp hf

/-- Compositional polynomial-time certificate for `ctwR`. -/
@[fun_prop]
theorem computableInPolyTime_ctwR' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    {p q : ℕ} (hq : q ≠ 0) (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => ctwR p q (f x)) encIn encUnary :=
  (computableInPolyTime_ctwParams p q hq).2.2.1.comp hf

/-- Compositional polynomial-time certificate for `ctwW`. -/
@[fun_prop]
theorem computableInPolyTime_ctwW' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    {p q : ℕ} (hq : q ≠ 0) (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => ctwW p q (f x)) encIn encUnary :=
  (computableInPolyTime_ctwParams p q hq).2.2.2.comp hf

/-- Compositional polynomial-time certificate for `fieldTable ∘ ctwL`. -/
@[fun_prop]
theorem computableInPolyTime_ctwFieldTable' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => fieldTable (ctwL (f x))) encIn encTable :=
  computableInPolyTime_ctwFieldTable.comp hf

/-- Polynomial-time subcube advice `a(X, r)` (after [ChenTalWang2026], Section 5.1, Lemma 5.1):
given unary `n`, concise subcube description `ρ ∈ {0, 1, ⋆}^m`, and seed `seed`, computes the
advice code vector. -/
@[expose] noncomputable def ctwSubcubeAdvice (p q n : ℕ) (ρ : List (Option Bool))
    (seed : List Bool) : List ℕ :=
  subcubeAdviceCode (ctwL n) (ctwR p q n) (ctwK n) (fieldTable (ctwL n)) ρ seed

/-- `ctwSubcubeAdvice p q` is deterministic polynomial-time computable on `MultiTapeTM`. -/
theorem computableInPolyTime_ctwSubcubeAdvice (p q : ℕ) (hq : q ≠ 0) :
    ComputableInPolyTime (fun x : ℕ × (List (Option Bool) × List Bool) =>
        ctwSubcubeAdvice p q x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits))
      (encList encNat) :=
  computableInPolyTime_subcubeAdviceCode.comp (by
    polytime : ComputableInPolyTime
      (fun x : ℕ × (List (Option Bool) × List Bool) =>
        SubcubeAdviceInput.mk (ctwL x.1) (ctwR p q x.1) (ctwK x.1) (fieldTable (ctwL x.1))
          x.2.1 x.2.2)
      (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits))
      encSubcubeAdviceInput)

/-! ### 2. Full tagged collection builder and exact slice recovery -/

private structure CollectionBuildState where
  seed : List Bool
  advCode : List ℕ
  inner : LayerBuildState
  deriving DecidableEq

private instance : Inhabited CollectionBuildState := ⟨⟨[], [], default⟩⟩

private enc_structure encCollectionBuildState : CollectionBuildState where
  seed : encBits, advCode : (encList encNat), inner : encLayerBuildState

attribute [local fun_prop] encCollectionBuildState_seed_polyTime
  encCollectionBuildState_advCode_polyTime encCollectionBuildState_inner_polyTime
  encCollectionBuildState_mk_polyTime

private def collectionBuildStep (st : CollectionBuildState) : List CollectionBuildState :=
  (layerBuildStep st.inner).map fun nxt => ⟨st.seed, st.advCode, nxt⟩

private noncomputable def collectionInit (p q n m : ℕ) : List CollectionBuildState :=
  let L := ctwL n
  let K := ctwK n
  let r := ctwR p q n
  let w := ctwW p q n
  (allMasks (2 * r * L)).flatMap fun seed =>
    let layers := polyHashLayerList L r K m (fieldTable L) seed
    (allBaseTuples (K + 1) (4 * m + 1)).map fun adv =>
      ⟨seed, adv, ⟨⟨m, w, layers.reverse, (decodeAdviceList m adv).reverse⟩, 0, 0, 0, 0, [], []⟩⟩

/-- Full explicit list-approximation collection `{P_{r, a}}` for parameters `(p, q, n, m)`:
returns all tagged entries `((seed, advCode), (s, mon))`. -/
noncomputable def listApproxCollection (p q n m : ℕ) :
    List ((List Bool × List ℕ) × (ℕ × List ℕ)) :=
  let final := (fun M => M.flatMap collectionBuildStep)^[(ctwK n + 1) * (2 * ctwW p q n + 1)]
    (collectionInit p q n m)
  final.map fun st => ((st.seed, st.advCode), (st.inner.s, st.inner.mon))

/-- Binary encoding of the flat emitted collection `listApproxCollection`: a list of
`((seed, advice), (coord, monomial))` records. -/
abbrev encListApproxCollection :
    List ((List Bool × List ℕ) × (ℕ × List ℕ)) ↪ List Bool :=
  encList (encProd (encProd encBits (encList encNat)) (encProd encNat (encList encNat)))

/-- Total `iterFlatMap` stream-size envelope for `listApproxCollection p q x.1 x.2`. -/
@[expose] noncomputable def collectionBoxN (p q : ℕ) (x : ℕ × ℕ) : ℕ :=
  2 ^ (2 * ctwR p q x.1 * ctwL x.1) * (4 * x.2 + 1) ^ (ctwK x.1 + 1) *
    ((x.2 + 1) * (2 * ctwW p q x.1 + 1) * (x.2 + 1) ^ (2 * ctwW p q x.1)) ^ (ctwK x.1 + 1)

private theorem collectionBuildStep_iter_eq (k : ℕ) (M : List CollectionBuildState) :
    (fun N => N.flatMap collectionBuildStep)^[k] M =
      M.flatMap fun st => ((fun N => N.flatMap layerBuildStep)^[k] [st.inner]).map
        fun nxt => ⟨st.seed, st.advCode, nxt⟩ := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, List.flatMap_assoc]
    refine List.flatMap_congr fun st _ => ?_
    simp only [Function.iterate_succ_apply, collectionBuildStep, List.flatMap_map,
      List.flatMap_singleton]
    rw [ForMathlib.List.flatMap_iterate_eq_flatMap layerBuildStep k (layerBuildStep st.inner),
      List.map_flatMap]

/-- Filtering `listApproxCollection p q n m` to a valid `(seed, advCode)` recovers
`listApproxPolyFor` exactly. -/
theorem filter_listApproxCollection_eq (p q n m : ℕ) {seed : List Bool} {adv : List ℕ}
    (hseed : seed ∈ allMasks (2 * ctwR p q n * ctwL n))
    (hadv : adv ∈ allBaseTuples (ctwK n + 1) (4 * m + 1)) :
    (((listApproxCollection p q n m).filter fun e => decide (e.1 = (seed, adv))).map Prod.snd) =
      listApproxPolyFor (ctwL n) (ctwR p q n) (ctwK n) m (ctwW p q n) seed adv := by
  unfold listApproxCollection collectionInit listApproxPolyFor layerPolyTagged
  rw [collectionBuildStep_iter_eq, List.map_flatMap, List.flatMap_assoc]
  have hprod_nd := List.nodup_flatMap_map (nodup_allMasks (2 * ctwR p q n * ctwL n))
    (fun _ => nodup_allBaseTuples (ctwK n + 1) (4 * m + 1)) (f := Prod.mk)
    fun _ _ _ _ h => Prod.mk.inj h
  have hprod_mem : (seed, adv) ∈ (allMasks (2 * ctwR p q n * ctwL n)).flatMap fun s =>
      (allBaseTuples (ctwK n + 1) (4 * m + 1)).map fun a => (s, a) :=
    List.mem_flatMap.mpr ⟨seed, hseed, List.mem_map.mpr ⟨adv, hadv, rfl⟩⟩
  have hres := ForMathlib.List.filter_flatMap_tagged (seed, adv) _
    (fun sa : List Bool × List ℕ =>
      let layers := polyHashLayerList (ctwL n) (ctwR p q n) (ctwK n) m (fieldTable (ctwL n)) sa.1
      let ctx : LayerBuildCtx := ⟨m, ctwW p q n, layers.reverse, (decodeAdviceList m sa.2).reverse⟩
      ((fun M => M.flatMap layerBuildStep)^[(ctwK n + 1) * (2 * ctwW p q n + 1)]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]).map fun st => (st.s, st.mon))
    hprod_nd hprod_mem
  simpa only [List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, length_polyHashLayerList] using hres

/-! ### 3. Native `MultiTapeTM` `linearPolyBox` certificate for `listApproxCollection` -/

private structure SeedLayerSpec where
  m : ℕ
  w : ℕ
  seed : List Bool
  layers : List (List ℕ)
  deriving DecidableEq

private instance : Inhabited SeedLayerSpec := ⟨⟨0, 0, [], []⟩⟩

private enc_structure encSeedLayerSpec : SeedLayerSpec where
  m : encUnary, w : encUnary, seed : encBits, layers : (encList (encList encNat))

attribute [local fun_prop] encSeedLayerSpec_m_polyTime encSeedLayerSpec_w_polyTime
  encSeedLayerSpec_seed_polyTime encSeedLayerSpec_layers_polyTime encSeedLayerSpec_mk_polyTime

private structure CollectionParams where
  L : ℕ
  r : ℕ
  K : ℕ
  m : ℕ
  w : ℕ
  tab : List (List (List Bool))

private instance : Inhabited CollectionParams := ⟨⟨0, 0, 0, 0, 0, []⟩⟩

private enc_structure encCollectionParams : CollectionParams where
  L : encUnary, r : encUnary, K : encUnary, m : encUnary, w : encUnary, tab : encTable

attribute [local fun_prop] encCollectionParams_L_polyTime encCollectionParams_r_polyTime
  encCollectionParams_K_polyTime encCollectionParams_m_polyTime encCollectionParams_w_polyTime
  encCollectionParams_tab_polyTime encCollectionParams_mk_polyTime

private theorem length_mem_allMasks {k : ℕ} {s : List Bool} (hs : s ∈ allMasks k) :
    s.length = k := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (allMasks_eq k ▸ hs)
  exact length_lowBits k _

private theorem length_encList_mem_allBaseTuples {k B : ℕ} {a : List ℕ}
    (ha : a ∈ allBaseTuples k B) : (encList encNat a).length ≤ k * (2 * B + 1) := by
  obtain ⟨hal, halt⟩ := mem_allBaseTuples_iff.mp ha
  exact length_encList_le_mul encNat hal.le fun d hd =>
    (length_encNat_le_self d).trans (halt d hd).le

private theorem collectionBuildStep_iter_inv (p q cU : ℕ) (Wbig : ℕ × ℕ → ℕ)
    (hRL : ∀ x, 2 * ctwR p q x.1 * ctwL x.1 ≤ cU * (Wbig x + 1))
    (hCtx : ∀ x, 256 * ((ctwK x.1 + 1) + 1) * (x.2 + 1) ^ 2 + 16 * ctwW p q x.1 + 16 ≤
      cU * (Wbig x + 1))
    (hCnt : ∀ x, (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1) ≤ cU * (Wbig x + 1)) :
    ∃ c, ∀ x k, k ≤ (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1) →
      ((fun M => M.flatMap collectionBuildStep)^[k] (collectionInit p q x.1 x.2)).length ≤
        c * (collectionBoxN p q x + 1) ∧
      ∀ st ∈ (fun M => M.flatMap collectionBuildStep)^[k] (collectionInit p q x.1 x.2),
        (encCollectionBuildState st).length ≤ c * ((Wbig x + 1) ^ 2 + 1) := by
  refine ⟨max 1 (8 * cU + 2048 * (2 * cU + 1) ^ 2 + 8), fun x k hk => ?_⟩
  rw [collectionBuildStep_iter_eq]
  have hst0_mem {st0 : CollectionBuildState} (hst0 : st0 ∈ collectionInit p q x.1 x.2) :
      ∃ seed ∈ allMasks (2 * ctwR p q x.1 * ctwL x.1),
        ∃ adv ∈ allBaseTuples (ctwK x.1 + 1) (4 * x.2 + 1),
          st0 = ⟨seed, adv, ⟨⟨x.2, ctwW p q x.1,
            (polyHashLayerList (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2
              (fieldTable (ctwL x.1)) seed).reverse,
            (decodeAdviceList x.2 adv).reverse⟩, 0, 0, 0, 0, [], []⟩⟩ := by
    obtain ⟨seed, hseed, hst0'⟩ := List.mem_flatMap.mp hst0
    obtain ⟨adv, hadv, rfl⟩ := List.mem_map.mp hst0'
    exact ⟨seed, hseed, adv, hadv, rfl⟩
  have hpr (seed : List Bool) :=
    polyHashLayerList_props (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2 (fieldTable (ctwL x.1)) seed
  constructor
  · rw [List.length_flatMap]
    let base := (x.2 + 1) * (2 * ctwW p q x.1 + 1) * (x.2 + 1) ^ (2 * ctwW p q x.1)
    have hj : (k + 2 * ctwW p q x.1) / (2 * ctwW p q x.1 + 1) ≤ ctwK x.1 + 1 :=
      Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
    have hsum : ((collectionInit p q x.1 x.2).map fun st0 =>
        (((fun N => N.flatMap layerBuildStep)^[k] [st0.inner]).map
          fun nxt => (⟨st0.seed, st0.advCode, nxt⟩ : CollectionBuildState)).length).sum ≤
        (collectionInit p q x.1 x.2).length * base ^ (ctwK x.1 + 1) :=
      (List.sum_le_sum (g := fun _ => base ^ (ctwK x.1 + 1)) fun st0 hst0 => by
        obtain ⟨seed, _, adv, _, rfl⟩ := hst0_mem hst0
        rw [List.length_map]
        have hstep := (layerBuildStep_iter_bounds ⟨x.2, ctwW p q x.1,
          (polyHashLayerList (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2
            (fieldTable (ctwL x.1)) seed).reverse, (decodeAdviceList x.2 adv).reverse⟩
          (fun _ hl => (hpr seed).2.1 _ (List.mem_reverse.mp hl))
          (fun _ hl => (hpr seed).2.2 _ (List.mem_reverse.mp hl)) k).1
        exact hstep.trans (Nat.pow_le_pow_right (by positivity) hj)).trans_eq (by simp)
    have hinit : (collectionInit p q x.1 x.2).length =
        2 ^ (2 * ctwR p q x.1 * ctwL x.1) * (4 * x.2 + 1) ^ (ctwK x.1 + 1) := by
      simp [collectionInit, List.length_flatMap, allMasks_eq, List.map_map, Function.comp_def,
        length_allBaseTuples, List.map_const', List.sum_replicate]
    rw [hinit] at hsum
    exact (show _ ≤ collectionBoxN p q x from hsum).trans
      ((Nat.le_succ _).trans
        (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))
  · intro st hst
    obtain ⟨st0, hst0, hst'⟩ := List.mem_flatMap.mp hst
    obtain ⟨nxt, hnxt, rfl⟩ := List.mem_map.mp hst'
    obtain ⟨seed, hseed, adv, hadv, rfl⟩ := hst0_mem hst0
    obtain ⟨hal, halt⟩ := mem_allBaseTuples_iff.mp hadv
    have hs_len : seed.length = 2 * ctwR p q x.1 * ctwL x.1 := length_mem_allMasks hseed
    have hinner := encLayerBuildState_iter_length_le _ (Wbig x) cU cU
      (fun _ hl => (hpr seed).2.1 _ (List.mem_reverse.mp hl))
      (fun _ hl => (hpr seed).2.2 _ (List.mem_reverse.mp hl))
      ((encLayerBuildCtx_polyHash_le (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2 (ctwW p q x.1) _
        seed adv hal halt).trans (hCtx x))
      (by simpa using hCnt x) k (by simpa using hk) nxt hnxt
    have hadv_enc := length_encList_mem_allBaseTuples hadv
    have hst_len : (encCollectionBuildState ⟨seed, adv, nxt⟩).length ≤
        4 * seed.length + 4 * (encList encNat adv).length +
        4 * (encLayerBuildState nxt).length + 4 := by
      enc_len [encCollectionBuildState_apply]
    have hWsq : Wbig x + 1 ≤ (Wbig x + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have := le_max_right 1 (8 * cU + 2048 * (2 * cU + 1) ^ 2 + 8)
    nlinarith [hRL x, hCtx x]

/-- Deterministic `MultiTapeTM` `linearPolyBox` certificate for `listApproxCollection`. -/
theorem computableInO_listApproxCollection_box (p q : ℕ) (hq : q ≠ 0) :
    ∃ d, ComputableInOWithOutput (fun x : ℕ × ℕ => listApproxCollection p q x.1 x.2)
      (encProd encUnary encUnary) encListApproxCollection
      (fun x => linearPolyBox (encProd encUnary encUnary x).length (collectionBoxN p q x)
        (x.1 + x.2 + 1) d)
      (fun x => linearPolyBox (encProd encUnary encUnary x).length (collectionBoxN p q x)
        (x.1 + x.2 + 1) d) := by
  let encIn := encProd encUnary encUnary
  let N := collectionBoxN p q
  let W : ℕ × ℕ → ℕ := fun x => x.1 + x.2 + 1
  let Ninit : ℕ × ℕ → ℕ := fun x =>
    2 ^ (2 * ctwR p q x.1 * ctwL x.1) * (4 * x.2 + 1) ^ (ctwK x.1 + 1)
  have hpar_pt : ComputableInPolyTime (fun x : ℕ × ℕ => CollectionParams.mk (ctwL x.1)
      (ctwR p q x.1) (ctwK x.1) x.2 (ctwW p q x.1) (fieldTable (ctwL x.1)))
      encIn encCollectionParams := by polytime
  let U1 : ℕ × ℕ → ℕ := fun x =>
    2 * ctwR p q x.1 * ctwL x.1 + (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1) +
    (256 * ((ctwK x.1 + 1) + 1) * (x.2 + 1) ^ 2 + 16 * ctwW p q x.1 + 16)
  have hIn_pb : PolyBounded W fun x => (encIn x).length := by
    have hM (x : ℕ × ℕ) : (encIn x).length ≤ 4 * W x := by enc_len [encIn, W]
    growth_poly [hM]
  obtain ⟨cU, Dpow, hU0⟩ :=
    (((PolyBounded.self.add
      ((by polytime : ComputableInPolyTime U1 encIn encUnary).polyBounded)).add
        hpar_pt.polyBounded_length).comp (g := id) hIn_pb).exists_le
  let Wbig : ℕ × ℕ → ℕ := fun x => (W x + 1) ^ Dpow
  have hU (x : ℕ × ℕ) : (encIn x).length + U1 x +
      (encCollectionParams ⟨ctwL x.1, ctwR p q x.1, ctwK x.1, x.2, ctwW p q x.1,
        fieldTable (ctwL x.1)⟩).length ≤ cU * (Wbig x + 1) :=
    (hU0 x).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hle {f : ℕ × ℕ → ℕ}
      (hf : ∀ x, f x ≤ (encIn x).length + U1 x + (encCollectionParams
        ⟨ctwL x.1, ctwR p q x.1, ctwK x.1, x.2, ctwW p q x.1, fieldTable (ctwL x.1)⟩).length) :
      f ≼ Wbig := ⟨cU, fun x => (hf x).trans (hU x)⟩
  have hIn_b : (fun x => (encIn x).length) ≼ Wbig := hle fun _ => by omega
  have hRL_b : (fun x => 2 * ctwR p q x.1 * ctwL x.1) ≼ Wbig :=
    hle fun _ => by dsimp only [U1]; omega
  have hCnt_b : (fun x => (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1)) ≼ Wbig :=
    hle fun _ => by dsimp only [U1]; omega
  have hNsz : (fun x => (Ninit x).size) ≼ Wbig := ⟨cU + 4, fun x => by
    have := Nat.size_mul_le (2 ^ (2 * ctwR p q x.1 * ctwL x.1)) ((4 * x.2 + 1) ^ (ctwK x.1 + 1))
    have : (2 ^ (2 * ctwR p q x.1 * ctwL x.1)).size ≤ 2 * ctwR p q x.1 * ctwL x.1 + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have := (Nat.size_pow_le (4 * x.2 + 1) (ctwK x.1 + 1)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_self _)) 1)
    have := hU x
    dsimp only [Ninit, U1] at *
    nlinarith⟩
  have h2_le (x : ℕ × ℕ) : 2 ^ (2 * ctwR p q x.1 * ctwL x.1) ≤ Ninit x + 1 :=
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))).trans (Nat.le_succ _)
  have hbox {α : Type} {encA : α ↪ List Bool} {f : ℕ × ℕ → α}
      (hf : ComputableInPolyTime f encIn encA) :=
    computableInO_of_polyTime_box (E := fun x => (encIn x).length) (N := Ninit) hf hIn_b
  obtain ⟨_, h2rL_o⟩ := hbox (unary_to_binary.comp (by polytime : ComputableInPolyTime
    (fun x : ℕ × ℕ => 2 * ctwR p q x.1 * ctwL x.1) encIn encUnary))
  obtain ⟨_, hseeds⟩ := computableInO_allMasks_box h2rL_o ⟨1, fun x => by simpa using h2_le x⟩ hRL_b
  obtain ⟨_, hK1_o⟩ := hbox (unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun x : ℕ × ℕ => ctwK x.1 + 1) encIn encUnary))
  obtain ⟨_, h4m_o⟩ := hbox (by polytime :
    ComputableInPolyTime (fun x : ℕ × ℕ => 4 * x.2 + 1) encIn encUnary)
  obtain ⟨_, hadv_o⟩ := computableInO_allBaseTuples_box hK1_o h4m_o
    (hle fun x => by dsimp only [Function.comp_def, U1]; nlinarith)
    (hle fun x => by dsimp only [U1]; nlinarith)
    ⟨1, fun x => by
      simpa [Function.comp_def] using
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_succ _)⟩
  obtain ⟨_, hpar_o⟩ := hbox hpar_pt
  have hmkSL : ComputableInPolyTime
      (fun q : CollectionParams × List Bool =>
        SeedLayerSpec.mk q.1.m q.1.w q.2 (polyHashLayerList q.1.L q.1.r q.1.K q.1.m q.1.tab q.2))
      (encProd encCollectionParams encBits) encSeedLayerSpec := by
    have _ := computableInPolyTime_polyHashLayerList.comp (by polytime : ComputableInPolyTime
      (fun q : CollectionParams × List Bool =>
        PolyHashLayerInput.mk q.1.L q.1.r q.1.K q.1.m q.1.tab q.2)
      (encProd encCollectionParams encBits) encPolyHashLayerInput)
    polytime
  obtain ⟨_, hSL_o⟩ := computableInO_streamMapWith_box hpar_o hseeds hmkSL (hle fun _ => by omega)
    ⟨1, fun x => by simpa [allMasks_eq] using h2_le x⟩
    ⟨cU, fun x s hs => by
      have := hU x
      rw [encBits_apply, length_mem_allMasks hs]
      dsimp only [Function.comp_def, U1] at *
      omega⟩
  have hmkInit : ComputableInPolyTime (fun q : SeedLayerSpec × List ℕ =>
      (⟨q.1.seed, q.2, ⟨⟨q.1.m, q.1.w, q.1.layers.reverse, (decodeAdviceList q.1.m q.2).reverse⟩,
        0, 0, 0, 0, [], []⟩⟩ : CollectionBuildState))
      (encProd encSeedLayerSpec (encList encNat)) encCollectionBuildState := by
    have _ := ComputableInPolyTime.listReverseWithInput
      (computableInPolyTime_decodeAdviceList.comp (by polytime : ComputableInPolyTime
        (fun q : SeedLayerSpec × List ℕ => (q.1.m, q.2))
        (encProd encSeedLayerSpec (encList encNat)) (encProd encUnary (encList encNat))))
    polytime
  obtain ⟨dInit, hinit_o⟩ := computableInO_cartProd_box hSL_o hadv_o hmkInit hNsz
    ⟨1, fun x => by simp [List.length_map, length_allMasks, length_allBaseTuples, Ninit]⟩
    ⟨32 * cU + 16, fun x sl hsl => by
      obtain ⟨seed, hseed, rfl⟩ := List.mem_map.mp hsl
      set ls := polyHashLayerList (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2
        (fieldTable (ctwL x.1)) seed
      have := length_encList_polyHashLayerList_le (ctwL x.1) (ctwR p q x.1) (ctwK x.1) x.2
        (fieldTable (ctwL x.1)) seed
      have := length_mem_allMasks hseed
      have := hU x
      dsimp only [Function.comp_def, U1] at *
      have : (encSeedLayerSpec ⟨x.2, ctwW p q x.1, seed, ls⟩).length ≤
          8 * x.2 + 8 * ctwW p q x.1 + 8 * seed.length +
          8 * (encList (encList encNat) ls).length + 8 := by
        enc_len [encSeedLayerSpec_apply]
      nlinarith⟩
    ⟨cU, fun x a ha => by
      have := length_encList_mem_allBaseTuples ha
      have := hU x
      dsimp only [Function.comp_def, U1] at *
      nlinarith⟩
  obtain ⟨_, hcnt_box⟩ := computableInO_of_polyTime_box (E := fun x => (encIn x).length) (N := N)
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun x : ℕ × ℕ => (ctwK x.1 + 1) * (2 * ctwW p q x.1 + 1)) encIn encUnary)) hIn_b
  obtain ⟨cInv, hcInv⟩ := collectionBuildStep_iter_inv p q cU Wbig
    (fun x => by have := hU x; dsimp only [U1] at this; omega)
    (fun x => by have := hU x; dsimp only [U1] at this; omega)
    (fun x => by have := hU x; dsimp only [U1] at this; omega)
  have hWbig_le (x : ℕ × ℕ) : Wbig x ≤ (Wbig x + 1) ^ 2 := by nlinarith
  have hinit_le : (fun x => linearPolyBox (encIn x).length (Ninit x) (Wbig x) dInit) ≼
      fun x => linearPolyBox (encIn x).length (N x) ((Wbig x + 1) ^ 2) dInit :=
    BigOLe.of_le fun x => linearPolyBox_mono le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
      (hWbig_le x) le_rfl
  have hinit_w : ComputableInOWithOutput (fun x => collectionInit p q x.1 x.2) encIn
      (encList encCollectionBuildState)
      (fun x => linearPolyBox (encIn x).length (N x) ((Wbig x + 1) ^ 2) dInit)
      (fun x => linearPolyBox (encIn x).length (N x) ((Wbig x + 1) ^ 2) dInit) :=
    (hinit_o.weaken hinit_le hinit_le).of_enc_eq fun _ =>
      congrArg (encList encCollectionBuildState) (by
        dsimp only [collectionInit, Function.comp_def]
        rw [List.flatMap_map])
  obtain ⟨_, hiter_o⟩ := computableInO_iterFlatMap_box
    (hcnt_box.weaken_linearPolyBox_width hWbig_le) hinit_w
    (by unfold collectionBuildStep; polytime) (hCnt_b.trans (BigOLe.of_le hWbig_le)) ⟨cInv, hcInv⟩
  obtain ⟨dFin, hfin_o⟩ := computableInO_streamMap_box hiter_o
    (by polytime : ComputableInPolyTime
      (fun st : CollectionBuildState => ((st.seed, st.advCode), (st.inner.s, st.inner.mon)))
      encCollectionBuildState _)
    ⟨cInv, fun x => (hcInv x _ le_rfl).1⟩ ⟨cInv, fun x => (hcInv x _ le_rfl).2⟩
  exact ⟨Dpow * (2 * dFin),
    hfin_o.collapse_linearPolyBox_pow_width.collapse_linearPolyBox_pow_width⟩

/-! ### 4. Asymptotic parameter inequalities and algorithmic list approximation -/

private theorem max_one_ceil_bounds {y : ℝ} (hy : 1 ≤ y) :
    y ≤ ((max 1 ⌈y⌉₊ : ℕ) : ℝ) ∧ ((max 1 ⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have hc := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)).le
  rw [Nat.cast_max, Nat.cast_one]
  exact ⟨(Nat.le_ceil y).trans (le_max_right _ _), max_le (by linarith) (by linarith)⟩

/-- Eventual two-sided growth bounds for the rational schedule parameters `ctwR p q` and
`ctwW p q` when `0 < p / q < 4`. -/
theorem eventually_ctwRW_bounds {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : (p : ℝ) / q < 4) :
    ∀ᶠ n : ℕ in atTop,
      let α : ℝ := (p : ℝ) / q
      (n : ℝ) ^ (α / 200) ≤ (ctwR p q n : ℝ) ∧ (ctwR p q n : ℝ) ≤ 2 * (n : ℝ) ^ (α / 200) ∧
      (n : ℝ) ^ (1 - α / 5) / 3 ≤ (ctwW p q n : ℝ) ∧ (ctwW p q n : ℝ) ≤ (n : ℝ) ^ (1 - α / 5) := by
  set α : ℝ := (p : ℝ) / q
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [
    hT.eventually (Real.eventually_mul_rpow_add_le_rpow (a := 0) (b := 1 - α / 5)
      (by linarith) (by linarith) 0 18),
    hT.eventually (Real.eventually_mul_rpow_add_le_rpow (a := 0) (b := α / 5)
      (by positivity) (by positivity) 0 2),
    eventually_ge_atTop 1] with n hE5 hE6 h1n
  simp only [zero_mul, zero_add] at hE5 hE6
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := hX ▸ by exact_mod_cast h1n
  have hX0 : 0 < X := by linarith
  have hr : X ^ (α / 200) ≤ (ctwR p q n : ℝ) ∧ (ctwR p q n : ℝ) ≤ 2 * X ^ (α / 200) := by
    unfold ctwR
    rw [show (p : ℝ) / (200 * (q : ℝ)) = α / 200 by dsimp only [α]; ring]
    exact max_one_ceil_bounds (Real.one_le_rpow hX1 (by positivity))
  set den := max 1 ⌈X ^ (α / 5)⌉₊
  obtain ⟨hden_ge, hden_le⟩ := max_one_ceil_bounds (y := X ^ (α / 5)) (by linarith)
  have hden_pos : (0 : ℝ) < (den : ℝ) := lt_of_lt_of_le (by positivity) hden_ge
  have hq_le : ((n / den : ℕ) : ℝ) ≤ X ^ (1 - α / 5) :=
    ((le_div_iff₀ hden_pos).mpr (hX ▸ by exact_mod_cast Nat.div_mul_le_self n den)).trans <|
      (div_le_div_of_nonneg_left hX0.le (Real.rpow_pos_of_pos hX0 _) hden_ge).trans_eq
        (by rw [Real.rpow_sub hX0, Real.rpow_one])
  have hq_ge : X ^ (1 - α / 5) / 3 ≤ ((n / den : ℕ) : ℝ) := by
    have hlt : n < (n / den + 1) * den := by
      simpa [Nat.add_mul] using Nat.lt_div_mul_add (a := n) (by exact_mod_cast hden_pos : 0 < den)
    have h1 : X / (den : ℝ) - 1 ≤ ((n / den : ℕ) : ℝ) :=
      sub_le_iff_le_add.mpr <| (div_le_iff₀ hden_pos).mpr (hX ▸ by exact_mod_cast hlt.le)
    have h2 : X ^ (1 - α / 5) / 2 ≤ X / (den : ℝ) := by
      rw [show X ^ (1 - α / 5) / 2 = X / (2 * X ^ (α / 5)) by
        rw [Real.rpow_sub hX0, Real.rpow_one, div_div, mul_comm]]
      exact div_le_div_of_nonneg_left hX0.le hden_pos hden_le
    linarith
  have hw_eq : (ctwW p q n : ℝ) = max 3 ((n / den : ℕ) : ℝ) := by
    unfold ctwW
    rw [show (p : ℝ) / (5 * (q : ℝ)) = α / 5 by dsimp only [α]; ring]
    push_cast [den]
    rfl
  exact ⟨hr.1, hr.2, hw_eq ▸ le_max_of_le_right hq_ge, hw_eq ▸ max_le (by linarith) hq_le⟩

private theorem collectionBox_le_two_pow {L K r w n m d : ℕ}
    (h4m : 4 * m + 1 ≤ 2 ^ L) (h2w : 2 * w + 1 ≤ 2 ^ L)
    (hE : (encProd encUnary encUnary (n, m)).length ≤ 2 ^ L) (hW : n + m + 2 ≤ 2 ^ L) :
    linearPolyBox (encProd encUnary encUnary (n, m)).length
      (2 ^ (2 * r * L) * (4 * m + 1) ^ (K + 1) *
        ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1)) (n + m + 1) d ≤
      2 ^ (2 * r * L + L * (2 * w + 3) * (K + 1) + L * d + 2) := by
  let E1 := 2 * r * L + L * (2 * w + 3) * (K + 1)
  have hN : 2 ^ (2 * r * L) * (4 * m + 1) ^ (K + 1) *
      ((m + 1) * (2 * w + 1) * (m + 1) ^ (2 * w)) ^ (K + 1) ≤ 2 ^ E1 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4m _))
      (Nat.pow_le_pow_left ((Nat.mul_le_mul (Nat.mul_le_mul (show m + 1 ≤ 2 ^ L by omega) h2w)
        (Nat.pow_le_pow_left (show m + 1 ≤ 2 ^ L by omega) (2 * w))).trans_eq
        (by rw [← pow_mul, ← pow_add, ← pow_add])) _)).trans_eq ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have hWd : (n + m + 1 + 1) ^ d ≤ 2 ^ (L * d) := pow_mul 2 L d ▸ Nat.pow_le_pow_left hW d
  have hE_le : 2 ^ L ≤ 2 ^ (E1 + L * d) := Nat.pow_le_pow_right (by decide) (by
    have := Nat.le_mul_of_pos_right L (Nat.mul_pos (by omega : 0 < 2 * w + 3) (Nat.succ_pos K))
    dsimp only [E1]
    nlinarith)
  have h1 := Nat.one_le_two_pow (n := E1)
  have hmul : (2 ^ E1 + 1) * 2 ^ (L * d) ≤ 2 * 2 ^ (E1 + L * d) :=
    (Nat.mul_le_mul_right _ (show 2 ^ E1 + 1 ≤ 2 * 2 ^ E1 by omega)).trans_eq
      (by rw [Nat.mul_assoc, ← pow_add])
  have hle := Nat.add_le_add (hE.trans hE_le)
    ((Nat.mul_le_mul (Nat.add_le_add_right hN 1) hWd).trans hmul)
  have h4 : 2 ^ (E1 + L * d + 2) = 4 * 2 ^ (E1 + L * d) := by rw [pow_succ, pow_succ]; ring
  unfold linearPolyBox
  dsimp only [E1] at hle h4
  omega

private theorem eventually_ctwLogBase_bounds {ε : ℝ} (hε4 : ε < 4) (C : ℝ)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hα_hi : (p : ℝ) / q < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ (n : ℝ) ∧ 3 ≤ Real.logb 2 (n : ℝ) ∧ (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      2 * (ctwR p q n : ℝ) * (ctwL n : ℝ) ≤ (n : ℝ) ^ (ε / 100) ∧
      ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - ε) →
        4 * (n : ℝ) + 4 * (m : ℝ) + 16 ≤ (n : ℝ) ^ 3 ∧ 4 * n + 4 * m + 16 ≤ 2 ^ ctwL n := by
  set α : ℝ := (p : ℝ) / q
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [
    eventually_ctwRW_bounds hp hq (by linarith),
    hT.eventually (Real.eventually_mul_rpow_add_le_rpow (a := max (5 / 2 - ε) 1)
      (b := ((3 : ℕ) : ℝ)) (max_lt (by cast_linarith) (by norm_num)) (by norm_num)
      (4 * (max C 1 + 1)) 16),
    hT.eventually (Real.eventually_logb_le_mul_rpow (r := 2) (b := α / 200) (c := 24⁻¹)
      (by norm_num) (by linarith) (by norm_num)),
    hT.eventually (Real.eventually_mul_rpow_add_le_rpow (a := α / 200) (b := ε / 200)
      (by linarith) (by linarith) 2 1),
    eventually_ge_atTop 8]
    with n hrw hC1 hE1 hE2 h8n
  obtain ⟨_, hr_le2, _, _⟩ := hrw
  simp only [Real.rpow_natCast] at hC1
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := hX ▸ by exact_mod_cast (by omega : 1 ≤ n)
  have hX0 : 0 < X := by linarith
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 X := hX ▸ Real.natLog_le_logb n 2
  have hlg3 : (3 : ℝ) ≤ Real.logb 2 X :=
    (by exact_mod_cast Nat.le_log_of_pow_le one_lt_two h8n : (3 : ℝ) ≤ Nat.log 2 n).trans hlog
  refine ⟨hX1, hlg3, hlog, ?_, fun m hmC => ?_⟩
  · have hAA : X ^ (ε / 100) = X ^ (ε / 200) * X ^ (ε / 200) :=
      (Real.rpow_add hX0 _ _).symm ▸ congrArg (X ^ ·) (by ring)
    have := Real.rpow_le_rpow_of_exponent_le hX1 (show α / 200 ≤ ε / 200 by linarith)
    have := Real.rpow_nonneg hX0.le (ε / 200)
    rw [hAA]
    unfold ctwL
    cast_nlinarith
  · have h4nm : 4 * (n : ℝ) + 4 * (m : ℝ) + 16 ≤ X ^ 3 := by
      have := hmC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hX0.le _))
      have := Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left (5 / 2 - ε) 1)
      have := (Real.rpow_one X).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_right (5 / 2 - ε) 1))
      nlinarith [le_max_right C 1]
    refine ⟨h4nm, ?_⟩
    have h3 : 4 * n + 4 * m + 16 ≤ n ^ 3 := by exact_mod_cast (hX ▸ h4nm)
    unfold ctwL
    rw [Nat.mul_comm 3, pow_mul]
    exact h3.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le 3)

/-- Eventual `2 ^ (n ^ (1 - ε / 6))` upper bound on the `linearPolyBox` runtime envelope of
`listApproxCollection p q` for `p / q ∈ (0.99 ε, ε)` and `m ≤ C n ^ (5 / 2 - ε)`. -/
theorem eventually_collectionBox_le_two_pow {ε : ℝ} (hε4 : ε < 4) (C : ℝ)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - ε) →
      (linearPolyBox (encProd encUnary encUnary (n, m)).length
        (collectionBoxN p q (n, m)) (n + m + 1) d : ℝ) ≤ 2 ^ ((n : ℝ) ^ (1 - ε / 6)) := by
  set α : ℝ := (p : ℝ) / q
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [
    eventually_ctwRW_bounds hp hq (by linarith),
    eventually_ctwLogBase_bounds hε4 C hp hq hα_hi,
    hT.eventually (Real.eventually_mul_log_rpow_le_rpow
      ((4 * (d : ℝ) + 63) * (Real.log 2)⁻¹ ^ 2) 2 (by linarith : 0 < (1 - ε / 6) - (1 - α / 5)))]
    with n hrw hbase hE7 m hmC
  obtain ⟨_, _, _, hw_hi⟩ := hrw
  obtain ⟨hX1, hlg3, hlog, hrL_le, hnm⟩ := hbase
  obtain ⟨_, hnm_2L⟩ := hnm m hmC
  set X : ℝ := (n : ℝ) with hX
  have hX0 : 0 < X := by linarith
  have h2w_2L : 2 * ctwW p q n + 1 ≤ 2 ^ ctwL n := by
    have : ctwW p q n ≤ n := by
      exact_mod_cast hX ▸ (hw_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX1
        (by linarith : 1 - α / 5 ≤ 1)).trans_eq (Real.rpow_one X)))
    omega
  have hE_len : (encProd encUnary encUnary (n, m)).length ≤ 4 * (n + m) + 16 := by enc_len
  refine (Nat.cast_le.mpr (collectionBox_le_two_pow (d := d) (by omega) h2w_2L
    (by omega) (by omega))).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h1w : (1 : ℝ) ≤ X ^ (1 - α / 5) := Real.one_le_rpow hX1 (by linarith)
  have hK_lg : (ctwK n : ℝ) + 1 ≤ 3 * Real.logb 2 X := by unfold ctwK; cast_linarith
  have hL_lg : (ctwL n : ℝ) ≤ 4 * Real.logb 2 X := by unfold ctwL; cast_linarith
  have h7 : (4 * (d : ℝ) + 63) * (Real.logb 2 X) ^ 2 ≤ X ^ ((1 - ε / 6) - (1 - α / 5)) := by
    rw [Real.logb, div_eq_inv_mul, mul_pow, ← mul_assoc]
    simpa [Real.rpow_two] using hE7
  have hlog2_pow : (4 * (d : ℝ) + 63) * (Real.logb 2 X) ^ 2 * X ^ (1 - α / 5) ≤
      X ^ (1 - ε / 6) :=
    (mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hX0.le (1 - α / 5))).trans_eq
      (by rw [← Real.rpow_add hX0, sub_add_cancel])
  have h1 : X ^ (ε / 100) ≤ (Real.logb 2 X) ^ 2 * X ^ (1 - α / 5) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) (by nlinarith))
  have h2 : (ctwL n : ℝ) * (2 * (ctwW p q n : ℝ) + 3) * ((ctwK n : ℝ) + 1) ≤
      60 * (Real.logb 2 X) ^ 2 * X ^ (1 - α / 5) :=
    (mul_le_mul (mul_le_mul hL_lg (by linarith : 2 * (ctwW p q n : ℝ) + 3 ≤ 5 * X ^ (1 - α / 5))
      (by positivity) (by positivity)) hK_lg (by positivity) (by positivity)).trans_eq (by ring)
  have hlg_sq : Real.logb 2 X ≤ (Real.logb 2 X) ^ 2 * X ^ (1 - α / 5) :=
    (le_mul_of_one_le_right (by linarith) (by linarith : (1 : ℝ) ≤ Real.logb 2 X)).trans
      (by rw [← sq]; exact le_mul_of_one_le_right (by positivity) h1w)
  have h3 : (ctwL n : ℝ) * (d : ℝ) + 2 ≤
      (4 * (d : ℝ) + 2) * (Real.logb 2 X) ^ 2 * X ^ (1 - α / 5) := by
    have := mul_le_mul_of_nonneg_right
      (hL_lg.trans (mul_le_mul_of_nonneg_left hlg_sq (by norm_num))) (Nat.cast_nonneg d)
    linarith [hlg3, hlg_sq]
  cast_linarith

/-- Eventual `2 ^ (-n ^ (ε / 500))` pointwise subcube failure-fraction bound for
`listApproxPolyFor` with advice `ctwSubcubeAdvice p q` on every subcube of dimension at most
`n ^ (2 - ε / 2)`. -/
theorem eventually_ctwSubcube_error_le {ε : ℝ} (hε4 : ε < 4) (C : ℝ)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hα_lo : 99 / 100 * ε < (p : ℝ) / q) (hα_hi : (p : ℝ) / q < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - ε) →
      ∀ ρ : List (Option Bool), ρ.length = m →
        (#(PartialAssignment.ofOptionList (m := m) ρ).free : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) →
        ∀ x : BitString m, (PartialAssignment.ofOptionList (m := m) ρ).Agrees x →
          (((allMasks (2 * ctwR p q n * ctwL n)).countP fun seed => decide (∃ s ≤ m,
              (layerPolyCoord (listApproxPolyFor (ctwL n) (ctwR p q n) (ctwK n) m
                (ctwW p q n) seed (ctwSubcubeAdvice p q n ρ seed)) s).eval x ≠
                  decide (weight x = s))) : ℝ) /
            ((allMasks (2 * ctwR p q n * ctwL n)).length : ℝ) ≤
            2 ^ (-(n : ℝ) ^ (ε / 500)) := by
  set α : ℝ := (p : ℝ) / q
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [
    eventually_ctwRW_bounds hp hq (by linarith),
    eventually_ctwLogBase_bounds hε4 C hp hq hα_hi,
    hT.eventually (Real.eventually_logb_le_mul_rpow (r := 2) (b := α / 200) (c := 24⁻¹)
      (by norm_num) (by linarith) (by norm_num)),
    hT.eventually (Real.eventually_mul_rpow_add_le_rpow (a := ε / 500) (b := α / 200)
      (by linarith) (by linarith) 1 1),
    hT.eventually (Real.eventually_mul_rpow_add_le_rpow (a := 0) (b := ε / 2 - 41 / 100 * α)
      (by linarith) (by linarith) 0 (324 * 8))]
    with n hrw hbase hE1 hE3 hE8 m hmC ρ hρ hfree x hx
  obtain ⟨hr_ge, hr_le2, hw_lo, _⟩ := hrw
  obtain ⟨hX1, hlg3, hlog, _, hnm⟩ := hbase
  obtain ⟨_, hnm_2L⟩ := hnm m hmC
  simp only [one_mul, zero_mul, zero_add] at hE3 hE8
  set X : ℝ := (n : ℝ) with hX
  have hX0 : 0 < X := by linarith
  have hn2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hmL : m ≤ 2 ^ ctwL n := by omega
  rw [show ((allMasks (2 * ctwR p q n * ctwL n)).length : ℝ) =
    (2 ^ (2 * ctwR p q n * ctwL n) : ℝ) by simp [allMasks_eq]]
  have hX2 : X ^ (2 - ε / 2) ≤ (2 : ℝ) ^ ctwK n := by
    unfold ctwK
    rw [Nat.mul_comm 2, pow_mul, ← Real.rpow_natCast (_ ^ _)]
    exact (Real.rpow_le_rpow_of_exponent_le hX1
      (by cast_linarith : 2 - ε / 2 ≤ ((2 : ℕ) : ℝ))).trans
      (Real.rpow_le_rpow hX0.le (hX ▸ by exact_mod_cast hn2.le) (by norm_num))
  have hμ : (#(PartialAssignment.ofOptionList (m := m) ρ).free : ℝ) / 2 ^ ctwK n ≤
      2 * (ctwW p q n : ℝ) / 3 :=
    (div_le_iff₀ (by positivity)).mpr ((hfree.trans hX2).trans (le_mul_of_one_le_left
      (by positivity) (by have : 3 ≤ ctwW p q n := le_max_left 3 _; cast_linarith)))
  refine (dens_listApproxPolyFor_ne_le (by unfold ctwL; omega) (by unfold ctwK ctwL; omega)
    (le_max_left _ _) hmL ρ hρ x hx (ctwW p q n)
    (lt_of_lt_of_le (by decide) (le_max_left _ _)) hμ).trans ?_
  have hM := max_le hfree (Real.one_le_rpow hX1 (by linarith))
  have hrat : (ctwR p q n : ℝ) ^ 2 *
      max (#(PartialAssignment.ofOptionList (m := m) ρ).free : ℝ) 1 /
      ((ctwW p q n : ℝ) / 3) ^ 2 ≤ 1 / 8 := by
    refine (div_le_div₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le2 2) hM
        (by positivity) (by positivity))
      (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith : X ^ (1 - α / 5) / 9 ≤ _) 2)).trans ?_
    have hrat_eq : (2 * X ^ (α / 200)) ^ 2 * X ^ (2 - ε / 2) / (X ^ (1 - α / 5) / 9) ^ 2 =
        324 * X ^ (-(ε / 2 - 41 / 100 * α)) := by
      rw [mul_pow, div_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_natCast (X ^ _),
        ← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le, mul_assoc, ← Real.rpow_add hX0]
      rw [show (2 : ℝ) ^ 2 * X ^ (α / 200 * (2 : ℕ) + (2 - ε / 2)) /
            (X ^ ((1 - α / 5) * (2 : ℕ)) / 9 ^ 2) =
          324 * (X ^ (α / 200 * (2 : ℕ) + (2 - ε / 2)) / X ^ ((1 - α / 5) * (2 : ℕ))) by ring,
        ← Real.rpow_sub hX0]
      congr 2
      push_cast
      ring
    rw [hrat_eq, Real.rpow_neg hX0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hX0 _)]
    linarith
  have h2r : (ctwR p q n : ℝ) + 1 ≤ 2 ^ ctwR p q n := by
    exact_mod_cast (ctwR p q n).lt_two_pow_self
  calc ((ctwK n : ℝ) + 1) * ((ctwR p q n : ℝ) *
        ((ctwR p q n : ℝ) ^ 2 * max (#(PartialAssignment.ofOptionList (m := m) ρ).free : ℝ) 1 /
          ((ctwW p q n : ℝ) / 3) ^ 2) ^ ctwR p q n)
      ≤ 2 ^ ctwR p q n * (2 ^ ctwR p q n * (1 / 8) ^ ctwR p q n) := by
          gcongr
          · exact (show (ctwK n : ℝ) + 1 ≤ (ctwR p q n : ℝ) + 1 by
              unfold ctwK
              cast_linarith).trans h2r
          · linarith
    _ = 2 ^ (-(ctwR p q n : ℝ)) := by
        rw [← mul_pow, ← mul_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
        norm_num
    _ ≤ 2 ^ (-X ^ (ε / 500)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Intermediate algorithmic step toward `#16252` (a step of
[Chen, Tal, Wang, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]; not a registered cited
endpoint): for every `0 < ε < 4` and `C : ℝ`, produces explicit rational schedule parameters `p, q`
(`q ≠ 0`) and a deterministic `MultiTapeTM` runtime envelope `T : ℕ × ℕ → ℕ` such that:
1. `listApproxCollection p q` is computable in deterministic `MultiTapeTM` time and space `O(T)`,
   with `T (n, m) ≤ 2 ^ (n ^ (1 - ε / 6))` for all sufficiently large `n` and `m ≤ C n^(2.5 - ε)`;
2. `ctwSubcubeAdvice p q` computes the subcube advice `a(X, r)` in deterministic polynomial time
   on `MultiTapeTM` from unary `n`, concise subcube `ρ ∈ {0, 1, ⋆}^m`, and seed `r`;
3. for all sufficiently large `n` and all `m ≤ C n^(2.5 - ε)`, the seed list `S` has
   `0 < |S| ≤ 2^(n^(ε/100))`, the advice list `A` has `|A| ≤ n^(10 log₂ n)`, every emitted slice
   of `listApproxCollection p q n m` has degree `≤ n^(1 - ε/6)`, and on every subcube `ρ` with
   `≤ n^(2 - ε/2)` free coordinates, every `x` agreeing with `ρ` is miscomputed by the emitted
   slice at `(seed, ctwSubcubeAdvice p q n ρ seed)` on at most a `2^(-n^(ε/500))` fraction of
   seeds `seed ∈ S`. -/
theorem exists_algorithmic_oneHotSum_listApprox {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 4) (C : ℝ) :
    ∃ (p q : ℕ) (_ : q ≠ 0) (T : ℕ × ℕ → ℕ),
      ComputableInOWithOutput (fun x : ℕ × ℕ => listApproxCollection p q x.1 x.2)
        (encProd encUnary encUnary) encListApproxCollection T T ∧
      ComputableInPolyTime (fun x : ℕ × (List (Option Bool) × List Bool) =>
          ctwSubcubeAdvice p q x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits)) (encList encNat) ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - ε) →
        let S := allMasks (2 * ctwR p q n * ctwL n)
        let A := allBaseTuples (ctwK n + 1) (4 * m + 1)
        let slice (seed : List Bool) (adv : List ℕ) :=
          ((listApproxCollection p q n m).filter fun e => decide (e.1 = (seed, adv))).map Prod.snd
        (T (n, m) : ℝ) ≤ 2 ^ ((n : ℝ) ^ (1 - ε / 6)) ∧
        0 < S.length ∧ (S.length : ℝ) ≤ 2 ^ ((n : ℝ) ^ (ε / 100)) ∧
        (A.length : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        (∀ seed ∈ S, ∀ adv ∈ A, ∀ s ≤ m,
          ((layerPolyCoord (slice seed adv) s).degree : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6)) ∧
        ∀ ρ : List (Option Bool), ρ.length = m →
          (#(PartialAssignment.ofOptionList (m := m) ρ).free : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) →
          (∀ seed ∈ S, ctwSubcubeAdvice p q n ρ seed ∈ A) ∧
          ∀ x : BitString m, (PartialAssignment.ofOptionList (m := m) ρ).Agrees x →
            ((S.countP fun seed => decide (∃ s ≤ m,
                (layerPolyCoord (slice seed (ctwSubcubeAdvice p q n ρ seed)) s).eval x ≠
                    decide (weight x = s))) : ℝ) / (S.length : ℝ) ≤
              2 ^ (-(n : ℝ) ^ (ε / 500)) := by
  obtain ⟨p, q, hq, hα_lo, hα_hi⟩ :=
    exists_nat_div_nat_btwn hε (by linarith : (99 / 100 : ℝ) * ε < ε)
  have hp : 0 < p := by
    by_contra hp0
    have hpe : p = 0 := by omega
    simp only [hpe, Nat.cast_zero, zero_div] at hα_lo
    linarith
  obtain ⟨d, hcoll_o⟩ := computableInO_listApproxCollection_box p q hq.ne'
  refine ⟨p, q, hq.ne', fun x => linearPolyBox (encProd encUnary encUnary x).length
      (collectionBoxN p q x) (x.1 + x.2 + 1) d,
    hcoll_o, computableInPolyTime_ctwSubcubeAdvice p q hq.ne', ?_⟩
  set α : ℝ := (p : ℝ) / (q : ℝ)
  have hT := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [
    eventually_ctwRW_bounds hp hq (by linarith),
    eventually_ctwLogBase_bounds hε4 C hp hq hα_hi,
    eventually_collectionBox_le_two_pow hε4 C hp hq hα_lo hα_hi d,
    eventually_ctwSubcube_error_le hε4 C hp hq hα_lo hα_hi,
    hT.eventually (Real.eventually_mul_log_rpow_le_rpow
      (6 * (Real.log 2)⁻¹) 1 (by linarith : 0 < (1 - ε / 6) - (1 - α / 5)))]
    with n hrw hbase hbox herr hE7 m hmC
  obtain ⟨_, _, _, hw_hi⟩ := hrw
  obtain ⟨hX1, hlg3, hlog, hrL_le, hnm⟩ := hbase
  obtain ⟨h4nm, _⟩ := hnm m hmC
  set X : ℝ := (n : ℝ) with hX
  have hX0 : 0 < X := by linarith
  refine ⟨hbox m hmC, by simp [allMasks_eq], ?_, ?_, fun seed hseed adv hadv s _ => ?_, ?_⟩
  · simp only [allMasks_eq, List.length_map, List.length_range, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_linarith)
  · rw [length_allBaseTuples]
    push_cast
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 4 * (m : ℝ) + 1 ≤ X ^ 3) _).trans
      ((by rw [Real.rpow_natCast, pow_mul] :
        (X ^ 3) ^ (ctwK n + 1) = X ^ ((3 * (ctwK n + 1) : ℕ) : ℝ)).le.trans
        (Real.rpow_le_rpow_of_exponent_le hX1 (by unfold ctwK; cast_linarith)))
  · dsimp only
    rw [filter_listApproxCollection_eq p q n m hseed hadv]
    have hdeg := degree_layerPolyCoord_le m (ctwW p q n)
      (polyHashLayerList (ctwL n) (ctwR p q n) (ctwK n) m (fieldTable (ctwL n)) seed)
      (decodeAdviceList m adv) s
    simp only [length_polyHashLayerList] at hdeg
    have h7 : 6 * Real.logb 2 X ≤ X ^ ((1 - ε / 6) - (1 - α / 5)) := by
      rw [Real.logb, div_eq_inv_mul, ← mul_assoc, ← Real.rpow_one (Real.log X)]
      exact hE7
    have hK_lg : (ctwK n : ℝ) + 1 ≤ 3 * Real.logb 2 X := by unfold ctwK; cast_linarith
    have hprod := mul_le_mul hK_lg (show 2 * (ctwW p q n : ℝ) ≤ 2 * X ^ (1 - α / 5) by linarith)
      (by positivity) (by positivity)
    have hbd := (mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hX0.le (1 - α / 5))).trans_eq
      (by rw [← Real.rpow_add hX0, sub_add_cancel])
    exact (Nat.cast_le.mpr hdeg).trans (by cast_linarith)
  · intro ρ hρ hfree
    have hadv_mem : ∀ seed ∈ allMasks (2 * ctwR p q n * ctwL n),
        ctwSubcubeAdvice p q n ρ seed ∈ allBaseTuples (ctwK n + 1) (4 * m + 1) := fun _ _ =>
      mem_allBaseTuples_iff.mpr ⟨length_subcubeAdviceCode _ _ _ _ _ _,
        fun u hu => hρ ▸ mem_subcubeAdviceCode_lt _ _ _ _ _ _ hu⟩
    refine ⟨hadv_mem, fun x hx => ?_⟩
    exact (congrArg (fun k : ℕ => (k : ℝ) / ((allMasks (2 * ctwR p q n * ctwL n)).length : ℝ))
      (List.countP_congr fun seed hseed => by
        simp only [decide_eq_true_eq, filter_listApproxCollection_eq p q n m hseed
          (hadv_mem seed hseed)])).trans_le (herr m hmC ρ hρ hfree x hx)

/-! ### 5. Non-vacuity witness -/

/-- Concrete non-vacuity check instantiating `exists_algorithmic_oneHotSum_listApprox` at
`ε = 1` and `C = 1`, exercising the `MultiTapeTM` collection builder, polynomial-time subcube
advice, emitted-slice degree bound, advice membership on the all-free subcube
`ρ = List.replicate 1 none`, pointwise error bound on `x = fun _ => false`, and the strict
regime inequality `2 ^ (-(n : ℝ) ^ (1 / 500)) < 1`. -/
private example :
    ∃ (p q : ℕ) (_ : q ≠ 0) (T : ℕ × ℕ → ℕ),
      ComputableInOWithOutput (fun x : ℕ × ℕ => listApproxCollection p q x.1 x.2)
        (encProd encUnary encUnary) encListApproxCollection T T ∧
      ComputableInPolyTime (fun x : ℕ × (List (Option Bool) × List Bool) =>
          ctwSubcubeAdvice p q x.1 x.2.1 x.2.2)
        (encProd encUnary (encProd (encList (encSilentOption encBool)) encBits)) (encList encNat) ∧
      ∃ n : ℕ, 0 < n ∧
        let S := allMasks (2 * ctwR p q n * ctwL n)
        let A := allBaseTuples (ctwK n + 1) (4 * 1 + 1)
        let ρ : List (Option Bool) := List.replicate 1 none
        let x : BitString 1 := fun _ => false
        let slice (seed : List Bool) (adv : List ℕ) :=
          ((listApproxCollection p q n 1).filter fun e => decide (e.1 = (seed, adv))).map Prod.snd
        (T (n, 1) : ℝ) ≤ 2 ^ ((n : ℝ) ^ (1 - (1 : ℝ) / 6)) ∧
        0 < S.length ∧
        (∀ seed ∈ S, ctwSubcubeAdvice p q n ρ seed ∈ A ∧
          ∀ s ≤ 1, ((layerPolyCoord (slice seed (ctwSubcubeAdvice p q n ρ seed)) s).degree : ℝ) ≤
            (n : ℝ) ^ (1 - (1 : ℝ) / 6)) ∧
        ((S.countP fun seed => decide (∃ s ≤ (1 : ℕ),
            (layerPolyCoord (slice seed (ctwSubcubeAdvice p q n ρ seed)) s).eval x ≠
              decide (weight x = s))) : ℝ) /
            (S.length : ℝ) ≤ 2 ^ (-(n : ℝ) ^ ((1 : ℝ) / 500)) ∧
        (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 500)) < 1 := by
  obtain ⟨p, q, hq, T, hcoll, hadv, hev⟩ :=
    exists_algorithmic_oneHotSum_listApprox (ε := 1) (by norm_num) (by norm_num) 1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n := max N 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
  have hm : ((1 : ℕ) : ℝ) ≤ 1 * (n : ℝ) ^ (5 / 2 - (1 : ℝ)) := by
    simpa using Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 5 / 2 - 1)
  obtain ⟨hT, hSpos, _, _, hdeg, hsub⟩ := hN n (le_max_left N 1) 1 hm
  have hfree : (#(PartialAssignment.ofOptionList (m := 1) (List.replicate 1 none)).free : ℝ) ≤
      (n : ℝ) ^ (2 - (1 : ℝ) / 2) := by
    have hcard : #(PartialAssignment.ofOptionList (m := 1) (List.replicate 1 none)).free ≤ 1 :=
      (Finset.card_le_univ _).trans (by simp)
    exact (by exact_mod_cast hcard : (_ : ℝ) ≤ 1).trans (Real.one_le_rpow hn1 (by norm_num))
  obtain ⟨hadv_mem, herr⟩ := hsub (List.replicate 1 none) (by simp) hfree
  have hag : (PartialAssignment.ofOptionList (m := 1) (List.replicate 1 none)).Agrees
      (fun _ => false) := by
    intro i b hb
    simp [PartialAssignment.ofOptionList] at hb
  have herr_lt : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 500)) < 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 500) :=
      lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hn1 (by norm_num))
    simpa [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hpos)
  exact ⟨p, q, hq, T, hcoll, hadv, n, Nat.pos_of_ne_zero (by omega), hT, hSpos,
    fun seed hseed => ⟨hadv_mem seed hseed, hdeg seed hseed _ (hadv_mem seed hseed)⟩,
    herr (fun _ => false) hag, herr_lt⟩

end Cslib.Circuits.Boolean.ChenTalWang
