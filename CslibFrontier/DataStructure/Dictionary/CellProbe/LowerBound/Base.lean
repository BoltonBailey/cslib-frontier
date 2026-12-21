/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.OuterGame
import CslibFrontier.Probability.PMF.Expect

/-!
# Base `Ω(n)` Bound, `MetaTree` Aggregation, and `optBits` Bridges

Information-theoretic `optBits` bridges, `ENNReal`-to-`ℝ` expectation conversion, the linear base
lower bound `det_expectedSeqProbes_ge_linear`, and the multi-level `MetaTree` probe aggregation
theorem `det_expectedSeqProbes_ge_of_outer_tree`. Depends only on `OuterGame` (zero dependency on
Section 8.1 `ModifiedInner`).

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.optBits_le_benchmarkBits_add`,
  `Cslib.DataStructure.Dictionary.CellProbe.optBits_two_pow_le_benchmarkBits_add_one`: bridges from
  `Dynamic.optBits` to `benchmarkBits`.
* `Cslib.DataStructure.Dictionary.CellProbe.ofReal_le_tsum_seqProbes_of_toReal_le`: expectation
  transfer from `ℝ` sums to `ENNReal` `tsum`.
* `Cslib.DataStructure.Dictionary.CellProbe.det_expectedSeqProbes_ge_linear`: `Ω(n)` lower bound.
* `Cslib.DataStructure.Dictionary.CellProbe.det_expectedSeqProbes_ge_of_outer_tree`: multi-level
  `MetaTree` aggregation theorem.
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.BitString Cslib.Probability

/-! ### Part B: Base `Ω(n)` Bound, Multi-Level `MetaTree` Aggregation, and `optBits` Bridges -/

/-- Bridge from `Dynamic.optBits` to `benchmarkBits` for general `1 ≤ V` (`n ≤ U`). -/
theorem optBits_le_benchmarkBits_add {U V n : ℕ} (hn : n ≤ U) (hV : 1 ≤ V) :
    (Dynamic.optBits U V n : ℝ) ≤ benchmarkBits U V n + (n : ℝ) + 1 := by
  have hc1 := (clog_two_lt_logb_add_one (Nat.choose_pos hn)).le
  have hc2 := mul_le_mul_of_nonneg_left (clog_two_lt_logb_add_one hV).le (Nat.cast_nonneg n)
  simp only [Dynamic.optBits, benchmarkBits_eq, Nat.cast_add, Nat.cast_mul]
  linarith only [hc1, hc2]

/-- Tight `+ 1`-bit bridge from `Dynamic.optBits` to `benchmarkBits` when `V = 2 ^ b` (including
key-only dictionaries `V = 1 = 2 ^ 0`). -/
theorem optBits_two_pow_le_benchmarkBits_add_one {U b n : ℕ} (hn : n ≤ U) :
    (Dynamic.optBits U (2 ^ b) n : ℝ) ≤ benchmarkBits U (2 ^ b) n + 1 := by
  have hc1 := (clog_two_lt_logb_add_one (Nat.choose_pos hn)).le
  simp only [Dynamic.optBits, benchmarkBits_eq, Nat.cast_add, Nat.cast_mul,
    Nat.clog_pow 2 b Nat.one_lt_two, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]
  linarith only [hc1]

/-- Lift a real-valued expected probe-count lower bound `L ≤ ∑' ops, (dist ops).toReal *
(D_det.seqProbes ops : ℝ)` into `ℝ≥0∞`: `ENNReal.ofReal L ≤ ∑' ops, dist ops *
(D_det.seqProbes ops : ℝ≥0∞)`. -/
theorem ofReal_le_tsum_seqProbes_of_toReal_le {Op : Type*} {Result : Op → Type}
    {cells w : ℕ} (dist : PMF (List Op)) (D_det : IndexedScheme Op Result cells w) {L : ℝ}
    (hL : L ≤ ∑' ops, (dist ops).toReal * (D_det.seqProbes ops : ℝ)) :
    ENNReal.ofReal L ≤ ∑' ops, dist ops * (D_det.seqProbes ops : ℝ≥0∞) := by
  set S : ℝ≥0∞ := ∑' ops, dist ops * (D_det.seqProbes ops : ℝ≥0∞)
  by_cases htop : S = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    have htsum := ENNReal.tsum_toReal_eq (f := fun ops => dist ops * (D_det.seqProbes ops : ℝ≥0∞))
      fun ops => ENNReal.mul_ne_top (PMF.apply_ne_top dist ops) (ENNReal.natCast_ne_top _)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htsum
    exact ENNReal.ofReal_le_ofReal (hL.trans_eq htsum.symm)

private def swapInitPerm (n : ℕ) (i : Fin n) : Equiv.Perm (Fin (2 * n)) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨n + i.val, by omega⟩

private def swapInitKeySeed {U V n : ℕ} (i : Fin n) :
    HardKeyValSeed U V n ≃ HardKeyValSeed U V n :=
  Function.Involutive.toPerm
    (fun s => ⟨(swapInitPerm n i).toEmbedding.trans s.keys, s.kv, s.delPerm⟩)
    fun s => HardKeyValSeed.ext (Function.Embedding.ext fun m => by simp [swapInitPerm]) rfl rfl

@[simp]
private theorem swapInitKeySeed_keys {U V n : ℕ} (i : Fin n) (s : HardKeyValSeed U V n) :
    (swapInitKeySeed i s).keys = (swapInitPerm n i).toEmbedding.trans s.keys := rfl

@[simp]
private theorem swapInitKeySeed_kv {U V n : ℕ} (i : Fin n) (s : HardKeyValSeed U V n) :
    (swapInitKeySeed i s).kv = s.kv := rfl

@[simp]
private theorem swapInitKeySeed_delPerm {U V n : ℕ} (i : Fin n) (s : HardKeyValSeed U V n) :
    (swapInitKeySeed i s).delPerm = s.delPerm := rfl

private theorem take_n_modeOps_eq_initInsertSeq (withQueries : Bool) {U V n : ℕ}
    (s : HardKeyValSeed U V n) :
    (s.modeOps withQueries).take n = initInsertSeq s.keys (fun idx => s.kv (s.keys idx)) := by
  cases withQueries <;> exact List.take_left' (length_initInsertSeq _ _)

private theorem tsum_modeDist_mul_natCast (withQueries : Bool) {U V n : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) (f : List (Dynamic.Op U) → ℕ) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (∑' ops, (modeDist withQueries U V n hU hV ops).toReal * (f ops : ℝ)) =
      ∑ s, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (f (s.modeOps withQueries) : ℝ) := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  rw [← map_modeOps_uniformOfFintype_hardKeyValSeed]
  exact PMF.tsum_toReal_map_mul_natCast _ (HardKeyValSeed.modeOps withQueries) f

/-- Zero probes on a single unit step `[k, k + 1)` leaves the cell-probe memory unchanged. -/
private theorem memAt_succ_eq_of_rangeProbes_eq_zero {Op : Type*} {Result : Op → Type}
    {cells w : ℕ} (D : IndexedScheme Op Result cells w) (ops : List Op) (k : ℕ)
    (hp : rangeProbes D 0 1 ops k (k + 1) = 0) :
    memAt D ops (k + 1) = memAt D ops k := by
  have hemp : rangeProbedCells D 0 1 ops k (k + 1) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((card_rangeProbedCells_le_rangeProbes D 0 1 ops k (k + 1)).trans hp.le))
  have hm := memAt_eq_runInterval_elemSlice D 0 1 ops (Nat.le_add_right k 1)
  simp only [rangeProbedCells, Nat.zero_add, Nat.one_mul] at hemp hm
  rw [hm]
  refine funext fun cell => D.nextMem_runInterval_eq_of_notMem_probedCellsInterval k _ _ ?_
  rw [hemp]; exact Finset.notMem_empty cell

/-- Every initial insertion index `i : Fin n` must probe at least one cell on either `s` or
`swapInitKeySeed i s`, otherwise step-`n` memory agrees and cannot distinguish whether `s.keys i`
was inserted. -/
private theorem one_le_initStepProbe_add_swap (withQueries : Bool) {U V n cells w : ℕ}
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (i : Fin n) (s : HardKeyValSeed U V n) :
    1 ≤ rangeProbes D_det 0 1 (s.modeOps withQueries) i.val (i.val + 1) +
      rangeProbes D_det 0 1 ((swapInitKeySeed i s).modeOps withQueries) i.val (i.val + 1) := by
  by_contra h0
  set s₂ := swapInitKeySeed i s
  set ops₁ := s.modeOps withQueries
  set ops₂ := s₂.modeOps withQueries
  have hops_raw {k : ℕ} (hk : k < n) (hne : k ≠ i.val) : ops₁[k]? = ops₂[k]? := by
    have hkey : s₂.keys ⟨k, by omega⟩ = s.keys ⟨k, by omega⟩ :=
      congrArg s.keys <| Equiv.swap_apply_of_ne_of_ne (fun h => hne (congrArg Fin.val h))
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hfr : (List.finRange n)[k]? = some ⟨k, hk⟩ := by
      rw [List.getElem?_eq_getElem (by simpa only [List.length_finRange] using hk),
        List.getElem_finRange]
      rfl
    have htake : (ops₁.take n)[k]? = (ops₂.take n)[k]? := by
      rw [take_n_modeOps_eq_initInsertSeq, take_n_modeOps_eq_initInsertSeq]
      simp only [initInsertSeq, List.getElem?_map, hfr, Option.map_some, s₂, swapInitKeySeed_kv,
        hkey]
    rwa [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk] at htake
  have hmem_n : memAt D_det ops₁ n = memAt D_det ops₂ n := by
    have htake_i : ops₁.take i.val = ops₂.take i.val := List.ext_getElem? fun j => by
      rw [List.getElem?_take, List.getElem?_take]
      split_ifs with hj
      exacts [hops_raw (hj.trans i.isLt) hj.ne, rfl]
    have hslice_after : elemSlice 0 1 ops₁ (i.val + 1) n = elemSlice 0 1 ops₂ (i.val + 1) n :=
      List.ext_getElem? fun k => by
        simp only [elemSlice, Nat.zero_add, Nat.one_mul, List.getElem?_take, List.getElem?_drop]
        split_ifs with hk
        exacts [hops_raw (by omega) (by omega), rfl]
    have hmem_i1 : memAt D_det ops₁ (i.val + 1) = memAt D_det ops₂ (i.val + 1) :=
      (memAt_succ_eq_of_rangeProbes_eq_zero D_det ops₁ i.val (by omega)).trans <|
        (congrArg (fun l => (D_det.runSeq l).2) htake_i :
            memAt D_det ops₁ i.val = memAt D_det ops₂ i.val).trans
          (memAt_succ_eq_of_rangeProbes_eq_zero D_det ops₂ i.val (by omega)).symm
    have hm1 := memAt_eq_runInterval_elemSlice D_det 0 1 ops₁ i.isLt
    have hm2 := memAt_eq_runInterval_elemSlice D_det 0 1 ops₂ i.isLt
    simp only [Nat.zero_add, Nat.one_mul] at hm1 hm2
    rw [hm1, hm2, hmem_i1, hslice_after]
  have hdec (s' : HardKeyValSeed U V n) :=
    Nat.add_zero n ▸ Nat.mul_zero (modeStride withQueries) ▸
      s'.decodeDict_memAt_modeOps withQueries hcorr (Nat.zero_le n)
  let u := s.keys ⟨i.val, by omega⟩
  have hu_eq := congrFun ((hdec s).symm.trans ((congrArg (decodeDict D_det n) hmem_n).trans
    (hdec s₂))) u
  have hu1 : u ∈ s.activeKeys 0 (Nat.zero_le n) :=
    Finset.mem_map.mpr ⟨s.delPerm.symm i, Finset.mem_univ _, by
      simp only [windowEmb_apply, Nat.zero_add, HardKeyValSeed.permKeyEmb,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        liftDelPerm_apply_lt s.delPerm (s.delPerm.symm i).isLt, u, Fin.eta,
        Equiv.apply_symm_apply]⟩
  have hu2 : u ∉ s₂.activeKeys 0 (Nat.zero_le n) := fun hu => by
    obtain ⟨k, -, heq⟩ := Finset.mem_map.mp hu
    simp only [windowEmb_apply, Nat.zero_add, HardKeyValSeed.permKeyEmb, s₂, swapInitKeySeed_keys,
      swapInitKeySeed_delPerm, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      liftDelPerm_apply_lt s.delPerm k.isLt, u] at heq
    have hswap := congrArg (swapInitPerm n i) (s.keys.injective heq)
    simp only [swapInitPerm, Equiv.swap_apply_self, Equiv.swap_apply_left, Fin.ext_iff] at hswap
    have := (s.delPerm k).isLt
    omega
  simp only [hu1, hu2, ↓reduceIte] at hu_eq
  cases hu_eq

/-- Base unconditional `Ω(n)` expected cell-probe lower bound across all `2 * n ≤ U`, `1 ≤ V`,
`cells`, and `w`: every initial insertion `i : Fin n` must probe at least one cell on either `s`
or `swapInitKeySeed i s` in order for step-`n` memory to distinguish whether `s.keys i` was
inserted. -/
theorem det_expectedSeqProbes_ge_linear (withQueries : Bool) {U V n cells w : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2) :
    ((n : ℝ) / 2) ≤
      ∑' ops, (modeDist withQueries U V n hU hV ops).toReal * (D_det.seqProbes ops : ℝ) := by
  classical
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  let μ := PMF.uniformOfFintype (HardKeyValSeed U V n)
  rw [tsum_modeDist_mul_natCast withQueries hU hV]
  let stepProbe (s : HardKeyValSeed U V n) (k : ℕ) : ℕ :=
    rangeProbes D_det 0 1 (s.modeOps withQueries) k (k + 1)
  have hsum_le_seq (s : HardKeyValSeed U V n) :
      (∑ i : Fin n, stepProbe s i.val) ≤ D_det.seqProbes (s.modeOps withQueries) := by
    have htel : ∀ m : ℕ, (∑ k ∈ Finset.range m, stepProbe s k) =
        rangeProbes D_det 0 1 (s.modeOps withQueries) 0 m := fun m => by
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, rangeProbes_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih,
          ← rangeProbes_append D_det 0 1 (s.modeOps withQueries) (Nat.zero_le m) (Nat.le_succ m)]
    rw [Fin.sum_univ_eq_sum_range, htel n]
    exact rangeProbes_le_seqProbes D_det 0 1 (s.modeOps withQueries) 0 n
  have hstep_ge (i : Fin n) : (1 / 2 : ℝ) ≤ ∑ s, (μ s).toReal * (stepProbe s i.val : ℝ) := by
    have hswap_sum : (∑ s, (μ s).toReal * (stepProbe (swapInitKeySeed i s) i.val : ℝ)) =
        ∑ s, (μ s).toReal * (stepProbe s i.val : ℝ) := by
      conv_rhs => rw [← Equiv.sum_comp (swapInitKeySeed i)]
      simp only [μ, PMF.uniformOfFintype_apply]
    have h1 : (1 : ℝ) ≤ ∑ s, (μ s).toReal *
        ((stepProbe s i.val : ℝ) + (stepProbe (swapInitKeySeed i s) i.val : ℝ)) :=
      (PMF.sum_toReal μ).symm.le.trans (Finset.sum_le_sum fun s _ =>
        le_mul_of_one_le_right ENNReal.toReal_nonneg
          (by exact_mod_cast one_le_initStepProbe_add_swap withQueries hcorr i s))
    simp only [mul_add, Finset.sum_add_distrib, hswap_sum] at h1
    linarith only [h1]
  calc ((n : ℝ) / 2) = ∑ _i : Fin n, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ i : Fin n, ∑ s, (μ s).toReal * (stepProbe s i.val : ℝ) :=
        Finset.sum_le_sum fun i _ => hstep_ge i
    _ = ∑ s, (μ s).toReal * (∑ i : Fin n, (stepProbe s i.val : ℝ)) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ s, (μ s).toReal * (D_det.seqProbes (s.modeOps withQueries) : ℝ) :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le_seq s) ENNReal.toReal_nonneg

/-- Multi-level `MetaTree` aggregation theorem ([LiLiangYuZhou2023], Section 3, Proof of
Theorem 3.1, p. 12 / PDF p. 13 and Section 6, Proof of Theorem 6.1, p. 26 / PDF p. 27): if across
levels `ℓ ∈ [1, H)` (`2 ≤ H`, with `T.blockSize (ℓ + 1) ≤ n / 2` so packed blocks cover `≥ n / 2`
meta-operations at every level) every node `(ℓ + 1, b)` satisfies the `OuterLemma` dichotomy at
`(γ, t = (H - 1) * (4 * γ / 25))`, then `E[seqProbes] ≥ (H - 1) * (γ / 400) * n`. -/
theorem det_expectedSeqProbes_ge_of_outer_tree (withQueries : Bool) {U V n cells w : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (T : MetaTree) (hT_hor : T.horizon = n) {H : ℕ} (hH : 2 ≤ H)
    (hblock_half : ∀ ℓ ∈ Finset.Ico 1 H, T.blockSize (ℓ + 1) ≤ n / 2)
    {γ : ℝ} (hγ : 0 < γ)
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (houter : ∀ ℓ ∈ Finset.Ico 1 H, ∀ b < T.nodeCount (ℓ + 1),
      (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
          ∑' ops, (modeDist withQueries U V n hU hV ops).toReal *
            (T.nodeCost D_det n (modeStride withQueries) ops ℓ b : ℝ) ∨
        (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * (((H - 1 : ℕ) : ℝ) * (4 * γ / 25)) ≤
          ∑' ops, (modeDist withQueries U V n hU hV ops).toReal *
            (T.nodeProbes D_det n (modeStride withQueries) ops (ℓ + 1) b : ℝ)) :
    ((H - 1 : ℕ) : ℝ) * (γ / 400) * (n : ℝ) ≤
      ∑' ops, (modeDist withQueries U V n hU hV ops).toReal * (D_det.seqProbes ops : ℝ) := by
  classical
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  let μ := PMF.uniformOfFintype (HardKeyValSeed U V n)
  let stride := modeStride withQueries
  let h1_real : ℝ := ((H - 1 : ℕ) : ℝ)
  have hh1_pos : 0 < h1_real := Nat.cast_pos.mpr (by omega)
  let E (f : HardKeyValSeed U V n → ℕ) : ℝ := ∑ s, (μ s).toReal * (f s : ℝ)
  have hE_nn (f : HardKeyValSeed U V n → ℕ) : 0 ≤ E f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hE_sum_le (S : Finset ℕ) (f : ℕ → HardKeyValSeed U V n → ℕ)
      (g : HardKeyValSeed U V n → ℕ) (h : ∀ s, (∑ x ∈ S, f x s) ≤ g s) :
      (∑ x ∈ S, E (f x)) ≤ E g := by
    dsimp only [E]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h s) ENNReal.toReal_nonneg
  have hnode_comb (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 H) (b : ℕ)
      (hb : b ∈ Finset.range (T.nodeCount (ℓ + 1))) :
      (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
        E (fun s => T.nodeCost D_det n stride (s.modeOps withQueries) ℓ b) +
          (1 / h1_real) *
            E (fun s => T.nodeProbes D_det n stride (s.modeOps withQueries) (ℓ + 1) b) := by
    rcases houter ℓ hℓ b (Finset.mem_range.mp hb) with hc | hp
    · rw [tsum_modeDist_mul_natCast] at hc
      exact le_add_of_le_of_nonneg hc (mul_nonneg (one_div_nonneg.mpr hh1_pos.le) (hE_nn _))
    · rw [tsum_modeDist_mul_natCast] at hp
      exact le_add_of_nonneg_of_le (hE_nn _) <|
        (by rw [mul_left_comm (1 / 16 * _), ← mul_assoc (1 / h1_real),
              one_div_mul_cancel hh1_pos.ne', one_mul, mul_right_comm,
              show (1 / 16 : ℝ) * (4 * γ / 25) = γ / 100 by linarith only] :
            (1 / h1_real) * ((1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * (h1_real * (4 * γ / 25))) = _) ▸
          mul_le_mul_of_nonneg_left hp (one_div_nonneg.mpr hh1_pos.le)
  have hlhs_le : h1_real * (γ / 200) * (n : ℝ) ≤
      ∑ ℓ ∈ Finset.Ico 1 H, ∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
        (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) :=
    (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc] :
        h1_real * (γ / 200) * (n : ℝ) = ∑ _ℓ ∈ Finset.Ico 1 H, (γ / 200) * (n : ℝ)) ▸
      Finset.sum_le_sum fun ℓ hℓ => by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_left_comm (T.nodeCount (ℓ + 1) : ℝ)]
        have hhor : (n : ℝ) ≤ 2 * ((T.nodeCount (ℓ + 1) : ℝ) * (T.blockSize (ℓ + 1) : ℝ)) := by
          exact_mod_cast hT_hor ▸ T.horizon_le_two_mul_nodeCount_mul_blockSize
            ((hblock_half ℓ hℓ).trans ((Nat.div_le_self n 2).trans_eq hT_hor.symm))
        linarith only [mul_le_mul_of_nonneg_left hhor
          (div_nonneg hγ.le (by linarith only : (0 : ℝ) ≤ 200))]
  have hcost_tot :
      (∑ ℓ ∈ Finset.Ico 1 H, ∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
        E (fun s => T.nodeCost D_det n stride (s.modeOps withQueries) ℓ b)) ≤
      E (fun s => D_det.seqProbes (s.modeOps withQueries)) := by
    simp_rw [show ∀ ℓ, (∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
        E (fun s => T.nodeCost D_det n stride (s.modeOps withQueries) ℓ b)) =
        E (fun s => ∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
          T.nodeCost D_det n stride (s.modeOps withQueries) ℓ b) from fun ℓ => by
      dsimp only [E]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Nat.cast_sum]]
    exact hE_sum_le (Finset.Ico 1 H) _ _ fun s =>
      (Finset.sum_le_sum_of_subset fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2).trans
        (T.sum_nodeCost_le_seqProbes_of_height D_det n stride (s.modeOps withQueries) H)
  have hprobe_tot :
      (∑ ℓ ∈ Finset.Ico 1 H, ∑ b ∈ Finset.range (T.nodeCount (ℓ + 1)),
        (1 / h1_real) *
          E (fun s => T.nodeProbes D_det n stride (s.modeOps withQueries) (ℓ + 1) b)) ≤
      E (fun s => D_det.seqProbes (s.modeOps withQueries)) := by
    simp_rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ =>
      hE_sum_le (Finset.range (T.nodeCount (ℓ + 1))) _ _ fun s =>
        T.sum_nodeProbes_le_seqProbes D_det n stride (s.modeOps withQueries) (ℓ + 1))
      (one_div_nonneg.mpr hh1_pos.le)).trans_eq <| by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hh1_pos.ne', one_mul]
  have h1 := Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum (hnode_comb ℓ hℓ)
  simp_rw [Finset.sum_add_distrib] at h1
  rw [tsum_modeDist_mul_natCast]
  linarith only [hlhs_le, h1, hcost_tot, hprobe_tot]

end Cslib.DataStructure.Dictionary.CellProbe
