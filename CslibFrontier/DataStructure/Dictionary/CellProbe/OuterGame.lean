/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Symmetry
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Multi-Round Outer Communication Game and Outer Lemma

Protocol 1, Claims 4.1–4.6, and Lemma 3.2 (`OuterLemma`) from Section 4 (with mode-parametric
support for Section 8's update-only game) of Li, Liang, Yu, and Zhou ([LiLiangYuZhou2023]; locators
below follow `arXiv:2306.02253v3`, where printed page `p` is PDF page `p + 1`).

Pinned source: [LiLiangYuZhou2023] (`arXiv:2306.02253v3`), Section 3, Lemma 3.2, p. 12 (PDF p. 13);
Section 4.1, Eq. (1), pp. 13–14 (PDF pp. 14–15); Section 4.2, Protocol 1 and Eqs. (2)–(3),
pp. 14–16 (PDF pp. 15–17); Section 4.3, Eq. (4), Claim 4.1, Eq. (5), Claim 4.2, Eq. (6),
Definition 4.3, Lemma 4.4, Claim 4.6, Eq. (7), and Eqs. (8)–(9), pp. 16–20 (PDF pp. 17–21);
Section 8, p. 27 (PDF p. 28).

Original formalization adaptations:
1. **Deterministic `c = 1` probe cap (`Sections 4.2, 5.1, and 5.2`):** `MetaTree.IsGoodSeg`,
   `IsQualified`, and `IsCappedConsistent` incorporate `|S_A^{[i]}|, |S_B| ≤ m_ℓ * t` directly,
   superseding Claim 4.5's per-segment expectation filtering while preventing conditional probe
   inflation on `{W = 1}` in Section 5.2 Eq. (11) and Section 8.1 Step 5 (`≤ (1 / 16) * λ_{ℓ+1}`
   probe-cap loss via Markov's inequality on `nodeProbes` in `MetaTree.sum_prob_not_isGoodSeg_le`).
2. **Independent `R_outer` and `R_inner` and child-segment `m_ℓ` alignment:**
   `outer_node_lower_bound` and `outer_lemma_insertQueryDelete` separate Step 1's end-memory
   entropy budget `R_outer` from the inner-game redundancy `R_inner`, and state the inner-game
   hypotheses at child-segment length `m_ℓ = T.blockSize ℓ` (matching Section 5 Lemma 5.1, p. 21 /
   PDF p. 22, where Lemma 3.2/4.4 on pp. 12, 18 / PDF pp. 13, 19 wrote `m_{ℓ+1}`).
3. **Mode-parametric `withQueries : Bool` (`stride = 3` vs. `stride = 2`):** sharing
   `kv : Fin U → Fin V` in Bob's prior observation (as in Section 8, p. 27 / PDF p. 28) leaves
   Eq. (1)'s partition entropy `log₂ m_{ℓ+1}! - λ_{ℓ+1} log₂ m_ℓ!` unchanged while reconstructing
   `S_end` uniformly across both `insertQueryDeleteDist` and `insertDeleteDist`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.benchmarkBits`: real-valued space benchmark
  `log₂ C(U, n) + n * log₂ V`.
* `Cslib.DataStructure.Dictionary.CellProbe.IsModeSeedConsistent`: mode-parametric inner-game
  seed consistency predicate (`withQueries : Bool`).

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.nodeStart_add_rest_le`: remaining child-segments
  horizon bound under `T.nodeStop (ℓ + 1) b ≤ n`.
* `Cslib.DataStructure.Dictionary.CellProbe.outer_node_lower_bound`,
  `Cslib.DataStructure.Dictionary.CellProbe.outer_lemma_insertQueryDelete`: mode-parametric Outer
  Lemma and Lemma 3.2 on `insertQueryDeleteDist` with independent `R_outer` and `R_inner`.

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 3, 4.1–4.3, 5.1, 5.2, and 8 (`arXiv:2306.02253v3`).
* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [L. G. Kraft, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated
  Pulses*][Kraft1949]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.BitString Cslib.Probability Cslib.Probability.Coding InformationTheory
open Finset (orderSubset orderSubset_apply image_orderSubset orderSubset_congr
  orderSubset_eq_of_embSetPermEquiv_fst image_perm_trans embSetPermEquiv
  embSetPermEquiv_symm_apply embSetPermEquiv_fst embSetPermEquiv_perm_trans)
open scoped BigOperators ENNReal

/-- Information-theoretic space benchmark `log₂ C(U, n) + n * log₂ V` in real bits
([LiLiangYuZhou2023], Section 3, p. 11 / PDF p. 12 and Section 7, p. 26 / PDF p. 27). -/
noncomputable def benchmarkBits (U V n : ℕ) : ℝ :=
  Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V

@[simp]
theorem benchmarkBits_eq (U V n : ℕ) :
    benchmarkBits U V n = Real.logb 2 (U.choose n) + (n : ℝ) * Real.logb 2 V := by rfl

/-! ### Outer Game observations, Eq. (2) end-memory entropy, and Eq. (1) partition entropy -/

private theorem block_end_le {t_st F m n : ℕ} (ht_end : t_st + F * m ≤ n) (i : Fin F) :
    t_st + i.val * m + m ≤ n :=
  Nat.add_assoc t_st _ m ▸
    (Nat.add_le_add_left ((Nat.succ_mul i.val m).symm ▸ Nat.mul_le_mul_right m i.isLt) t_st).trans
      ht_end

private theorem block_elem_lt {F m : ℕ} (i : Fin F) (r : Fin m) : i.val * m + r.val < F * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m i.isLt)

/-- Bob's prior observation at node `(ℓ + 1, b)` in the Outer Game ([LiLiangYuZhou2023],
Section 4.1, p. 14 / PDF p. 15 and Section 8, p. 27 / PDF p. 28):
`(C_st, A, d, π, kv)`. -/
@[ext]
private structure BobOuterObs (U V cells w F m : ℕ) where
  startMem : Mem cells w
  inserted : Finset (Fin U)
  deleted : Fin (F * m) → Fin U
  blockPerms : Fin F → Equiv.Perm (Fin m)
  kv : Fin U → Fin V

private instance {U V cells w F m : ℕ} : Finite (BobOuterObs U V cells w F m) :=
  Finite.of_injective (fun o => (o.startMem, o.inserted, o.deleted, o.blockPerms, o.kv))
    fun a b h => by cases a; cases b; cases h; rfl

/-- Bob's observation extracted from `s : HardKeyValSeed U V n` at `[t_st, t_st + F * m)`. -/
private noncomputable def bobOuterObsOf (withQueries : Bool) {U V n cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t_st F m : ℕ) (ht_end : t_st + F * m ≤ n) (s : HardKeyValSeed U V n) :
    BobOuterObs U V cells w F m where
  startMem := memAt D_det (s.modeOps withQueries) (n + modeStride withQueries * t_st)
  inserted := s.insertedSet t_st (F * m) ht_end
  deleted r := segDeletedKeys s.keys s.delPerm t_st (F * m) ht_end r
  blockPerms i := (embSetPermEquiv (Fin U) m
    (segInsertedKeys s.keys (t_st + i.val * m) m (block_end_le ht_end i))).2
  kv := s.kv

/-- Ordered partition `(A^{[0]}, …, A^{[F - 1]})` of `A` that Bob must learn in Protocol 1. -/
private def outerTarget {U V n : ℕ} (t_st F m : ℕ) (ht_end : t_st + F * m ≤ n)
    (s : HardKeyValSeed U V n) : Fin F → Finset (Fin U) :=
  fun i => s.insertedSet (t_st + i.val * m) m (block_end_le ht_end i)

open Classical in
/-- Eq. (2) of [LiLiangYuZhou2023] (Section 4.2, p. 15 / PDF p. 16): given Bob's observation
`bobOuterObsOf`, the end-of-node memory `C_end` has conditional entropy at most `R_outer` whenever
`cells * w ≤ benchmarkBits U V n + R_outer`. -/
private theorem conditionalEntropy_endMem_le (withQueries : Bool) {U V n cells w : ℕ} {R_outer : ℝ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (hspace : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_outer)
    {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (t_st F m : ℕ) (ht_end : t_st + F * m ≤ n) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    let μ := PMF.uniformOfFintype (HardKeyValSeed U V n)
    let endMem (s : HardKeyValSeed U V n) :=
      memAt D_det (s.modeOps withQueries) (n + modeStride withQueries * (t_st + F * m))
    PMF.conditionalEntropy
      (μ.map fun s => (bobOuterObsOf withQueries D_det t_st F m ht_end s, endMem s)) ≤
      R_outer := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  dsimp only
  let μ := PMF.uniformOfFintype (HardKeyValSeed U V n)
  let t_end := t_st + F * m
  let endMem (s : HardKeyValSeed U V n) :=
    memAt D_det (s.modeOps withQueries) (n + modeStride withQueries * t_end)
  have hnU : n ≤ U := by omega
  let kvEndOfMem (C : Mem cells w) :=
    extractKeySetVals hnU hV (decodeDict D_det (n + modeStride withQueries * t_end) C)
  let inferKvEnd (o : BobOuterObs U V cells w F m) :=
    extractKeySetVals hnU hV fun u =>
      if u ∈ o.inserted then some (o.kv u).val
      else if u ∈ Finset.univ.image o.deleted then none
      else decodeDict D_det (n + modeStride withQueries * t_st) o.startMem u
  have hinfer_eq (s : HardKeyValSeed U V n) :
      inferKvEnd (bobOuterObsOf withQueries D_det t_st F m ht_end s) =
        kvEndOfMem (endMem s) := by
    dsimp only [inferKvEnd, bobOuterObsOf, kvEndOfMem, endMem, t_end]
    rw [s.decodeDict_memAt_modeOps withQueries hcorr (Nat.le_of_add_right_le ht_end),
      s.decodeDict_memAt_modeOps withQueries hcorr ht_end, s.activeKeys_add ht_end]
    refine congrArg (extractKeySetVals hnU hV) (funext fun u => ?_)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hA : u ∈ s.insertedSet t_st (F * m) ht_end
    · simp only [hA, or_true, ↓reduceIte]
    · by_cases hD : u ∈ Finset.univ.image (segDeletedKeys s.keys s.delPerm t_st (F * m) ht_end) <;>
        simp only [hA, hD, not_true_eq_false, not_false_eq_true, and_false, and_true, or_false,
          ↓reduceIte]
  have hinj_mem : PMF.entropy (μ.map fun s => (kvEndOfMem (endMem s), endMem s)) =
      PMF.entropy (μ.map endMem) := by
    simpa only [_root_.PMF.map_comp, Function.comp_def] using
      PMF.entropy_map_of_injective (μ.map endMem) (f := fun C => (kvEndOfMem C, C))
        fun _ _ h => congrArg Prod.snd h
  have hmem_le : PMF.entropy (μ.map endMem) ≤ ((cells * w : ℕ) : ℝ) :=
    (PMF.entropy_le_log_card _).trans_eq <| by
      rw [card_mem, ← pow_mul, mul_comm w, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
  let _ : Nonempty ({ K : Finset (Fin U) // K.card = n } × (Fin n → Fin V)) :=
    ⟨sizedDictEquiv U V n (nonempty_sizedDict hnU hV).some⟩
  have hunif : μ.map (fun s => kvEndOfMem (endMem s)) =
      PMF.uniformOfFintype ({ K : Finset (Fin U) // K.card = n } × (Fin n → Fin V)) := by
    have hfn : (fun s : HardKeyValSeed U V n => kvEndOfMem (endMem s)) =
        (fun ops => extractKeySetVals hnU hV
          ((Dynamic.spec U V n).run (Dictionary.empty U)
            (ops.take (n + modeStride withQueries * t_end))).1) ∘
          HardKeyValSeed.modeOps withQueries := funext fun s => by
      dsimp only [Function.comp_apply, kvEndOfMem, endMem, t_end]
      rw [s.decodeDict_memAt_modeOps withQueries hcorr ht_end,
        s.run_take_modeOps_fst withQueries ht_end, s.windowDict_eq_ite ht_end]
    rw [hfn, ← _root_.PMF.map_comp, map_modeOps_uniformOfFintype_hardKeyValSeed withQueries hU hV]
    cases withQueries
    · simpa only [modeDist_false, modeStride, Bool.false_eq_true, ↓reduceIte] using
        map_extractKeySetVals_insertDeleteDist hU hV ht_end hnU
    · simpa only [modeDist_true, modeStride, ↓reduceIte] using
        map_extractKeySetVals_insertQueryDeleteDist hU hV ht_end hnU
  have hkv_ent : PMF.entropy ((μ.map fun s => (kvEndOfMem (endMem s), endMem s)).map Prod.fst) =
      benchmarkBits U V n := by
    rw [_root_.PMF.map_comp,
      show Prod.fst ∘ (fun s => (kvEndOfMem (endMem s), endMem s)) =
        fun s => kvEndOfMem (endMem s) from rfl, hunif,
      PMF.entropy_uniform,
      (Fintype.ofEquiv_card (sizedDictEquiv U V n).symm).symm.trans (card_sizedDict U V n),
      Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by exact_mod_cast (Nat.choose_pos hnU).ne')
        (pow_pos (by exact_mod_cast hV) n).ne', Real.logb_pow]
    rfl
  have hce_step := PMF.conditionalEntropy_map_fst_ge
    (μ.map fun s => (bobOuterObsOf withQueries D_det t_st F m ht_end s, endMem s)) inferKvEnd
  simp only [_root_.PMF.map_comp, Function.comp_def, hinfer_eq] at hce_step
  refine hce_step.trans ?_
  rw [PMF.conditionalEntropy, hinj_mem, hkv_ent]
  linarith only [hmem_le, hspace]

private def insKeyOffsetEmb {n : ℕ} (t_st N : ℕ) (h : t_st + N ≤ n) :
    Fin N ↪ Fin (2 * n) :=
  (Fin.natAddEmb (n + t_st)).trans (Fin.castLEEmb (by omega))

private noncomputable def actInsKeyPerm {n : ℕ} (t_st N : ℕ) (h : t_st + N ≤ n)
    (γ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (2 * n)) :=
  γ.viaEmbedding (insKeyOffsetEmb t_st N h)

private noncomputable def actInsSeed {U V n : ℕ} (t_st N : ℕ) (h : t_st + N ≤ n)
    (γ : Equiv.Perm (Fin N)) : HardKeyValSeed U V n ≃ HardKeyValSeed U V n where
  toFun s := ⟨(actInsKeyPerm t_st N h γ).toEmbedding.trans s.keys, s.kv, s.delPerm⟩
  invFun s := ⟨(actInsKeyPerm t_st N h γ).symm.toEmbedding.trans s.keys, s.kv, s.delPerm⟩
  left_inv s := HardKeyValSeed.ext (Function.Embedding.ext fun j =>
    congrArg s.keys ((actInsKeyPerm t_st N h γ).apply_symm_apply j)) rfl rfl
  right_inv s := HardKeyValSeed.ext (Function.Embedding.ext fun j =>
    congrArg s.keys ((actInsKeyPerm t_st N h γ).symm_apply_apply j)) rfl rfl

private theorem actInsKeyPerm_lt {n t_st N : ℕ} (h : t_st + N ≤ n)
    (γ : Equiv.Perm (Fin N)) {j : Fin (2 * n)} (hj : j.val < n + t_st) :
    actInsKeyPerm t_st N h γ j = j :=
  Equiv.Perm.viaEmbedding_apply_of_notMem γ (insKeyOffsetEmb t_st N h) j fun ⟨r, hr⟩ =>
    Nat.not_le.mpr hj ((Nat.le_add_right _ r.val).trans_eq (congrArg Fin.val hr))

private theorem actInsKeyPerm_ins {n t_st N : ℕ} (h : t_st + N ≤ n)
    (γ : Equiv.Perm (Fin N)) (r : Fin N) :
    actInsKeyPerm t_st N h γ ⟨n + t_st + r.val, by have := r.isLt; omega⟩ =
      ⟨n + t_st + (γ r).val, by have := (γ r).isLt; omega⟩ :=
  Equiv.Perm.viaEmbedding_apply γ (insKeyOffsetEmb t_st N h) r

private def blockPerm {F m : ℕ} (δ : Fin F → Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (F * m)) :=
  finProdFinEquiv.symm.trans
    (({ toFun := fun p => (p.1, δ p.1 p.2)
        invFun := fun p => (p.1, (δ p.1).symm p.2)
        left_inv := fun ⟨i, r⟩ => Prod.ext rfl ((δ i).symm_apply_apply r)
        right_inv := fun ⟨i, r⟩ => Prod.ext rfl ((δ i).apply_symm_apply r) } :
      Equiv.Perm (Fin F × Fin m)).trans finProdFinEquiv)

private theorem blockPerm_apply {F m : ℕ} (δ : Fin F → Equiv.Perm (Fin m))
    (i : Fin F) (r : Fin m) :
    blockPerm δ (finProdFinEquiv (i, r)) = finProdFinEquiv (i, δ i r) := by
  simp [blockPerm]

open Classical in
/-- Eq. (1) of [LiLiangYuZhou2023] (Section 4.1, p. 14 / PDF p. 15): given Bob's observation
`bobOuterObsOf`, the ordered partition `outerTarget` has conditional entropy at least
`∑_{i < F} log₂ C((F - i) * m, m) = log₂ (F * m)! - F * log₂ m!`. -/
private theorem sum_logb_choose_le_conditionalEntropy_outerTarget (withQueries : Bool)
    {U V n cells w : ℕ} (hU : 2 * n ≤ U) (hV : 1 ≤ V)
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t_st F m : ℕ) (ht_end : t_st + F * m ≤ n) :
    letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    let μ := PMF.uniformOfFintype (HardKeyValSeed U V n)
    (∑ i : Fin F, Real.logb 2 (((F - i.val) * m).choose m)) ≤
      PMF.conditionalEntropy (μ.map fun s =>
        (bobOuterObsOf withQueries D_det t_st F m ht_end s,
         outerTarget t_st F m ht_end s)) := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  dsimp only
  set μ := PMF.uniformOfFintype (HardKeyValSeed U V n)
  set obs := bobOuterObsOf withQueries D_det t_st F m ht_end
  set tgt := outerTarget t_st F m ht_end
  set M_nat : ℕ := ∏ i : Fin F, ((F - i.val) * m).choose m
  have hch_pos (i : Fin F) : 0 < ((F - i.val) * m).choose m :=
    Nat.choose_pos (Nat.le_mul_of_pos_left m (Nat.sub_pos_of_lt i.isLt))
  have hM_pos_nat : 0 < M_nat := Finset.prod_pos fun i _ => hch_pos i
  have hlog_M : Real.logb 2 (M_nat : ℝ) =
      ∑ i : Fin F, Real.logb 2 (((F - i.val) * m).choose m) := by
    rw [Nat.cast_prod]; exact Real.logb_prod Finset.univ _ fun i _ => mod_cast (hch_pos i).ne'
  rw [← hlog_M]
  refine logb_le_conditionalEntropy_of_fiber_le μ obs tgt (Nat.cast_pos.mpr hM_pos_nat)
    fun o P => ?_
  let G := Equiv.Perm (Fin (F * m))
  let _ : Nonempty G := ⟨1⟩
  let H := Fin F → Equiv.Perm (Fin m)
  let act := actInsSeed (U := U) (V := V) t_st (F * m) ht_end
  have htake_eq (γ : G) (s : HardKeyValSeed U V n) :
      ((act γ s).modeOps withQueries).take (n + modeStride withQueries * t_st) =
        (s.modeOps withQueries).take (n + modeStride withQueries * t_st) := by
    have hk : ∀ idx : Fin (2 * n), idx.val < n + t_st → (act γ s).keys idx = s.keys idx :=
      fun idx hlt => congrArg s.keys (actInsKeyPerm_lt ht_end γ hlt)
    have hinit : initInsertSeq (act γ s).keys (fun idx => s.kv ((act γ s).keys idx)) =
        initInsertSeq s.keys (fun idx => s.kv (s.keys idx)) :=
      List.map_congr_left fun i _ => by
        simp only [hk ⟨i.val, by omega⟩ (Nat.lt_add_right t_st i.isLt)]
    cases withQueries <;>
      simp only [HardKeyValSeed.modeOps, Bool.false_eq_true, ↓reduceIte, HardKeyValSeed.ops,
        HardKeyValSeed.updateOps, modeStride, take_insertDeleteSeq, take_insertQueryDeleteSeq] <;>
      rw [show (act γ s).kv = s.kv from rfl, show (act γ s).delPerm = s.delPerm from rfl, hinit] <;>
      congr 1 <;> refine List.flatMap_congr fun j hj => ?_
    all_goals
      obtain ⟨r, hr, hget⟩ := List.mem_take_iff_getElem.mp hj
      simp only [List.length_finRange, lt_min_iff, List.getElem_finRange] at hr hget
      dsimp only [deleteInsertMetaOp, queryDeleteInsertMetaOp]
      rw [hk ⟨(s.delPerm j).val, by omega⟩ (Nat.lt_add_right t_st (s.delPerm j).isLt),
        hk ⟨n + j.val, by omega⟩ (Nat.add_lt_add_left (hget ▸ hr.1) n)]
  have hseg_full (γ : G) (s : HardKeyValSeed U V n) :
      segInsertedKeys (act γ s).keys t_st (F * m) ht_end =
        γ.toEmbedding.trans (segInsertedKeys s.keys t_st (F * m) ht_end) :=
    Function.Embedding.ext fun r => by
      simp only [act, actInsSeed, segInsertedKeys_apply, Equiv.coe_fn_mk,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      rw [show (⟨n + (t_st + r.val), by omega⟩ : Fin (2 * n)) = ⟨n + t_st + r.val, by omega⟩
          from Fin.ext (Nat.add_assoc ..).symm, actInsKeyPerm_ins ht_end γ]
      exact congrArg s.keys (Fin.ext (Nat.add_assoc ..))
  have hseg_eq (γ : G) (s : HardKeyValSeed U V n) (i : Fin F) (r : Fin m) :
      segInsertedKeys (act γ s).keys (t_st + i.val * m) m (block_end_le ht_end i) r =
        segInsertedKeys s.keys t_st (F * m) ht_end (γ (finProdFinEquiv (i, r))) := by
    refine Eq.trans ?_
      (congrArg (fun e : Fin (F * m) ↪ Fin U => e (finProdFinEquiv (i, r))) (hseg_full γ s))
    simp only [segInsertedKeys_apply]
    exact congrArg (act γ s).keys (Fin.ext (by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Nat.mul_comm, Nat.add_assoc,
        Nat.add_comm r.val]))
  let piOf (s : HardKeyValSeed U V n) : H := fun i =>
    (embSetPermEquiv (Fin U) m
      (segInsertedKeys s.keys (t_st + i.val * m) m (block_end_le ht_end i))).2
  have hobs_eq (γ : G) (s : HardKeyValSeed U V n) :
      obs (act γ s) = { obs s with blockPerms := piOf (act γ s) } :=
    BobOuterObs.ext (congrArg (fun ops => (D_det.runSeq ops).2) (htake_eq γ s))
      (by simp only [obs, bobOuterObsOf, HardKeyValSeed.insertedSet, hseg_full, image_perm_trans])
      (funext fun r => by
        simp only [obs, bobOuterObsOf, segDeletedKeys_apply, act, actInsSeed, Equiv.coe_fn_mk,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        exact congrArg s.keys (actInsKeyPerm_lt ht_end γ
          (Nat.lt_add_right t_st (s.delPerm ⟨t_st + r.val, by omega⟩).isLt))) rfl rfl
  have hinj_orbit (s : HardKeyValSeed U V n) :
      Function.Injective (fun γ : G => (piOf (act γ s), tgt (act γ s))) := by
    intro γ₁ γ₂ heq; rcases Prod.mk.inj heq with ⟨hpi, htgt⟩
    ext x; obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective x
    have hfeq := congrArg (fun e : Fin m ↪ Fin U => e r) ((embSetPermEquiv (Fin U) m).injective
      (Prod.ext (Subtype.ext (by
          rw [embSetPermEquiv_fst, embSetPermEquiv_fst]; exact congrFun htgt i))
        (congrFun hpi i)))
    exact congrArg Fin.val ((segInsertedKeys s.keys t_st (F * m) ht_end).injective
      ((hseg_eq γ₁ s i r).symm.trans (hfeq.trans (hseg_eq γ₂ s i r))))
  have hpi_block (δ : H) (γ : G) (s : HardKeyValSeed U V n) :
      piOf (act ((blockPerm δ).trans γ) s) = fun i => (δ i).trans (piOf (act γ s) i) :=
    funext fun i => by
      have hseg_b : segInsertedKeys (act ((blockPerm δ).trans γ) s).keys (t_st + i.val * m) m
            (block_end_le ht_end i) =
          (δ i).toEmbedding.trans (segInsertedKeys (act γ s).keys (t_st + i.val * m) m
            (block_end_le ht_end i)) :=
        Function.Embedding.ext fun r => by
          rw [hseg_eq _ s i r, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            hseg_eq γ s i (δ i r), Equiv.trans_apply, blockPerm_apply δ i r]
      dsimp only [piOf]; rw [hseg_b]; exact embSetPermEquiv_perm_trans (δ i) _
  have hcard_pi_fiber (s : HardKeyValSeed U V n) (π₀ : H) :
      (Finset.univ.filter fun γ : G => piOf (act γ s) = π₀).card = M_nat := by
    have hpart := PMF.card_mul_card_filter_eq_of_equiv Finset.univ (fun γ : G => piOf (act γ s))
      Finset.univ (fun _ _ => Finset.mem_univ _) π₀ fun π₁ _ => by
        let δ : H := fun i => (π₀ i).trans (π₁ i).symm
        refine ⟨Equiv.mulRight (blockPerm δ), fun _ => by simp only [Finset.mem_univ], fun γ => ?_⟩
        change piOf (act ((blockPerm δ).trans γ) s) = π₀ ↔ _
        rw [hpi_block]
        refine ⟨fun h => funext fun i => Equiv.ext fun r => by
          simpa [δ] using congrArg (fun e => e ((π₀ i).symm (π₁ i r))) (congrFun h i),
          fun h => h ▸ funext fun i => Equiv.ext fun r => by simp [δ]⟩
    dsimp only [H, G] at hpart
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin] at hpart
    rw [← Nat.prod_choose_partition_mul_pow_factorial F m, mul_comm M_nat] at hpart
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.factorial_pos m) F) hpart
  refine PMF.toReal_map_pair_le_div_nat_of_orbit_bound μ obs tgt o P act hM_pos_nat
    (fun _ _ _ => by dsimp only [μ]; rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply])
    fun s _ ⟨γ₀, hγ₀, _⟩ => ?_
  have hiff (γ : G) : obs (act γ s) = o ↔ piOf (act γ s) = o.blockPerms := by
    rw [hobs_eq γ s, ← hγ₀, hobs_eq γ₀ s]
    simp only [BobOuterObs.ext_iff, true_and, and_true]
  rw [Finset.filter_congr fun γ _ => hiff γ, hcard_pi_fiber s o.blockPerms]
  refine (Nat.mul_le_mul_right M_nat (Finset.card_le_one.mpr fun γ₁ h₁ γ₂ h₂ => ?_)).trans_eq
    (Nat.one_mul M_nat)
  rw [Finset.mem_filter] at h₁ h₂
  exact hinj_orbit s (Prod.ext (((hiff γ₁).mp h₁.2.1).trans ((hiff γ₂).mp h₂.2.1).symm)
    (h₁.2.2.trans h₂.2.2.symm))

/-! ### Protocol 1 candidate sets, message encoding, and Claims 4.1–4.2 -/

/-- Mode-parametric inner-game seed consistency (`withQueries = true` recovers `IsSeedConsistent`;
`withQueries = false` gives the update-only consistency predicate of Section 8, p. 28 / PDF p. 29,
adapted with the `c = 1` deterministic probe cap). -/
@[expose] def IsModeSeedConsistent (withQueries : Bool) {U V n cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) (γ t : ℝ) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    Prop :=
  let stride := modeStride withQueries
  let ops := s.modeOps withQueries
  ∃ hB : B.card = m,
    IsCappedConsistent D_det (n + stride * t₀) (memAt D_det ops (n + stride * t₀)) γ m t
      (elemSlice n stride ops t₀ (t₀ + m)) (s.modeCandidateOps withQueries t₀ m ht₀ B hB)

@[simp]
theorem isModeSeedConsistent_true_iff {U V n cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) (γ t : ℝ) (s : HardKeyValSeed U V n) (B : Finset (Fin U)) :
    IsModeSeedConsistent true D_det t₀ m ht₀ γ t s B ↔
      IsSeedConsistent D_det t₀ m ht₀ γ t s B := by
  simp [IsModeSeedConsistent, IsSeedConsistent, memAt, modeStride, HardKeyValSeed.modeOps,
    HardKeyValSeed.modeCandidateOps_eq]

/-- Remaining child-segments end bound
`nodeStart (ℓ + 1) b + k * blockSize ℓ + (fanout (ℓ + 1) - k) * blockSize ℓ ≤ n` when
`nodeStop (ℓ + 1) b ≤ n` and `k ≤ fanout (ℓ + 1)`. -/
theorem nodeStart_add_rest_le (T : MetaTree) {n ℓ b : ℕ}
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (k : ℕ) (hk : k ≤ T.fanout (ℓ + 1)) :
    T.nodeStart (ℓ + 1) b + k * T.blockSize ℓ + (T.fanout (ℓ + 1) - k) * T.blockSize ℓ ≤ n := by
  rwa [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hk, ← T.nodeStop_succ]

/-- Child-segment end bound `nodeStart (ℓ + 1) b + i * blockSize ℓ + blockSize ℓ ≤ n` when
`nodeStop (ℓ + 1) b ≤ n`. -/
private theorem seg_stop_le (T : MetaTree) {n ℓ b : ℕ}
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (i : Fin (T.fanout (ℓ + 1))) :
    T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ + T.blockSize ℓ ≤ n :=
  (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt i.isLt)) _).trans
    (nodeStart_add_rest_le T ht_stop i.val i.isLt.le)

/-- Candidate family `F_all^{[i]}` of all `m_ℓ`-subsets of the remaining inserted-key pool `A_rest`
at round `i` of Protocol 1 ([LiLiangYuZhou2023], Section 4.2, Protocol 1 Line 5, p. 14 / PDF
p. 15). -/
private noncomputable def outerAllCandidates {U V n : ℕ} (T : MetaTree) (ℓ b : ℕ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1))) : Finset (Finset (Fin U)) :=
  (s.insertedSet (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ)
    ((T.fanout (ℓ + 1) - i.val) * T.blockSize ℓ)
    (nodeStart_add_rest_le T ht_stop i.val i.isLt.le)).powersetCard (T.blockSize ℓ)

open Classical in
/-- Qualified candidate family `F_qual^{[i]}` at round `i` of Protocol 1 ([LiLiangYuZhou2023],
Section 4.2, Protocol 1 Line 9, p. 14 / PDF p. 15, adapted with the `c = 1` probe cap in
`IsQualified`). -/
private noncomputable def outerQualCandidates (withQueries : Bool) {U V n cells w : ℕ}
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (γ t : ℝ)
    (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1))) : Finset (Finset (Fin U)) :=
  let stride := modeStride withQueries
  let ops := s.modeOps withQueries
  let t₀ := T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ
  have ht₀ : t₀ + T.blockSize ℓ ≤ n := seg_stop_le T ht_stop i
  (outerAllCandidates T ℓ b ht_stop s i).filter fun B =>
    ∃ hB : B.card = T.blockSize ℓ,
      IsQualified D_det (n + stride * t₀) (memAt D_det ops (n + stride * t₀))
        (memAt D_det ops (n + stride * T.nodeStop (ℓ + 1) b)) γ (T.blockSize ℓ) t
        (s.modeCandidateOps withQueries t₀ (T.blockSize ℓ) ht₀ B hB)

/-- Neighbor candidate family `F_nbr^{[i]} = {B ∈ F_all^{[i]} | m_ℓ / 2 ≤ |A^{[i]} ∩ B|}`
([LiLiangYuZhou2023], Section 4.3, p. 16 / PDF p. 17). -/
private noncomputable def outerNbrCandidates {U V n : ℕ} (T : MetaTree) (ℓ b : ℕ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1))) : Finset (Finset (Fin U)) :=
  let t₀ := T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ
  have ht₀ : t₀ + T.blockSize ℓ ≤ n := seg_stop_le T ht_stop i
  (outerAllCandidates T ℓ b ht_stop s i).filter fun B =>
    T.blockSize ℓ / 2 ≤ (s.insertedSet t₀ (T.blockSize ℓ) ht₀ ∩ B).card

open Classical in
/-- Active candidate family sent in round `i` of Protocol 1: `F_qual^{[i]}` on a good segment,
otherwise `F_all^{[i]}`. -/
private noncomputable def outerRoundCandidates (withQueries : Bool) {U V n cells w : ℕ}
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (γ t : ℝ)
    (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1))) : Finset (Finset (Fin U)) :=
  if T.IsGoodSeg D_det n (modeStride withQueries) (s.modeOps withQueries) γ t ℓ b i then
    outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s i
  else
    outerAllCandidates T ℓ b ht_stop s i

open Classical in
/-- Round-`i` message `M_i` sent by Alice in Protocol 1 ([LiLiangYuZhou2023], Section 4.2,
Protocol 1 Lines 6–12, pp. 14–16 / PDF pp. 15–17): 1 indicator bit `X_i` followed by a fixed-width
index in `F_qual^{[i]}` when `X_i = 1` or in `F_all^{[i]}` when `X_i = 0`. -/
private noncomputable def outerRoundMsg (withQueries : Bool) {U V n cells w : ℕ} (T : MetaTree)
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (γ t : ℝ) (ℓ b : ℕ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1))) : List Bool :=
  let t₀ := T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ
  let C := outerRoundCandidates withQueries T D_det γ t ℓ b ht_stop s i
  decide (T.IsGoodSeg D_det n (modeStride withQueries) (s.modeOps withQueries) γ t ℓ b i) ::
    encodeMemFinset C C.card (s.insertedSet t₀ (T.blockSize ℓ) (seg_stop_le T ht_stop i))

/-- Concatenated `λ_{ℓ+1}`-round transcript `(M_1, …, M_{λ_{ℓ+1}})` of Protocol 1 after `C_end`
([LiLiangYuZhou2023], Section 4.2, Eq. (3), p. 16 / PDF p. 17). -/
private noncomputable def outerProtocolMsg (withQueries : Bool) {U V n cells w : ℕ} (T : MetaTree)
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (γ t : ℝ) (ℓ b : ℕ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n) : List Bool :=
  (List.finRange (T.fanout (ℓ + 1))).flatMap
    (outerRoundMsg withQueries T D_det γ t ℓ b ht_stop s)

private theorem mem_outerAllCandidates_self {U V n : ℕ} (T : MetaTree) (ℓ b : ℕ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1))) :
    s.insertedSet (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ) (T.blockSize ℓ)
      (seg_stop_le T ht_stop i) ∈ outerAllCandidates T ℓ b ht_stop s i := by
  dsimp only [outerAllCandidates]
  rw [Finset.mem_powersetCard]
  refine ⟨fun u hu => ?_, (Finset.card_image_of_injective _
      (segInsertedKeys _ _ _ _).injective).trans (Finset.card_fin _)⟩
  simp only [HardKeyValSeed.insertedSet, segInsertedKeys_apply, Finset.mem_image,
    Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨r, rfl⟩ := hu
  have hle : T.blockSize ℓ ≤ (T.fanout (ℓ + 1) - i.val) * T.blockSize ℓ :=
    Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt i.isLt)
  exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hle⟩, rfl⟩

private theorem mem_outerQualCandidates_self (withQueries : Bool) {U V n cells w : ℕ}
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (γ t : ℝ) (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1)))
    (hgood : T.IsGoodSeg D_det n (modeStride withQueries) (s.modeOps withQueries) γ t ℓ b i) :
    s.insertedSet (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ) (T.blockSize ℓ)
      (seg_stop_le T ht_stop i) ∈
      outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s i := by
  classical
  have hcard : (s.insertedSet (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ)
      (T.blockSize ℓ) (seg_stop_le T ht_stop i)).card = T.blockSize ℓ :=
    (Finset.card_image_of_injective _ (segInsertedKeys _ _ _ _).injective).trans (Finset.card_fin _)
  refine Finset.mem_filter.mpr ⟨mem_outerAllCandidates_self T ℓ b ht_stop s i, hcard, ?_⟩
  rw [← s.elemSlice_modeOps_eq_trueCandidate withQueries (seg_stop_le T ht_stop i)]
  have hq := T.isQualified_elemSlice_of_isGoodSeg D_det n (modeStride withQueries)
    (s.modeOps withQueries) ℓ b i hgood
  have hsp : T.nodeStop ℓ (b * T.fanout (ℓ + 1) + i.val) =
      T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ + T.blockSize ℓ :=
    (T.nodeStop_child ℓ b i.val).trans <|
      (congrArg (T.nodeStart (ℓ + 1) b + ·) (Nat.succ_mul i.val _)).trans (Nat.add_assoc ..).symm
  simpa only [T.nodeStart_child, hsp] using hq

private theorem mem_outerRoundCandidates_self (withQueries : Bool) {U V n cells w : ℕ}
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (γ t : ℝ) (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n) (s : HardKeyValSeed U V n)
    (i : Fin (T.fanout (ℓ + 1))) :
    s.insertedSet (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ) (T.blockSize ℓ)
      (seg_stop_le T ht_stop i) ∈
      outerRoundCandidates withQueries T D_det γ t ℓ b ht_stop s i := by
  dsimp only [outerRoundCandidates]
  split_ifs with hgood
  · exact mem_outerQualCandidates_self withQueries T D_det γ t ℓ b ht_stop s i hgood
  · exact mem_outerAllCandidates_self T ℓ b ht_stop s i

open Classical in
/-- Claim 4.2 ([LiLiangYuZhou2023], Section 4.3, Claim 4.2 and Eq. (6), pp. 17–18 / PDF pp. 18–19):
if the expected far-consistent candidate count on segment `i` is bounded by
`C((F - i) * m_ℓ, m_ℓ) * U ^ (-γ * m_ℓ)`, `2 ^ 64 ≤ F`, `2 ≤ U`, and `F ≤ (γ / 2) * log₂ U`, then
`Pr[¬ (F_qual^{[i]} ⊆ F_nbr^{[i]}) ∧ IsGoodSeg(i)] ≤ 1 / 8`. -/
private theorem prob_not_qualSubsetNbr_and_isGoodSeg_le_one_eighth (withQueries : Bool)
    {U V n cells w : ℕ} (hU : 2 * n ≤ U) (hU2 : 2 ≤ U) (hV : 1 ≤ V)
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    {γ t : ℝ} (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    (hF_lo : 2 ^ 64 ≤ T.fanout (ℓ + 1))
    (hF_hi : (T.fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U)
    (i : Fin (T.fanout (ℓ + 1)))
    (hexp :
      haveI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
      (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        (((((outerAllCandidates T ℓ b ht_stop s i).filter fun B =>
          (s.insertedSet (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ) (T.blockSize ℓ)
            (seg_stop_le T ht_stop i) ∩ B).card < T.blockSize ℓ / 2).filter
          (IsModeSeedConsistent withQueries D_det
            (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ) (T.blockSize ℓ)
            (seg_stop_le T ht_stop i) γ t s)).card : ℕ) : ℝ)) ≤
        (((T.fanout (ℓ + 1) - i.val) * T.blockSize ℓ).choose (T.blockSize ℓ) : ℝ) *
          (U : ℝ) ^ (-γ * (T.blockSize ℓ : ℝ))) :
    haveI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
    (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
      (if ¬ (outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s i ⊆
            outerNbrCandidates T ℓ b ht_stop s i) ∧
          T.IsGoodSeg D_det n (modeStride withQueries) (s.modeOps withQueries) γ t ℓ b i
        then (1 : ℝ) else 0)) ≤ 1 / 8 := by
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  let F := T.fanout (ℓ + 1)
  let m := T.blockSize ℓ
  let t₀ := T.nodeStart (ℓ + 1) b + i.val * m
  let ht₀ : t₀ + m ≤ n := seg_stop_le T ht_stop i
  have hpt (s : HardKeyValSeed U V n) :
      (if ¬ (outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s i ⊆
            outerNbrCandidates T ℓ b ht_stop s i) ∧
          T.IsGoodSeg D_det n (modeStride withQueries) (s.modeOps withQueries) γ t ℓ b i
        then (1 : ℝ) else 0) ≤
      (((((outerAllCandidates T ℓ b ht_stop s i).filter fun B =>
        (s.insertedSet t₀ m ht₀ ∩ B).card < m / 2).filter
        (IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t s)).card : ℕ) : ℝ) := by
    split_ifs with hbad
    · obtain ⟨B, hBQ, hBnbr⟩ := Finset.not_subset.mp hbad.1
      obtain ⟨hB_all, hB_card, hB_qual⟩ := Finset.mem_filter.mp hBQ
      have hcc := T.isCappedConsistent_of_isGoodSeg D_det n (modeStride withQueries)
        (s.modeOps withQueries) ℓ b i (ops_B := s.modeCandidateOps withQueries t₀ m ht₀ B hB_card)
        hbad.2 (by rwa [T.nodeStart_child])
      rw [T.nodeStart_child, (T.nodeStop_child ℓ b i.val).trans
        ((congrArg (T.nodeStart (ℓ + 1) b + ·) (Nat.succ_mul i.val m)).trans
          (Nat.add_assoc ..).symm)] at hcc
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hB_all, lt_of_not_ge fun hge =>
            hBnbr (Finset.mem_filter.mpr ⟨hB_all, hge⟩)⟩,
          (⟨hB_card, hcc⟩ : IsModeSeedConsistent withQueries D_det t₀ m ht₀ γ t s B)⟩⟩)
    · exact Nat.cast_nonneg _
  have hchoose_le : (((F - i.val) * m).choose m : ℝ) ≤ (2 : ℝ) ^ ((F : ℝ) * (m : ℝ)) := by
    rw [← Nat.cast_mul, Real.rpow_natCast]
    exact_mod_cast (Nat.choose_le_choose m (Nat.mul_le_mul_right m (Nat.sub_le F i.val))).trans
      (Nat.choose_le_two_pow (F * m) m)
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.two_pos hU2)
  have hUrpow : (U : ℝ) ^ (-γ * (m : ℝ)) = (2 : ℝ) ^ (-(γ * (m : ℝ) * Real.logb 2 U)) := by
    conv_lhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' hU_pos]
    rw [← Real.rpow_mul zero_le_two, mul_comm, neg_mul, neg_mul]
  have hexp_le : (F : ℝ) * (m : ℝ) - γ * (m : ℝ) * Real.logb 2 U ≤ (-3 : ℝ) := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := mod_cast T.blockSize_pos ℓ
    have hF6 : (6 : ℝ) ≤ (F : ℝ) := mod_cast le_trans (by decide : 6 ≤ 2 ^ 64) hF_lo
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith only [hF_hi] : 2 * (F : ℝ) ≤ γ * Real.logb 2 U) (zero_le_one.trans hm_ge1)
    rw [mul_right_comm γ (Real.logb 2 U) m] at h1
    linarith only [h1,
      (mul_one (6 : ℝ)) ▸ mul_le_mul hF6 hm_ge1 zero_le_one (by linarith only [hF6])]
  calc _ ≤ (((F - i.val) * m).choose m : ℝ) * (U : ℝ) ^ (-γ * (m : ℝ)) :=
        (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hpt s) ENNReal.toReal_nonneg).trans hexp
    _ ≤ ((2 : ℝ) ^ ((F : ℝ) * (m : ℝ))) * ((U : ℝ) ^ (-γ * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hchoose_le (Real.rpow_nonneg hU_pos.le _)
    _ = (2 : ℝ) ^ ((F : ℝ) * (m : ℝ) - γ * (m : ℝ) * Real.logb 2 U) := by
        rw [hUrpow, ← Real.rpow_add two_pos, sub_eq_add_neg]
    _ ≤ (2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    _ = 1 / 8 := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) from by rw [Nat.cast_ofNat],
          Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
        exact congrArg (·⁻¹) (by exact_mod_cast (rfl : 2 ^ 3 = 8))

/-! ### Protocol 1 decodability, Eq. (3), and Lemma 3.2 (`OuterLemma`) -/

private theorem modeCandidateOps_eq_of_bobOuterObs_eq (withQueries : Bool) {U V n cells w : ℕ}
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    {ht_end : T.nodeStart (ℓ + 1) b + T.fanout (ℓ + 1) * T.blockSize ℓ ≤ n}
    {s₁ s₂ : HardKeyValSeed U V n}
    (hobs : bobOuterObsOf withQueries D_det (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1))
        (T.blockSize ℓ) ht_end s₁ =
      bobOuterObsOf withQueries D_det (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1))
        (T.blockSize ℓ) ht_end s₂)
    (i : Fin (T.fanout (ℓ + 1))) (B : Finset (Fin U)) (hB : B.card = T.blockSize ℓ) :
    s₁.modeCandidateOps withQueries (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ)
      (T.blockSize ℓ) (seg_stop_le T ht_stop i) B hB =
    s₂.modeCandidateOps withQueries (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ)
      (T.blockSize ℓ) (seg_stop_le T ht_stop i) B hB := by
  have hd_full := congrArg BobOuterObs.deleted hobs
  have hpi := congrFun (congrArg BobOuterObs.blockPerms hobs) i
  have hkv := congrArg BobOuterObs.kv hobs
  dsimp only [bobOuterObsOf] at hd_full hpi hkv
  have hd : segDeletedKeys s₁.keys s₁.delPerm (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ)
      (T.blockSize ℓ) (seg_stop_le T ht_stop i) =
      segDeletedKeys s₂.keys s₂.delPerm (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ)
      (T.blockSize ℓ) (seg_stop_le T ht_stop i) := Function.Embedding.ext fun r => by
    have hr := congrFun hd_full ⟨i.val * T.blockSize ℓ + r.val, block_elem_lt i r⟩
    simp only [segDeletedKeys_apply] at hr ⊢
    have hfin : (⟨T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ + r.val,
          by have := seg_stop_le T ht_stop i; omega⟩ : Fin n) =
        ⟨T.nodeStart (ℓ + 1) b + (i.val * T.blockSize ℓ + r.val),
          by have := seg_stop_le T ht_stop i; omega⟩ :=
      Fin.ext (Nat.add_assoc ..)
    simpa only [hfin] using hr
  rw [HardKeyValSeed.modeCandidateOps_eq, HardKeyValSeed.modeCandidateOps_eq]
  cases withQueries
  · simp only [Bool.false_eq_true, ↓reduceIte, HardKeyValSeed.candidateUpdateOps_eq, hd, hpi, hkv]
  · simp only [↓reduceIte, HardKeyValSeed.candidateOps_eq, hd, hpi, hkv]

private theorem outerAll_and_qual_eq_of_prev (withQueries : Bool) {U V n cells w : ℕ}
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (γ t : ℝ) (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    {ht_end : T.nodeStart (ℓ + 1) b + T.fanout (ℓ + 1) * T.blockSize ℓ ≤ n}
    {s₁ s₂ : HardKeyValSeed U V n}
    (hobs : bobOuterObsOf withQueries D_det (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1))
        (T.blockSize ℓ) ht_end s₁ =
      bobOuterObsOf withQueries D_det (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1))
        (T.blockSize ℓ) ht_end s₂)
    (hend : memAt D_det (s₁.modeOps withQueries)
        (n + modeStride withQueries * T.nodeStop (ℓ + 1) b) =
      memAt D_det (s₂.modeOps withQueries)
        (n + modeStride withQueries * T.nodeStop (ℓ + 1) b))
    (i : Fin (T.fanout (ℓ + 1)))
    (hprev : ∀ j : Fin (T.fanout (ℓ + 1)), j.val < i.val →
      outerTarget (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1)) (T.blockSize ℓ) ht_end s₁ j =
      outerTarget (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1)) (T.blockSize ℓ) ht_end s₂ j) :
    outerAllCandidates T ℓ b ht_stop s₁ i = outerAllCandidates T ℓ b ht_stop s₂ i ∧
      outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s₁ i =
        outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s₂ i := by
  classical
  let t_st := T.nodeStart (ℓ + 1) b
  let F := T.fanout (ℓ + 1)
  let m := T.blockSize ℓ
  let stride := modeStride withQueries
  have hmem_k : ∀ k : ℕ, k ≤ i.val →
      memAt D_det (s₁.modeOps withQueries) (n + stride * (t_st + k * m)) =
        memAt D_det (s₂.modeOps withQueries) (n + stride * (t_st + k * m)) := by
    intro k hk
    induction k with
    | zero =>
      simpa only [bobOuterObsOf, Nat.zero_mul, Nat.add_zero] using
        congrArg BobOuterObs.startMem hobs
    | succ k ih =>
      let j : Fin F := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans i.isLt.le)⟩
      rw [(congrArg (t_st + ·) (Nat.succ_mul k m)).trans (Nat.add_assoc ..).symm,
        memAt_eq_runInterval_elemSlice D_det n stride _ (Nat.le_add_right _ m),
        memAt_eq_runInterval_elemSlice D_det n stride _ (Nat.le_add_right _ m),
        ih (Nat.le_of_succ_le hk),
        s₁.elemSlice_modeOps_eq_trueCandidate withQueries (seg_stop_le T ht_stop j),
        s₂.elemSlice_modeOps_eq_trueCandidate withQueries (seg_stop_le T ht_stop j)]
      refine congrArg (fun ops => (D_det.runInterval _ _ ops).2) ?_
      have hj_eq := hprev j (lt_of_lt_of_le (Nat.lt_succ_self k) hk)
      dsimp only [outerTarget] at hj_eq
      simp only [hj_eq]
      exact modeCandidateOps_eq_of_bobOuterObs_eq withQueries T D_det ℓ b ht_stop hobs j _ _
  have hfm : i.val * m + (F - i.val) * m = F * m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le i.isLt.le]
  have hrest_eq (s : HardKeyValSeed U V n) :
      s.insertedSet (t_st + i.val * m) ((F - i.val) * m)
        (nodeStart_add_rest_le T ht_stop i.val i.isLt.le) =
      s.insertedSet t_st (F * m) ht_end \
        (Finset.univ.filter fun j : Fin F => j.val < i.val).biUnion
          (outerTarget t_st F m ht_end s) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, outerTarget, HardKeyValSeed.insertedSet, segInsertedKeys_apply, Finset.mem_image]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨⟨⟨i.val * m + r.val, by omega⟩, congrArg s.keys (Fin.ext (by dsimp only; omega))⟩, ?_⟩
      rintro ⟨j, hj, r', heq⟩
      have hval := congrArg Fin.val (s.keys.injective heq)
      have hjm : j.val * m + m ≤ i.val * m :=
        (Nat.succ_mul j.val m).symm ▸ Nat.mul_le_mul_right m hj
      have := r'.isLt
      dsimp at hval
      omega
    · rintro ⟨⟨x, rfl⟩, hnot⟩
      obtain ⟨⟨j, r'⟩, hx⟩ := finProdFinEquiv.surjective x
      have hx_val : x.val = j.val * m + r'.val := by
        rw [← hx]
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Nat.mul_comm, Nat.add_comm]
      by_cases hj : j.val < i.val
      · exact (hnot ⟨j, hj, r', congrArg s.keys (Fin.ext (by dsimp; omega))⟩).elim
      · have := Nat.mul_le_mul_right m (Nat.le_of_not_lt hj)
        exact ⟨⟨x.val - i.val * m, by have := x.isLt; omega⟩,
          congrArg s.keys (Fin.ext (by dsimp; omega))⟩
  have hA_eq : s₁.insertedSet t_st (F * m) ht_end = s₂.insertedSet t_st (F * m) ht_end :=
    congrArg BobOuterObs.inserted hobs
  have hall : outerAllCandidates T ℓ b ht_stop s₁ i = outerAllCandidates T ℓ b ht_stop s₂ i := by
    dsimp only [outerAllCandidates]
    rw [hrest_eq s₁, hrest_eq s₂, hA_eq,
      Finset.biUnion_congr rfl fun j hj => hprev j (Finset.mem_filter.mp hj).2]
  refine ⟨hall, ?_⟩
  dsimp only [outerQualCandidates]
  rw [hall, hmem_k i.val le_rfl, hend]
  exact Finset.filter_congr fun B _ => exists_congr fun hB => by
    rw [modeCandidateOps_eq_of_bobOuterObs_eq withQueries T D_det ℓ b ht_stop hobs i B hB]

private theorem outerProtocolMsg_prefix_imp (withQueries : Bool) {U V n cells w : ℕ}
    (T : MetaTree) (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w)
    (γ t : ℝ) (ℓ b : ℕ) (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    {ht_end : T.nodeStart (ℓ + 1) b + T.fanout (ℓ + 1) * T.blockSize ℓ ≤ n}
    {s₁ s₂ : HardKeyValSeed U V n}
    (hobs : bobOuterObsOf withQueries D_det (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1))
        (T.blockSize ℓ) ht_end s₁ =
      bobOuterObsOf withQueries D_det (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1))
        (T.blockSize ℓ) ht_end s₂)
    (hend : memAt D_det (s₁.modeOps withQueries)
        (n + modeStride withQueries * T.nodeStop (ℓ + 1) b) =
      memAt D_det (s₂.modeOps withQueries)
        (n + modeStride withQueries * T.nodeStop (ℓ + 1) b))
    (hpref : outerProtocolMsg withQueries T D_det γ t ℓ b ht_stop s₁ <+:
      outerProtocolMsg withQueries T D_det γ t ℓ b ht_stop s₂) :
    outerTarget (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1)) (T.blockSize ℓ) ht_end s₁ =
    outerTarget (T.nodeStart (ℓ + 1) b) (T.fanout (ℓ + 1)) (T.blockSize ℓ) ht_end s₂ := by
  classical
  let F := T.fanout (ℓ + 1)
  let tailMsg (s : HardKeyValSeed U V n) (k : ℕ) : List Bool :=
    ((List.finRange F).drop k).flatMap (outerRoundMsg withQueries T D_det γ t ℓ b ht_stop s)
  let tgt := outerTarget (U := U) (V := V) (T.nodeStart (ℓ + 1) b) F (T.blockSize ℓ) ht_end
  have hstep : ∀ k : ℕ, k ≤ F →
      (∀ j : Fin F, j.val < k → tgt s₁ j = tgt s₂ j) ∧
      tailMsg s₁ k <+: tailMsg s₂ k := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa [tailMsg, outerProtocolMsg]⟩
    | succ k ih =>
      obtain ⟨hprev, htk⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin F := ⟨k, hk⟩
      have hdrop (s : HardKeyValSeed U V n) :
          tailMsg s k = outerRoundMsg withQueries T D_det γ t ℓ b ht_stop s i ++
            tailMsg s (k + 1) := by
        dsimp only [tailMsg]
        rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact hk),
          List.flatMap_cons, List.getElem_finRange]
        rfl
      rw [hdrop s₁, hdrop s₂] at htk
      obtain ⟨hall_eq, hqual_eq⟩ := outerAll_and_qual_eq_of_prev withQueries T D_det γ t ℓ b
        ht_stop hobs hend i hprev
      have hg_iff :
          T.IsGoodSeg D_det n (modeStride withQueries) (s₁.modeOps withQueries) γ t ℓ b i ↔
          T.IsGoodSeg D_det n (modeStride withQueries) (s₂.modeOps withQueries) γ t ℓ b i := by
        obtain ⟨r, hr⟩ := htk
        simpa only [outerRoundMsg, List.cons_append, List.cons.injEq, decide_eq_decide] using
          (List.cons.inj hr).1
      have hC_eq : outerRoundCandidates withQueries T D_det γ t ℓ b ht_stop s₁ i =
          outerRoundCandidates withQueries T D_det γ t ℓ b ht_stop s₂ i :=
        if_congr hg_iff hqual_eq hall_eq
      obtain ⟨hmsg_i, htk1⟩ := prefix_append_of_length_eq
        (by simp only [outerRoundMsg, List.length_cons, length_encodeMemFinset, hC_eq]) htk
      have htgt_i : tgt s₁ i = tgt s₂ i := by
        dsimp only [tgt, outerTarget]
        exact encodeMemFinset_inj
          (mem_outerRoundCandidates_self withQueries T D_det γ t ℓ b ht_stop s₁ i)
          (hC_eq.symm ▸ mem_outerRoundCandidates_self withQueries T D_det γ t ℓ b ht_stop s₂ i)
          le_rfl (by simpa only [outerRoundMsg, ← hC_eq] using (List.cons.inj hmsg_i).2)
      refine ⟨fun j hj => ?_, htk1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hprev j hlt
      · exact (Fin.ext heq : j = i) ▸ htgt_i
  exact funext fun j => (hstep F le_rfl).1 j j.isLt

open Classical in
/-- Mode-parametric Outer Lemma ([LiLiangYuZhou2023], Section 3, Lemma 3.2, p. 12 / PDF p. 13 and
Section 4, pp. 13–20 / PDF pp. 14–21): at any internal node `(ℓ + 1, b)` (`1 ≤ ℓ`,
`T.nodeStop (ℓ + 1) b ≤ n`) with `2 ^ 64 ≤ λ_{ℓ+1} ≤ (γ / 2) * log₂ U` and
`100 * R_outer ≤ m_{ℓ+1} * log₂ λ_{ℓ+1}`, if every first-half child segment satisfies the
inner-game expected far-consistent candidate bound, then either
`E[nodeCost] ≥ (γ / 100) * m_{ℓ+1}` or `E[nodeProbes] ≥ (1 / 16) * m_{ℓ+1} * t`. -/
theorem outer_node_lower_bound (withQueries : Bool) {U V n cells w : ℕ} {R_outer γ t : ℝ}
    (hU : 2 * n ≤ U) (hU2 : 2 ≤ U) (hV : 1 ≤ V)
    (hspace_outer : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_outer)
    (T : MetaTree) {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (modeHorizon withQueries n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (hγ : 0 < γ) (ht : 0 < t) {ℓ b : ℕ} (hℓ : 1 ≤ ℓ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    (hF_lo : 2 ^ 64 ≤ T.fanout (ℓ + 1))
    (hF_hi : (T.fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U)
    (hR_outer : 100 * R_outer ≤ (T.blockSize (ℓ + 1) : ℝ) * Real.logb 2 (T.fanout (ℓ + 1)))
    (hinner : ∀ i : Fin (T.fanout (ℓ + 1)), i.val < T.fanout (ℓ + 1) / 2 →
      let t₀ := T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ
      let r_rest := (T.fanout (ℓ + 1) - i.val) * T.blockSize ℓ
      let hrest : t₀ + r_rest ≤ n := nodeStart_add_rest_le T ht_stop i.val i.isLt.le
      let ht₀ : t₀ + T.blockSize ℓ ≤ n := by
        have := Nat.le_mul_of_pos_left (T.blockSize ℓ) (Nat.sub_pos_of_lt i.isLt)
        omega
      letI : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
      (∑ s : HardKeyValSeed U V n, ((PMF.uniformOfFintype (HardKeyValSeed U V n)) s).toReal *
        ((((((s.insertedSet t₀ r_rest hrest).powersetCard (T.blockSize ℓ)).filter fun B =>
          (s.insertedSet t₀ (T.blockSize ℓ) ht₀ ∩ B).card < T.blockSize ℓ / 2).filter
          (IsModeSeedConsistent withQueries D_det t₀ (T.blockSize ℓ) ht₀ γ t s)).card : ℕ) : ℝ)) ≤
        (r_rest.choose (T.blockSize ℓ) : ℝ) * (U : ℝ) ^ (-γ * (T.blockSize ℓ : ℝ))) :
    (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
        ∑' ops, (modeDist withQueries U V n hU hV ops).toReal *
          (T.nodeCost D_det n (modeStride withQueries) ops ℓ b : ℝ) ∨
      (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t ≤
        ∑' ops, (modeDist withQueries U V n hU hV ops).toReal *
          (T.nodeProbes D_det n (modeStride withQueries) ops (ℓ + 1) b : ℝ) := by
  classical
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb hU, fun _ => ⟨0, hV⟩, 1⟩⟩
  let μ := PMF.uniformOfFintype (HardKeyValSeed U V n)
  let F := T.fanout (ℓ + 1)
  let m := T.blockSize ℓ
  let t_st := T.nodeStart (ℓ + 1) b
  let stride := modeStride withQueries
  have hF_pos_nat : 0 < F := (Nat.pow_pos Nat.two_pos).trans_le hF_lo
  have hnodeStop : t_st + F * m = T.nodeStop (ℓ + 1) b := (T.nodeStop_succ ℓ b).symm
  have ht_end : t_st + F * m ≤ n := hnodeStop.trans_le ht_stop
  have hm_ge2 : 2 ≤ m := (Nat.pow_le_pow_right Nat.two_pos hℓ).trans (T.two_pow_le_blockSize ℓ)
  have hF_even : 2 ∣ F := T.even_fanout (ℓ + 1) (Nat.le_add_left 1 ℓ)
  have hexp (f : List (Dynamic.Op U) → ℕ) :
      ∑' ops, (modeDist withQueries U V n hU hV ops).toReal * (f ops : ℝ) =
        ∑ s, (μ s).toReal * (f (s.modeOps withQueries) : ℝ) := by
    rw [← map_modeOps_uniformOfFintype_hardKeyValSeed]
    exact PMF.tsum_toReal_map_mul_natCast μ (HardKeyValSeed.modeOps withQueries) _
  rw [hexp, hexp]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hcost_lt, hprobe_lt⟩
  let obs (s : HardKeyValSeed U V n) := bobOuterObsOf withQueries D_det t_st F m ht_end s
  let endMem (s : HardKeyValSeed U V n) :=
    memAt D_det (s.modeOps withQueries) (n + stride * (t_st + F * m))
  let tgt (s : HardKeyValSeed U V n) := outerTarget t_st F m ht_end s
  let msg (s : HardKeyValSeed U V n) := outerProtocolMsg withQueries T D_det γ t ℓ b ht_stop s
  -- Eq. (1), Eq. (2), and prefix-free compression -> Eq. (3)
  have heq3 : (∑ i : Fin F, Real.logb 2 (((F - i.val) * m).choose m)) - R_outer ≤
      ∑ s, (μ s).toReal * ((msg s).length : ℝ) := by
    have hpf_len : PMF.conditionalEntropy (μ.map fun s => ((obs s, endMem s), tgt s)) ≤
        ∑ s, (μ s).toReal * ((msg s).length : ℝ) :=
      conditionalEntropy_map_le_expected_length_of_prefix_imp μ (fun s => (obs s, endMem s))
        tgt msg fun s₁ _ s₂ _ hoc hp =>
          outerProtocolMsg_prefix_imp withQueries T D_det γ t ℓ b ht_stop (Prod.mk.inj hoc).1
            (by dsimp only [endMem] at hoc; rw [← hnodeStop]; exact (Prod.mk.inj hoc).2) hp
    linarith only [
      sum_logb_choose_le_conditionalEntropy_outerTarget withQueries hU hV D_det t_st F m ht_end,
      conditionalEntropy_endMem_le withQueries hU hV hspace_outer hcorr t_st F m ht_end,
      PMF.conditionalEntropy_le_add_conditionalEntropy μ obs endMem tgt, hpf_len]
  -- Upper bound E[|msg|] via Eq. (4) + Claims 4.1, 4.2, and 4.6
  set halfSet := Finset.univ.filter fun i : Fin F => i.val < F / 2
  set gap : ℝ := (1 / 4) * (m : ℝ) * Real.logb 2 F
  let goodXY (s : HardKeyValSeed U V n) (i : Fin F) : Prop :=
    T.IsGoodSeg D_det n stride (s.modeOps withQueries) γ t ℓ b i ∧
      outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s i ⊆
        outerNbrCandidates T ℓ b ht_stop s i
  let halfSum (f : HardKeyValSeed U V n → Fin F → ℝ) : ℝ :=
    ∑ i ∈ halfSet, ∑ s, (μ s).toReal * f s i
  let indGood (s : HardKeyValSeed U V n) (i : Fin F) : ℝ :=
    if T.IsGoodSeg D_det n stride (s.modeOps withQueries) γ t ℓ b i then 1 else 0
  let indBad (s : HardKeyValSeed U V n) (i : Fin F) : ℝ :=
    if ¬ (outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s i ⊆
          outerNbrCandidates T ℓ b ht_stop s i) ∧
        T.IsGoodSeg D_det n stride (s.modeOps withQueries) γ t ℓ b i
      then 1 else 0
  let indGoodXY (s : HardKeyValSeed U V n) (i : Fin F) : ℝ := if goodXY s i then 1 else 0
  have hrest_card (s : HardKeyValSeed U V n) (i : Fin F) :
      (s.insertedSet (T.nodeStart (ℓ + 1) b + i.val * T.blockSize ℓ)
        ((T.fanout (ℓ + 1) - i.val) * T.blockSize ℓ)
        (nodeStart_add_rest_le T ht_stop i.val i.isLt.le)).card = (F - i.val) * m :=
    (Finset.card_image_of_injective _ (segInsertedKeys _ _ _ _).injective).trans (Finset.card_fin _)
  have hFA_card (s : HardKeyValSeed U V n) (i : Fin F) :
      (outerAllCandidates T ℓ b ht_stop s i).card = ((F - i.val) * m).choose m :=
    (Finset.card_powersetCard _ _).trans (congrArg (·.choose m) (hrest_card s i))
  have hround_le (s : HardKeyValSeed U V n) (i : Fin F) :
      ((outerRoundMsg withQueries T D_det γ t ℓ b ht_stop s i).length : ℝ) ≤
        (2 + Real.logb 2 (((F - i.val) * m).choose m)) +
          (-gap) * (if i ∈ halfSet ∧ goodXY s i then (1 : ℝ) else 0) := by
    let C := outerRoundCandidates withQueries T D_det γ t ℓ b ht_stop s i
    have hC_pos : 1 ≤ C.card :=
      Finset.card_pos.mpr ⟨_, mem_outerRoundCandidates_self withQueries T D_det γ t ℓ b ht_stop s i⟩
    have hlen : ((outerRoundMsg withQueries T D_det γ t ℓ b ht_stop s i).length : ℝ) =
        (Nat.clog 2 C.card : ℝ) + 1 := by
      simp only [outerRoundMsg, List.length_cons, length_encodeMemFinset, Nat.cast_add,
        Nat.cast_one, C]
    by_cases hhi : i ∈ halfSet ∧ goodXY s i
    · have hclog := clog_two_lt_logb_add_one_of_le hC_pos
        (b := (outerNbrCandidates T ℓ b ht_stop s i).card)
        (Nat.cast_le.mpr (Finset.card_le_card
          (by rw [show C = _ from ite_eq_left hhi.2.1]; exact hhi.2.2)))
      have hmA := Finset.mem_powersetCard.mp (mem_outerAllCandidates_self T ℓ b ht_stop s i)
      have hi_lt : i.val < F / 2 := (Finset.mem_filter.mp hhi.1).2
      have hgap := quarter_mul_logb_le_logb_powersetCard_sub_nbr (T.even_blockSize hℓ) hm_ge2
        hF_even ((Nat.pow_le_pow_right Nat.two_pos (by decide : 20 ≤ 64)).trans hF_lo) hmA.1 hmA.2
        (by rw [hrest_card]; exact Nat.mul_le_mul_right m (by obtain ⟨q, hq⟩ := hF_even; omega))
        (by rw [hrest_card]; exact Nat.mul_le_mul_right m (Nat.sub_le F i.val))
      change gap ≤ Real.logb 2 (outerAllCandidates T ℓ b ht_stop s i).card -
        Real.logb 2 (outerNbrCandidates T ℓ b ht_stop s i).card at hgap
      rw [hFA_card s i] at hgap
      rw [hlen, ite_eq_left hhi]
      linarith only [hclog, hgap]
    · have hC_sub : C ⊆ outerAllCandidates T ℓ b ht_stop s i := by
        dsimp only [C, outerRoundCandidates]
        split_ifs
        exacts [Finset.filter_subset _ _, subset_rfl]
      have hclog := clog_two_lt_logb_add_one_of_le hC_pos (b := (((F - i.val) * m).choose m : ℝ))
        (hFA_card s i ▸ Nat.cast_le.mpr (Finset.card_le_card hC_sub))
      rw [hlen, ite_eq_right hhi]
      linarith only [hclog]
  have hlogF_ge : (64 : ℝ) ≤ Real.logb 2 F := by
    simpa only [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat] using
      Real.logb_le_logb_of_le one_lt_two (pow_pos two_pos 64)
        (by exact_mod_cast hF_lo : (2 : ℝ) ^ 64 ≤ F)
  have hsum_half : (∑ i : Fin F, ∑ s, (μ s).toReal *
        (if i ∈ halfSet ∧ goodXY s i then (1 : ℝ) else 0)) = halfSum indGoodXY := by
    rw [← Finset.sum_subset (Finset.subset_univ halfSet) fun i _ hi => by
      simp only [hi, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun s _ => ?_
    dsimp only [indGoodXY]
    by_cases h : goodXY s i <;> simp only [hi, h, and_self, and_false, ↓reduceIte]
  have hexp_msg_le : (∑ s, (μ s).toReal * ((msg s).length : ℝ)) ≤
      2 * (F : ℝ) + (∑ i : Fin F, Real.logb 2 (((F - i.val) * m).choose m)) -
        halfSum indGoodXY * gap := by
    calc (∑ s, (μ s).toReal * ((msg s).length : ℝ))
        = ∑ i : Fin F, ∑ s, (μ s).toReal *
            ((outerRoundMsg withQueries T D_det γ t ℓ b ht_stop s i).length : ℝ) := by
          dsimp only [msg, outerProtocolMsg]
          simp_rw [List.length_flatMap, ← Fin.sum_univ_def, Nat.cast_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ i : Fin F, ((2 + Real.logb 2 (((F - i.val) * m).choose m)) +
            (-gap) * ∑ s, (μ s).toReal * (if i ∈ halfSet ∧ goodXY s i then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => PMF.sum_le_affine μ (fun s => hround_le s i)
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, hsum_half, neg_mul, ← sub_eq_add_neg,
            mul_comm (F : ℝ) 2, mul_comm gap]
  -- Bound halfSum indGoodXY ≥ (3 / 16) * F
  have hclaim41 : (F : ℝ) / 4 ≤ halfSum indGood :=
    T.quarter_fanout_le_sum_prob_isGoodSeg D_det n stride μ
      (HardKeyValSeed.modeOps withQueries) hγ ht ℓ b hcost_lt.le hprobe_lt.le
  have hhalf_card : (halfSet.card : ℝ) ≤ (F : ℝ) / 2 := by
    rw [le_div_iff₀ two_pos,
      Fin.card_filter_val_lt.trans (Nat.min_eq_right (Nat.div_le_self F 2))]
    exact_mod_cast Nat.div_mul_le_self F 2
  have hclaim42_sum : halfSum indBad ≤ (F : ℝ) / 16 :=
    (Finset.sum_le_sum fun i hi =>
      prob_not_qualSubsetNbr_and_isGoodSeg_le_one_eighth withQueries hU hU2 hV T D_det ℓ b
        ht_stop hF_lo hF_hi i (hinner i (Finset.mem_filter.mp hi).2)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; linarith only [hhalf_card])
  have hgoodXY_ge : (3 / 16 : ℝ) * (F : ℝ) ≤ halfSum indGoodXY := by
    have hdiff : halfSum indGoodXY = halfSum indGood - halfSum indBad := by
      dsimp only [halfSum]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => congrArg _ ?_
      dsimp only [indGoodXY, indGood, indBad, goodXY]
      by_cases h1 : T.IsGoodSeg D_det n stride (s.modeOps withQueries) γ t ℓ b i <;>
        by_cases h2 : outerQualCandidates withQueries T D_det γ t ℓ b ht_stop s i ⊆
          outerNbrCandidates T ℓ b ht_stop s i <;>
        simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
          ↓reduceIte, sub_zero, sub_self]
    linarith only [hdiff, hclaim41, hclaim42_sum]
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF_pos_nat
  have h128F := mul_le_mul_of_nonneg_right
    ((show (128 : ℝ) = 2 * 64 by linarith only) ▸
      mul_le_mul (mod_cast hm_ge2 : (2 : ℝ) ≤ m) hlogF_ge (by linarith only) (by linarith only))
    hF_pos.le
  rw [mul_right_comm (m : ℝ) (Real.logb 2 F) (F : ℝ)] at h128F
  have hprod_ge : (3 / 64 : ℝ) * ((m : ℝ) * (F : ℝ) * Real.logb 2 F) ≤ halfSum indGoodXY * gap := by
    have h := mul_le_mul_of_nonneg_right hgoodXY_ge
      (mul_nonneg (mul_nonneg (by linarith only : (0 : ℝ) ≤ 1 / 4) (Nat.cast_nonneg m))
        (by linarith only [hlogF_ge]))
    change _ ≤ halfSum indGoodXY * gap at h
    linarith only [h]
  rw [show (T.blockSize (ℓ + 1) : ℝ) = (m : ℝ) * (F : ℝ) by
    simp only [MetaTree.blockSize_succ, Nat.cast_mul, m, F]] at hR_outer
  linarith only [heq3, hexp_msg_le, hR_outer, h128F, hprod_ge, hF_pos]

/-- **Lemma 3.2 (`OuterLemma`)** on `insertQueryDeleteDist` ([LiLiangYuZhou2023], Section 3,
Lemma 3.2, p. 12 / PDF p. 13 and Section 4, pp. 13–20 / PDF pp. 14–21, with independent
`R_outer`, `R_inner`, and child-segment `m_ℓ` alignment): either
`E[nodeCost] ≥ (γ / 100) * m_{ℓ+1}` or `E[nodeProbes] ≥ (1 / 16) * m_{ℓ+1} * t`. -/
theorem outer_lemma_insertQueryDelete {U V n cells w : ℕ} {R_outer R_inner γ t : ℝ}
    (hU : 4 * n ≤ U) (hV : 1 ≤ V)
    (hspace_outer : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_outer)
    (hspace_inner : ((cells * w : ℕ) : ℝ) ≤ benchmarkBits U V n + R_inner)
    (T : MetaTree) {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
    (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
      (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
    (hγ : 0 < γ) (ht : 0 < t) {ℓ b : ℕ} (hℓ : 1 ≤ ℓ)
    (ht_stop : T.nodeStop (ℓ + 1) b ≤ n)
    (hm_lo : (n : ℝ) ^ (1 - γ / 2) ≤ (T.blockSize ℓ : ℝ))
    (hF_lo : 2 ^ 64 ≤ T.fanout (ℓ + 1))
    (hF_hi : (T.fanout (ℓ + 1) : ℝ) ≤ (γ / 2) * Real.logb 2 U)
    (hR_outer : 100 * R_outer ≤ (T.blockSize (ℓ + 1) : ℝ) * Real.logb 2 (T.fanout (ℓ + 1)))
    (hbudget_inner : R_inner + 11 * (T.blockSize ℓ : ℝ) + 6 * (T.blockSize ℓ : ℝ) * t +
      γ * (T.blockSize ℓ : ℝ) * (w : ℝ) + (3 / 2) * γ * (T.blockSize ℓ : ℝ) * Real.logb 2 U ≤
      ((T.blockSize ℓ : ℝ) / 2) * Real.logb 2 ((U : ℝ) / (n : ℝ))) :
    (γ / 100) * (T.blockSize (ℓ + 1) : ℝ) ≤
        ∑' ops, (insertQueryDeleteDist U V n (by omega) hV ops).toReal *
          (T.nodeCost D_det n 3 ops ℓ b : ℝ) ∨
      (1 / 16) * (T.blockSize (ℓ + 1) : ℝ) * t ≤
        ∑' ops, (insertQueryDeleteDist U V n (by omega) hV ops).toReal *
          (T.nodeProbes D_det n 3 ops (ℓ + 1) b : ℝ) := by
  have hm_ge2 : 2 ≤ T.blockSize ℓ :=
    (Nat.pow_le_pow_right (by omega) hℓ).trans (T.two_pow_le_blockSize ℓ)
  have hU2 : 2 ≤ U := by
    have hF_ge2 : 2 ≤ T.fanout (ℓ + 1) := T.two_le_fanout (Nat.le_add_left 1 ℓ)
    have h1 : 2 * T.blockSize ℓ ≤ T.blockSize ℓ * T.fanout (ℓ + 1) := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hF_ge2
    have h2 : T.blockSize (ℓ + 1) ≤ T.nodeStop (ℓ + 1) b :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
    rw [T.blockSize_succ] at h2; omega
  exact
    outer_node_lower_bound true (by omega) hU2 hV hspace_outer T
      (by simpa only [modeHorizon, modeStride, ↓reduceIte,
        (Nat.add_comm (3 * n) n).symm.trans (Nat.succ_mul 3 n).symm] using hcorr)
      hγ ht hℓ ht_stop hF_lo hF_hi hR_outer fun i hi => by
        have hrest_ge : 2 * T.blockSize ℓ ≤ (T.fanout (ℓ + 1) - i.val) * T.blockSize ℓ :=
          Nat.mul_le_mul_right _ (by
            have h4 : 4 ≤ T.fanout (ℓ + 1) := le_trans (by decide : 4 ≤ 2 ^ 64) hF_lo
            clear hF_lo
            omega)
        classical
        dsimp only
        simp_rw [Finset.filter_congr fun B _ => isModeSeedConsistent_true_iff D_det _ _ _ γ t _ B]
        exact expected_card_cappedConsistent_segmentRest_lt_half_le hU hV hγ hm_lo
          hspace_inner hbudget_inner hcorr hm_ge2 hrest_ge
          (nodeStart_add_rest_le T ht_stop i.val i.isLt.le)

end Cslib.DataStructure.Dictionary.CellProbe
