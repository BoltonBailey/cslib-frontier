/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Echelon
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Internal active-state matrix compression and layer-loop ghost-basis invariant

Proves that restricting an ROABP's layer matrices to `inst.activeStates` preserves
`inst.toMvPolynomial` (`toMvPolynomial_eq_activeCompressed_prod`) and establishes the full
layer-loop ghost-basis invariant (`ghostBasisInv_layerLoop`) backing
`Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaDecide_eq_true_iff`.

Imported privately by `SparseRazShpilka` so none of these internal compression helpers enter the
public API.

## Implementation notes

* Active-state compression is justified via `prod_compress_matrices`, which requires only that
  nonzero entries of every layer matrix land in columns inside the range of `activeStateEmb`.
* Named helpers (`activeStateEmb`, `compressedLayerMat`, `activeLayerGroups`, `prefixVars`,
  `prefixVec`) eliminate inline `let` bindings from theorem statements.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP.Internal

open Cslib.Algorithms.WordRAM.ROABP MvPolynomial

/-! ## Active-state matrix compression and layer-loop invariant -/

/-- Compressing a product of matrices to an embedded subset of indices preserves `(f a, f b)`
entries whenever every matrix has nonzero entries only in columns within `Set.range f`. -/
private theorem prod_compress_matrices {R : Type*} [CommRing R] {w w' : ℕ}
    (f : Fin w' ↪ Fin w) :
    ∀ (As : List (Matrix (Fin w) (Fin w) R)),
      (∀ A ∈ As, ∀ i j : Fin w, A i j ≠ 0 → j ∈ Set.range f) →
      ∀ (a b : Fin w'),
        (As.map fun A => Matrix.of fun x y : Fin w' => A (f x) (f y)).prod a b =
          As.prod (f a) (f b)
  | [], _, a, b => by
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, f.injective.ne h]
  | A :: Bs, hA, a, b => by
    classical
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Matrix.of_apply]
    simp_rw [prod_compress_matrices f Bs (fun B hB => hA B (List.mem_cons_of_mem A hB))]
    rw [← Finset.sum_image (f := fun x : Fin w => A (f a) x * Bs.prod x (f b))
      (g := fun x : Fin w' => f x) (fun _ _ _ _ hxy => f.injective hxy)]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hAx : A (f a) x = 0 := by
      by_contra hne
      obtain ⟨y, rfl⟩ := hA A List.mem_cons_self (f a) x hne
      exact hx (Finset.mem_image_of_mem f (Finset.mem_univ y))
    rw [hAx, zero_mul]

private theorem idxOf_eq_iff_getElem_of_nodup {l : List ℕ} (hnd : l.Nodup)
    {x : ℕ} (hx : x ∈ l) (i : Fin l.length) :
    x = l[i.val] ↔ l.idxOf x = i.val := by
  constructor
  · intro h
    rw [h, hnd.idxOf_getElem i.val i.isLt]
  · intro h
    simpa [h] using (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)).symm

/-- Embedding of compressed active-state indices into declared state indices `Fin inst.width`. -/
private def activeStateEmb (inst : ModSparseROABP) (hwf : inst.WellFormed) :
    Fin inst.activeStates.length ↪ Fin inst.width where
  toFun i := ⟨inst.activeStates[i.val], activeStates_lt_width hwf _ (List.getElem_mem i.isLt)⟩
  inj' a b hab :=
    Fin.ext ((List.Nodup.getElem_inj_iff (activeStates_nodup inst)).mp (congrArg Fin.val hab))

/-- Active-state-compressed multivariate matrix for variable `v` and sparse layer `L`. -/
noncomputable def compressedLayerMat (inst : ModSparseROABP) (hwf : inst.WellFormed)
    (v : ℕ) (L : List SparseNatCellTerm) :
    Matrix (Fin inst.activeStates.length) (Fin inst.activeStates.length)
      (MvPolynomial (Fin inst.numVars) (ZMod inst.modulus)) :=
  Matrix.of fun a b =>
    sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width v L
      (activeStateEmb inst hwf a) (activeStateEmb inst hwf b)

/-- Indexed list of exponent groups for a layer `L` under active-state compression. -/
private def activeLayerGroups (inst : ModSparseROABP) (L : List SparseNatCellTerm) :
    Fin (layerActiveExps L).length → List GroupedCellTerm := fun g =>
  (L.filter fun t => decide (t.exp = (layerActiveExps L)[g.val])).map fun t =>
    { row := inst.activeStates.idxOf t.row
      col := inst.activeStates.idxOf t.col
      coeff := t.coeff % inst.modulus }

/-- Set of variables visited by the first `k` layers of `inst`. -/
def prefixVars (inst : ModSparseROABP) (k : ℕ) : Set (Fin inst.numVars) :=
  {x | ∃ i, ∃ _ : i < k, ∃ hi' : i < inst.order.length, inst.order[i]'hi' = x.val}

/-- Row vector obtained from `e_src` after multiplying the first `k` compressed layer matrices. -/
@[expose] noncomputable def prefixVec (inst : ModSparseROABP) (hwf : inst.WellFormed) (k : ℕ)
    (j : Fin inst.activeStates.length) :
    MvPolynomial (Fin inst.numVars) (ZMod inst.modulus) :=
  (((inst.order.zip inst.layers).take k).map fun pair =>
    compressedLayerMat inst hwf pair.fst pair.snd).prod
    ⟨inst.activeStates.idxOf inst.src, activeStates_src_lt inst⟩ j

theorem toMvPolynomial_eq_activeCompressed_prod (inst : ModSparseROABP)
    (hwf : inst.WellFormed) :
    inst.toMvPolynomial =
      ((inst.order.zip inst.layers).map fun pair =>
        compressedLayerMat inst hwf pair.fst pair.snd).prod
        ⟨inst.activeStates.idxOf inst.src, activeStates_src_lt inst⟩
        ⟨inst.activeStates.idxOf inst.snk, activeStates_snk_lt inst⟩ := by
  have hemb_src :
      activeStateEmb inst hwf ⟨inst.activeStates.idxOf inst.src, activeStates_src_lt inst⟩ =
        ⟨inst.src, hwf.src_lt⟩ :=
    Fin.ext (List.getElem_idxOf (activeStates_src_lt inst))
  have hemb_snk :
      activeStateEmb inst hwf ⟨inst.activeStates.idxOf inst.snk, activeStates_snk_lt inst⟩ =
        ⟨inst.snk, hwf.snk_lt⟩ :=
    Fin.ext (List.getElem_idxOf (activeStates_snk_lt inst))
  simp only [ModSparseROABP.toMvPolynomial, hwf.src_lt, hwf.snk_lt, and_self, ↓reduceDIte]
  rw [← hemb_src, ← hemb_snk]
  symm
  have hmap :
      ((inst.order.zip inst.layers).map fun pair =>
        compressedLayerMat inst hwf pair.fst pair.snd) =
      ((inst.order.zip inst.layers).map fun pair =>
        sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd).map
        (fun A => Matrix.of fun x y =>
          A (activeStateEmb inst hwf x) (activeStateEmb inst hwf y)) := by
    simp [compressedLayerMat, List.map_map, Function.comp_def]
  rw [hmap]
  refine prod_compress_matrices (activeStateEmb inst hwf) _ (fun A hA i j hne => ?_) _ _
  obtain ⟨⟨v, L⟩, hvL, rfl⟩ := List.mem_map.mp hA
  have hvlt : v < inst.numVars := hwf.order_lt v (List.of_mem_zip hvL).1
  simp only [sparseNatLayerMvMatrix, hvlt, ↓reduceDIte, Matrix.map_apply,
    evalSparseNatLayer, Matrix.of_apply] at hne
  have hex : ∃ t ∈ L, t.row = i.val ∧ t.col = j.val := by
    by_contra hnone
    push Not at hnone
    apply hne
    rw [List.sum_eq_zero fun x hx => ?_, map_zero]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    split_ifs with hrc
    · exact (hnone t ht hrc.1 hrc.2).elim
    · rfl
  obtain ⟨t, ht, _, hcol⟩ := hex
  have hj_mem : j.val ∈ inst.activeStates :=
    hcol ▸ (mem_activeStates_of_term (List.of_mem_zip hvL).2 ht).2
  exact ⟨⟨inst.activeStates.idxOf j.val, List.idxOf_lt_length_of_mem hj_mem⟩,
    Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hj_mem))⟩

private theorem activeCompressedLayer_eq_groupedSum (inst : ModSparseROABP)
    (hwf : inst.WellFormed) (v : ℕ) (hv : v < inst.numVars)
    (L : List SparseNatCellTerm) (hL : L ∈ inst.layers) :
    compressedLayerMat inst hwf v L =
      groupedLayerMvMatrix (ZMod inst.modulus) inst.numVars inst.activeStates.length
        ⟨v, hv⟩ (layerActiveExps L) (activeLayerGroups inst L) := by
  refine Matrix.ext fun r c => ?_
  simp only [compressedLayerMat, groupedLayerMvMatrix, Matrix.of_apply, sparseNatLayerMvMatrix, hv,
    ↓reduceDIte, Matrix.map_apply, evalSparseNatLayer, map_list_sum, List.map_map]
  let fTerm : SparseNatCellTerm → MvPolynomial (Fin inst.numVars) (ZMod inst.modulus) :=
    fun t => Polynomial.aeval (X ⟨v, hv⟩ : MvPolynomial (Fin inst.numVars) (ZMod inst.modulus))
      (if t.row = (activeStateEmb inst hwf r).val ∧ t.col = (activeStateEmb inst hwf c).val then
        Polynomial.monomial t.exp (t.coeff : ZMod inst.modulus) else 0)
  change (L.map fTerm).sum = _
  rw [list_sum_partition_by_key (fun t : SparseNatCellTerm => t.exp) fTerm
    (layerActiveExps L) (List.nodup_eraseDupsBy_eq _) L
    (fun t ht => (List.mem_eraseDupsBy_eq).mpr (List.mem_map_of_mem ht))]
  have hsum_fin :
      ((layerActiveExps L).map fun e =>
        ((L.filter fun t => decide (t.exp = e)).map fTerm).sum).sum =
      ∑ g : Fin (layerActiveExps L).length,
        ((L.filter fun t => decide (t.exp = (layerActiveExps L)[g.val])).map fTerm).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp)
  rw [hsum_fin]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [activeLayerGroups, fTerm, List.map_map, Function.comp_def, List.sum_smul]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have htf := List.mem_filter.mp ht
  have hte : t.exp = (layerActiveExps L)[g.val] := of_decide_eq_true htf.right
  have hact := mem_activeStates_of_term hL htf.left
  have hrow_iff := idxOf_eq_iff_getElem_of_nodup (activeStates_nodup inst) hact.1 r
  have hcol_iff := idxOf_eq_iff_getElem_of_nodup (activeStates_nodup inst) hact.2 c
  by_cases hrc : inst.activeStates.idxOf t.row = r.val ∧ inst.activeStates.idxOf t.col = c.val
  · have hrc' : t.row = (activeStateEmb inst hwf r).val ∧
        t.col = (activeStateEmb inst hwf c).val := ⟨hrow_iff.mpr hrc.1, hcol_iff.mpr hrc.2⟩
    rw [ite_eq_left hrc', ite_eq_left hrc, hte, Polynomial.aeval_monomial, algebraMap_eq,
      ZMod.natCast_mod, smul_eq_C_mul]
  · have hrc' : ¬ (t.row = (activeStateEmb inst hwf r).val ∧
        t.col = (activeStateEmb inst hwf c).val) :=
      fun h => hrc ⟨hrow_iff.mp h.1, hcol_iff.mp h.2⟩
    simp [hrc, hrc']

private theorem prefixVars_succ (inst : ModSparseROABP) {k : ℕ}
    (hk_ord : k < inst.order.length) (hv_lt : inst.order[k]'hk_ord < inst.numVars) :
    insert (⟨inst.order[k]'hk_ord, hv_lt⟩ : Fin inst.numVars) (prefixVars inst k) =
      prefixVars inst (k + 1) := by
  ext ⟨x, hx⟩
  simp only [Set.mem_insert_iff, prefixVars, Set.mem_ofPred_eq, Fin.mk.injEq]
  grind

theorem ghostBasisInv_layerLoop (inst : ModSparseROABP)
    (hprime : inst.modulus.Prime) (hwf : inst.WellFormed) :
    ∀ k ≤ inst.layers.length,
      GhostBasisInv (prefixVars inst k)
        (((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).take k).foldl
          (processLayerNat inst.modulus)
          (EchelonState.init inst.activeStates.length (inst.activeStates.idxOf inst.src)))
        (prefixVec inst hwf k) Set.univ := by
  set states := inst.activeStates
  set groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
  intro k
  induction k with
  | zero =>
    intro _
    have hvec0 : prefixVec inst hwf 0 =
        fun j => if (⟨inst.activeStates.idxOf inst.src, activeStates_src_lt inst⟩ :
          Fin inst.activeStates.length) = j then 1 else 0 :=
      funext fun j => by simp [prefixVec, Matrix.one_apply]
    simpa only [List.take_zero, List.foldl_nil, hvec0] using
      ghostBasisInv_init (S := prefixVars inst 0) hprime (activeStates_src_lt inst)
  | succ k ih =>
    intro hk
    have hk_ord : k < inst.order.length := by grind [hwf.order_length_eq]
    let v : ℕ := inst.order[k]'hk_ord
    have hv_lt : v < inst.numVars := hwf.order_lt v (List.getElem_mem hk_ord)
    have hv_notMem : (⟨v, hv_lt⟩ : Fin inst.numVars) ∉ prefixVars inst k := by
      rintro ⟨i, hik, _, hvi⟩
      have := (List.Nodup.getElem_inj_iff hwf.order_nodup).mp hvi
      omega
    let L := inst.layers[k]'(by omega)
    have hLmem : L ∈ inst.layers := List.getElem_mem (by omega)
    have hgroups_wf : ∀ g, ∀ t ∈ activeLayerGroups inst L g, t.InBounds states.length := by
      intro g x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have hact := mem_activeStates_of_term hLmem (List.mem_filter.mp ht).left
      exact ⟨List.idxOf_lt_length_of_mem hact.1, List.idxOf_lt_length_of_mem hact.2⟩
    have hstep := processLayerNat_spec hprime hv_notMem (ih (Nat.le_of_succ_le hk))
      (layerActiveExps L) (List.nodup_eraseDupsBy_eq _) (activeLayerGroups inst L) hgroups_wf
    have hofFn : List.ofFn (activeLayerGroups inst L) =
        groupedLayerTerms inst.modulus states L :=
      List.ext_getElem (by simp) fun _ _ _ => by simp [groupedLayerTerms, activeLayerGroups, states]
    have htake_g : groupsList.take (k + 1) =
        groupsList.take k ++ [groupedLayerTerms inst.modulus states L] := by
      rw [List.take_succ_eq_append_getElem (by grind)]
      simp [groupsList, L]
    have hpref_vec :
        (fun j => ∑ q : Fin inst.activeStates.length,
          prefixVec inst hwf k q * compressedLayerMat inst hwf v L q j) =
        prefixVec inst hwf (k + 1) := funext fun j => by
      have htake_z : (inst.order.zip inst.layers).take (k + 1) =
          (inst.order.zip inst.layers).take k ++ [(v, L)] := by
        rw [List.take_succ_eq_append_getElem (by grind [hwf.order_length_eq])]
        simp [v, L]
      simp only [prefixVec, htake_z, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, Matrix.mul_apply]
    rw [htake_g, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hofFn]
    rwa [prefixVars_succ inst hk_ord hv_lt,
      ← activeCompressedLayer_eq_groupedSum inst hwf v hv_lt L hLmem, hpref_vec] at hstep

end Cslib.Algorithms.WordRAM.ROABP.Internal
