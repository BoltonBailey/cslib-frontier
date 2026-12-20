/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Canonical MSF Decision-Tree Complexity `T*(m, n)` and Lower Bound

A step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), formalizing the canonical
worst-case complexity function `T*(m, n)` and Propositions 5.1–5.2 (§5.1, p. 25):
isomorphism invariance (`optDepth_reindex`) and embedding monotonicity (`optDepth_le_of_inj`,
`optDepth_le_of_submask`), equivalence of the `≤ m` and exact-`m` definitions of `optDepthMN` for
`m ≤ n.choose 2` (`optDepthMN_eq_exact`), the generic query-program upper bound
(`optDepthMN_le_of_freeM`), the cycle-cover lower bound `m ≤ 2 * optDepthMN m n`
(`le_two_mul_optDepthMN`), and monotonicity (`optDepthMN_mono_m`, `optDepthMN_mono_n`).

## Main definitions

* `Cslib.Query.MinimumSpanningForest.optDepthMN`: worst-case optimal comparison depth `T*(m, n)`
  over simple graphs on `n` vertices with at most `m` edges (equal to the exact-`m` maximum when
  `m ≤ n.choose 2` by `optDepthMN_eq_exact`).

## Main results

* `Cslib.Query.MinimumSpanningForest.msf_reindex_perm`,
  `Cslib.Query.MinimumSpanningForest.optDepth_reindex`,
  `Cslib.Query.MinimumSpanningForest.optDepth_le_of_inj`: isomorphism invariance and supergraph /
  embedding monotonicity of `optDepth`.
* `Cslib.Query.MinimumSpanningForest.optDepthMN_eq_exact`: equivalence with the exact-`m`-edge
  maximum for `m ≤ n.choose 2`.
* `Cslib.Query.MinimumSpanningForest.optDepth_le_optDepthMN_of_isSimple`: any `e`-edge `n`-vertex
  simple graph with `e ≤ m` satisfies `optDepth ends ≤ optDepthMN m n`.
* `Cslib.Query.MinimumSpanningForest.optDepthMN_le_of_freeM`: uniform upper bound from any
  monotone comparison-query MSF family.
* `Cslib.Query.MinimumSpanningForest.le_two_mul_optDepthMN`: Proposition 5.1 of
  [PettieRamachandran2002], `m ≤ 2 * optDepthMN m n` for `3 ≤ m`, `3 ≤ n`, `m ≤ n.choose 2`.
* `Cslib.Query.MinimumSpanningForest.optDepthMN_mono_m`,
  `Cslib.Query.MinimumSpanningForest.optDepthMN_mono_n`: Proposition 5.2 of
  [PettieRamachandran2002] (`optDepthMN m₁ n ≤ optDepthMN m₂ n` and vertex monotonicity).
-/

public section

namespace Cslib.Query.MinimumSpanningForest

/-! ## Reindexing and Canonical Reduction of Simple Graphs -/

theorem joins_reindex {E₁ E₂ V₁ V₂ : Type*} (ends₁ : E₁ → Sym2 V₁) (ends₂ : E₂ → Sym2 V₂)
    (ι : E₁ ↪ E₂) (φ : V₁ ↪ V₂)
    (hEnds : ∀ i : E₁, Sym2.map φ (ends₁ i) = ends₂ (ι i))
    (S : Finset E₁) (u v : V₁) :
    Cslib.Multigraph.Joins ends₁ (S : Set E₁) u v ↔
      Cslib.Multigraph.Joins ends₂ ((S.map ι : Finset E₂) : Set E₂) (φ u) (φ v) := by
  refine ⟨Cslib.Multigraph.Joins.lift φ fun e he a b hab =>
      Cslib.Multigraph.Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e, he, rfl⟩))
        (by simpa [hab] using (hEnds e).symm), fun hc => ?_⟩
  let pull : V₂ → V₁ := Function.extend φ id (fun _ => u)
  have hpull : ∀ a : V₁, pull (φ a) = a := fun a => φ.injective.extend_apply id _ a
  have hmap : Cslib.Multigraph.Joins ends₁ (S : Set E₁) (pull (φ u)) (pull (φ v)) :=
    Cslib.Multigraph.Joins.lift pull (fun g hg a b hab => by
      obtain ⟨e, heS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hg)
      induction he : ends₁ e using Sym2.ind with | _ a₁ b₁ =>
      have hsym : s(φ a₁, φ b₁) = s(a, b) := by rw [← Sym2.map_mk (f := φ), ← he, hEnds e, hab]
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [hpull] using Cslib.Multigraph.Joins.of_mem heS he
      · simpa only [hpull] using (Cslib.Multigraph.Joins.of_mem heS he).symm) hc
  rwa [hpull u, hpull v] at hmap

/-- Transport `Cslib.Multigraph.msf` across any edge/vertex embedding whose external edges weigh
at least as much as every embedded edge (unifies `msf_reindex_perm` and `optDepth_le_of_inj`). -/
private theorem msf_preimage_emb {e₁ e₂ n₁ n₂ : ℕ} {W₂ : Type*} [LinearOrder W₂]
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (ι : Fin e₁ ↪ Fin e₂) (φ : Fin n₁ ↪ Fin n₂)
    (hEnds : ∀ i : Fin e₁, Sym2.map φ (ends₁ i) = ends₂ (ι i))
    (p₁ : Equiv.Perm (Fin e₁)) (w₂ : Fin e₂ → W₂)
    (hord : ∀ a b : Fin e₁, p₁ a < p₁ b ↔ w₂ (ι a) < w₂ (ι b))
    (hlight : ∀ (f : Fin e₂) (i : Fin e₁), w₂ f < w₂ (ι i) → f ∈ Set.range ι) :
    (Cslib.Multigraph.msf ends₂ w₂ Finset.univ).preimage ι ι.injective.injOn =
      Cslib.Multigraph.msf ends₁ p₁ Finset.univ := by
  ext i
  rw [Finset.mem_preimage]
  induction hi : ends₁ i using Sym2.ind with | _ u v =>
  rw [Cslib.Multigraph.mem_msf_iff w₂ (by rw [← hEnds i, hi, Sym2.map_mk]),
    Cslib.Multigraph.mem_msf_iff p₁ hi]
  simp only [Finset.mem_univ, true_and]
  have hset : {f : Fin e₂ | w₂ f < w₂ (ι i)} =
      (((Finset.univ.filter fun j : Fin e₁ => p₁ j < p₁ i).map ι : Finset _) : Set _) :=
    Set.ext fun f => by
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun hf => let ⟨j, hj⟩ := hlight f i hf; ⟨j, (hord j i).mpr (hj ▸ hf), hj⟩,
        fun ⟨j, hj, hfj⟩ => hfj ▸ (hord j i).mp hj⟩
  rw [hset, show {f : Fin e₁ | p₁ f < p₁ i} =
    ((Finset.univ.filter fun j : Fin e₁ => p₁ j < p₁ i : Finset _) : Set _) from Set.ext fun _ =>
      by simp]
  exact not_congr (joins_reindex ends₁ ends₂ ι φ hEnds _ u v).symm

/-- Transport `Cslib.Multigraph.msf` along an edge/vertex embedding equivalence preserving order. -/
theorem msf_reindex_perm {e₁ e₂ n₁ n₂ : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (σ : Fin e₁ ≃ Fin e₂) (φ : Fin n₁ ↪ Fin n₂)
    (hEnds : ∀ i : Fin e₁, Sym2.map φ (ends₁ i) = ends₂ (σ i))
    (p₁ : Equiv.Perm (Fin e₁)) (p₂ : Equiv.Perm (Fin e₂))
    (hp : ∀ a b : Fin e₁, (p₁ a).val < (p₁ b).val ↔ (p₂ (σ a)).val < (p₂ (σ b)).val) :
    Cslib.Multigraph.msf ends₂ p₂ Finset.univ =
      (Cslib.Multigraph.msf ends₁ p₁ Finset.univ).map σ.toEmbedding := by
  have hpre := msf_preimage_emb ends₁ ends₂ σ.toEmbedding φ hEnds p₁ p₂
    (fun a b => hp a b) fun f _ _ => ⟨σ.symm f, σ.apply_symm_apply f⟩
  ext g
  have hmem := Finset.ext_iff.mp hpre (σ.symm g)
  simp only [Finset.mem_preimage, Equiv.coe_toEmbedding, σ.apply_symm_apply] at hmem
  simpa [Finset.mem_map, σ.eq_symm_apply] using hmem

private def findPre {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) (x : Fin e₂) : Option (Fin e₁) :=
  (List.finRange e₁).find? fun a => decide (ι a = x)

private theorem findPre_some {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) {x : Fin e₂} {a : Fin e₁}
    (h : findPre ι x = some a) : ι a = x :=
  of_decide_eq_true (List.find?_some (p := fun b => decide (ι b = x)) h)

private theorem findPre_eq_some {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) (a : Fin e₁) :
    findPre ι (ι a) = some a := by
  cases h : findPre ι (ι a) with
  | none =>
    have hnone := List.find?_eq_none.mp h a (List.mem_finRange a)
    simp at hnone
  | some b => exact congrArg some (ι.injective (findPre_some ι h))

private noncomputable def MSFTree.restrictEmb {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) :
    MSFDT e₂ → MSFDT e₁
  | .leaf ans => .leaf (ans.preimage ι ι.injective.injOn)
  | .node x y l r =>
    match findPre ι x, findPre ι y with
    | some a, some b => .node a b (l.restrictEmb ι) (r.restrictEmb ι)
    | some _, none => l.restrictEmb ι
    | none, some _ => r.restrictEmb ι
    | none, none => if x.val < y.val then l.restrictEmb ι else r.restrictEmb ι

private theorem MSFTree.restrictEmb_depth_le {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) (T : MSFDT e₂) :
    (T.restrictEmb ι).depth ≤ T.depth := by
  induction T with
  | leaf _ => simp [restrictEmb, depth]
  | node x y l r ihl ihr =>
    dsimp only [restrictEmb]
    cases findPre ι x <;> cases findPre ι y <;> dsimp only
    · split_ifs <;> simp only [depth] <;> omega
    all_goals simp only [depth]; omega

private theorem MSFTree.restrictEmb_eval {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂)
    (p₁ : Equiv.Perm (Fin e₁)) (w₂ : Fin e₂ → ℕ) (p₂ : Equiv.Perm (Fin e₂))
    (hw₂ : ∀ x y, (p₂ x).val < (p₂ y).val ↔ w₂ x < w₂ y)
    (hmatch : ∀ x, match findPre ι x with | some a => w₂ x = (p₁ a).val | none => w₂ x = e₁ + x.val)
    (T : MSFDT e₂) :
    (T.restrictEmb ι).eval p₁ = (T.eval p₂).preimage ι ι.injective.injOn := by
  induction T with
  | leaf ans => rfl
  | node x y l r ihl ihr =>
    have hx_spec := hmatch x
    have hy_spec := hmatch y
    dsimp only [restrictEmb, eval]
    cases hx : findPre ι x <;> cases hy : findPre ι y <;>
      simp only [hx, hy] at hx_spec hy_spec <;>
      simp only [eval, hw₂ x y, hx_spec, hy_spec]
    · simp only [Nat.add_lt_add_iff_left]
      split_ifs <;> assumption
    · rename_i b
      have := (p₁ b).isLt
      simp only [show ¬(e₁ + x.val < (p₁ b).val) by omega, ↓reduceIte, ihr]
    · rename_i a
      have := (p₁ a).isLt
      simp only [show (p₁ a).val < e₁ + y.val by omega, ↓reduceIte, ihl]
    · split_ifs <;> assumption

/-- Embedding monotonicity of optimal decision-tree depth: adding edges and embedding vertices
cannot decrease `optDepth`. -/
theorem optDepth_le_of_inj {e₁ e₂ n₁ n₂ : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (ι : Fin e₁ ↪ Fin e₂) (φ : Fin n₁ ↪ Fin n₂)
    (hEnds : ∀ i : Fin e₁, Sym2.map φ (ends₁ i) = ends₂ (ι i)) :
    optDepth ends₁ ≤ optDepth ends₂ := by
  obtain ⟨T₂, hcorr₂, hd₂⟩ := exists_opt_msfDT ends₂
  have hcorr₁ : (T₂.restrictEmb ι).Correct ends₁ := (MSFDT.correct_iff _ _).mpr fun p₁ => by
    let w₂ : Fin e₂ → ℕ := fun x =>
      match findPre ι x with | some a => (p₁ a).val | none => e₁ + x.val
    have hw₂ : Function.Injective w₂ := fun x y h => by
      dsimp only [w₂] at h
      cases hx : findPre ι x <;> cases hy : findPre ι y <;> simp only [hx, hy] at h
      · exact Fin.ext (by omega)
      · rename_i b
        have := (p₁ b).isLt
        omega
      · rename_i a
        have := (p₁ a).isLt
        omega
      · rename_i a b
        exact (findPre_some ι hx).symm.trans (p₁.injective (Fin.ext h) ▸ findPre_some ι hy)
    let p₂ := orderPerm w₂ hw₂
    have heval := T₂.restrictEmb_eval ι p₁ w₂ p₂ (orderPerm_lt_iff w₂ hw₂)
      fun x => by cases hx : findPre ι x <;> simp [w₂, hx]
    rw [heval, (MSFDT.correct_iff _ _).mp hcorr₂ p₂,
      msf_congr_lt ends₂ p₂ w₂ Finset.univ (orderPerm_lt_iff w₂ hw₂)]
    refine msf_preimage_emb ends₁ ends₂ ι φ hEnds p₁ w₂
      (fun _ _ => by simp [w₂, findPre_eq_some]) fun f i hlt => ?_
    cases hf : findPre ι f with
    | none =>
      simp only [w₂, hf, findPre_eq_some] at hlt
      have := (p₁ i).isLt
      omega
    | some j => exact ⟨j, findPre_some ι hf⟩
  exact (optDepth_le_of_correct hcorr₁).trans ((T₂.restrictEmb_depth_le ι).trans hd₂.le)

theorem optDepth_reindex {e₁ e₂ n₁ n₂ : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (σ : Fin e₁ ≃ Fin e₂) (φ : Fin n₁ ↪ Fin n₂)
    (hEnds : ∀ i : Fin e₁, Sym2.map φ (ends₁ i) = ends₂ (σ i)) :
    optDepth ends₁ = optDepth ends₂ := by
  have heq : e₁ = e₂ := by simpa using Fintype.card_congr σ
  obtain ⟨T₁, hcorr₁, hd₁⟩ := exists_opt_msfDT ends₁
  refine le_antisymm (optDepth_le_of_inj ends₁ ends₂ σ.toEmbedding φ hEnds) <|
    (optDepth_le_of_correct (T := (T₁.mapLeaves (Finset.map σ.toEmbedding)).liftEmb σ)
      ((MSFDT.correct_iff _ _).mpr fun p => by
        let c : Equiv.Perm (Fin e₁) := σ.trans (p.trans (Fin.castOrderIso heq.symm).toEquiv)
        rw [MSFTree.liftEmb_eval σ _ c p (fun _ _ => by simp [c, Fin.castOrderIso]),
          MSFTree.mapLeaves_eval, (MSFDT.correct_iff _ _).mp hcorr₁ c,
          msf_reindex_perm ends₁ ends₂ σ φ hEnds c p
            (fun _ _ => by simp [c, Fin.castOrderIso])])).trans
      (by simp [hd₁])

theorem optDepth_endsOfMask_le {r₁ r₂ mask : ℕ} (hrr : r₁ ≤ r₂)
    (hmask : mask < 2 ^ r₁.choose 2) :
    optDepth (endsOfMask r₁ mask) = optDepth (endsOfMask r₂ mask) := by
  have hmap := maskEdgePairs_cast hrr hmask
  refine optDepth_reindex (endsOfMask r₁ mask) (endsOfMask r₂ mask)
    (Fin.castOrderIso (by rw [hmap, List.length_map] : (maskEdgePairs r₁ mask).length = _)).toEquiv
    (Fin.castLEEmb hrr) fun i => ?_
  dsimp only [endsOfMask]
  simp only [Fin.getElem_fin, List.getElem_of_eq hmap, List.getElem_map]
  rfl

private theorem length_maskEdgePairs_maskOfFinset {n : ℕ} (S : Finset (Fin (n.choose 2))) :
    (maskEdgePairs n (maskOfFinset S)).length = S.card := by
  rw [length_maskEdgePairs, ← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  exact congrArg Finset.card <| Finset.ext fun j => by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk,
      testBit_maskOfFinset, decide_eq_true_eq]
    exact ⟨fun ⟨_, hj, hmem⟩ => ⟨⟨j, hj⟩, hmem, rfl⟩,
      fun ⟨x, hx, hxj⟩ => hxj ▸ ⟨x.isLt, x.isLt, hx⟩⟩

private theorem exists_ordered_pair_of_not_isDiag {n : ℕ} {s : Sym2 (Fin n)} (hnd : ¬ s.IsDiag) :
    ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧ s = s(p.1, p.2) := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hnd
    have hne : a.val ≠ b.val := fun h => hnd (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), hlt, rfl⟩
    · exact ⟨(b, a), hgt, Sym2.eq_swap⟩

private theorem idxOf_eq_iff_of_mem {α : Type*} [DecidableEq α] {ys : List α} {x y : α}
    (hx : x ∈ ys) (hy : y ∈ ys) : ys.idxOf x = ys.idxOf y ↔ x = y :=
  ⟨fun h => by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hx),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
    simp only [h], congrArg ys.idxOf⟩

theorem optDepth_eq_endsOfMask_of_isSimple {e n : ℕ} (ends : Fin e → Sym2 (Fin n))
    (hG : IsSimple ends) :
    ∃ mask < 2 ^ n.choose 2, (maskEdgePairs n mask).length = e ∧
      optDepth ends = optDepth (endsOfMask n mask) := by
  classical
  have hG' := (isSimple_iff ends).mp hG
  choose pairOf hpair_lt hpair_sym2 using fun i => exists_ordered_pair_of_not_isDiag (hG'.1 i)
  let idxFun : Fin e ↪ Fin (n.choose 2) :=
    ⟨fun i => ⟨Nat.pairIdx (pairOf i).1.val (pairOf i).2.val,
        Nat.pairIdx_lt_choose_two (hpair_lt i) (pairOf i).2.isLt⟩,
     fun i₁ i₂ heq =>
       let ⟨h1, h2⟩ := Nat.pairIdx_inj (hpair_lt i₁) (hpair_lt i₂) (congrArg Fin.val heq)
       hG'.2 (by rw [hpair_sym2 i₁, hpair_sym2 i₂, Prod.ext (Fin.ext h1) (Fin.ext h2)])⟩
  let mask := maskOfFinset (Finset.univ.map idxFun)
  have hmem_iff (k : ℕ) : mask.testBit k = true ↔ ∃ i : Fin e, (idxFun i).val = k := by
    simp only [mask, testBit_maskOfFinset, decide_eq_true_eq, Finset.mem_map, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨_, i, hi⟩ => ⟨i, congrArg Fin.val hi⟩,
      fun ⟨i, hi⟩ => ⟨hi ▸ (idxFun i).isLt, i, Fin.ext hi⟩⟩
  have hmem_pairs (i : Fin e) : pairOf i ∈ maskEdgePairs n mask :=
    mem_maskEdgePairs_iff.mpr ⟨hpair_lt i, (hmem_iff _).mpr ⟨i, rfl⟩⟩
  let f : Fin e → Fin (maskEdgePairs n mask).length := fun i =>
    ⟨(maskEdgePairs n mask).idxOf (pairOf i), List.idxOf_lt_length_of_mem (hmem_pairs i)⟩
  have hf_get (i : Fin e) : (maskEdgePairs n mask)[(f i).val] = pairOf i :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_pairs i))
  let σ : Fin e ≃ Fin (maskEdgePairs n mask).length := Equiv.ofBijective f
    ⟨fun i₁ i₂ he => hG'.2 <| by
        rw [hpair_sym2 i₁, hpair_sym2 i₂,
          (idxOf_eq_iff_of_mem (hmem_pairs i₁) (hmem_pairs i₂)).mp (congrArg Fin.val he)],
     fun k => by
        obtain ⟨hlt, htb⟩ := mem_maskEdgePairs_iff.mp (List.getElem_mem k.isLt)
        obtain ⟨i, hi⟩ := (hmem_iff _).mp htb
        have ⟨h1, h2⟩ := Nat.pairIdx_inj (hpair_lt i) hlt hi
        exact ⟨i, Fin.ext ((maskEdgePairs_nodup n mask).getElem_inj_iff.mp
          ((hf_get i).trans (Prod.ext (Fin.ext h1) (Fin.ext h2))))⟩⟩
  refine ⟨mask, maskOfFinset_lt _, by simpa using Fintype.card_congr σ.symm,
    optDepth_reindex ends (endsOfMask n mask) σ (Equiv.refl (Fin n)).toEmbedding fun i => ?_⟩
  change Sym2.map id (ends i) =
    s((maskEdgePairs n mask)[(f i).val].1, (maskEdgePairs n mask)[(f i).val].2)
  rw [Sym2.map_id, id_eq, hf_get i, hpair_sym2 i]

/-- Bitmask supergraph monotonicity: turning on additional edge bits in `mask` cannot decrease
`optDepth (endsOfMask r mask)`. -/
theorem optDepth_le_of_submask {r mask₁ mask₂ : ℕ}
    (hsub : ∀ k : ℕ, mask₁.testBit k = true → mask₂.testBit k = true) :
    optDepth (endsOfMask r mask₁) ≤ optDepth (endsOfMask r mask₂) := by
  have hmem : ∀ p ∈ maskEdgePairs r mask₁, p ∈ maskEdgePairs r mask₂ := fun p hp =>
    mem_maskEdgePairs_iff.mpr <| (mem_maskEdgePairs_iff.mp hp).imp_right (hsub _)
  let ι : Fin (maskEdgePairs r mask₁).length ↪ Fin (maskEdgePairs r mask₂).length :=
    ⟨fun i => ⟨(maskEdgePairs r mask₂).idxOf (maskEdgePairs r mask₁)[i.val],
        List.idxOf_lt_length_of_mem (hmem _ (List.getElem_mem i.isLt))⟩,
     fun i₁ i₂ he => Fin.ext <| (maskEdgePairs_nodup r mask₁).getElem_inj_iff.mp <|
       (idxOf_eq_iff_of_mem (hmem _ (List.getElem_mem i₁.isLt))
         (hmem _ (List.getElem_mem i₂.isLt))).mp (congrArg Fin.val he)⟩
  refine optDepth_le_of_inj (endsOfMask r mask₁) (endsOfMask r mask₂)
    ι (Equiv.refl (Fin r)).toEmbedding fun i => ?_
  have hi' := List.idxOf_lt_length_of_mem (hmem _ (List.getElem_mem i.isLt))
  change Sym2.map id (endsOfMask r mask₁ i) =
    s((maskEdgePairs r mask₂)[(maskEdgePairs r mask₂).idxOf (maskEdgePairs r mask₁)[i.val]].1,
      (maskEdgePairs r mask₂)[(maskEdgePairs r mask₂).idxOf (maskEdgePairs r mask₁)[i.val]].2)
  rw [Sym2.map_id, id_eq, endsOfMask, List.getElem_idxOf hi']
  rfl

/-! ## Worst-Case Optimal Depth `T*(m, n)` -/

/-- Worst-case optimal decision-tree depth `T*(m, n)` over all simple graphs on `n` vertices with
at most `m` edges (equal to the exact-`m` maximum for `m ≤ n.choose 2` by `optDepthMN_eq_exact`). -/
noncomputable def optDepthMN (m n : ℕ) : ℕ :=
  ((Finset.range (2 ^ n.choose 2)).filter fun mask =>
    (maskEdgePairs n mask).length ≤ m).sup fun mask => optDepth (endsOfMask n mask)

theorem optDepth_endsOfMask_le_optDepthMN {m n mask : ℕ}
    (hmask : mask < 2 ^ n.choose 2) (hlen : (maskEdgePairs n mask).length ≤ m) :
    optDepth (endsOfMask n mask) ≤ optDepthMN m n := by
  refine Finset.le_sup (f := fun k => optDepth (endsOfMask n k)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmask, hlen⟩

theorem exists_endsOfMask_eq_optDepthMN (m n : ℕ) :
    ∃ mask < 2 ^ n.choose 2, (maskEdgePairs n mask).length ≤ m ∧
      optDepth (endsOfMask n mask) = optDepthMN m n := by
  let S := (Finset.range (2 ^ n.choose 2)).filter fun mask =>
    (maskEdgePairs n mask).length ≤ m
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.two_pow_pos _), by simp [maskEdgePairs_zero]⟩⟩
  obtain ⟨mask, hmem, hsup⟩ := Finset.exists_mem_eq_sup S hne (fun k => optDepth (endsOfMask n k))
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  exact ⟨mask, hmem.1, hmem.2, hsup.symm⟩

/-- For `m ≤ n.choose 2`, `optDepthMN m n` agrees with the exact-`m`-edge maximum `T*(m, n)` of
[PettieRamachandran2002], Section 5.1. -/
theorem optDepthMN_eq_exact {m n : ℕ} (hm : m ≤ n.choose 2) :
    optDepthMN m n = ((Finset.range (2 ^ n.choose 2)).filter fun mask =>
      (maskEdgePairs n mask).length = m).sup fun mask => optDepth (endsOfMask n mask) := by
  obtain ⟨mask, hmask, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m n
  refine le_antisymm ?_ (Finset.sup_mono fun _ hm =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.le⟩)
  change optDepthMN m n ≤ _
  rw [← heq]
  let S₁ : Finset (Fin (n.choose 2)) := Finset.univ.filter fun j => mask.testBit j.val = true
  have hmask_eq : maskOfFinset S₁ = mask := Nat.eq_of_testBit_eq fun k => by
    rw [testBit_maskOfFinset]
    by_cases hk : k < n.choose 2
    · simp [S₁, hk]
    · have htb := Nat.testBit_eq_false_of_lt
        (hmask.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
      simp [hk, htb]
  obtain ⟨S₂, hsubS, _, hS₂_card⟩ := Finset.exists_subsuperset_card_eq (n := m)
    (Finset.subset_univ S₁) (by rwa [← length_maskEdgePairs_maskOfFinset, hmask_eq])
    (by simpa using hm)
  exact (optDepth_le_of_submask fun k hk => by
      rw [← hmask_eq, testBit_maskOfFinset, decide_eq_true_eq] at hk
      exact (testBit_maskOfFinset S₂ k).trans (decide_eq_true ⟨hk.1, hsubS hk.2⟩)).trans
    (Finset.le_sup (f := fun k => optDepth (endsOfMask n k))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (maskOfFinset_lt S₂),
        (length_maskEdgePairs_maskOfFinset S₂).trans hS₂_card⟩))

theorem optDepth_le_optDepthMN_of_isSimple {e n m : ℕ} (ends : Fin e → Sym2 (Fin n))
    (hG : IsSimple ends) (hle : e ≤ m) :
    optDepth ends ≤ optDepthMN m n := by
  obtain ⟨mask, hmask, hlen, heq⟩ := optDepth_eq_endsOfMask_of_isSimple ends hG
  rw [heq]
  exact optDepth_endsOfMask_le_optDepthMN hmask (hlen ▸ hle)

/-- Uniform decision-tree upper bound `T*(m, n) ≤ f m` from any monotone comparison-query MSF
algorithm family solving simple graphs on `r` vertices with `e` edges in at most `f e` queries. -/
theorem optDepthMN_le_of_freeM (m n : ℕ) (f : ℕ → ℕ) (hf_mono : Monotone f)
    (alg : ∀ {e r : ℕ}, (Fin e → Sym2 (Fin r)) → FreeM (LEQuery (Fin e)) (Finset (Fin e)))
    (hcorr : ∀ {e r : ℕ} (ends : Fin e → Sym2 (Fin r)), IsSimple ends →
      ∀ p : Equiv.Perm (Fin e),
        (alg ends).eval (LEQuery.keyOracle p) = Cslib.Multigraph.msf ends p Finset.univ)
    (hdepth : ∀ {e r : ℕ} (ends : Fin e → Sym2 (Fin r)), IsSimple ends →
      ∀ p : Equiv.Perm (Fin e),
        (alg ends).countQueries (LEQuery.keyOracle p) ≤ f e) :
    optDepthMN m n ≤ f m := by
  obtain ⟨mask, _, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m n
  rw [← heq]
  have hs := endsOfMask_isSimple n mask
  exact (optDepth_le_of_freeM (endsOfMask n mask) (alg (endsOfMask n mask))
    (f (maskEdgePairs n mask).length) (hcorr _ hs) (hdepth _ hs)).trans (hf_mono hlen)

/-! ## Propositions 5.1 and 5.2 ([PettieRamachandran2002]) -/

/-- Path variables inspected along decision tree `T` when following permutation `p`. -/
def MSFTree.traceVars {e : ℕ} {α : Type} :
    MSFTree e α → Equiv.Perm (Fin e) → Finset (Fin e)
  | .leaf _, _ => ∅
  | .node i j l r, p => {i, j} ∪ if (p i).val < (p j).val then l.traceVars p else r.traceVars p

theorem MSFTree.card_traceVars_le {e : ℕ} {α : Type} (T : MSFTree e α)
    (p : Equiv.Perm (Fin e)) : (T.traceVars p).card ≤ 2 * T.depth := by
  induction T with
  | leaf _ => simp [MSFTree.traceVars, MSFTree.depth]
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.traceVars, MSFTree.depth]
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_le_two ?_).trans_eq
      (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]))
    split_ifs
    · exact ihl.trans (Nat.mul_le_mul_left 2 (le_max_left _ _))
    · exact ihr.trans (Nat.mul_le_mul_left 2 (le_max_right _ _))

theorem MSFTree.eval_eq_of_not_mem_traceVars {e : ℕ} {α : Type} (T : MSFTree e α)
    (p q : Equiv.Perm (Fin e)) (iStar : Fin e) (hnot : iStar ∉ T.traceVars p)
    (hagree : ∀ a b : Fin e, a ≠ iStar → b ≠ iStar →
      ((q a).val < (q b).val ↔ (p a).val < (p b).val)) :
    T.eval q = T.eval p := by
  induction T with
  | leaf _ => rfl
  | node a b l r ihl ihr =>
    simp only [MSFTree.traceVars, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hnot
    obtain ⟨⟨han, hbn⟩, hsub⟩ := hnot
    simp only [MSFTree.eval, hagree a b (Ne.symm han) (Ne.symm hbn)]
    split_ifs at hsub ⊢
    · exact ihl hsub
    · exact ihr hsub

private theorem exists_perm_min_and_max {e : ℕ} (iStar : Fin e) :
    (∃ pMin : Equiv.Perm (Fin e), (∀ f, ¬ pMin f < pMin iStar) ∧
      ∀ a b : Fin e, a ≠ iStar → b ≠ iStar → ((pMin a).val < (pMin b).val ↔ a.val < b.val)) ∧
    (∃ pMax : Equiv.Perm (Fin e), (∀ f, f ≠ iStar → pMax f < pMax iStar) ∧
      ∀ a b : Fin e, a ≠ iStar → b ≠ iStar → ((pMax a).val < (pMax b).val ↔ a.val < b.val)) := by
  let w : ℕ → Fin e → ℕ := fun v j => if j = iStar then v else j.val + 1
  have hw : ∀ v, v = 0 ∨ e < v → Function.Injective (w v) := fun v hv a b h => by
    dsimp only [w] at h
    split_ifs at h with ha hb hb <;>
      first | exact ha.trans hb.symm | exact Fin.ext (by omega)
  have hord : ∀ v hv a b, a ≠ iStar → b ≠ iStar →
      ((orderPerm (w v) (hw v hv) a).val < (orderPerm (w v) (hw v hv) b).val ↔ a.val < b.val) :=
    fun v hv a b ha hb => by
      rw [← Fin.lt_def, orderPerm_lt_iff]
      simp only [w, ha, hb, ↓reduceIte]
      omega
  refine ⟨⟨orderPerm (w 0) (hw 0 (.inl rfl)), fun f => by
      rw [orderPerm_lt_iff]
      dsimp only [w]
      split_ifs <;> omega, hord 0 (.inl rfl)⟩,
    ⟨orderPerm (w (e + 1)) (hw (e + 1) (.inr (Nat.lt_succ_self e))), fun f hf => by
      rw [orderPerm_lt_iff]
      simp only [w, hf, ↓reduceIte]
      exact Nat.succ_lt_succ f.isLt, hord (e + 1) (.inr (Nat.lt_succ_self e))⟩⟩

/-- General cycle-cover lower bound: if every edge of `ends : Fin e → Sym2 (Fin n)` has
distinct endpoints and lies on a simple cycle, then `e ≤ 2 * optDepth ends`. -/
theorem edges_le_two_mul_optDepth_of_all_on_cycle {e n : ℕ}
    (ends : Fin e → Sym2 (Fin n)) (hnoloop : ∀ i : Fin e, ¬ (ends i).IsDiag)
    (hcyc : ∀ i : Fin e, ∀ a b : Fin n, ends i = s(a, b) →
      Cslib.Multigraph.Joins ends (Finset.univ.erase i : Finset (Fin e)) a b) :
    e ≤ 2 * optDepth ends := by
  by_contra hlt
  obtain ⟨T, hcorr, hd⟩ := exists_opt_msfDT ends
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (T.traceVars (Equiv.refl _)).card < (Finset.univ : Finset (Fin e)).card by
      have := T.card_traceVars_le (Equiv.refl _)
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)
  obtain ⟨⟨pMin, hpMin0, hpMin_ord⟩, ⟨pMax, hpMaxE, hpMax_ord⟩⟩ := exists_perm_min_and_max iStar
  have hcorr' := (MSFDT.correct_iff _ _).mp hcorr
  have huEq : Cslib.Multigraph.msf ends pMin Finset.univ =
      Cslib.Multigraph.msf ends pMax Finset.univ := by
    rw [← hcorr' pMin, ← hcorr' pMax,
      T.eval_eq_of_not_mem_traceVars _ pMin iStar hiStar (by simpa using hpMin_ord),
      T.eval_eq_of_not_mem_traceVars _ pMax iStar hiStar (by simpa using hpMax_ord)]
  induction hi : ends iStar using Sym2.ind with | _ a b =>
  have hin : iStar ∈ Cslib.Multigraph.msf ends pMin Finset.univ :=
    (Cslib.Multigraph.mem_msf_iff pMin hi).mpr ⟨Finset.mem_univ _, fun hc => by
      have hemp : {f | f ∈ (Finset.univ : Finset (Fin e)) ∧ pMin f < pMin iStar} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hpMin0 x hx.2
      exact hnoloop iStar (by simp [hi, Cslib.Multigraph.joins_empty_iff.mp (hemp ▸ hc)])⟩
  exact Cslib.Multigraph.notMem_msf_of_joins (w := pMax)
    (X := (Finset.univ.erase iStar : Finset (Fin e))) (by simp)
    (fun f hf => hpMaxE f (by simpa using hf)) hi (hcyc iStar a b hi) (huEq ▸ hin)

private theorem nat_cycle_edge_on_cycle {e n : ℕ} (ends : Fin e → Sym2 (Fin n))
    (k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hcyc : ∀ t : Fin k, ∃ i : Fin e,
      ends i = s(⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩,
        ⟨(t.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩))
    (hother : ∀ i : Fin e, ∀ v ∈ ends i, v.val < k) :
    ∀ i : Fin e, ∀ a b : Fin n, ends i = s(a, b) →
      Cslib.Multigraph.Joins ends (Finset.univ.erase i : Finset (Fin e)) a b := by
  classical
  choose cEdge hcEdge_sym using hcyc
  have hmod : ∀ u < 2 * k, u % k = if u < k then u else u - k := fun u hu => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcEdge_inj : Function.Injective cEdge := fun s t h => by
    rcases Sym2.eq_iff.mp ((hcEdge_sym s).symm.trans (h ▸ hcEdge_sym t)) with ⟨e1, _⟩ | ⟨e1, e2⟩
    · exact Fin.ext (Fin.mk.inj e1)
    · have h1 := Fin.mk.inj e1
      have h2 := Fin.mk.inj e2
      rw [hmod (t.val + 1) (by omega)] at h1
      rw [hmod (s.val + 1) (by omega)] at h2
      split_ifs at h1 h2 <;> omega
  have conn_steps (i : Fin e) (start len : ℕ)
      (havoid : ∀ r < len, cEdge ⟨(start + r) % k, Nat.mod_lt _ (by omega)⟩ ≠ i) :
      Cslib.Multigraph.Joins ends (Finset.univ.erase i : Finset (Fin e))
        ⟨start % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩
        ⟨(start + len) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩ := by
    induction len with
    | zero => simpa using Cslib.Multigraph.Joins.refl _
    | succ len ih =>
      have hstep := Cslib.Multigraph.Joins.of_mem
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨havoid len (Nat.lt_succ_self len), Finset.mem_univ _⟩))
        (hcEdge_sym ⟨(start + len) % k, Nat.mod_lt _ (by omega)⟩)
      have hmod' : ((start + len) % k + 1) % k = (start + (len + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact (ih fun r hr => havoid r (Nat.lt_succ_of_lt hr)).trans (by simpa [hmod'] using hstep)
  intro i a b hab
  by_cases hcy : ∃ t : Fin k, cEdge t = i
  · obtain ⟨t, rfl⟩ := hcy
    have hp := conn_steps (cEdge t) (t.val + 1) (k - 1) fun r hr heq => by
      have h1 : (t.val + 1 + r) % k = t.val := congrArg Fin.val (hcEdge_inj heq)
      rw [hmod (t.val + 1 + r) (by omega)] at h1
      split_ifs at h1 <;> omega
    have hend : (t.val + 1 + (k - 1)) % k = t.val := by
      rw [show t.val + 1 + (k - 1) = t.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt t.isLt]
    rcases Sym2.eq_iff.mp ((hcEdge_sym t).symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [hend] using hp.symm
    · simpa [hend] using hp
  · have p1 := conn_steps i 0 a.val fun _ _ h => hcy ⟨_, h⟩
    have p2 := conn_steps i 0 b.val fun _ _ h => hcy ⟨_, h⟩
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (hother i a (hab ▸ Sym2.mem_mk_left a b)),
      Nat.mod_eq_of_lt (hother i b (hab ▸ Sym2.mem_mk_right a b)), Fin.eta] at p1 p2
    exact p1.symm.trans p2

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Proposition 5.1 (§5.1, p. 25):
for `3 ≤ m`, `3 ≤ n`, and `m ≤ n.choose 2`, `m ≤ 2 * optDepthMN m n`. -/
theorem le_two_mul_optDepthMN {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hle : m ≤ n.choose 2) :
    m ≤ 2 * optDepthMN m n := by
  classical
  let k := min m n
  have hk3 : 3 ≤ k := le_min hm hn
  have hkn : k ≤ n := min_le_right m n
  let cycPair : Fin k → Fin n × Fin n := fun t =>
    if ht : t.val + 1 < k then
      (⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩, ⟨t.val + 1, by omega⟩)
    else (⟨0, by omega⟩, ⟨k - 1, by omega⟩)
  have hcp_lt (t : Fin k) : (cycPair t).1.val < (cycPair t).2.val := by
    dsimp only [cycPair]
    split_ifs <;> dsimp only <;> omega
  let cycIdx : Fin k → Fin (n.choose 2) := fun t =>
    ⟨Nat.pairIdx (cycPair t).1.val (cycPair t).2.val,
      Nat.pairIdx_lt_choose_two (hcp_lt t) (cycPair t).2.isLt⟩
  have hcyc_card : (Finset.univ.image cycIdx).card = k := by
    rw [Finset.card_image_of_injective _ fun t₁ t₂ h => by
        have ⟨h1, h2⟩ := Nat.pairIdx_inj (hcp_lt t₁) (hcp_lt t₂) (congrArg Fin.val h)
        dsimp only [cycPair] at h1 h2
        split_ifs at h1 h2 <;> dsimp only at h1 h2 <;> exact Fin.ext (by omega),
      Finset.card_fin]
  obtain ⟨S, hcyc_sub, _, hS_card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _)
    (hcyc_card.trans_le (min_le_left m n)) (by simpa using hle)
  have hcyc : ∀ t : Fin k, ∃ i : Fin (maskEdgePairs n (maskOfFinset S)).length,
      endsOfMask n (maskOfFinset S) i = s(⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩,
        ⟨(t.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩) := fun t => by
    have hmem_cp : cycPair t ∈ maskEdgePairs n (maskOfFinset S) :=
      mem_maskEdgePairs_iff.mpr ⟨hcp_lt t, by
        simp only [testBit_maskOfFinset, decide_eq_true_eq]
        exact ⟨(cycIdx t).isLt, hcyc_sub (Finset.mem_image_of_mem cycIdx (Finset.mem_univ t))⟩⟩
    obtain ⟨pos, hpos, hget⟩ := List.mem_iff_getElem.mp hmem_cp
    refine ⟨⟨pos, hpos⟩, ?_⟩
    simp only [endsOfMask, Fin.getElem_fin, hget, cycPair]
    split_ifs with ht
    · simp [Nat.mod_eq_of_lt ht]
    · have ht' : t.val = k - 1 := by omega
      have hmod' : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp [ht', hmod']
  have hother : ∀ i : Fin (maskEdgePairs n (maskOfFinset S)).length,
      ∀ v ∈ endsOfMask n (maskOfFinset S) i, v.val < k := fun i v hv => by
    by_cases hmn : m ≤ n
    · have hS_eq : S = Finset.univ.image cycIdx := (Finset.eq_of_subset_of_card_le hcyc_sub
        (le_of_eq ((hS_card.trans (min_eq_left hmn).symm).trans hcyc_card.symm))).symm
      obtain ⟨hlt, htb⟩ := mem_maskEdgePairs_iff.mp (List.getElem_mem i.isLt)
      rw [testBit_maskOfFinset, decide_eq_true_eq] at htb
      obtain ⟨_, hmem⟩ := htb
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hS_eq.subset hmem)
      have ⟨h1, h2⟩ := Nat.pairIdx_inj (hcp_lt t) hlt (congrArg Fin.val ht)
      have hcp_ub : (cycPair t).1.val < k ∧ (cycPair t).2.val < k := by
        dsimp only [cycPair]
        split_ifs <;> dsimp only <;> omega
      rcases Sym2.mem_iff.mp (by simpa [endsOfMask] using hv) with rfl | rfl <;> omega
    · exact lt_of_lt_of_eq v.isLt (min_eq_right (by omega : n ≤ m)).symm
  rw [← (length_maskEdgePairs_maskOfFinset S).trans hS_card]
  exact (edges_le_two_mul_optDepth_of_all_on_cycle (endsOfMask n (maskOfFinset S))
      ((isSimple_iff _).mp (endsOfMask_isSimple n (maskOfFinset S))).1
      (nat_cycle_edge_on_cycle _ k hk3 hkn hcyc hother)).trans
    (Nat.mul_le_mul_left 2 (optDepth_endsOfMask_le_optDepthMN (maskOfFinset_lt S) le_rfl))

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Proposition 5.2 (§5.1, p. 25):
`optDepthMN m₁ n ≤ optDepthMN m₂ n` when `m₁ ≤ m₂` (coupled with `optDepthMN_eq_exact` and
`optDepth_le_of_submask` for supergraph monotonicity when `m₂ ≤ n.choose 2`). -/
theorem optDepthMN_mono_m {m₁ m₂ n : ℕ} (h : m₁ ≤ m₂) : optDepthMN m₁ n ≤ optDepthMN m₂ n := by
  obtain ⟨mask, hmask, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m₁ n
  rw [← heq]
  exact optDepth_endsOfMask_le_optDepthMN hmask (hlen.trans h)

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Proposition 5.2 (§5.1, p. 25):
`optDepthMN m n₁ ≤ optDepthMN m n₂` when `n₁ ≤ n₂`. -/
theorem optDepthMN_mono_n {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : optDepthMN m n₁ ≤ optDepthMN m n₂ := by
  obtain ⟨mask, hmask, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m n₁
  rw [← heq, optDepth_endsOfMask_le h hmask]
  have hpow : 2 ^ n₁.choose 2 ≤ 2 ^ n₂.choose 2 :=
    Nat.pow_le_pow_right (by omega) (Nat.choose_le_choose 2 h)
  have hlen2 : (maskEdgePairs n₂ mask).length = (maskEdgePairs n₁ mask).length := by
    rw [maskEdgePairs_cast h hmask, List.length_map]
  exact optDepth_endsOfMask_le_optDepthMN (hmask.trans_le hpow) (hlen2 ▸ hlen)

end Cslib.Query.MinimumSpanningForest
