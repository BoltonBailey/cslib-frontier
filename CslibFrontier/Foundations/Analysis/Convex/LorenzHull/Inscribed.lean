/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Basic

/-!
# Inscribed Probability Lorenz Polygon Approximation

Shared nonzero-generator slope-sorting utility (`exists_slopeSorted_nonzero_gens`) and the small
inscribed probability Lorenz polygon approximation building block motivated by Steinberger and
Zhang ([SteinbergerZhang2026], Section 5, Lemma 3, p. 4): every probability Lorenz polygon admits
an inscribed probability Lorenz polygon with at most `⌈2 / δ⌉₊ + 1` generators within planar
Euclidean distance `δ`.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_slopeSorted_nonzero_gens`: slope-sorted permutation of
  nonzero generators preserving sums, filters, and support functions.
* `Cslib.Analysis.Convex.LorenzHull.exists_inscribed_lorenzPolygon`: small inscribed Lorenz
  polygon approximation within Euclidean distance `δ` (Section 5, Lemma 3, p. 4).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 3, p. 4.
-/

public section

open scoped BigOperators

namespace Cslib.Analysis.Convex.LorenzHull

private def dot2Hom (u : ℝ × ℝ) : (ℝ × ℝ) →+ ℝ where
  toFun := dot2 u
  map_zero' := by simp only [dot2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  map_add' := dot2_add_right u

private theorem dot2_list_sum (u : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    dot2 u l.sum = (l.map (dot2 u)).sum := by
  simpa only [dot2Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.map_id, Function.comp_def,
    id_eq] using (List.sum_map_hom l id (dot2Hom u)).symm

private theorem list_sum_nonneg_coords {B : List (ℝ × ℝ)}
    (hB : ∀ v ∈ B, 0 ≤ v.1 ∧ 0 ≤ v.2) : 0 ≤ B.sum.1 ∧ 0 ≤ B.sum.2 := by
  induction B with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a t ih =>
    have ha := hB a (List.mem_cons_self ..)
    have ht := ih fun w hw => hB w (List.mem_cons_of_mem a hw)
    simp only [List.sum_cons, Prod.fst_add, Prod.snd_add]
    exact ⟨add_nonneg ha.1 ht.1, add_nonneg ha.2 ht.2⟩

private theorem fst_eq_zero_of_slopeLe {v w : ℝ × ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) (hw1 : 0 ≤ w.1) (hv1 : v.1 = 0)
    (hvw : slopeLe v w) : w.1 = 0 := by
  have hv2 : 0 < v.2 := lt_of_le_of_ne hv.2.1 fun h0 => hv.2.2 (Prod.ext hv1 h0.symm)
  have : v.2 * w.1 ≤ 0 := by simpa only [slopeLe, hv1, mul_zero] using hvw
  exact le_antisymm (nonpos_of_mul_nonpos_right this hv2) hw1

private theorem slopeLe_trans {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0)) (hc : 0 ≤ c.1 ∧ 0 ≤ c.2)
    (hab : slopeLe a b) (hbc : slopeLe b c) : slopeLe a c := by
  by_cases hb1 : b.1 = 0
  · simp only [slopeLe, fst_eq_zero_of_slopeLe hb hc.1 hb1 hbc, mul_zero]
    exact mul_nonneg hc.2 ha.1
  · have hb1pos : 0 < b.1 := lt_of_le_of_ne hb.1 (Ne.symm hb1)
    have hmul : a.2 * c.1 * b.1 ≤ c.2 * a.1 * b.1 := by
      calc a.2 * c.1 * b.1 = (a.2 * b.1) * c.1 := by ring
        _ ≤ (b.2 * a.1) * c.1 := mul_le_mul_of_nonneg_right hab hc.1
        _ = (b.2 * c.1) * a.1 := by ring
        _ ≤ (c.2 * b.1) * a.1 := mul_le_mul_of_nonneg_right hbc ha.1
        _ = c.2 * a.1 * b.1 := by ring
    exact le_of_mul_le_mul_right hmul hb1pos

private noncomputable def slopeInsert (v : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [v]
  | w :: ws =>
    open scoped Classical in
    if slopeLe v w then v :: w :: ws else w :: slopeInsert v ws

private noncomputable def slopeSort : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | v :: vs => slopeInsert v (slopeSort vs)

private theorem slopeInsert_perm (v : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    (slopeInsert v l).Perm (v :: l) := by
  classical
  induction l with
  | nil => exact List.Perm.refl _
  | cons w ws ih =>
    unfold slopeInsert
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons w).trans (List.Perm.swap v w ws)

private theorem slopeSort_perm (l : List (ℝ × ℝ)) : (slopeSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons v vs ih => exact (slopeInsert_perm v _).trans (ih.cons v)

private theorem slopeInsert_pairwise {v : ℝ × ℝ} {l : List (ℝ × ℝ)}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0))
    (hl : ∀ w ∈ l, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0))
    (hp : l.Pairwise slopeLe) :
    (slopeInsert v l).Pairwise slopeLe := by
  classical
  induction l with
  | nil => simp only [slopeInsert, List.pairwise_singleton]
  | cons w ws ih =>
    unfold slopeInsert
    rcases List.pairwise_cons.mp hp with ⟨hw_ws, hp_ws⟩
    have hw := hl w (List.mem_cons_self ..)
    have hws : ∀ z ∈ ws, 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z ≠ (0, 0) :=
      fun z hz => hl z (List.mem_cons_of_mem w hz)
    split_ifs with hvw
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hw_ws, hp_ws⟩⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hvw
      · exact slopeLe_trans ⟨hv.1, hv.2.1⟩ hw ⟨(hws z hzs).1, (hws z hzs).2.1⟩ hvw (hw_ws z hzs)
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hws hp_ws⟩
      rcases List.mem_cons.mp ((slopeInsert_perm v ws).subset hz) with rfl | hzs
      · exact le_of_not_ge hvw
      · exact hw_ws z hzs

private theorem slopeSort_pairwise {l : List (ℝ × ℝ)}
    (hl : ∀ w ∈ l, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0)) :
    (slopeSort l).Pairwise slopeLe := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons v vs ih =>
    have hvs : ∀ w ∈ vs, 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) :=
      fun w hw => hl w (List.mem_cons_of_mem v hw)
    exact slopeInsert_pairwise (hl v (List.mem_cons_self ..))
      (fun w hw => hvs w ((slopeSort_perm vs).subset hw)) (ih hvs)

private theorem filter_nonzero_sum (l : List (ℝ × ℝ)) [DecidablePred fun v : ℝ × ℝ => v ≠ (0, 0)] :
    (l.filter fun v => decide (v ≠ (0, 0))).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons, List.sum_cons]
    split_ifs with h
    · rw [List.sum_cons, ih]
    · have ha : a = (0, 0) := by_contra fun hne => h (decide_eq_true hne)
      rw [ih, ha]; exact (zero_add t.sum).symm

/-- Every probability Lorenz polygon admits a slope-sorted list `s` of nonzero generators that
has length at most `L.gens.length`, contains every nonzero generator of `L`, sums to `(1, 1)`,
preserves the support function, and preserves every Boolean-filtered generator sum. -/
theorem exists_slopeSorted_nonzero_gens (L : LorenzPolygon) :
    ∃ s : List (ℝ × ℝ),
      s.length ≤ L.gens.length ∧
      (∀ v ∈ s, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) ∧
      (∀ v ∈ L.gens, v ≠ (0, 0) → v ∈ s) ∧
      s.sum = (1, 1) ∧
      s.Pairwise slopeLe ∧
      (∀ u : ℝ × ℝ, (s.map fun v => max 0 (dot2 u v)).sum = L.supportFn u) ∧
      (∀ q : ℝ × ℝ → Bool, (s.filter q).sum = (L.gens.filter q).sum) := by
  classical
  let nz : List (ℝ × ℝ) := L.gens.filter fun v => decide (v ≠ (0, 0))
  have hnz_prop : ∀ v ∈ nz, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0) := fun v hv => by
    rcases List.mem_filter.mp hv with ⟨hmem, hne⟩
    exact ⟨(L.nonneg v hmem).1, (L.nonneg v hmem).2, of_decide_eq_true hne⟩
  have hnz_supp : ∀ u : ℝ × ℝ, (nz.map fun v => max 0 (dot2 u v)).sum = L.supportFn u := fun u => by
    have hfilt : ∀ l : List (ℝ × ℝ),
        ((l.filter fun v => decide (v ≠ (0, 0))).map fun v => max 0 (dot2 u v)).sum =
          (l.map fun v => max 0 (dot2 u v)).sum := fun l => by
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · rw [List.map_cons, List.sum_cons, ih]
        · have ha : a = (0, 0) := by_contra fun hne => h (decide_eq_true hne)
          rw [ih, ha]; simp only [dot2_def, mul_zero, add_zero, max_self, zero_add]
    rw [hfilt, ← LorenzPolygon.supportFn_eq_list_sum]
  let s : List (ℝ × ℝ) := slopeSort nz
  have hs_perm : s.Perm nz := slopeSort_perm nz
  refine ⟨s, hs_perm.length_eq.le.trans (List.length_filter_le _ _),
    fun v hv => hnz_prop v (hs_perm.subset hv),
    fun v hv hne => hs_perm.symm.subset (List.mem_filter.mpr ⟨hv, decide_eq_true hne⟩),
    hs_perm.sum_eq.trans ((filter_nonzero_sum L.gens).trans L.sum_eq),
    slopeSort_pairwise hnz_prop,
    fun u => (hs_perm.map _).sum_eq.trans (hnz_supp u), fun q => ?_⟩
  rw [(hs_perm.filter q).sum_eq]
  have hcomm : (nz.filter q) = (L.gens.filter q).filter fun v => decide (v ≠ (0, 0)) := by
    dsimp only [nz]; rw [List.filter_filter, List.filter_filter]
    exact congrArg (fun p => L.gens.filter p) (funext fun _ => Bool.and_comm _ _)
  rw [hcomm, filter_nonzero_sum]

private noncomputable def packBlocksGo (τ : ℝ) (cur : List (ℝ × ℝ)) :
    List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => [cur]
  | v :: vs =>
    open scoped Classical in
    if (cur.sum.1 + cur.sum.2) + (v.1 + v.2) ≤ τ then
      packBlocksGo τ (cur ++ [v]) vs
    else
      cur :: packBlocksGo τ [v] vs

private noncomputable def packBlocks (τ : ℝ) : List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => []
  | v :: vs => packBlocksGo τ [v] vs

private theorem packBlocksGo_flatten (τ : ℝ) (cur : List (ℝ × ℝ)) (vs : List (ℝ × ℝ)) :
    (packBlocksGo τ cur vs).flatten = cur ++ vs := by
  classical
  induction vs generalizing cur with
  | nil => simp only [packBlocksGo, List.flatten_singleton, List.append_nil]
  | cons v vs ih =>
    unfold packBlocksGo; split_ifs
    · rw [ih, List.append_assoc, List.singleton_append]
    · simp only [List.flatten_cons, ih, List.singleton_append]

private theorem packBlocksGo_head_ge (τ : ℝ) (c rs : List (ℝ × ℝ))
    (hrs : ∀ v ∈ rs, 0 ≤ v.1 ∧ 0 ≤ v.2) :
    ∃ hne : 0 < (packBlocksGo τ c rs).length,
      c.sum.1 + c.sum.2 ≤
        ((packBlocksGo τ c rs)[0]'hne).sum.1 + ((packBlocksGo τ c rs)[0]'hne).sum.2 := by
  classical
  induction rs generalizing c with
  | nil => exact ⟨Nat.zero_lt_one, le_rfl⟩
  | cons v rs ih =>
    unfold packBlocksGo; split_ifs
    · obtain ⟨hne, hle⟩ := ih (c ++ [v]) fun w hw => hrs w (List.mem_cons_of_mem v hw)
      have hv := hrs v (List.mem_cons_self ..)
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, Prod.fst_add,
        Prod.snd_add] at hle
      exact ⟨hne, by linarith⟩
    · exact ⟨Nat.zero_lt_succ _, le_rfl⟩

private theorem packBlocksGo_spec (τ : ℝ) (cur vs : List (ℝ × ℝ))
    (hcur : cur.length = 1 ∨ cur.sum.1 + cur.sum.2 ≤ τ)
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ 0 ≤ v.2) :
    (∀ B ∈ packBlocksGo τ cur vs, B.length = 1 ∨ B.sum.1 + B.sum.2 ≤ τ) ∧
    (∀ (i : ℕ) (h : i + 1 < (packBlocksGo τ cur vs).length),
      τ < ((packBlocksGo τ cur vs)[i].sum.1 + (packBlocksGo τ cur vs)[i].sum.2) +
          ((packBlocksGo τ cur vs)[i + 1].sum.1 + (packBlocksGo τ cur vs)[i + 1].sum.2)) := by
  classical
  induction vs generalizing cur with
  | nil =>
    exact ⟨fun _ hB => List.mem_singleton.mp hB ▸ hcur,
      fun _ h => by simp [packBlocksGo] at h⟩
  | cons v vs ih =>
    have hvs' : ∀ w ∈ vs, 0 ≤ w.1 ∧ 0 ≤ w.2 := fun w hw => hvs w (List.mem_cons_of_mem v hw)
    unfold packBlocksGo
    split_ifs with hle
    · exact ih (cur ++ [v]) (Or.inr (by simp [List.sum_append]; linarith)) hvs'
    · have hrec := ih [v] (Or.inl rfl) hvs'
      refine ⟨fun B hB => (List.mem_cons.mp hB).elim (· ▸ hcur) (hrec.1 B), fun i hi => ?_⟩
      cases i with
      | zero =>
        obtain ⟨_, h0⟩ := packBlocksGo_head_ge τ [v] vs hvs'
        simp only [List.sum_cons, List.sum_nil, add_zero] at h0
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        linarith
      | succ j => exact hrec.2 j (by simp only [List.length_cons] at hi; omega)

private theorem adj_pair_sum_gt {τ : ℝ} :
    ∀ (xs : List ℝ), (∀ x ∈ xs, 0 ≤ x) →
      (∀ (i : ℕ) (h : i + 1 < xs.length), τ < xs[i] + xs[i + 1]) →
      2 ≤ xs.length → ((xs.length / 2 : ℕ) : ℝ) * τ < xs.sum
  | [], _, _, h2 => by simp only [List.length_nil] at h2; omega
  | [_], _, _, h2 => by simp only [List.length_singleton] at h2; omega
  | [a, b], _, hadj, _ => by
      have h0 := hadj 0 (by simp)
      simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv, Nat.cast_one,
        one_mul, List.sum_cons, List.sum_nil, add_zero, List.getElem_cons_zero,
        List.getElem_cons_succ] using h0
  | [a, b, c], hnn, hadj, _ => by
      have h0 := hadj 0 (by simp)
      have hc := hnn c (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..)))
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv, Nat.cast_one,
        one_mul, List.sum_cons, List.sum_nil, add_zero, List.getElem_cons_zero,
        List.getElem_cons_succ] at h0 ⊢
      linarith
  | a :: b :: c :: d :: rest, hnn, hadj, _ => by
      have h0 := hadj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      have ih := adj_pair_sum_gt (c :: d :: rest)
        (fun x hx => hnn x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
        (fun i hi => by
          have h := hadj (i + 2) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa only [List.getElem_cons_succ] using h)
        (by simp)
      have hdiv : (a :: b :: c :: d :: rest).length / 2 = (c :: d :: rest).length / 2 + 1 := by
        simp only [List.length_cons]; omega
      rw [hdiv, Nat.cast_add, Nat.cast_one, add_mul, one_mul, List.sum_cons, List.sum_cons]
      linarith

private theorem slope_dot2_nonneg_of_pos {u v w : ℝ × ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) (hw : 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0))
    (hvw : slopeLe v w) (hu : u.1 < 0 ∧ 0 < u.2) (hvpos : 0 < dot2 u v) : 0 ≤ dot2 u w := by
  by_cases hv1 : v.1 = 0
  · simp only [dot2_def, fst_eq_zero_of_slopeLe hv hw.1 hv1 hvw, mul_zero, zero_add]
    exact mul_nonneg hu.2.le hw.2.1
  · have hv1pos : 0 < v.1 := lt_of_le_of_ne hv.1 (Ne.symm hv1)
    have h1 : (-u.1) * v.1 < u.2 * v.2 := by simp only [dot2_def] at hvpos; linarith
    have h2 : (-u.1) * w.1 * v.1 ≤ u.2 * w.2 * v.1 := by
      calc (-u.1) * w.1 * v.1 = ((-u.1) * v.1) * w.1 := by ring
        _ ≤ (u.2 * v.2) * w.1 := mul_le_mul_of_nonneg_right h1.le hw.1
        _ = u.2 * (v.2 * w.1) := by ring
        _ ≤ u.2 * (w.2 * v.1) := mul_le_mul_of_nonneg_left hvw hu.2.le
        _ = u.2 * w.2 * v.1 := by ring
    have h3 : (-u.1) * w.1 ≤ u.2 * w.2 := le_of_mul_le_mul_right h2 hv1pos
    simp only [dot2_def]; linarith

private theorem slope_dot2_nonpos_of_neg {u v w : ℝ × ℝ}
    (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) (hw : 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0))
    (hvw : slopeLe v w) (hu : 0 < u.1 ∧ u.2 < 0) (hvneg : dot2 u v < 0) : dot2 u w ≤ 0 := by
  have hneg := slope_dot2_nonneg_of_pos (u := (-u.1, -u.2)) hv hw hvw
    ⟨by linarith, by linarith⟩ (by simp only [dot2_def] at hvneg ⊢; linarith)
  simp only [dot2_def] at hneg ⊢; linarith

private theorem sum_map_le_of_le {α : Type*} {l : List α} {f g : α → ℝ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_sum_coords_map (l : List (ℝ × ℝ)) :
    (l.map Prod.fst).sum = l.sum.1 ∧ (l.map Prod.snd).sum = l.sum.2 :=
  ⟨by simpa only [AddMonoidHom.fst_apply, List.map_id, Function.comp_def, id_eq] using
      List.sum_map_hom l id (AddMonoidHom.fst ℝ ℝ),
   by simpa only [AddMonoidHom.snd_apply, List.map_id, Function.comp_def, id_eq] using
      List.sum_map_hom l id (AddMonoidHom.snd ℝ ℝ)⟩

private theorem block_gap_eq_zero_of_unmixed (u : ℝ × ℝ) (B : List (ℝ × ℝ))
    (h : (∀ v ∈ B, 0 ≤ dot2 u v) ∨ (∀ v ∈ B, dot2 u v ≤ 0)) :
    (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) = 0 := by
  rcases h with hpos | hneg
  · have h1 : (B.map fun v => max 0 (dot2 u v)).sum = dot2 u B.sum := by
      rw [dot2_list_sum]
      exact congrArg List.sum (List.map_congr_left fun v hv => max_eq_right (hpos v hv))
    have h2 : 0 ≤ dot2 u B.sum := by
      rw [dot2_list_sum]
      exact List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact hpos v hv
    rw [h1, max_eq_right h2, sub_self]
  · have h1 : (B.map fun v => max 0 (dot2 u v)).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact max_eq_left (hneg v hv)
    have h2 : dot2 u B.sum ≤ 0 := by
      rw [dot2_list_sum]
      exact (sum_map_le_of_le (g := fun _ => 0) hneg).trans_eq
        (List.sum_eq_zero fun x hx => (List.mem_map.mp hx).choose_spec.2.symm)
    rw [h1, max_eq_left h2, sub_self]

private theorem block_support_gap_le (u : ℝ × ℝ) (B : List (ℝ × ℝ))
    (hB : ∀ v ∈ B, 0 ≤ v.1 ∧ 0 ≤ v.2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : B.length = 1 ∨ B.sum.1 + B.sum.2 ≤ 2 * δ) :
    (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) ≤
      δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
  have hnonneg_rhs : 0 ≤ δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) :=
    mul_nonneg hδ (Real.sqrt_nonneg _)
  rcases hsmall with hlen | hsum
  · rcases List.length_eq_one_iff.mp hlen with ⟨v, rfl⟩
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_self] using
      hnonneg_rhs
  · have hPN : (B.map fun v => max 0 (dot2 u v)).sum - (B.map fun v => max 0 (-dot2 u v)).sum =
        dot2 u B.sum := by
      rw [dot2_list_sum]
      conv_lhs => rw [← List.ofFn_getElem (xs := B)]
      conv_rhs => rw [← List.ofFn_getElem (xs := B)]
      simp only [List.map_ofFn, List.sum_ofFn, ← Finset.sum_sub_distrib, Function.comp_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (dot2 u B[i.val]) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
    have hgap : (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) ≤
        min ((B.map fun v => max 0 (dot2 u v)).sum) ((B.map fun v => max 0 (-dot2 u v)).sum) :=
      le_min (by linarith [le_max_left (0 : ℝ) (dot2 u B.sum)])
        (by linarith [le_max_right (0 : ℝ) (dot2 u B.sum)])
    have hbd_fst : ∀ w : ℝ × ℝ, 0 ≤ w.1 → w.2 ≤ 0 →
        (B.map fun v => max 0 (dot2 w v)).sum ≤ w.1 * B.sum.1 := fun w hw1 hw2 =>
      (sum_map_le_of_le fun v hv => max_le (mul_nonneg hw1 (hB v hv).1)
        (by simp only [dot2_def]; nlinarith [(hB v hv).2])).trans_eq
        (by rw [List.sum_map_mul_left, (list_sum_coords_map B).1])
    have hbd_snd : ∀ w : ℝ × ℝ, w.1 ≤ 0 → 0 ≤ w.2 →
        (B.map fun v => max 0 (dot2 w v)).sum ≤ w.2 * B.sum.2 := fun w hw1 hw2 =>
      (sum_map_le_of_le fun v hv => max_le (mul_nonneg hw2 (hB v hv).2)
        (by simp only [dot2_def]; nlinarith [(hB v hv).1])).trans_eq
        (by rw [List.sum_map_mul_left, (list_sum_coords_map B).2])
    have hB_nn := list_sum_nonneg_coords hB
    have hmin_bd : min (|u.1| * B.sum.1) (|u.2| * B.sum.2) ≤ δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
      have h1 : |u.1| ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) :=
        (Real.sqrt_sq_eq_abs u.1) ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.2])
      have h2 : |u.2| ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) :=
        (Real.sqrt_sq_eq_abs u.2) ▸ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.1])
      have hm1 := (min_le_left _ (|u.2| * B.sum.2)).trans (mul_le_mul_of_nonneg_right h1 hB_nn.1)
      have hm2 := (min_le_right (|u.1| * B.sum.1) _).trans (mul_le_mul_of_nonneg_right h2 hB_nn.2)
      nlinarith [Real.sqrt_nonneg (u.1 ^ 2 + u.2 ^ 2)]
    have hneg_dot : (B.map fun v => max 0 (-dot2 u v)).sum =
        (B.map fun v => max 0 (dot2 (-u.1, -u.2) v)).sum :=
      congrArg List.sum (List.map_congr_left fun v _ => by simp only [dot2_def]; ring_nf)
    rcases le_total 0 u.1 with hu1 | hu1 <;> rcases le_total 0 u.2 with hu2 | hu2
    · rw [block_gap_eq_zero_of_unmixed u B (Or.inl fun v hv => by
        simp only [dot2_def]; nlinarith [(hB v hv).1, (hB v hv).2])]
      exact hnonneg_rhs
    · have hP := (abs_of_nonneg hu1) ▸ hbd_fst u hu1 hu2
      have hN := (abs_of_nonpos hu2) ▸ (hneg_dot ▸ hbd_snd (-u.1, -u.2) (by linarith) (by linarith))
      exact hgap.trans ((min_le_min hP hN).trans hmin_bd)
    · have hP := (abs_of_nonneg hu2) ▸ hbd_snd u hu1 hu2
      have hN := (abs_of_nonpos hu1) ▸ (hneg_dot ▸ hbd_fst (-u.1, -u.2) (by linarith) (by linarith))
      exact hgap.trans ((min_le_min hP hN).trans ((min_comm _ _).le.trans hmin_bd))
    · rw [block_gap_eq_zero_of_unmixed u B (Or.inr fun v hv => by
        simp only [dot2_def]; nlinarith [(hB v hv).1, (hB v hv).2])]
      exact hnonneg_rhs

private theorem blocks_supportFn_le_flatten (blocks : List (List (ℝ × ℝ))) (u : ℝ × ℝ) :
    (blocks.map fun B => max 0 (dot2 u B.sum)).sum ≤
      (blocks.flatten.map fun v => max 0 (dot2 u v)).sum := by
  rw [List.map_flatten, List.sum_flatten, List.map_map]
  refine sum_map_le_of_le fun B _ => ?_
  rw [dot2_list_sum]
  exact max_le (List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; exact le_max_left _ _)
    (sum_map_le_of_le fun v _ => le_max_right _ _)

private theorem blocks_gap_sum_le (u : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (bs : List (List (ℝ × ℝ))),
      (∀ B ∈ bs, ∀ v ∈ B, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) →
      (∀ B ∈ bs, B.length = 1 ∨ B.sum.1 + B.sum.2 ≤ 2 * δ) →
      (bs.Pairwise fun B₁ B₂ => ∀ v ∈ B₁, ∀ w ∈ B₂, slopeLe v w) →
      (bs.map fun B => (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum)).sum ≤
        δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
  | [], _, _, _ => mul_nonneg hδ.le (Real.sqrt_nonneg _)
  | B :: bs, hbs_mem, hbs_sm, hbs_pw => by
    rw [List.map_cons, List.sum_cons]
    rcases List.pairwise_cons.mp hbs_pw with ⟨hB_bs, hbs_pw'⟩
    by_cases hmix : (∃ v ∈ B, 0 < dot2 u v) ∧ (∃ w ∈ B, dot2 u w < 0)
    · have hrest0 : (bs.map fun B' =>
          (B'.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B'.sum)).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨B', hB', rfl⟩
        apply block_gap_eq_zero_of_unmixed
        obtain ⟨v, hvB, hvpos⟩ := hmix.1
        obtain ⟨w, hwB, hwneg⟩ := hmix.2
        have hvP := hbs_mem B (List.mem_cons_self ..) v hvB
        have hwP := hbs_mem B (List.mem_cons_self ..) w hwB
        rcases opp_sign_of_dot2_pos_neg ⟨hvP.1, hvP.2.1⟩ ⟨hwP.1, hwP.2.1⟩ hvpos hwneg with
          hu | hu
        · exact Or.inl fun z hz => slope_dot2_nonneg_of_pos hvP
            (hbs_mem B' (List.mem_cons_of_mem B hB') z hz) (hB_bs B' hB' v hvB z hz) hu hvpos
        · exact Or.inr fun z hz => slope_dot2_nonpos_of_neg hwP
            (hbs_mem B' (List.mem_cons_of_mem B hB') z hz) (hB_bs B' hB' w hwB z hz) hu hwneg
      rw [hrest0, add_zero]
      exact block_support_gap_le u B
        (fun v hv => let h := hbs_mem B (List.mem_cons_self ..) v hv; ⟨h.1, h.2.1⟩)
        hδ.le (hbs_sm B (List.mem_cons_self ..))
    · have hB0 : (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum) = 0 := by
        apply block_gap_eq_zero_of_unmixed
        by_cases h1 : ∃ v ∈ B, 0 < dot2 u v
        · exact Or.inl fun w hw => by_contra fun hlt => hmix ⟨h1, ⟨w, hw, lt_of_not_ge hlt⟩⟩
        · exact Or.inr fun v hv => by_contra fun hgt => h1 ⟨v, hv, lt_of_not_ge hgt⟩
      rw [hB0, zero_add]
      exact blocks_gap_sum_le u hδ bs
        (fun X hX => hbs_mem X (List.mem_cons_of_mem B hX))
        (fun X hX => hbs_sm X (List.mem_cons_of_mem B hX)) hbs_pw'

private theorem packed_blocks_length_le {δ : ℝ} (hδ : 0 < δ) (blocks : List (List (ℝ × ℝ)))
    (hflat_sum : blocks.flatten.sum = (1, 1))
    (hB_nn : ∀ B ∈ blocks, 0 ≤ B.sum.1 ∧ 0 ≤ B.sum.2)
    (hadj : ∀ (i : ℕ) (h : i + 1 < blocks.length),
      2 * δ < (blocks[i].sum.1 + blocks[i].sum.2) +
        (blocks[i + 1].sum.1 + blocks[i + 1].sum.2)) :
    blocks.length ≤ ⌈2 / δ⌉₊ + 1 := by
  by_cases h2 : 2 ≤ blocks.length
  · let xs : List ℝ := blocks.map fun B => B.sum.1 + B.sum.2
    have hxs_sum : xs.sum = 2 := by
      have hc := list_sum_coords_map (blocks.map List.sum)
      rw [List.map_map, List.map_map, ← List.sum_flatten, hflat_sum] at hc
      dsimp only [Function.comp_def] at hc
      have hadd : xs.sum = (blocks.map fun B => B.sum.1).sum + (blocks.map fun B => B.sum.2).sum :=
        List.sum_map_add
      rw [hadd, hc.1, hc.2]
      norm_num
    have hgt := adj_pair_sum_gt xs
      (fun _ hx => by
        rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
        exact add_nonneg (hB_nn B hB).1 (hB_nn B hB).2)
      (fun i hi => by rw [List.length_map] at hi; simpa only [xs, List.getElem_map] using hadj i hi)
      (by simpa only [xs, List.length_map] using h2)
    rw [hxs_sum, List.length_map] at hgt
    have hlt_div : ((2 * (blocks.length / 2) : ℕ) : ℝ) < 2 / δ :=
      (lt_div_iff₀ hδ).mpr (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
    have hlt_ceil : 2 * (blocks.length / 2) < ⌈2 / δ⌉₊ := by
      exact_mod_cast hlt_div.trans_le (Nat.le_ceil _)
    omega
  · omega

private theorem euclidDist_proj_le_of_supportFn_gap (L L' : LorenzPolygon) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ u : ℝ × ℝ, L.supportFn u ≤ L'.supportFn u + δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2))
    {r : ℝ × ℝ} (hr : r ∈ L.hull) :
    euclidDist r (L'.euclidProj r) ≤ δ := by
  set p := L'.euclidProj r
  obtain ⟨q, hq, hqEq⟩ := L'.exists_mem_hull_dot2_eq_supportFn (r - p)
  have hd : dot2 (r - p) (q - p) ≤ 0 :=
    (LorenzPolygon.isMin_euclidDistSq_iff_dot2_le L'.convex_hull (L'.euclidProj_mem r)).mp
      (L'.euclidProj_isMin r) q hq
  have hsq : euclidDist r p ^ 2 ≤ δ * euclidDist r p := by
    rw [sq_euclidDist]
    have hg : L.supportFn (r - p) ≤ L'.supportFn (r - p) + δ * euclidDist r p := hgap (r - p)
    have hr_le := L.dot2_le_supportFn hr (r - p)
    simp only [euclidDistSq_def, dot2_def, Prod.fst_sub, Prod.snd_sub] at hd hqEq hr_le ⊢
    linarith
  nlinarith [euclidDist_nonneg r p]

/-- Small inscribed probability Lorenz polygon approximation ([SteinbergerZhang2026], Section 5,
Lemma 3, p. 4): for every probability Lorenz polygon `L` and `0 < δ`, there exists an inscribed
probability Lorenz polygon `L'` with `L'.hull ⊆ L.hull`, at most `⌈2 / δ⌉₊ + 1` generators, and
every point of `L.hull` within planar Euclidean distance `δ` of `L'.hull`. -/
theorem exists_inscribed_lorenzPolygon (L : LorenzPolygon) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L' : LorenzPolygon,
      L'.hull ⊆ L.hull ∧
      L'.gens.length ≤ ⌈2 / δ⌉₊ + 1 ∧
      ∀ r ∈ L.hull, ∃ r' ∈ L'.hull, euclidDist r r' ≤ δ := by
  obtain ⟨s, _, hs_prop, _, hs_sum, hs_pw, hs_supp, _⟩ := exists_slopeSorted_nonzero_gens L
  cases hs_eq : s with
  | nil =>
    rw [hs_eq, List.sum_nil] at hs_sum
    exact absurd (congrArg Prod.fst hs_sum) zero_ne_one
  | cons v₀ vs =>
    let blocks : List (List (ℝ × ℝ)) := packBlocks (2 * δ) (v₀ :: vs)
    have hflat : blocks.flatten = v₀ :: vs := by
      simpa only [blocks, packBlocks, List.singleton_append] using
        packBlocksGo_flatten (2 * δ) [v₀] vs
    have hspec := packBlocksGo_spec (2 * δ) [v₀] vs (Or.inl rfl) fun w hw =>
      let h := hs_prop w (hs_eq ▸ List.mem_cons_of_mem v₀ hw)
      ⟨h.1, h.2.1⟩
    have hB_mem : ∀ B ∈ blocks, ∀ v ∈ B, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0) := fun B hB v hv =>
      hs_prop v (hs_eq.symm ▸ hflat ▸ List.mem_flatten.mpr ⟨B, hB, hv⟩)
    have hB_nn : ∀ B ∈ blocks, 0 ≤ B.sum.1 ∧ 0 ≤ B.sum.2 := fun B hB =>
      list_sum_nonneg_coords fun v hv =>
        let h := hB_mem B hB v hv
        ⟨h.1, h.2.1⟩
    let L' : LorenzPolygon :=
      { gens := blocks.map List.sum
        nonneg := fun w hw => by
          rcases List.mem_map.mp hw with ⟨B, hB, rfl⟩
          exact hB_nn B hB
        sum_eq := by rw [← List.sum_flatten, hflat, ← hs_eq, hs_sum] }
    have hL'_supp : ∀ u, L'.supportFn u = (blocks.map fun B => max 0 (dot2 u B.sum)).sum :=
      fun u => by
        rw [LorenzPolygon.supportFn_eq_list_sum]
        exact (List.map_map ..).symm ▸ rfl
    have hsub : L'.hull ⊆ L.hull :=
      (LorenzPolygon.hull_subset_iff_supportFn_le L' L).mpr fun u => by
        rw [hL'_supp u, ← hs_supp u, hs_eq, ← hflat]
        exact blocks_supportFn_le_flatten blocks u
    have hlen : L'.gens.length ≤ ⌈2 / δ⌉₊ + 1 := by
      rw [show L'.gens.length = blocks.length from List.length_map _]
      exact packed_blocks_length_le hδ blocks (by rw [hflat, ← hs_eq, hs_sum]) hB_nn hspec.2
    have hsup_gap : ∀ u : ℝ × ℝ,
        L.supportFn u ≤ L'.supportFn u + δ * Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := fun u => by
      have hdiff : L.supportFn u - L'.supportFn u =
          (blocks.map fun B =>
            (B.map fun v => max 0 (dot2 u v)).sum - max 0 (dot2 u B.sum)).sum := by
        rw [← hs_supp u, hs_eq, ← hflat, List.map_flatten, List.sum_flatten, List.map_map,
          hL'_supp u]
        conv_rhs => rw [← List.ofFn_getElem (xs := blocks)]
        simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, Finset.sum_sub_distrib]
        congr 1 <;> (conv_lhs => rw [← List.ofFn_getElem (xs := blocks)]) <;>
          simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
      have hpw_blocks : blocks.Pairwise fun B₁ B₂ => ∀ v ∈ B₁, ∀ w ∈ B₂, slopeLe v w :=
        (List.pairwise_flatten.mp (hflat.symm ▸ hs_eq ▸ hs_pw)).2
      linarith [blocks_gap_sum_le u hδ blocks hB_mem hspec.1 hpw_blocks]
    exact ⟨L', hsub, hlen, fun r hr =>
      ⟨L'.euclidProj r, L'.euclidProj_mem r,
        euclidDist_proj_le_of_supportFn_gap L L' hδ.le hsup_gap hr⟩⟩

private example :
    let sixGenPoly : LorenzPolygon :=
      { gens := [(1 / 4, 0), (1 / 4, 1 / 12), (1 / 6, 1 / 12), (1 / 6, 1 / 6), (1 / 6, 1 / 3),
          (0, 1 / 3)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    ∃ L' : LorenzPolygon,
      L'.hull ⊆ sixGenPoly.hull ∧ L'.gens.length ≤ 5 ∧ L'.gens.length < sixGenPoly.gens.length ∧
      (∀ r ∈ sixGenPoly.hull, ∃ r' ∈ L'.hull, euclidDist r r' ≤ 1 / 2) ∧
      ∃ r' ∈ L'.hull, euclidDist (1 / 4, 0) r' ≤ 1 / 2 := by
  intro sixGenPoly
  obtain ⟨L', hsub, hlen, hdist⟩ :=
    exists_inscribed_lorenzPolygon sixGenPoly (by norm_num : (0 : ℝ) < 1 / 2)
  have hceil : ⌈2 / (1 / 2 : ℝ)⌉₊ = 4 := by
    rw [show (2 : ℝ) / (1 / 2 : ℝ) = (4 : ℕ) by norm_num, Nat.ceil_natCast]
  have hpt : ((1 / 4 : ℝ), (0 : ℝ)) ∈ sixGenPoly.hull := by
    refine ⟨fun i => if i.val = 0 then 1 else 0,
      fun i => by dsimp only; split_ifs <;> constructor <;> norm_num, ?_⟩
    change ((1 / 4 : ℝ), (0 : ℝ)) =
      ∑ i : Fin 6, (if i.val = 0 then (1 : ℝ) else 0) • sixGenPoly.gens[i]
    ext <;> simp only [Fin.sum_univ_six, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, sixGenPoly] <;> norm_num
  have hsix : sixGenPoly.gens.length = 6 := rfl
  exact ⟨L', hsub, by omega, by omega, hdist, hdist _ hpt⟩

end Cslib.Analysis.Convex.LorenzHull
