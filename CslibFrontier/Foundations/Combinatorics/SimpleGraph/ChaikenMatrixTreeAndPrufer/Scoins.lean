/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.UndirectedForests

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cayley's `W`-Rooted Forest Formula and Scoins's (1962) `K_{m, n}` Formulas

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
determinantal enumerations of rooted spanning forests and spanning trees of complete and complete
bipartite graphs, derived from Chaiken's principal-minor theorem
(`chaiken_principal_minor_inForest`) and the undirected Kirchhoff–Chaiken correspondence
(`kirchhoff_chaiken_undirected_rootedForest`).

## Main definitions

* `scoinsForestCount`: closed-form count of spanning `W`-rooted forests of `K_{m, n}` with `a` left
  roots and `b` right roots.

## Main results

* `card_rootedInForests_complete`: Cayley's `W`-rooted spanning-forest count on `Fin n`
  (`1` if `W.card = n`, else `W.card * n ^ (n - W.card - 1)`).
* `scoins_card_rootedForests_completeBipartite`: generalized Scoins `W`-rooted forest formula for
  `completeBipartiteGraph (Fin m) (Fin n)`.
* `scoins_card_spanningTrees_completeBipartite`: Scoins's (1962) `m ^ (n - 1) * n ^ (m - 1)`
  spanning-tree formula for `completeBipartiteGraph (Fin m) (Fin n)`.

## Implementation notes

Both the complete-graph and complete-bipartite determinant evaluations factor through a single
rank-1 matrix-determinant-lemma helper (`det_diag_sub_const`), evaluating
`det (a • 1 - b • J) = a ^ k * (1 - k * b / a)` over `ℚ` (zero `Real` / `Complex` dependency).
For `completeBipartiteGraph (Fin m) (Fin n)`, we reindex vertices into `Fin (m + n)` via
`finCompleteBipartiteIso`, partition `Wᶜ` into left and right blocks, and take the Schur complement
with respect to the diagonal left block `n • 1`.

## References

* H. I. Scoins, *The number of trees with nodes of alternate parity*, Proc. Cambridge Philos. Soc.
  58 (1962).
* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

/-- Scoins's closed-form count of spanning rooted forests of
`completeBipartiteGraph (Fin m) (Fin n)` having `a` left roots and `b` right roots: `m ^ (n - b)`
when `a = m`, `n ^ (m - a)` when `b = n`, and
`n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b)` otherwise. -/
@[expose] def scoinsForestCount (m n a b : ℕ) : ℕ :=
  if a = m then m ^ (n - b)
  else if b = n then n ^ (m - a)
  else n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b)

private theorem det_diag_sub_const {α : Type*} [Fintype α] [DecidableEq α]
    (a b : ℚ) (ha : a ≠ 0) :
    (Matrix.of fun i j : α => (if i = j then a else 0) - b).det =
      a ^ Fintype.card α * (1 - (Fintype.card α : ℚ) * b / a) := by
  let u : α → ℚ := fun _ => 1
  have hmat : (Matrix.of fun i j : α => (if i = j then a else 0) - b) =
      a • (1 + Matrix.replicateCol Unit (-(b / a) • u) * Matrix.replicateRow Unit u) := by
    ext i j
    have hmul : (Matrix.replicateCol Unit (-(b / a) • u) * Matrix.replicateRow Unit u) i j =
        -(b / a) := by
      simp [Matrix.mul_apply, u]
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hmul, smul_eq_mul,
      mul_add, mul_neg, mul_div_cancel₀ _ ha]
    split_ifs <;> ring
  rw [hmat, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [u, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

private def finCompleteBipartite (m n : ℕ) : SimpleGraph (Fin (m + n)) :=
  (completeBipartiteGraph (Fin m) (Fin n)).comap finSumFinEquiv.symm

private instance instDecidableRelFinCompleteBipartiteAdj (m n : ℕ) :
    DecidableRel (finCompleteBipartite m n).Adj :=
  fun i j => inferInstanceAs (Decidable
    (((finSumFinEquiv.symm i).isLeft ∧ (finSumFinEquiv.symm j).isRight) ∨
      ((finSumFinEquiv.symm i).isRight ∧ (finSumFinEquiv.symm j).isLeft)))

private def finCompleteBipartiteIso (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g finCompleteBipartite m n where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro u v
    simp [finCompleteBipartite]

private theorem sum_forestArcWeight_indicator {R : Type*} [CommRing R] {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (W : Finset (Fin N)) :
    (∑ f ∈ Finset.univ.filter (IsRootedInForest W),
      forestArcWeight (Matrix.of fun i j => if G.Adj i j then (1 : R) else 0) W f) =
    ((Finset.univ.filter fun f : Fin N → Fin N =>
      IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card : R) := by
  have hterm : ∀ f ∈ Finset.univ.filter (IsRootedInForest W),
      forestArcWeight (Matrix.of fun i j => if G.Adj i j then (1 : R) else 0) W f =
        if ∀ i ∈ Wᶜ, G.Adj i (f i) then 1 else 0 := by
    intro f _
    dsimp only [forestArcWeight, Matrix.of_apply]
    split_ifs with hadj
    · exact Finset.prod_eq_one fun i hi => ite_eq_left (hadj i hi)
    · push Not at hadj
      obtain ⟨i₀, hi₀, hnot⟩ := hadj
      exact Finset.prod_eq_zero hi₀ (ite_eq_right hnot)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem det_scoins_eq_cast {m n a b p q : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : p + a = m) (hq : q + b = n) :
    (n : ℚ) ^ p * ((m : ℚ) ^ q * (1 - (q : ℚ) * (p : ℚ) / ((m : ℚ) * (n : ℚ)))) =
      (scoinsForestCount m n a b : ℚ) := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [scoinsForestCount]
  split_ifs with ham hbn
  · have hp0 : p = 0 := by omega
    have hq_eq : q = n - b := by omega
    simp [hp0, hq_eq]
  · have hq0 : q = 0 := by omega
    have hp_eq : p = m - a := by omega
    simp [hq0, hp_eq]
  · have hab_le : a * b ≤ a * n + b * m :=
      le_trans (Nat.mul_le_mul_left a (by omega)) (Nat.le_add_right _ _)
    have hpow_p : (n : ℚ) ^ p = (n : ℚ) ^ (m - a - 1) * n := by
      rw [← pow_succ]
      congr 1
      omega
    have hpow_q : (m : ℚ) ^ q = (m : ℚ) ^ (n - b - 1) * m := by
      rw [← pow_succ]
      congr 1
      omega
    have hpQ : (p : ℚ) = (m : ℚ) - a := eq_sub_of_add_eq (by exact_mod_cast hp)
    have hqQ : (q : ℚ) = (n : ℚ) - b := eq_sub_of_add_eq (by exact_mod_cast hq)
    rw [hpow_p, hpow_q, hpQ, hqQ]
    push_cast [Nat.cast_sub hab_le]
    field_simp
    ring

private theorem card_rootedInForests_finCompleteBipartite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (W : Finset (Fin m ⊕ Fin n)) :
    (Finset.univ.filter fun f : Fin (m + n) → Fin (m + n) =>
        IsRootedInForest (W.map finSumFinEquiv.toEmbedding) f ∧
          ∀ i ∈ (W.map finSumFinEquiv.toEmbedding)ᶜ,
            (finCompleteBipartite m n).Adj i (f i)).card =
      scoinsForestCount m n
        (W.filter fun v => v.isLeft).card
        (W.filter fun v => v.isRight).card := by
  set W' := W.map finSumFinEquiv.toEmbedding
  let L := {i : Fin m // Sum.inl i ∉ W}
  let R := {j : Fin n // Sum.inr j ∉ W}
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : Matrix (Fin (m + n)) (Fin (m + n)) ℚ :=
    Matrix.of fun i j => if (finCompleteBipartite m n).Adj i j then 1 else 0
  let eSum : L ⊕ R ≃ {v : Fin m ⊕ Fin n // v ∉ W} :=
    { toFun := Sum.elim (fun ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩) (fun ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩)
      invFun := fun ⟨v, hv⟩ => match v, hv with
        | Sum.inl i, hi => Sum.inl ⟨i, hi⟩
        | Sum.inr j, hj => Sum.inr ⟨j, hj⟩
      left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
  let eMap : {v : Fin m ⊕ Fin n // v ∉ W} ≃ {x : Fin (m + n) // x ∈ W'ᶜ} :=
    Equiv.subtypeEquiv finSumFinEquiv fun v => by simp [W']
  let e : L ⊕ R ≃ Fin W'ᶜ.card :=
    (eSum.trans eMap).trans (W'ᶜ.orderIsoOfFin rfl).toEquiv.symm
  have he_inl (x : L) :
      (W'ᶜ.orderEmbOfFin rfl) (e (Sum.inl x)) = finSumFinEquiv (Sum.inl x.val) := by
    change ((W'ᶜ.orderIsoOfFin rfl) ((W'ᶜ.orderIsoOfFin rfl).symm _)).val = _
    rw [(W'ᶜ.orderIsoOfFin rfl).apply_symm_apply]
    rfl
  have he_inr (y : R) :
      (W'ᶜ.orderEmbOfFin rfl) (e (Sum.inr y)) = finSumFinEquiv (Sum.inr y.val) := by
    change ((W'ᶜ.orderIsoOfFin rfl) ((W'ᶜ.orderIsoOfFin rfl).symm _)).val = _
    rw [(W'ᶜ.orderIsoOfFin rfl).apply_symm_apply]
    rfl
  have hrow (u : Fin m ⊕ Fin n) :
      (∑ j : Fin (m + n), w (finSumFinEquiv u) j) = if u.isLeft then (n : ℚ) else (m : ℚ) := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    cases u <;> simp [w, finCompleteBipartite]
  let A : Matrix L L ℚ := (n : ℚ) • 1
  let B : Matrix L R ℚ := Matrix.of fun _ _ => -1
  let C : Matrix R L ℚ := Matrix.of fun _ _ => -1
  let D : Matrix R R ℚ := (m : ℚ) • 1
  have hblock : (finsetComplMinor w.laplacian W' W' rfl).submatrix e e =
      Matrix.fromBlocks A B C D := by
    ext u v
    rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
    · simp only [Matrix.submatrix_apply, finsetComplMinor, he_inl, Matrix.laplacian_apply,
        Matrix.fromBlocks_apply₁₁, A, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hrow, Sum.isLeft_inl, ↓reduceIte]
      by_cases hx : x₁ = x₂
      · simp [hx, w, finCompleteBipartite]
      · have hne : x₁.val ≠ x₂.val := Subtype.coe_ne_coe.mpr hx
        simp [hx, hne, w, finCompleteBipartite]
    · have hne : finSumFinEquiv (Sum.inl x₁.val) ≠ finSumFinEquiv (Sum.inr y₂.val) :=
        finSumFinEquiv.injective.ne Sum.inl_ne_inr
      rw [Matrix.submatrix_apply, finsetComplMinor, Matrix.submatrix_apply, he_inl, he_inr,
        Matrix.laplacian_apply, ite_eq_right hne]
      simp [w, finCompleteBipartite, B]
    · have hne : finSumFinEquiv (Sum.inr y₁.val) ≠ finSumFinEquiv (Sum.inl x₂.val) :=
        finSumFinEquiv.injective.ne Sum.inr_ne_inl
      rw [Matrix.submatrix_apply, finsetComplMinor, Matrix.submatrix_apply, he_inr, he_inl,
        Matrix.laplacian_apply, ite_eq_right hne]
      simp [w, finCompleteBipartite, C]
    · simp only [Matrix.submatrix_apply, finsetComplMinor, he_inr, Matrix.laplacian_apply,
        Matrix.fromBlocks_apply₂₂, D, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hrow, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte]
      by_cases hy : y₁ = y₂
      · simp [hy, w, finCompleteBipartite]
      · have hne : y₁.val ≠ y₂.val := Subtype.coe_ne_coe.mpr hy
        simp [hy, hne, w, finCompleteBipartite]
  let instInvA : Invertible A := ⟨(n : ℚ)⁻¹ • 1, by simp [A, smul_smul, hn_ne],
    by simp [A, smul_smul, hn_ne]⟩
  have hschur : D - C * ⅟A * B =
      Matrix.of fun y₁ y₂ : R =>
        (if y₁ = y₂ then (m : ℚ) else 0) - (Fintype.card L : ℚ) * (n : ℚ)⁻¹ := by
    have hinv : (⅟A : Matrix L L ℚ) = (n : ℚ)⁻¹ • 1 := rfl
    ext y₁ y₂
    rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp [B, C, D, Matrix.mul_apply, Matrix.one_apply, mul_comm]
  have hL : Fintype.card L + (W.filter fun v => v.isLeft).card = m := by
    have hW_l : (W.filter fun v => v.isLeft) =
        (Finset.univ.filter fun i : Fin m => Sum.inl i ∈ W).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (_ | _) <;> simp
    rw [hW_l, Finset.card_map, Fintype.card_subtype, add_comm,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hR : Fintype.card R + (W.filter fun v => v.isRight).card = n := by
    have hW_r : (W.filter fun v => v.isRight) =
        (Finset.univ.filter fun j : Fin n => Sum.inr j ∈ W).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (_ | _) <;> simp
    rw [hW_r, Finset.card_map, Fintype.card_subtype, add_comm,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  apply Nat.cast_injective (R := ℚ)
  rw [← sum_forestArcWeight_indicator (finCompleteBipartite m n) W',
    ← chaiken_principal_minor_inForest w W', ← Matrix.det_submatrix_equiv_self e, hblock,
    Matrix.det_fromBlocks₁₁, hschur,
    det_diag_sub_const (m : ℚ) ((Fintype.card L : ℚ) * (n : ℚ)⁻¹) hm_ne,
    ← det_scoins_eq_cast hm hn hL hR]
  have hdetA : A.det = (n : ℚ) ^ Fintype.card L := by simp [A]
  rw [hdetA]
  field_simp

private theorem natCard_isSpanningRootedForest_eq_card_rootedInForest {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (W : Finset (Fin N)) :
    Nat.card {F : SimpleGraph (Fin N) // IsSpanningRootedForest G W F} =
      (Finset.univ.filter fun f : Fin N → Fin N =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card := by
  classical
  let S := G.edgeFinset.powerset.filter fun E : Finset (Sym2 (Fin N)) =>
    IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))
  have hforest_card :
      (Finset.univ.filter fun f : Fin N → Fin N =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card = S.card := by
    apply Nat.cast_injective (R := ℤ)
    rw [← sum_forestArcWeight_indicator (R := ℤ) G W,
      ← chaiken_principal_minor_inForest
        (Matrix.of fun i j => if G.Adj i j then (1 : ℤ) else 0) W,
      kirchhoff_chaiken_undirected_rootedForest G (fun _ => (1 : ℤ)) W]
    simp [S]
  rw [hforest_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  exact Nat.card_congr
    { toFun := fun E =>
        ⟨SimpleGraph.fromEdgeSet (E.val : Set _), (Finset.mem_filter.mp E.property).right⟩
      invFun := fun F =>
        ⟨F.val.edgeFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he =>
          SimpleGraph.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono F.property.le (SimpleGraph.mem_edgeFinset.mp he)),
          by simpa using F.property⟩⟩
      left_inv := fun E => Subtype.ext <| Finset.coe_injective <| by
        rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
        ext e
        simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet, and_iff_left_iff_imp]
        intro he
        exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp
          (Finset.mem_powerset.mp (Finset.mem_filter.mp E.property).left he))
      right_inv := fun F => Subtype.ext (by simp) }

private theorem isSpanningRootedForest_comap_of_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    {W : Finset V₁} {F : SimpleGraph V₁} (hF : IsSpanningRootedForest G₁ W F) :
    IsSpanningRootedForest G₂ (W.map φ.toEquiv.toEmbedding) (F.comap φ.symm) := by
  let isoF : F ≃g F.comap φ.symm :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        simp }
  refine ⟨fun u v huv => φ.symm.map_rel_iff.mp (hF.le huv),
    isoF.isAcyclic_iff.mp hF.isAcyclic, fun v => ?_⟩
  obtain ⟨r, ⟨hrW, hreach⟩, huniq⟩ := hF.existsUnique_root (φ.symm v)
  refine ⟨φ r, ⟨Finset.mem_map.mpr ⟨r, hrW, rfl⟩,
    by simpa [isoF] using hreach.map isoF.toHom⟩, ?_⟩
  rintro r' ⟨hr'W, hreach'⟩
  obtain ⟨r₀, hr₀W, rfl⟩ := Finset.mem_map.mp hr'W
  have hreach'' : F.Reachable (φ.symm v) (φ.symm (φ r₀)) := hreach'.map isoF.symm.toHom
  rw [φ.symm_apply_apply] at hreach''
  exact congrArg φ (huniq r₀ ⟨hr₀W, hreach''⟩)

private theorem natCard_isSpanningRootedForest_congr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (W : Finset V₁) :
    Nat.card {F : SimpleGraph V₁ // IsSpanningRootedForest G₁ W F} =
      Nat.card {F : SimpleGraph V₂ //
        IsSpanningRootedForest G₂ (W.map φ.toEquiv.toEmbedding) F} := by
  have hW_back : (W.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = W := by
    ext x
    simp only [Finset.mem_map_equiv]
    change φ.symm (φ x) ∈ W ↔ x ∈ W
    rw [φ.symm_apply_apply]
  exact Nat.card_congr
    { toFun := fun F => ⟨F.val.comap φ.symm, isSpanningRootedForest_comap_of_iso φ F.property⟩
      invFun := fun F => ⟨F.val.comap φ, by
        have h := isSpanningRootedForest_comap_of_iso φ.symm F.property
        rwa [hW_back] at h⟩
      left_inv := fun _ => Subtype.ext (by
        ext u v
        simp)
      right_inv := fun _ => Subtype.ext (by
        ext u v
        simp) }

private theorem natCard_isSpanningRootedForest_bot {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) :
    Nat.card {F : SimpleGraph V // IsSpanningRootedForest (⊥ : SimpleGraph V) W F} =
      if W = Finset.univ then 1 else 0 := by
  have hbot_reach {u v : V} : (⊥ : SimpleGraph V).Reachable u v ↔ u = v := by
    refine ⟨fun ⟨p⟩ => ?_, fun h => h ▸ SimpleGraph.Reachable.refl u⟩
    cases p with
    | nil => rfl
    | cons h _ => exact h.elim
  split_ifs with hW
  · subst hW
    have : Unique {F : SimpleGraph V //
        IsSpanningRootedForest (⊥ : SimpleGraph V) Finset.univ F} :=
      ⟨⟨⟨⊥, le_rfl, SimpleGraph.isAcyclic_bot, fun v =>
          ⟨v, ⟨Finset.mem_univ v, .refl v⟩, fun _ hr => (hbot_reach.mp hr.2).symm⟩⟩⟩,
        fun ⟨_, hF⟩ => Subtype.ext (le_bot_iff.mp hF.le)⟩
    exact Nat.card_unique
  · obtain ⟨v₀, hv₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hW)
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨F, hF⟩ => ?_⟩)
    obtain ⟨r, ⟨hrW, hreach⟩, _⟩ := hF.existsUnique_root v₀
    rw [le_bot_iff.mp hF.le, hbot_reach] at hreach
    exact hv₀ (hreach ▸ hrW)

/-- **Cayley's `W`-rooted spanning-forest formula:** for every `W : Finset (Fin n)`, the number of
spanning `W`-rooted in-forests on `Fin n` is `1` if `W.card = n` and
`W.card * n ^ (n - W.card - 1)` if `W.card < n`. -/
theorem card_rootedInForests_complete {n : ℕ} (W : Finset (Fin n)) :
    (Finset.univ.filter (IsRootedInForest W)).card =
      if W.card = n then 1 else W.card * n ^ (n - W.card - 1) := by
  by_cases hW : W.Nonempty
  · obtain ⟨r₀, _⟩ := hW
    have hn_pos : 1 ≤ n := Fin.pos r₀
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_le : W.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ W
    apply Nat.cast_injective (R := ℚ)
    let wAll : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun _ _ => 1
    have hrhs : (∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight wAll W f) =
        ((Finset.univ.filter (IsRootedInForest W)).card : ℚ) := by
      simp [forestArcWeight, wAll]
    rw [← hrhs, ← chaiken_principal_minor_inForest wAll W]
    split_ifs with hWn
    · have : IsEmpty (Fin Wᶜ.card) := by
        rw [Finset.card_compl, Fintype.card_fin, hWn, Nat.sub_self]
        exact inferInstance
      rw [Matrix.det_isEmpty, Nat.cast_one]
    · have hmat : finsetComplMinor wAll.laplacian W W rfl =
          Matrix.of fun a b : Fin Wᶜ.card => (if a = b then (n : ℚ) else 0) - 1 := by
        ext a b
        simp only [finsetComplMinor, Matrix.submatrix_apply, Matrix.laplacian_apply,
          Matrix.of_apply, OrderEmbedding.eq_iff_eq, wAll, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hWc : Wᶜ.card = n - W.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hpow : (n : ℚ) ^ Wᶜ.card = (n : ℚ) ^ (n - W.card - 1) * n := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hmat, det_diag_sub_const (n : ℚ) 1 hn_ne, Fintype.card_fin, hpow, hWc]
      push_cast [Nat.cast_sub hcard_le]
      field_simp
      ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hW
    subst hW
    simp only [Finset.card_empty, zero_mul]
    split_ifs with h0n
    · subst h0n
      have huniv : Finset.univ.filter (IsRootedInForest (∅ : Finset (Fin 0))) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ =>
          ⟨fun _ hr => absurd hr (Finset.notMem_empty _), fun i => i.elim0, fun i => i.elim0⟩
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      exact Finset.notMem_empty _ (hf.iterate_mem ⟨0, Nat.pos_of_ne_zero (Ne.symm h0n)⟩)

/-- **Generalized Scoins `W`-rooted complete-bipartite forest formula:** for all `m, n : ℕ` and
any root set `W : Finset (Fin m ⊕ Fin n)` having `a` left roots and `b` right roots, the number of
spanning `W`-rooted forests of `completeBipartiteGraph (Fin m) (Fin n)` equals
`scoinsForestCount m n a b` (`m ^ (n - b)` if `a = m`, `n ^ (m - a)` if `b = n`, and
`n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b)` otherwise). -/
theorem scoins_card_rootedForests_completeBipartite {m n : ℕ}
    (W : Finset (Fin m ⊕ Fin n)) :
    Nat.card {F : SimpleGraph (Fin m ⊕ Fin n) //
        IsSpanningRootedForest (completeBipartiteGraph (Fin m) (Fin n)) W F} =
      scoinsForestCount m n
        (W.filter fun v => v.isLeft).card
        (W.filter fun v => v.isRight).card := by
  by_cases hm : m = 0
  · subst hm
    have hbot : completeBipartiteGraph (Fin 0) (Fin n) = ⊥ := by
      ext (i | _) (j | _) <;> first | exact i.elim0 | exact j.elim0 | simp
    have hL : W.filter (fun v => v.isLeft) = ∅ := by
      ext (i | _) <;> first | exact i.elim0 | simp
    have hR : W.filter (fun v => v.isRight) = W := by
      ext (i | _) <;> first | exact i.elim0 | simp
    have hle : W.card ≤ n := by simpa using Finset.card_le_univ W
    rw [hbot, natCard_isSpanningRootedForest_bot, hL, hR]
    simp only [← Finset.card_eq_iff_eq_univ, Fintype.card_sum, Fintype.card_fin, zero_add,
      Finset.card_empty, scoinsForestCount, ↓reduceIte]
    split_ifs with hW
    · simp [hW]
    · exact (zero_pow (by omega)).symm
  · by_cases hn : n = 0
    · subst hn
      have hbot : completeBipartiteGraph (Fin m) (Fin 0) = ⊥ := by
        ext (_ | i) (_ | j) <;> first | exact i.elim0 | exact j.elim0 | simp
      have hL : W.filter (fun v => v.isLeft) = W := by
        ext (_ | i) <;> first | exact i.elim0 | simp
      have hR : W.filter (fun v => v.isRight) = ∅ := by
        ext (_ | i) <;> first | exact i.elim0 | simp
      have hle : W.card ≤ m := by simpa using Finset.card_le_univ W
      rw [hbot, natCard_isSpanningRootedForest_bot, hL, hR]
      simp only [← Finset.card_eq_iff_eq_univ, Fintype.card_sum, Fintype.card_fin, add_zero,
        Finset.card_empty, scoinsForestCount, ↓reduceIte]
      split_ifs with hW
      · simp
      · exact (zero_pow (by omega)).symm
    · rw [natCard_isSpanningRootedForest_congr (finCompleteBipartiteIso m n) W]
      exact (natCard_isSpanningRootedForest_eq_card_rootedInForest _ _).trans
        (card_rootedInForests_finCompleteBipartite (Nat.pos_of_ne_zero hm)
          (Nat.pos_of_ne_zero hn) W)

/-- **Scoins's Complete-Bipartite Spanning-Tree Formula (1962):** for all `m, n : ℕ` with
`1 ≤ m + n`, `completeBipartiteGraph (Fin m) (Fin n)` has exactly `m ^ (n - 1) * n ^ (m - 1)`
labelled spanning trees. -/
theorem scoins_card_spanningTrees_completeBipartite (m n : ℕ) (hmn : 1 ≤ m + n) :
    Nat.card {T : SimpleGraph (Fin m ⊕ Fin n) //
        T ≤ completeBipartiteGraph (Fin m) (Fin n) ∧ T.IsTree} =
      m ^ (n - 1) * n ^ (m - 1) := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let r₀ : Fin m ⊕ Fin n :=
    if hm : 1 ≤ m then Sum.inl ⟨0, hm⟩ else Sum.inr ⟨0, by omega⟩
  have htree_iff (F : SimpleGraph (Fin m ⊕ Fin n)) :
      IsSpanningRootedForest G {r₀} F ↔ F ≤ G ∧ F.IsTree := by
    rw [SimpleGraph.isTree_iff]
    refine ⟨fun hF => ⟨hF.le, ?_, hF.isAcyclic⟩, fun ⟨hle, hconn, hacyc⟩ =>
      ⟨hle, hacyc, fun v => ⟨r₀, ⟨Finset.mem_singleton_self r₀, hconn v r₀⟩,
        fun _ hr => Finset.mem_singleton.mp hr.1⟩⟩⟩
    have : Nonempty (Fin m ⊕ Fin n) := ⟨r₀⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨r₀, fun v => by
      obtain ⟨r, ⟨hr, hvr⟩, _⟩ := hF.existsUnique_root v
      exact (Finset.mem_singleton.mp hr ▸ hvr).symm⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight htree_iff).symm,
    scoins_card_rootedForests_completeBipartite (m := m) (n := n) {r₀}]
  dsimp only [scoinsForestCount]
  by_cases hm : 1 ≤ m
  · have hr₀ : r₀ = Sum.inl ⟨0, hm⟩ := dite_eq_left hm
    simp only [hr₀, Finset.filter_singleton, Sum.isLeft_inl, Sum.isRight_inl,
      Bool.false_eq_true, ↓reduceIte, Finset.card_singleton, Finset.card_empty]
    split_ifs with h1m h0n
    · subst h1m
      simp
    · subst h0n
      simp
    · have hm_pow : n ^ (m - 1 - 1) * n = n ^ (m - 1) := by
        rw [← pow_succ]
        congr 1
        omega
      simp only [Nat.sub_zero, one_mul, zero_mul, add_zero, mul_zero]
      rw [mul_right_comm, hm_pow, mul_comm]
  · have hm0 : m = 0 := by omega
    have hr₀ : r₀ = Sum.inr ⟨0, by omega⟩ := dite_eq_right hm
    simp [hr₀, hm0, Finset.filter_singleton]

end Cslib.Combinatorics.ChaikenAndPrufer
