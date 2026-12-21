/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Flows

/-!
# Tait's Cubic `4`-Flow Equivalence and Petersen's `2`-Factorization Theorem

Proves P. G. Tait's equivalence (1880) between nowhere-zero `4`-flows and proper `3`-edge-colorings
on loopless cubic multigraphs, and J. Petersen's `2`-factorization theorem (1891) decomposing every
finite `2 r`-regular multigraph into `r` pairwise edge-disjoint spanning `2`-factors.

## Main results

* `tait_cubic_four_flow_iff_three_edge_colorable`: Tait's equivalence between nowhere-zero `4`-flows
  and proper `3`-edge-colorings on loopless cubic multigraphs.
* `petersen_even_regular_two_factorization`: Petersen's `2`-factorization of every `2 r`-regular
  multigraph into `r` pairwise edge-disjoint spanning `2`-factors.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

open scoped BigOperators
open Internal

/-! ### 1. Tait's equivalence on loopless cubic multigraphs -/

private theorem cubic_zmod4_decomp {n m : ℕ} {G : FinLoopMultigraph n m}
    (hreg : ∀ v : Fin n, multiVertDegree G v = 3) (hflow : HasNowhereZeroIntFlow G 4) :
    ∃ (R M₀ H : Finset (Fin m)),
      M₀ ∪ H = Finset.univ ∧
      ∀ v : Fin n,
        let G' := flipEdgeOrient G R
        subDeg G' M₀ v = 1 ∧
        (((H.filter fun e => G'.tail e = v).card = 2 ∧
          (H.filter fun e => G'.head e = v).card = 0) ∨
         ((H.filter fun e => G'.tail e = v).card = 0 ∧
          (H.filter fun e => G'.head e = v).card = 2)) := by
  rcases hflow with ⟨φ, hK, hbd⟩
  let R := Finset.univ.filter fun e => (φ e : ZMod 4) = 3
  let G' := flipEdgeOrient G R
  let φ' (e : Fin m) : ℤ := if e ∈ R then -φ e else φ e
  have hmod4 (e : Fin m) : (φ' e : ZMod 4) = 1 ∨ (φ' e : ZMod 4) = 2 := by
    have hvals : φ e = 1 ∨ φ e = 2 ∨ φ e = 3 ∨ φ e = -1 ∨ φ e = -2 ∨ φ e = -3 := by
      rcases abs_cases (φ e) with ⟨h, _⟩ | ⟨h, _⟩ <;> have := hbd e <;> grind
    rcases hvals with h | h | h | h | h | h <;>
      simp only [φ', R, Finset.mem_filter, Finset.mem_univ, true_and, h] <;> decide
  let M₀ := Finset.univ.filter fun e => (φ' e : ZMod 4) = 2
  let H := Finset.univ.filter fun e => (φ' e : ZMod 4) = 1
  have hdisj : Disjoint M₀ H :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => absurd (h1.symm.trans h2) (by decide)
  have hunion : M₀ ∪ H = Finset.univ := Finset.ext fun e => by simpa [M₀, H] using (hmod4 e).symm
  have hcheck4 : ∀ o i t0 h0 : Fin 4, o.val + i.val + t0.val + h0.val = 3 →
      (o.val : ZMod 4) + 2 * t0.val = i.val + 2 * h0.val →
      t0.val + h0.val = 1 ∧ ((o.val = 2 ∧ i.val = 0) ∨ (o.val = 0 ∧ i.val = 2)) := by decide
  refine ⟨R, M₀, H, hunion, fun v => ?_⟩
  have hdeg' : subDeg G' M₀ v + subDeg G' H v = 3 := by
    rw [← Finset.union_sdiff_cancel_left hdisj, hunion, subDeg_add_sdiff G' (Finset.subset_univ _),
      subDeg_flipEdgeOrient]
    exact hreg v
  have hsum_cast (P : Fin m → Prop) [DecidablePred P] :
      Int.castRingHom (ZMod 4) (∑ e ∈ Finset.univ.filter P, φ' e) =
        (H.filter P).card + 2 * (M₀.filter P).card := by
    rw [map_sum, ← hunion, Finset.filter_union, Finset.sum_union
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), add_comm]
    simp only [Int.coe_castRingHom]
    rw [Finset.sum_eq_card_nsmul (s := H.filter P)
        fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2,
      Finset.sum_eq_card_nsmul (s := M₀.filter P)
        fun _ h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2]
    simp only [nsmul_eq_mul, mul_comm, one_mul]
  unfold subDeg at hdeg'
  exact hcheck4 ⟨(H.filter (G'.tail · = v)).card, by omega⟩
    ⟨(H.filter (G'.head · = v)).card, by omega⟩ ⟨(M₀.filter (G'.tail · = v)).card, by omega⟩
    ⟨(M₀.filter (G'.head · = v)).card, by omega⟩ (by dsimp only; omega)
    (by
      simpa only [← hsum_cast, φ', G'] using congrArg (Int.castRingHom (ZMod 4))
        (isKirchhoffFlow_flipEdgeOrient (R := R) hK v))

private theorem proper_coloring_of_three_one_factors {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (M : Fin 3 → Finset (Fin m))
    (hcov : ∀ e : Fin m, e ∈ M 0 ∨ e ∈ M 1 ∨ e ∈ M 2)
    (hdeg : ∀ (c : Fin 3) (v : Fin n), subDeg G (M c) v = 1) :
    IsProperMultiEdgeColorable G 3 := by
  let col : Fin m → Fin 3 := fun e => if e ∈ M 0 then 0 else if e ∈ M 1 then 1 else 2
  have hmem_col (e : Fin m) : e ∈ M (col e) := by
    dsimp only [col]
    split_ifs with h0 h1 <;> [exact h0; exact h1; exact ((hcov e).resolve_left h0).resolve_left h1]
  refine ⟨col, fun e₁ e₂ hne hinc hcol_eq => ?_⟩
  have huniq (v : Fin n) (h1 : G.tail e₁ = v ∨ G.head e₁ = v)
      (h2 : G.tail e₂ = v ∨ G.head e₂ = v) : False := by
    have hcard : ((M (col e₁)).filter fun e => G.tail e = v ∨ G.head e = v).card = 1 := by
      rw [Finset.filter_or, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.2 fun e _ ht hh => hloop e (ht.trans hh.symm))]
      exact hdeg (col e₁) v
    exact hne (Finset.card_le_one.1 hcard.le e₁ (Finset.mem_filter.2 ⟨hmem_col e₁, h1⟩)
      e₂ (Finset.mem_filter.2 ⟨hcol_eq ▸ hmem_col e₂, h2⟩))
  exact (by tauto : (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂) ∨
      (G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂)).elim
    (fun h => huniq _ (.inl rfl) (h.imp Eq.symm Eq.symm))
    (fun h => huniq _ (.inr rfl) (h.imp Eq.symm Eq.symm))

/-- P. G. Tait's theorem (1880): a loopless cubic multigraph has a nowhere-zero `4`-flow iff it is
properly `3`-edge-colorable. -/
theorem tait_cubic_four_flow_iff_three_edge_colorable {n m : ℕ} (G : FinLoopMultigraph n m)
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3) :
    HasNowhereZeroIntFlow G 4 ↔ IsProperMultiEdgeColorable G 3 := by
  refine ⟨fun hflow => ?_, fun ⟨col, hcol⟩ => exists_int_four_flow_of_zmod2_prod
    ⟨fun e => colorToV4 (col e), colorToV4_flow_of_cubic_coloring hloop hreg hcol⟩⟩
  rcases cubic_zmod4_decomp hreg hflow with ⟨R, M₀, H, hunion, hlocal⟩
  let G' := flipEdgeOrient G R
  have hH_end (g : Fin m → Fin n)
      (h02 : ∀ v, (H.filter (g · = v)).card = 2 ∨ (H.filter (g · = v)).card = 0)
      (e : Fin m) (he : e ∈ H) : g e ∈ Finset.univ.filter fun v => (H.filter (g · = v)).card = 2 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (h02 (g e)).resolve_right
      (Finset.card_pos.2 ⟨e, (Finset.mem_filter (p := (g · = g e))).2 ⟨he, rfl⟩⟩).ne'⟩
  rcases hall_peel_matching G' H
      (Finset.univ.filter fun v => (H.filter (G'.tail · = v)).card = 2)
      (Finset.univ.filter fun v => (H.filter (G'.head · = v)).card = 2) 2 (by decide)
      (hH_end G'.tail fun v => (hlocal v).2.imp And.left And.left)
      (hH_end G'.head fun v => ((hlocal v).2.imp And.right And.right).symm)
      (fun _ hv => (Finset.mem_filter.1 hv).2) (fun _ hw => (Finset.mem_filter.1 hw).2) with
    ⟨M₁, hM₁sub, hM₁out, hM₁in⟩
  have hzero (g : Fin m → Fin n) {v} (h0 : (H.filter (g · = v)).card = 0) :
      (M₁.filter (g · = v)).card = 0 :=
    Nat.eq_zero_of_le_zero
      ((Finset.card_le_card (Finset.filter_subset_filter _ hM₁sub)).trans_eq h0)
  have hM₁_deg (v : Fin n) : subDeg G' M₁ v = 1 := by
    unfold subDeg
    rcases (hlocal v).2 with ⟨ho, hi⟩ | ⟨ho, hi⟩
    · rw [hM₁out v (Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩), hzero G'.head hi]
    · rw [hzero G'.tail ho, hM₁in v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)]
  have hM₂_deg (v : Fin n) : subDeg G' (H \ M₁) v = 1 :=
    Nat.add_left_cancel (n := 1) <| by
      rw [← hM₁_deg v, subDeg_add_sdiff G' hM₁sub v, hM₁_deg v]
      rcases (hlocal v).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [subDeg, G', h1, h2]
  exact proper_coloring_of_three_one_factors hloop (fun | 0 => M₀ | 1 => M₁ | 2 => H \ M₁)
    (fun e => (Finset.mem_union.1 (hunion.symm ▸ Finset.mem_univ e)).imp_right fun hH =>
      (Classical.em (e ∈ M₁)).imp_right fun h1 => Finset.mem_sdiff.2 ⟨hH, h1⟩)
    fun c v => (subDeg_flipEdgeOrient G R _ v).symm.trans <| by
      fin_cases c <;> [exact (hlocal v).1; exact hM₁_deg v; exact hM₂_deg v]

/-! ### 2. Petersen's `2`-factorization theorem -/

private theorem balanced_two_factor_peel {n m : ℕ} (G : FinLoopMultigraph n m) :
    ∀ (r : ℕ) (E : Finset (Fin m)),
      (∀ v : Fin n, (E.filter fun e => G.tail e = v).card = r ∧
        (E.filter fun e => G.head e = v).card = r) →
      ∃ F : Fin r → Finset (Fin m),
        (∀ i : Fin r, IsMultiKFactor G 2 (F i)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = E
  | 0, E, hbal =>
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by
      simp [Finset.eq_empty_of_forall_notMem fun e he =>
        (Finset.card_pos.2 ⟨e, (Finset.mem_filter (p := (G.tail · = G.tail e))).2 ⟨he, rfl⟩⟩).ne'
          (hbal (G.tail e)).1]⟩
  | r + 1, E, hbal => by
    rcases hall_peel_matching G E Finset.univ Finset.univ (r + 1) (Nat.succ_pos r)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun v _ => (hbal v).1) (fun v _ => (hbal v).2) with ⟨M, hMsub, hMout, hMin⟩
    have hside (g : Fin m → Fin n) (hE : ∀ v, (E.filter (g · = v)).card = r + 1)
        (hM : ∀ v ∈ Finset.univ, (M.filter (g · = v)).card = 1) (v : Fin n) :
        ((E \ M).filter (g · = v)).card = r := Nat.add_left_cancel (n := 1) <| by
      rw [← hM v (Finset.mem_univ _), card_filter_add_card_filter_sdiff hMsub, hE v,
        add_comm, hM v (Finset.mem_univ _)]
    rcases balanced_two_factor_peel G r (E \ M)
        (fun v => ⟨hside _ (fun v => (hbal v).1) hMout v, hside _ (fun v => (hbal v).2) hMin v⟩)
      with ⟨F', hF'k, hF'disj, hF'union⟩
    have hdisj (j : Fin r) : Disjoint M (F' j) := disjoint_sdiff_self_right.mono_right
      (hF'union ▸ Finset.subset_biUnion_of_mem F' (Finset.mem_univ j))
    refine ⟨Fin.cons M F',
      Fin.cases (fun v => by
        rw [Fin.cons_zero, hMout v (Finset.mem_univ _), hMin v (Finset.mem_univ _)]) hF'k,
      fun i j => Fin.cases
        (Fin.cases (fun h => absurd rfl h) (fun j' _ => hdisj j'))
        (fun i' => Fin.cases (fun _ => (hdisj i').symm)
          (fun j' h => hF'disj i' j' fun he => h (congrArg Fin.succ he))) i j,
      (Finset.ext fun e => by simp [Fin.exists_fin_succ, ← hF'union]).trans
        (Finset.union_sdiff_of_subset hMsub)⟩

/-- J. Petersen's `2`-factorization theorem (1891): every finite `2 r`-regular multigraph
decomposes into `r` pairwise edge-disjoint spanning `2`-factors. -/
theorem petersen_even_regular_two_factorization {n m : ℕ} (G : FinLoopMultigraph n m)
    (r : ℕ) (hreg : ∀ v : Fin n, multiVertDegree G v = 2 * r) :
    ∃ F : Fin r → Finset (Fin m),
      (∀ i : Fin r, IsMultiKFactor G 2 (F i)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = Finset.univ := by
  rcases exists_balanced_orient_of_even_degree G Finset.univ
      (fun v => ⟨r, by simpa [subDeg, multiVertDegree, two_mul] using hreg v⟩) with ⟨φ, hK, _, hpm⟩
  set R := Finset.univ.filter (φ · = -1)
  set G' := flipEdgeOrient G R
  have hφ'1 (e : Fin m) : (if e ∈ R then -φ e else φ e) = 1 := by
    rcases hpm e (Finset.mem_univ e) with h | h <;> simp [R, h]
  have hbal (v : Fin n) :
      (Finset.univ.filter fun e => G'.tail e = v).card = r ∧
      (Finset.univ.filter fun e => G'.head e = v).card = r := by
    have hKv : ((Finset.univ.filter (G'.tail · = v)).card : ℤ) =
        (Finset.univ.filter (G'.head · = v)).card := by
      simpa [hφ'1] using isKirchhoffFlow_flipEdgeOrient (R := R) hK v
    have hdeg : subDeg G' Finset.univ v = 2 * r :=
      (subDeg_flipEdgeOrient G R Finset.univ v).trans (hreg v)
    simp only [subDeg] at hdeg; omega
  rcases balanced_two_factor_peel G' r Finset.univ hbal with ⟨F, hFk, hFdisj, hFunion⟩
  exact ⟨F, fun i v => (subDeg_flipEdgeOrient G R (F i) v).symm.trans (hFk i v), hFdisj, hFunion⟩

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
