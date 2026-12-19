/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Flows
import Mathlib.Data.ZMod.Basic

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
  let R : Finset (Fin m) := Finset.univ.filter fun e => (φ e : ZMod 4) = 3
  let G' : FinLoopMultigraph n m := flipEdgeOrient G R
  let φ' : Fin m → ℤ := fun e => if e ∈ R then -φ e else φ e
  have hK' : IsKirchhoffFlow G' φ' := isKirchhoffFlow_flipEdgeOrient hK
  have hmod4 (e : Fin m) : (φ' e : ZMod 4) = 1 ∨ (φ' e : ZMod 4) = 2 := by
    have h1 : φ e ≠ 0 := fun h0 => by
      have := (hbd e).left
      simp [h0] at this
    have hbd2 := (hbd e).right
    have h2 := abs_le.mp (by omega : |φ e| ≤ 3)
    have hvals : φ e = 1 ∨ φ e = 2 ∨ φ e = 3 ∨ φ e = -1 ∨ φ e = -2 ∨ φ e = -3 := by omega
    dsimp only [φ', R]
    rcases hvals with h | h | h | h | h | h <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h] <;> decide
  let M₀ : Finset (Fin m) := Finset.univ.filter fun e => (φ' e : ZMod 4) = 2
  let H : Finset (Fin m) := Finset.univ.filter fun e => (φ' e : ZMod 4) = 1
  have hdisj : Disjoint M₀ H := Finset.disjoint_left.mpr fun e h1 h2 =>
    absurd ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right) (by decide)
  have hunion : M₀ ∪ H = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, M₀, H, Finset.mem_filter, true_and]
    exact (hmod4 e).symm
  have hcheck4 : ∀ o i t0 h0 : Fin 4, o.val + i.val + t0.val + h0.val = 3 →
      (o.val : ZMod 4) + 2 * (t0.val : ZMod 4) = (i.val : ZMod 4) + 2 * (h0.val : ZMod 4) →
      t0.val + h0.val = 1 ∧ ((o.val = 2 ∧ i.val = 0) ∨ (o.val = 0 ∧ i.val = 2)) := by
    decide
  refine ⟨R, M₀, H, hunion, fun v => ?_⟩
  have hdeg' : subDeg G' M₀ v + subDeg G' H v = 3 := by
    have hsub := subDeg_add_sdiff G' (Finset.subset_univ M₀) v
    have hsdiff : Finset.univ \ M₀ = H := by
      rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
    rw [hsdiff, subDeg_flipEdgeOrient G R Finset.univ v] at hsub
    exact hsub.trans (hreg v)
  have hsum_cast (P : Fin m → Prop) [DecidablePred P] :
      ((∑ e ∈ Finset.univ.filter P, φ' e : ℤ) : ZMod 4) =
        (((H.filter P).card : ZMod 4) + 2 * ((M₀.filter P).card : ZMod 4)) := by
    have hms : ((∑ e ∈ Finset.univ.filter P, φ' e : ℤ) : ZMod 4) =
        ∑ e ∈ Finset.univ.filter P, (φ' e : ZMod 4) :=
      map_sum (Int.castRingHom (ZMod 4)) φ' (Finset.univ.filter P)
    have hval (S : Finset (Fin m)) (c : ZMod 4) (hS : ∀ e ∈ S, (φ' e : ZMod 4) = c) :
        (∑ e ∈ S.filter P, (φ' e : ZMod 4)) = (S.filter P).card * c := by
      rw [Finset.sum_congr rfl fun e he => hS e (Finset.mem_filter.mp he).left,
        Finset.sum_const, nsmul_eq_mul]
    have hpart : Finset.univ.filter P = H.filter P ∪ M₀.filter P := by
      rw [← Finset.filter_union, Finset.union_comm, hunion]
    rw [hms, hpart, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hdisj.symm),
      hval H 1 (fun e he => (Finset.mem_filter.mp he).right),
      hval M₀ 2 (fun e he => (Finset.mem_filter.mp he).right), mul_one, mul_comm]
  have hzb := congrArg (Int.castRingHom (ZMod 4)) (hK' v)
  simp only [Int.coe_castRingHom, hsum_cast] at hzb
  set o := (H.filter fun e => G'.tail e = v).card
  set i := (H.filter fun e => G'.head e = v).card
  set t0 := (M₀.filter fun e => G'.tail e = v).card
  set h0 := (M₀.filter fun e => G'.head e = v).card
  have hdeg'' : o + i + t0 + h0 = 3 := by
    unfold subDeg at hdeg'
    omega
  exact hcheck4 ⟨o, by omega⟩ ⟨i, by omega⟩ ⟨t0, by omega⟩ ⟨h0, by omega⟩ hdeg'' hzb

private theorem proper_coloring_of_three_one_factors {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (R : Finset (Fin m)) (M : Fin 3 → Finset (Fin m))
    (hcov : ∀ e : Fin m, e ∈ M 0 ∨ e ∈ M 1 ∨ e ∈ M 2)
    (hdeg : ∀ (c : Fin 3) (v : Fin n), subDeg (flipEdgeOrient G R) (M c) v = 1) :
    IsProperMultiEdgeColorable G 3 := by
  let G' := flipEdgeOrient G R
  have hloop' : IsLooplessMulti G' := fun e => by
    have := hloop e
    dsimp only [G', flipEdgeOrient]
    split_ifs <;> grind
  have hend_eq (e : Fin m) (v : Fin n) :
      (G'.tail e = v ∨ G'.head e = v) ↔ (G.tail e = v ∨ G.head e = v) := by
    dsimp only [G', flipEdgeOrient]
    split_ifs <;> grind
  let col : Fin m → Fin 3 := fun e => if e ∈ M 0 then 0 else if e ∈ M 1 then 1 else 2
  have hmem_col (e : Fin m) : e ∈ M (col e) := by
    dsimp only [col]
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · exact ((hcov e).resolve_left h0).resolve_left h1
  refine ⟨col, fun e₁ e₂ hne hinc hcol_eq => ?_⟩
  have hshared : ∃ v : Fin n, (G'.tail e₁ = v ∨ G'.head e₁ = v) ∧
      (G'.tail e₂ = v ∨ G'.head e₂ = v) := by
    have : ∃ v : Fin n, (G.tail e₁ = v ∨ G.head e₁ = v) ∧ (G.tail e₂ = v ∨ G.head e₂ = v) := by
      rcases hinc with h | h | h | h
      · exact ⟨G.tail e₁, Or.inl rfl, Or.inl h.symm⟩
      · exact ⟨G.tail e₁, Or.inl rfl, Or.inr h.symm⟩
      · exact ⟨G.head e₁, Or.inr rfl, Or.inl h.symm⟩
      · exact ⟨G.head e₁, Or.inr rfl, Or.inr h.symm⟩
    rcases this with ⟨v, hv1, hv2⟩
    exact ⟨v, (hend_eq e₁ v).mpr hv1, (hend_eq e₂ v).mpr hv2⟩
  rcases hshared with ⟨v, hv1, hv2⟩
  set c := col e₁
  have h1 : subDeg G' (M c) v = 1 := hdeg c v
  unfold subDeg at h1
  have hdisj : Disjoint ((M c).filter fun e => G'.tail e = v)
      ((M c).filter fun e => G'.head e = v) :=
    Finset.disjoint_left.mpr fun e ha hb =>
      hloop' e ((Finset.mem_filter.mp ha).right.trans (Finset.mem_filter.mp hb).right.symm)
  rw [← Finset.card_union_of_disjoint hdisj] at h1
  have hsub : ({e₁, e₂} : Finset (Fin m)) ⊆
      ((M c).filter fun e => G'.tail e = v) ∪ ((M c).filter fun e => G'.head e = v) := by
    intro e he
    have hm1 := hmem_col e₁
    have hm2 : e₂ ∈ M c := hcol_eq ▸ hmem_col e₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_filter] at he ⊢
    grind
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne, h1] at hc
  omega

/-- P. G. Tait's theorem (1880): a loopless cubic multigraph has a nowhere-zero `4`-flow iff it is
properly `3`-edge-colorable. -/
theorem tait_cubic_four_flow_iff_three_edge_colorable {n m : ℕ} (G : FinLoopMultigraph n m)
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3) :
    HasNowhereZeroIntFlow G 4 ↔ IsProperMultiEdgeColorable G 3 := by
  constructor
  · intro hflow
    rcases cubic_zmod4_decomp hreg hflow with ⟨R, M₀, H, hunion, hlocal⟩
    let G' := flipEdgeOrient G R
    let S : Finset (Fin n) := Finset.univ.filter fun v => (H.filter fun e => G'.tail e = v).card = 2
    let T : Finset (Fin n) := Finset.univ.filter fun v => (H.filter fun e => G'.head e = v).card = 2
    have hH_end (g : Fin m → Fin n)
        (h02 : ∀ v : Fin n, (H.filter fun x => g x = v).card = 2 ∨
          (H.filter fun x => g x = v).card = 0) :
        ∀ e ∈ H, g e ∈ Finset.univ.filter fun v => (H.filter fun x => g x = v).card = 2 := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpos : 0 < (H.filter fun x => g x = g e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      rcases h02 (g e) with h2 | h0
      · exact h2
      · omega
    rcases hall_peel_matching G' H S T 2 (by omega)
        (hH_end G'.tail fun v => (hlocal v).right.imp And.left And.left)
        (hH_end G'.head fun v => ((hlocal v).right.imp And.right And.right).symm)
        (fun _ hv => (Finset.mem_filter.mp hv).right)
        (fun _ hw => (Finset.mem_filter.mp hw).right) with ⟨M₁, hM₁sub, hM₁out, hM₁in⟩
    have hdeg_zero (g : Fin m → Fin n) (v : Fin n) (h0 : (H.filter fun e => g e = v).card = 0) :
        (M₁.filter fun e => g e = v).card = 0 := by
      have hle := Finset.card_le_card (Finset.filter_subset_filter (fun e => g e = v) hM₁sub)
      omega
    have hM₁_deg (v : Fin n) : subDeg G' M₁ v = 1 := by
      unfold subDeg
      rcases (hlocal v).right with ⟨ho2, hi0⟩ | ⟨ho0, hi2⟩
      · rw [hM₁out v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho2⟩), hdeg_zero G'.head v hi0]
      · rw [hdeg_zero G'.tail v ho0, hM₁in v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩)]
    have hM₂_deg (v : Fin n) : subDeg G' (H \ M₁) v = 1 := by
      have hadd := subDeg_add_sdiff G' hM₁sub v
      have h1 := hM₁_deg v
      have hH2 : subDeg G' H v = 2 := by
        unfold subDeg
        rcases (hlocal v).right with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact (congrArg₂ (· + ·) h1' h2').trans rfl
        · exact (congrArg₂ (· + ·) h1' h2').trans rfl
      omega
    let M : Fin 3 → Finset (Fin m) := fun c => match c with
      | ⟨0, _⟩ => M₀
      | ⟨1, _⟩ => M₁
      | ⟨2, _⟩ => H \ M₁
    refine proper_coloring_of_three_one_factors hloop R M (fun e => ?_) fun c v => ?_
    · rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ e) with h0 | hH
      · exact Or.inl h0
      · by_cases h1 : e ∈ M₁
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hH, h1⟩))
    · fin_cases c
      · exact (hlocal v).left
      · exact hM₁_deg v
      · exact hM₂_deg v
  · rintro ⟨col, hcol⟩
    exact exists_int_four_flow_of_zmod2_prod
      ⟨fun e => colorToV4 (col e), colorToV4_flow_of_cubic_coloring hloop hreg hcol⟩

/-! ### 2. Petersen's `2`-factorization theorem -/

private theorem balanced_two_factor_peel {n m : ℕ} (G : FinLoopMultigraph n m) :
    ∀ (r : ℕ) (E : Finset (Fin m)),
      (∀ v : Fin n, (E.filter fun e => G.tail e = v).card = r ∧
        (E.filter fun e => G.head e = v).card = r) →
      ∃ F : Fin r → Finset (Fin m),
        (∀ i : Fin r, IsMultiKFactor G 2 (F i)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = E
  | 0, E, hbal => by
    have hE : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
      have h0 := (hbal (G.tail e)).left
      have hpos : 0 < (E.filter fun x => G.tail x = G.tail e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      omega
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [hE, Finset.univ_eq_empty, Finset.biUnion_empty]
  | r + 1, E, hbal => by
    rcases hall_peel_matching G E Finset.univ Finset.univ (r + 1) (Nat.succ_pos r)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun v _ => (hbal v).left) (fun v _ => (hbal v).right) with ⟨M, hMsub, hMout, hMin⟩
    have hbal' (v : Fin n) : ((E \ M).filter fun e => G.tail e = v).card = r ∧
        ((E \ M).filter fun e => G.head e = v).card = r := by
      have ht := card_filter_add_card_filter_sdiff hMsub (fun e => G.tail e = v)
      have hh := card_filter_add_card_filter_sdiff hMsub (fun e => G.head e = v)
      have h1 := hMout v (Finset.mem_univ v)
      have h2 := hMin v (Finset.mem_univ v)
      have hb := hbal v
      exact ⟨by omega, by omega⟩
    rcases balanced_two_factor_peel G r (E \ M) hbal' with ⟨F', hF'k, hF'disj, hF'union⟩
    have hdisj_MF (j : Fin r) : Disjoint M (F' j) := Finset.disjoint_left.mpr fun e heM heFj =>
      (Finset.mem_sdiff.mp (hF'union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, heFj⟩)).right
        heM
    refine ⟨Fin.cons M F', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases (fun v => ?_) (fun j => by simpa only [Fin.cons_succ] using hF'k j) i
      have h1 := hMout v (Finset.mem_univ v)
      have h2 := hMin v (Finset.mem_univ v)
      simp only [Fin.cons_zero]
      omega
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simpa only [Fin.cons_zero, Fin.cons_succ] using hdisj_MF j'
      · simpa only [Fin.cons_zero, Fin.cons_succ] using (hdisj_MF i').symm
      · exact hF'disj i' j' (fun h => hij (congrArg Fin.succ h))
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ => Fin.cases (fun hM => hMsub hM)
          (fun j hj => (Finset.mem_sdiff.mp
            (hF'union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)).left) i hi,
        fun heE => ?_⟩
      by_cases heM : e ∈ M
      · exact ⟨0, by simpa only [Fin.cons_zero] using heM⟩
      · rcases Finset.mem_biUnion.mp (hF'union.symm ▸ Finset.mem_sdiff.mpr ⟨heE, heM⟩) with
          ⟨j, _, hj⟩
        exact ⟨j.succ, by simpa only [Fin.cons_succ] using hj⟩

/-- J. Petersen's `2`-factorization theorem (1891): every finite `2 r`-regular multigraph
decomposes into `r` pairwise edge-disjoint spanning `2`-factors. -/
theorem petersen_even_regular_two_factorization {n m : ℕ} (G : FinLoopMultigraph n m)
    (r : ℕ) (hreg : ∀ v : Fin n, multiVertDegree G v = 2 * r) :
    ∃ F : Fin r → Finset (Fin m),
      (∀ i : Fin r, IsMultiKFactor G 2 (F i)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = Finset.univ := by
  have heven (v : Fin n) : Even (subDeg G Finset.univ v) :=
    ⟨r, by
      change multiVertDegree G v = r + r
      rw [hreg v]
      omega⟩
  rcases exists_balanced_orient_of_even_degree G Finset.univ heven with ⟨φ, hK, _, hpm⟩
  let R : Finset (Fin m) := Finset.univ.filter fun e => φ e = -1
  let G' : FinLoopMultigraph n m := flipEdgeOrient G R
  let φ' : Fin m → ℤ := fun e => if e ∈ R then -φ e else φ e
  have hK' : IsKirchhoffFlow G' φ' := isKirchhoffFlow_flipEdgeOrient hK
  have hφ'1 (e : Fin m) : φ' e = 1 := by
    dsimp only [φ', R]
    rcases hpm e (Finset.mem_univ e) with h | h <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h] <;> decide
  have hbal (v : Fin n) :
      (Finset.univ.filter fun e => G'.tail e = v).card = r ∧
      (Finset.univ.filter fun e => G'.head e = v).card = r := by
    have hKv := hK' v
    simp only [hφ'1, Finset.sum_const, nsmul_eq_mul, mul_one] at hKv
    have hEq := Int.ofNat.inj hKv
    have hdeg : (Finset.univ.filter fun e => G'.tail e = v).card +
        (Finset.univ.filter fun e => G'.head e = v).card = 2 * r :=
      (subDeg_flipEdgeOrient G R Finset.univ v).trans (hreg v)
    exact ⟨by omega, by omega⟩
  rcases balanced_two_factor_peel G' r Finset.univ hbal with ⟨F, hFk, hFdisj, hFunion⟩
  exact ⟨F, fun i v => (subDeg_flipEdgeOrient G R (F i) v).symm.trans (hFk i v), hFdisj, hFunion⟩

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
