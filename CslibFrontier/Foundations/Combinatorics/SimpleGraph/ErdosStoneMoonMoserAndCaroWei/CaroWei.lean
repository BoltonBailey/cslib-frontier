/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity.Finset

/-!
# Caro–Wei Rational Independence and Clique Bounds

Strictly zero-`Real`, zero-`Complex`, zero-probability pure-Mathlib formalization of Y. Caro's
(1979) and V. K. Wei's (1981) rational lower bounds on `α(G)` and `ω(G)` and their exact equality
classifications, together with computable `Finset.sup` definitions bridged to Mathlib's
`SimpleGraph.indepNum` and `SimpleGraph.cliqueNum`.

## Main definitions

* `maxIndepCard`, `maxCliqueCard`: computable independence and clique numbers `α(G)` and `ω(G)`.

## Main results

* `maxIndepCard_and_maxCliqueCard_spec`, `maxIndepCard_eq_indepNum`, `maxCliqueCard_eq_cliqueNum`:
  exact attainment and bridges to Mathlib's `SimpleGraph.indepNum` and `SimpleGraph.cliqueNum`.
* `caro_wei_le_maxIndepCard`, `caro_wei_le_maxCliqueCard`: Caro–Wei rational bounds via
  deterministic permutation double-counting.
* `caro_wei_eq_maxIndepCard_iff`, `caro_wei_eq_maxCliqueCard_iff`: exact equality `iff`
  characterizations (disjoint union of cliques / `SimpleGraph.IsCompleteMultipartite`).

## References

* Y. Caro, *New results on the independence number*, Tech. Report, Tel-Aviv Univ., 1979.
* V. K. Wei, *A lower bound on the stability number of a simple graph*, Bell Labs Tech. Memo., 1981.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.SimpleGraph.ErdosStoneMoonMoser

open scoped BigOperators _root_.SimpleGraph

universe u

/-- Computable independence number `α(G)` of a finite simple graph (`0` when `IsEmpty V`). -/
@[expose] def maxIndepCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun S : Finset V => G.IsIndepSet (S : Set V)).sup Finset.card

/-- Computable clique number `ω(G)` of a finite simple graph (`0` when `IsEmpty V`). -/
@[expose] def maxCliqueCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun S : Finset V => G.IsClique (S : Set V)).sup Finset.card

private theorem sup_card_filter_spec {V : Type u} [Fintype V] (P : Finset V → Prop)
    [DecidablePred P] (h0 : P ∅) :
    (∃ S : Finset V, P S ∧ S.card = (Finset.univ.filter P).sup Finset.card) ∧
    (∀ S : Finset V, P S → S.card ≤ (Finset.univ.filter P).sup Finset.card) := by
  obtain ⟨S, hS, hScard⟩ :=
    Finset.exists_mem_eq_sup _ ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩ Finset.card
  exact ⟨⟨S, (Finset.mem_filter.mp hS).2, hScard.symm⟩,
    fun T hT => Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)⟩

/-- Exact attainment and upper-bound specification of `maxIndepCard` and `maxCliqueCard`
(valid for every finite type `V`, including `Empty`). -/
theorem maxIndepCard_and_maxCliqueCard_spec {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = maxIndepCard G) ∧
    (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ maxIndepCard G) ∧
    (∃ C : Finset V, G.IsClique (C : Set V) ∧ C.card = maxCliqueCard G) ∧
    (∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ maxCliqueCard G) :=
  let hI := sup_card_filter_spec (fun S : Finset V => G.IsIndepSet (S : Set V)) (by simp)
  let hC := sup_card_filter_spec (fun S : Finset V => G.IsClique (S : Set V)) (by simp)
  ⟨hI.1, hI.2, hC.1, hC.2⟩

/-- Bridge between computable `maxIndepCard G` and Mathlib's `G.indepNum`. -/
theorem maxIndepCard_eq_indepNum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    maxIndepCard G = G.indepNum :=
  let ⟨⟨_, hS, hSc⟩, hle, _, _⟩ := maxIndepCard_and_maxCliqueCard_spec G
  let ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  le_antisymm (hSc ▸ hS.card_le_indepNum) (hT.card_eq ▸ hle T hT.isIndepSet)

/-- Bridge between computable `maxCliqueCard G` and Mathlib's `G.cliqueNum`. -/
theorem maxCliqueCard_eq_cliqueNum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    maxCliqueCard G = G.cliqueNum :=
  let ⟨_, _, ⟨_, hC, hCc⟩, hle⟩ := maxIndepCard_and_maxCliqueCard_spec G
  let ⟨T, hT⟩ := G.exists_isNClique_cliqueNum
  le_antisymm (hCc ▸ hC.card_le_cliqueNum) (hT.card_eq ▸ hle T hT.isClique)

private def permMinIndep {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (σ : Equiv.Perm V) : Finset V :=
  Finset.univ.filter fun v => ∀ w : V, G.Adj v w → r (σ v) < r (σ w)

private theorem isIndepSet_permMinIndep {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (σ : Equiv.Perm V) :
    G.IsIndepSet ((permMinIndep G r σ : Finset V) : Set V) := fun u hu v hv _ hadj =>
  lt_asymm ((Finset.mem_filter.mp hu).2 v hadj) ((Finset.mem_filter.mp hv).2 u hadj.symm)

private theorem sum_caro_wei_mul_perm {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V → ℕ) (hr : Function.Injective r) :
    (Fintype.card (Equiv.Perm V) : ℚ) * ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ =
      ∑ σ : Equiv.Perm V, ((permMinIndep G r σ).card : ℚ) := by
  have hcard (v : V) : (G.degree v + 1) *
      (Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G r σ).card =
        Fintype.card (Equiv.Perm V) := by
    let Nv : Finset V := insert v (G.neighborFinset v)
    have hsw_mem {u w : V} (hu : u ∈ Nv) (hw : w ∈ Nv) : Equiv.swap v u w ∈ Nv := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> first | exact Finset.mem_insert_self v _ | assumption
    have hmin {u : V} {σ : Equiv.Perm V} (hu : u ∈ Nv)
        (hσ : σ ∈ Finset.univ.filter fun σ => v ∈ permMinIndep G r σ) {w : V} (hw : w ∈ Nv)
        (hne : w ≠ u) : r ((σ * Equiv.swap v u) u) < r ((σ * Equiv.swap v u) w) := by
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).2).2 _ <| (G.mem_neighborFinset v _).mp <|
          (Finset.mem_insert.mp (hsw_mem hu hw)).resolve_left fun h =>
            hne ((Equiv.swap v u).injective (h.trans (Equiv.swap_apply_right v u).symm))
    rw [← G.card_neighborFinset_eq_degree,
      ← Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      ← Finset.card_product, ← Finset.card_univ]
    refine Finset.card_bij (fun p _ => p.2 * Equiv.swap v p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · rintro ⟨u₁, σ₁⟩ h₁ ⟨u₂, σ₂⟩ h₂ heq
      rw [Finset.mem_product] at h₁ h₂
      obtain rfl : u₁ = u₂ := by_contra fun hne =>
        lt_asymm (hmin h₁.1 h₁.2 h₂.1 (Ne.symm hne)) (heq ▸ hmin h₂.1 h₂.2 h₁.1 hne)
      exact Prod.ext rfl (mul_right_cancel heq)
    · intro τ _
      obtain ⟨u, hu, hle⟩ := Finset.exists_min_image Nv (fun w => r (τ w))
        ⟨v, Finset.mem_insert_self v _⟩
      refine ⟨(u, τ * Equiv.swap v u), Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hadj => by
          simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
            lt_of_le_of_ne (hle _ (hsw_mem hu (Finset.mem_insert_of_mem
              ((G.mem_neighborFinset v w).mpr hadj)))) fun h => (G.ne_of_adj hadj).symm
              ((Equiv.swap v u).injective ((τ.injective (hr h)).symm.trans
                (Equiv.swap_apply_left v u).symm))⟩⟩⟩,
        by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
  rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun v =>
      ((Finset.univ.filter fun σ : Equiv.Perm V => v ∈ permMinIndep G r σ).card : ℚ)) fun v _ =>
      (mul_inv_eq_iff_eq_mul₀ (by positivity)).mpr <| by
        exact_mod_cast (hcard v).symm.trans (mul_comm _ _)]
  norm_cast
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Caro (1979) and Wei's (1981) rational lower bound on the independence number `α(G)`, proved
by deterministic permutation double-counting (including `V = Empty`). -/
theorem caro_wei_le_maxIndepCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ ≤ (maxIndepCard G : ℚ) :=
  le_of_mul_le_mul_left ((sum_caro_wei_mul_perm G (fun v => (Fintype.equivFin V v).val)
      (fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h))).trans_le <| by
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ (maxIndepCard G : ℚ) fun σ _ =>
        Nat.cast_le.mpr ((maxIndepCard_and_maxCliqueCard_spec G).2.1 _
          (isIndepSet_permMinIndep G _ σ)))
    (Nat.cast_pos.mpr Fintype.card_pos)

private theorem maxIndepCard_compl_and_sum {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    maxIndepCard Gᶜ = maxCliqueCard G ∧
    ∑ v : V, ((Gᶜ.degree v + 1 : ℚ))⁻¹ = ∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ :=
  ⟨by simp only [maxIndepCard, maxCliqueCard, SimpleGraph.isIndepSet_compl],
    Finset.sum_congr rfl fun v _ => congrArg Inv.inv <| eq_sub_of_add_eq <| by
      have := G.degree_compl v
      have := G.degree_lt_card_verts v
      exact_mod_cast (by omega : Gᶜ.degree v + 1 + G.degree v = Fintype.card V)⟩

/-- Dual Caro–Wei rational lower bound on the clique number `ω(G)` (including `V = Empty`). -/
theorem caro_wei_le_maxCliqueCard {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ ≤ (maxCliqueCard G : ℚ) := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  obtain ⟨hcard_eq, hsum_eq⟩ := maxIndepCard_compl_and_sum G
  rw [← hsum_eq, ← hcard_eq]
  exact caro_wei_le_maxIndepCard Gᶜ

/-- Exact equality characterization for Caro–Wei: `∑ v, (deg v + 1)⁻¹ = α(G)` iff `G` is a
disjoint union of cliques (adjacency is transitive on distinct vertices). -/
theorem caro_wei_eq_maxIndepCard_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, ((G.degree v + 1 : ℚ))⁻¹ = (maxIndepCard G : ℚ)) ↔
      ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  obtain ⟨⟨S₀, hS₀_ind, hS₀_card⟩, hS_le, _, _⟩ := maxIndepCard_and_maxCliqueCard_spec G
  refine ⟨fun heq u v w huv hvw huw => by_contra fun hnuw => ?_, fun htrans => ?_⟩
  · let r (x : V) : ℕ :=
      if x = v then 0 else if x = u then 1 else if x = w then 2 else (Fintype.equivFin V x).val + 3
    have hr : Function.Injective r := fun x y h => by
      dsimp only [r] at h
      split_ifs at h <;> first | grind | exact (Fintype.equivFin V).injective (Fin.ext (by omega))
    let I := permMinIndep G r 1
    have hI_card : I.card = maxIndepCard G := Nat.cast_injective (R := ℚ) <|
      (Finset.sum_eq_sum_iff_of_le fun σ _ =>
        Nat.cast_le.mpr (hS_le _ (isIndepSet_permMinIndep G r σ))).mp (by
        rw [← sum_caro_wei_mul_perm G r hr, heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        1 (Finset.mem_univ _)
    have hv_mem : v ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, fun _ h => by grind [Equiv.Perm.one_apply, G.ne_of_adj h]⟩
    have hnot {x : V} (hx : G.Adj x v) : x ∉ I := fun h => by
      grind [(Finset.mem_filter.mp h).2 v hx, Equiv.Perm.one_apply, G.ne_of_adj hx]
    have hno {x z : V} (hx : x = u ∨ x = w) (hz : z ∈ I.erase v) : ¬ G.Adj z x := fun hzx =>
      let ⟨hzv, hzm⟩ := Finset.mem_erase.mp hz
      by grind [(Finset.mem_filter.mp hzm).2 x hzx, Equiv.Perm.one_apply, G.ne_of_adj huv,
        G.ne_of_adj hvw, show z ≠ u from fun h => hnot huv (h ▸ hzm),
        show z ≠ w from fun h => hnot hvw.symm (h ▸ hzm)]
    have hle := hS_le (insert u (insert w (I.erase v))) fun a ha b hb hab hadj => by
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha' <;> rcases hb with rfl | rfl | hb' <;> first
        | exact hab rfl | exact hnuw hadj | exact hnuw hadj.symm
        | exact hno (Or.inl rfl) hb' hadj.symm | exact hno (Or.inr rfl) hb' hadj.symm
        | exact hno (Or.inl rfl) ha' hadj | exact hno (Or.inr rfl) ha' hadj
        | exact isIndepSet_permMinIndep G r 1 (Finset.mem_erase.mp ha').2
            (Finset.mem_erase.mp hb').2 hab hadj
    rw [Finset.card_insert_of_notMem (by simp [huw, hnot huv]),
      Finset.card_insert_of_notMem (by simp [hnot hvw.symm])] at hle
    have := Finset.card_erase_add_one hv_mem
    omega
  · let cl (v : V) : Finset V := insert v (G.neighborFinset v)
    have hcl_eq {u v : V} (huv : u ∈ cl v) : cl u = cl v := Finset.ext fun x => by
      simp only [cl, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at huv ⊢
      exact huv.elim (· ▸ Iff.rfl) fun hvu =>
        ⟨fun h => h.elim (fun h => Or.inr (h ▸ hvu)) fun hux =>
            if hxv : x = v then Or.inl hxv else Or.inr (htrans v u x hvu hux (Ne.symm hxv)),
          fun h => h.elim (fun h => Or.inr (h ▸ hvu.symm)) fun hvx =>
            if hxu : x = u then Or.inl hxu else Or.inr (htrans u v x hvu.symm hvx (Ne.symm hxu))⟩
    refine le_antisymm (caro_wei_le_maxIndepCard G) <| (Nat.cast_le.mpr <| hS₀_card ▸
      (Finset.card_image_of_injOn (f := cl) fun u hu v hv heq =>
        (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self u _ : u ∈ cl v)).elim id fun hvu =>
          by_contra fun hne => hS₀_ind hv hu (Ne.symm hne)
            ((G.mem_neighborFinset v u).mp hvu)).symm.trans_le
        (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ S₀)))).trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := cl)
        (fun v _ => Finset.mem_image_of_mem cl (Finset.mem_univ v)),
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hA
    rw [show Finset.univ.filter (fun v => cl v = cl v₀) = cl v₀ from Finset.ext fun u =>
        ⟨fun h => (Finset.mem_filter.mp h).2 ▸ Finset.mem_insert_self u _,
          fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcl_eq h⟩⟩,
      Finset.sum_congr rfl (g := fun _ => ((cl v₀).card : ℚ)⁻¹) fun u hu => by
        rw [← hcl_eq hu, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
          G.card_neighborFinset_eq_degree, Nat.cast_add, Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.insert_nonempty v₀ _).card_pos.ne')]

/-- Dual Caro–Wei equality characterization: `∑ v, (|V| - deg v)⁻¹ = ω(G)` iff `G` is complete
multipartite (`G.IsCompleteMultipartite`). -/
theorem caro_wei_eq_maxCliqueCard_iff {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, ((Fintype.card V - G.degree v : ℚ))⁻¹ = (maxCliqueCard G : ℚ)) ↔
      G.IsCompleteMultipartite := by
  let _ : DecidableRel Gᶜ.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  obtain ⟨hcard_eq, hsum_eq⟩ := maxIndepCard_compl_and_sum G
  rw [← hsum_eq, ← hcard_eq, caro_wei_eq_maxIndepCard_iff Gᶜ]
  refine ⟨fun h => ⟨fun u v w hnuv hnvw =>
    if huv : u = v then huv ▸ hnvw
    else if hvw : v = w then hvw ▸ hnuv
    else if huw : u = w then huw ▸ G.loopless.irrefl u
    else (h u v w ⟨huv, hnuv⟩ ⟨hvw, hnvw⟩ huw).2⟩, fun h u v w huv hvw huw =>
    ⟨huw, h.trans u v w huv.2 hvw.2⟩⟩

end Cslib.SimpleGraph.ErdosStoneMoonMoser
