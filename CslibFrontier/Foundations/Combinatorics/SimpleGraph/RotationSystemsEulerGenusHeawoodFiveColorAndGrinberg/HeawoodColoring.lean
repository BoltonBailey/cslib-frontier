/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.PlanarGenusBounds
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.HeawoodCrossing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Heawood's Planar Five-Color Theorem and Positive-Genus Map Coloring

Proves P. J. Heawood's (1890) Planar Five-Color Theorem purely combinatorially via rotation
systems and Kempe-chain swapping, together with the zero-`Real` all-genus Heawood map-coloring
theorem (`heawoodNumber g = ⌊(7 + √(1 + 48 g)) / 2⌋`) and toroidal `7`-color sharpness on `K_7`.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.heawoodNumber`: computable integer Heawood bound
  `(7 + Nat.sqrt (1 + 48 * g)) / 2`.

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.heawood_planar_five_colorable`: every finite
  simple combinatorially planar graph is properly `5`-colorable.
* `Cslib.Combinatorics.PlanarAndRotationSystems.heawood_positive_genus_colorable_and_torus_sharp`:
  combined statement of the positive-genus Heawood theorem, small values `H(1) = 7, H(2) = 8,
  H(3) = 9`, and toroidal sharpness on `K_7`.

## Implementation notes

The five-color induction deletes a vertex `v` of degree `≤ 5` using `exists_rot_delete_vertex`.
When all `5` colors appear among `v`'s neighbors, `crossing_kempe_false` rules out simultaneous
crossing Kempe paths between opposite pairs in the cyclic rotation at `v`, guaranteeing a valid
Kempe swap.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

universe u

section HeawoodColoring

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma card_subtype_erase_lt (v : V) :
    Fintype.card ↥((Finset.univ.erase v : Finset V) : Set V) < Fintype.card V := by
  simpa [Finset.card_univ] using Finset.card_erase_lt_of_mem (Finset.mem_univ v)

private def kempeGraph (G : SimpleGraph V) (v : V)
    (col : ↥((Finset.univ.erase v : Finset V) : Set V) → Fin 5) (c₁ c₂ : Fin 5) :
    SimpleGraph ↥((Finset.univ.erase v : Finset V) : Set V) where
  Adj x y := G.Adj x.val y.val ∧ (col x = c₁ ∨ col x = c₂) ∧ (col y = c₁ ∨ col y = c₂)
  symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.right, h.right.left⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.val h.left⟩

private lemma colorable_extend_vertex {G : SimpleGraph V} {v : V} {k : ℕ}
    (col : ↥((Finset.univ.erase v : Finset V) : Set V) → Fin k)
    (hcol : ∀ x y, (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Adj x y → col x ≠ col y)
    (c : Fin k)
    (hc : ∀ w : ↥((Finset.univ.erase v : Finset V) : Set V), G.Adj v w.val → col w ≠ c) :
    G.Colorable k :=
  ⟨SimpleGraph.Coloring.mk
    (fun u => if hu : u = v then c else col ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩⟩)
    (fun {x y} hxy => by
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
      · simpa only [dite_eq_left hx, dite_eq_right hy] using (hc _ (hx ▸ hxy)).symm
      · simpa only [dite_eq_right hx, dite_eq_left hy] using hc _ (hy ▸ hxy.symm)
      · simpa only [dite_eq_right hx, dite_eq_right hy] using
          hcol ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
            ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩ hxy)⟩

private lemma card_filter_erase_adj_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).card = G.degree v := by
  rw [degree_eq_card_filter_adj]
  refine Finset.card_bij (fun w _ => w.val)
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, Finset.mem_erase.mpr
      ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm, Finset.mem_univ _⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)

private lemma colorable_of_induce_erase_of_card_image_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {k : ℕ}
    (C_sub : (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Coloring (Fin k))
    (hfree : ((Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).image fun x => C_sub x).card < k) :
    G.Colorable k := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show _ < (Finset.univ : Finset (Fin k)).card by
      simpa only [Finset.card_univ, Fintype.card_fin] using hfree)
  exact colorable_extend_vertex (fun x => C_sub x) (fun _ _ h => C_sub.valid h) c fun w hvw heq =>
    hc (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, heq⟩)

private lemma kempe_path_props {H : SimpleGraph V} {v : V}
    (col : ↥((Finset.univ.erase v : Finset V) : Set V) → Fin 5) {c₁ c₂ : Fin 5}
    {u₁ u₂ : ↥((Finset.univ.erase v : Finset V) : Set V)} (hcu₁ : col u₁ = c₁)
    (p_raw : (kempeGraph H v col c₁ c₂).Walk u₁ u₂) :
    (p_raw.toPath.val.support.map Subtype.val).Nodup ∧
    v ∉ p_raw.toPath.val.support.map Subtype.val ∧
    (∀ x ∈ p_raw.toPath.val.support, col x = c₁ ∨ col x = c₂) ∧
    (∀ (i : ℕ) (hi : i + 1 < (p_raw.toPath.val.support.map Subtype.val).length),
      H.Adj (p_raw.toPath.val.support.map Subtype.val)[i]
        (p_raw.toPath.val.support.map Subtype.val)[i + 1]) := by
  let p := p_raw.toPath
  refine ⟨p.property.support_nodup.map Subtype.val_injective, fun hm => ?_, fun _ hx =>
      imp_of_adj (p.val.reachable_of_mem_support p.val.start_mem_support hx)
        (P := fun z => col z = c₁ ∨ col z = c₂) (fun _ _ hxy _ => hxy.2.2) (Or.inl hcu₁),
      fun i hi => ?_⟩
  · rcases List.mem_map.mp hm with ⟨x, -, hx⟩
    exact (Finset.mem_erase.mp x.property).1 hx
  · simp only [List.length_map, SimpleGraph.Walk.length_support] at hi
    have hi' : i < p_raw.toPath.val.length := by omega
    simpa only [List.getElem_map, ← p_raw.toPath.val.getVert_eq_support_getElem hi'.le,
      ← p_raw.toPath.val.getVert_eq_support_getElem hi'] using
      (p_raw.toPath.val.adj_getVert_succ hi').1

/-- Given a proper `5`-coloring `col` of `G` minus `v`, if two distinct neighbors `a, b` of `v` with
distinct colors `col a ≠ col b` are not connected by a `{col a, col b}`-colored Kempe path in
`G \ {v}`, then swapping `col a ↔ col b` on the Kempe component of `a` yields a proper `5`-coloring
of `G`. -/
private lemma kempe_recolor_of_not_reachable {G : SimpleGraph V} {v : V}
    (col : ↥((Finset.univ.erase v : Finset V) : Set V) → Fin 5)
    (hcol : ∀ x y, (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Adj x y → col x ≠ col y)
    {a b : ↥((Finset.univ.erase v : Finset V) : Set V)}
    (hab_col : col a ≠ col b)
    (huniv_col : ∀ w : ↥((Finset.univ.erase v : Finset V) : Set V),
      G.Adj v w.val → col w = col a → w = a)
    (huniv_col_b : ∀ w : ↥((Finset.univ.erase v : Finset V) : Set V),
      G.Adj v w.val → col w = col b → w = b)
    (hnot_k : ¬ (kempeGraph G v col (col a) (col b)).Reachable a b) :
    G.Colorable 5 := by
  classical
  let S : Finset V := Finset.univ.erase v
  let K := kempeGraph G v col (col a) (col b)
  let col' : ↥(S : Set V) → Fin 5 := fun x =>
    if K.Reachable a x then (if col x = col a then col b else col a) else col x
  have hcol'_in : ∀ x : ↥(S : Set V), K.Reachable a x → col x = col a ∨ col x = col b := fun _ hx =>
    imp_of_adj hx (P := fun z => col z = col a ∨ col z = col b) (fun _ _ hxy _ => hxy.2.2)
      (Or.inl rfl)
  have hbdry : ∀ {x y : ↥(S : Set V)}, G.Adj x.val y.val → K.Reachable a x → ¬ K.Reachable a y →
      col y ≠ col a ∧ col y ≠ col b := fun hxy hrx hry =>
    not_or.mp fun hy => hry (hrx.trans
      (SimpleGraph.Adj.reachable (G := K) ⟨hxy, hcol'_in _ hrx, hy⟩))
  have hcol'_valid : ∀ x y : ↥(S : Set V), G.Adj x.val y.val → col' x ≠ col' y := fun x y hxy => by
    have hxy_ne := hcol x y hxy
    by_cases hrx : K.Reachable a x <;> by_cases hry : K.Reachable a y
    · rcases hcol'_in x hrx with hx | hx <;> rcases hcol'_in y hry with hy | hy <;>
        simp_all [col', hab_col.symm]
    · obtain ⟨h1, h2⟩ := hbdry hxy hrx hry
      simp only [col', hrx, hry, ↓reduceIte]
      split_ifs <;> simp [h1.symm, h2.symm]
    · obtain ⟨h1, h2⟩ := hbdry hxy.symm hry hrx
      simp only [col', hrx, hry, ↓reduceIte]
      split_ifs <;> simp [h1, h2]
    · simpa only [col', hrx, hry, ↓reduceIte] using hxy_ne
  have hfree : ∀ w : ↥(S : Set V), G.Adj v w.val → col' w ≠ col a := fun w hvw => by
    by_cases hrw : K.Reachable a w
    · rcases hcol'_in w hrw with hw | hw
      · simp [col', hrw, hw, hab_col.symm]
      · have hwb := huniv_col_b w hvw hw
        rw [hwb] at hrw
        exact absurd hrw hnot_k
    · simp only [col', hrw, ↓reduceIte]
      exact fun hwa => hrw (huniv_col w hvw hwa ▸ .rfl)
  exact colorable_extend_vertex col' hcol'_valid (col a) hfree

/-- P. J. Heawood's (1890) Planar Five-Color Theorem: every finite simple combinatorially planar
graph is properly `5`-colorable (proved purely combinatorially via rotation systems, zero
topology). -/
theorem heawood_planar_five_colorable (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsCombPlanar G) : G.Colorable 5 := by
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → IsCombPlanar H → H.Colorable 5 from
    h (Fintype.card V) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hcard ⟨R, hplan⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hE : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨SimpleGraph.Coloring.mk hE.elim (fun {x} _ => hE.elim x)⟩
    · obtain ⟨v, hdeg_v⟩ :=
        (planar_and_genus_edge_and_degree_bounds H).2.2.1 ⟨R, hplan⟩ (by omega)
      let S : Finset W := Finset.univ.erase v
      obtain ⟨R_v, hg_v⟩ := exists_rot_delete_vertex R v
      obtain ⟨C_sub⟩ := ih _ (hcard ▸ card_subtype_erase_lt v) _ rfl ⟨R_v, by omega⟩
      let col : ↥(S : Set W) → Fin 5 := fun x => C_sub x
      let nbrs : Finset ↥(S : Set W) := Finset.univ.filter fun w => H.Adj v w.val
      by_cases hfree : (nbrs.image col).card < 5
      · exact colorable_of_induce_erase_of_card_image_lt C_sub hfree
      · have hnbr_card : nbrs.card = H.degree v := card_filter_erase_adj_eq_degree H v
        have himg_le : (nbrs.image col).card ≤ nbrs.card := Finset.card_image_le
        have hnbr5 : nbrs.card = 5 := by omega
        have hcol_inj : Set.InjOn col nbrs := (Finset.card_image_iff (s := nbrs)).mp (by omega)
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < nbrs.card)
        let d0 : H.Dart := ⟨(v, w0.val), (Finset.mem_filter.mp hw0).2⟩
        have hfst_i : ∀ k : ℕ, (R.rot^[k] d0).fst = v := fun k => by
          induction k with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', R.rot_fst, ihm]
        have hadj_i : ∀ k : ℕ, H.Adj v (R.rot^[k] d0).snd := fun k => hfst_i k ▸ (R.rot^[k] d0).adj
        let v_of (k : ℕ) : ↥(S : Set W) := ⟨(R.rot^[k] d0).snd,
          Finset.mem_erase.mpr ⟨(H.ne_of_adj (hadj_i k)).symm, Finset.mem_univ _⟩⟩
        have hv_mem : ∀ k : ℕ, v_of k ∈ nbrs := fun k =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_i k⟩
        let p := Function.minimalPeriod R.rot d0
        have hv_inj : ∀ i j, i < p → j < p → v_of i = v_of j → i = j := fun i j hi hj heq =>
          Function.iterate_injOn_Iio_minimalPeriod hi hj (SimpleGraph.Dart.ext _ _
            (Prod.ext ((hfst_i i).trans (hfst_i j).symm) (congrArg Subtype.val heq)))
        have hp_eq5 : p = 5 := by
          rw [← hnbr5, ← Finset.card_range p]
          refine Finset.card_bij (fun k _ => v_of k) (fun k _ => hv_mem k)
            (fun i hi j hj => hv_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
            (fun w hw => ?_)
          obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot d0 ⟨(v, w.val),
            (Finset.mem_filter.mp hw).2⟩).mp (R.rot_single_orbit d0 _ rfl)
          exact ⟨k % p, Finset.mem_range.mpr (Nat.mod_lt k
            (Function.minimalPeriod_pos_of_mem_periodicPts (R.rot.injective.mem_periodicPts d0))),
            Subtype.ext (congrArg (·.snd)
              ((Function.IsPeriodicPt.iterate_mod_apply Function.iterate_minimalPeriod k).trans
                hk))⟩
        have hcol_ne : ∀ i j, i < 5 → j < 5 → i ≠ j → col (v_of i) ≠ col (v_of j) :=
          fun i j hi hj hij h =>
            hij (hv_inj i j (by omega) (by omega) (hcol_inj (hv_mem i) (hv_mem j) h))
        have huniq : ∀ k, ∀ w : ↥(S : Set W),
            H.Adj v w.val → col w = col (v_of k) → w = v_of k := fun k w hvw h =>
          hcol_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩) (hv_mem k) h
        let K (i j : ℕ) := kempeGraph H v col (col (v_of i)) (col (v_of j))
        by_cases hk02 : (K 0 2).Reachable (v_of 0) (v_of 2)
        · by_cases hk13 : (K 1 3).Reachable (v_of 1) (v_of 3)
          · rcases hk02, hk13 with ⟨⟨p_raw⟩, ⟨q_raw⟩⟩
            obtain ⟨hp_nd, hv_not_p, hp_cols, hp_adj_H⟩ := kempe_path_props col rfl p_raw
            obtain ⟨hq_nd, hv_not_q, hq_cols, hq_adj_H⟩ := kempe_path_props col rfl q_raw
            have hdisj : ∀ x ∈ p_raw.toPath.val.support.map Subtype.val,
                x ∉ q_raw.toPath.val.support.map Subtype.val := by
              rintro _ hxp hxq
              rcases List.mem_map.mp hxp, List.mem_map.mp hxq with ⟨⟨u, hup, rfl⟩, ⟨u', huq, hu_eq⟩⟩
              obtain rfl : u = u' := Subtype.ext hu_eq.symm
              rcases hp_cols u hup with h1 | h1 <;> rcases hq_cols u huq with h2 | h2 <;>
                exact hcol_ne _ _ (by decide) (by decide) (by decide) (h1.symm.trans h2)
            exact False.elim (crossing_kempe_false R hplan d0
              (hp_eq5 ▸ Function.iterate_minimalPeriod) _ _ hp_nd hq_nd hv_not_p hv_not_q hdisj
              hp_adj_H hq_adj_H (by simp [List.head?_eq_getElem?, v_of])
              (by simp [List.getLast?_eq_getElem?, v_of])
              (by simp [List.head?_eq_getElem?, v_of]) (by simp [List.getLast?_eq_getElem?, v_of]))
          · exact kempe_recolor_of_not_reachable col (fun _ _ h => C_sub.valid h)
              (hcol_ne 1 3 (by decide) (by decide) (by decide)) (huniq 1) (huniq 3) hk13
        · exact kempe_recolor_of_not_reachable col (fun _ _ h => C_sub.valid h)
            (hcol_ne 0 2 (by decide) (by decide) (by decide)) (huniq 0) (huniq 2) hk02

/-! ### Positive-genus Heawood map-coloring theorem -/

/-- Computable zero-`Real` Heawood number `heawoodNumber g = ⌊(7 + √(1 + 48 g)) / 2⌋`. -/
@[expose] def heawoodNumber (g : ℕ) : ℕ :=
  (7 + Nat.sqrt (1 + 48 * g)) / 2

/-- Quadratic integer characterization of `heawoodNumber g ≤ h` for all `g, h ≥ 1`. -/
private lemma heawoodNumber_le_iff (g h : ℕ) (hg1 : 1 ≤ g) (hh1 : 1 ≤ h) :
    (heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1)) ∧
    (6 * (h - 1) + 12 * (g - 1) < h * (h - 1) → heawoodNumber g ≤ h) := by
  have hsq : 7 ≤ Nat.sqrt (1 + 48 * g) := Nat.le_sqrt.mpr (by omega)
  have hiff : heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1) := by
    by_cases hh7 : h < 7
    · unfold heawoodNumber
      exact ⟨fun _ => by omega, fun _ => by nlinarith⟩
    · have hstep : heawoodNumber g ≤ h ↔ Nat.sqrt (1 + 48 * g) < 2 * h - 5 := by
        unfold heawoodNumber
        omega
      rw [hstep, Nat.sqrt_lt']
      have : 1 + 48 * g = 49 + 48 * (g - 1) := by omega
      have : 2 * h - 5 + 5 = 2 * h := by omega
      constructor <;> intro _ <;> nlinarith
  refine ⟨hiff, fun hweak => hiff.mpr ?_⟩
  have : h - 1 + 1 = h := by omega
  nlinarith

/-- Every nonempty finite graph of Euler genus `≤ g` (`g ≥ 1`) has a vertex of degree strictly
less than any `h ≥ heawoodNumber g`. -/
private lemma exists_degree_lt_of_eulerGenus_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : GraphRotationSystem G) {g h : ℕ}
    (hg1 : 1 ≤ g) (hgle : eulerGenus R ≤ g) (hHg : heawoodNumber g ≤ h) (hV1 : 1 ≤ Fintype.card V) :
    ∃ v : V, G.degree v < h := by
  have hsq : 7 ≤ Nat.sqrt (1 + 48 * g) := Nat.le_sqrt.mpr (by omega)
  have hh_ge7 : 7 ≤ h := by
    unfold heawoodNumber at hHg
    omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let S : Finset V := compFinset G v₀
  have hclosed := compFinset_closed G v₀
  let G₁ := G.induce (S : Set V)
  let R₁ := restrictClosedRot R S hclosed
  have hdeg_eq : ∀ u : ↥(S : Set V), G₁.degree u = G.degree u.val := fun u => by
    rw [degree_eq_card_filter_adj, degree_eq_card_filter_adj]
    exact Finset.card_bij (fun w _ => w.val)
      (fun _ hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, (hclosed u.val w (Finset.mem_filter.mp hw).2).mp u.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
  by_cases hC_le : Fintype.card ↥(S : Set V) ≤ h
  · have hv₀_S : v₀ ∈ (S : Set V) := (mem_compFinset_iff_reachable G v₀ v₀).mpr .rfl
    have hlt := G₁.degree_lt_card_verts ⟨v₀, hv₀_S⟩
    rw [hdeg_eq] at hlt
    dsimp only at hlt
    exact ⟨v₀, by omega⟩
  · have hg₁ : eulerGenus R₁ ≤ g := by
      have h := (split_closed_subset R S hclosed).euler_genus
      change eulerGenus R = eulerGenus R₁ + _ at h
      omega
    have hE_bd := (planar_and_genus_edge_and_degree_bounds G₁).2.2.2 R₁ g hg1 hg₁
      (connected_induce_compFinset G v₀) (by omega)
    by_contra hall
    push Not at hall
    have hsum_ge : h * Fintype.card ↥(S : Set V) ≤ ∑ u : ↥(S : Set V), G₁.degree u := by
      rw [mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ => hdeg_eq u ▸ hall u.val
    have hsum_eq := G₁.sum_degrees_eq_twice_card_edges
    have hineq := (heawoodNumber_le_iff g h hg1 (by omega)).1.mp hHg
    nlinarith

/-- Every finite graph of Euler genus `≤ g` (`g ≥ 1`) is `h`-colorable whenever
`heawoodNumber g ≤ h`. -/
private lemma colorable_of_eulerGenus_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : GraphRotationSystem G) {g h : ℕ}
    (hg1 : 1 ≤ g) (hgle : eulerGenus R ≤ g) (hHg : heawoodNumber g ≤ h) :
    G.Colorable h := by
  suffices hall : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (R_H : GraphRotationSystem H),
      Fintype.card W = n → eulerGenus R_H ≤ g → H.Colorable h from
    hall (Fintype.card V) G R rfl hgle
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ R_H hcard hg_H
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hE : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨SimpleGraph.Coloring.mk hE.elim (fun {x} _ => hE.elim x)⟩
    · obtain ⟨v, hdeg_v⟩ := exists_degree_lt_of_eulerGenus_le H R_H hg1 hg_H hHg (by omega)
      obtain ⟨R_v, hg_v⟩ := exists_rot_delete_vertex R_H v
      obtain ⟨C_sub⟩ := ih _ (hcard ▸ card_subtype_erase_lt v) _ R_v rfl (hg_v.trans hg_H)
      exact colorable_of_induce_erase_of_card_image_lt C_sub
        (lt_of_le_of_lt Finset.card_image_le (card_filter_erase_adj_eq_degree H v ▸ hdeg_v))

/-- P. J. Heawood's (1890) positive-genus map-coloring theorem (`0 Real`, all `g ≥ 1`) and exact
toroidal `7`-color sharpness on `K_7`. -/
theorem heawood_positive_genus_colorable_and_torus_sharp :
    (∀ g h : ℕ, 1 ≤ g → 1 ≤ h →
      (heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1)) ∧
      (6 * (h - 1) + 12 * (g - 1) < h * (h - 1) → heawoodNumber g ≤ h)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : GraphRotationSystem G) {g h : ℕ},
      1 ≤ g → eulerGenus R ≤ g → heawoodNumber g ≤ h →
      (1 ≤ Fintype.card V → ∃ v : V, G.degree v < h) ∧ G.Colorable h) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : GraphRotationSystem G),
      eulerGenus R ≤ 1 → G.Colorable 7) ∧
    heawoodNumber 1 = 7 ∧ heawoodNumber 2 = 8 ∧ heawoodNumber 3 = 9 ∧
    (⊤ : SimpleGraph (Fin 7)).Colorable 7 ∧ ¬ (⊤ : SimpleGraph (Fin 7)).Colorable 6 := by
  have hH : ∀ g s, s * s ≤ 1 + 48 * g → 1 + 48 * g < (s + 1) * (s + 1) →
      heawoodNumber g = (7 + s) / 2 := fun g s h1 h2 => by
    have : Nat.sqrt (1 + 48 * g) = s := by
      have := Nat.le_sqrt.mpr h1
      have := Nat.sqrt_lt.mpr h2
      omega
    simp [heawoodNumber, this]
  have hH1 : heawoodNumber 1 = 7 := hH 1 7 (by decide) (by decide)
  refine ⟨heawoodNumber_le_iff,
    fun G _ R g h hg1 hgle hHg =>
      ⟨exists_degree_lt_of_eulerGenus_le G R hg1 hgle hHg,
        colorable_of_eulerGenus_le G R hg1 hgle hHg⟩,
    fun G _ R hle1 => colorable_of_eulerGenus_le G R (g := 1) (h := 7) le_rfl hle1 (le_of_eq hH1),
    hH1, hH 2 9 (by decide) (by decide), hH 3 12 (by decide) (by decide),
    ⟨SimpleGraph.Coloring.mk id (fun {u v} h => h)⟩, fun ⟨C⟩ => ?_⟩
  obtain ⟨u, v, huv, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin 7 => C x) (by decide)
  exact C.valid huv hceq

end HeawoodColoring

end Cslib.Combinatorics.PlanarAndRotationSystems
