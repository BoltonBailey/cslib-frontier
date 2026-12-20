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
import Mathlib.Tactic.Lemma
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
  have hcard : Fintype.card ↥((Finset.univ.erase v : Finset V) : Set V) =
      (Finset.univ.erase v).card := by simp
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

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
      by_cases hx : x = v
      · subst hx
        have hy : y ≠ x := (G.ne_of_adj hxy).symm
        simp only [dite_eq_right hy, ↓reduceDIte]
        exact (hc ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩ hxy).symm
      · by_cases hy : y = v
        · subst hy
          simp only [dite_eq_right hx, ↓reduceDIte]
          exact hc ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩ hxy.symm
        · simp only [dite_eq_right hx, dite_eq_right hy]
          exact hcol ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
            ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩ hxy)⟩

private lemma card_filter_erase_adj_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).card = G.degree v := by
  rw [degree_eq_card_filter_adj]
  refine Finset.card_bij (fun w _ => w.val)
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).right⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, Finset.mem_erase.mpr
      ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).right).symm, Finset.mem_univ _⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).right⟩, rfl⟩)

private lemma colorable_of_induce_erase_of_card_image_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {k : ℕ}
    (C_sub : (G.induce ((Finset.univ.erase v : Finset V) : Set V)).Coloring (Fin k))
    (hfree : ((Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).image fun x => C_sub x).card < k) :
    G.Colorable k := by
  have hlt : ((Finset.univ.filter fun w : ↥((Finset.univ.erase v : Finset V) : Set V) =>
      G.Adj v w.val).image fun x => C_sub x).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hfree
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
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
  let xs : List V := p.val.support.map Subtype.val
  have hnd : xs.Nodup := p.property.support_nodup.map Subtype.val_injective
  have hv_not : v ∉ xs := by
    intro hm
    rcases List.mem_map.mp hm with ⟨x, -, hx⟩
    exact (Finset.mem_erase.mp x.property).left hx
  have hcols : ∀ x ∈ p.val.support, col x = c₁ ∨ col x = c₂ := fun _ hx =>
    imp_of_adj (p.val.reachable_of_mem_support p.val.start_mem_support hx)
      (P := fun z => col z = c₁ ∨ col z = c₂) (fun _ _ hxy _ => hxy.right.right) (Or.inl hcu₁)
  have hwalk_adj : ∀ {x y : ↥((Finset.univ.erase v : Finset V) : Set V)}
      (w : (kempeGraph H v col c₁ c₂).Walk x y) (i : ℕ) (hi : i + 1 < w.support.length),
      (kempeGraph H v col c₁ c₂).Adj w.support[i] w.support[i + 1] := by
    intro x y w
    induction w with
    | nil =>
      intro i hi
      simp at hi
    | @cons a b c hab q ihq =>
      intro i hi
      cases i with
      | zero =>
        cases q with
        | nil => simpa using hab
        | cons _ _ => simpa using hab
      | succ m =>
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
        exact ihq m (by simpa using hi)
  have hadj_H : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1] := by
    intro i hi
    have hi' : i + 1 < p.val.support.length := by simpa [xs] using hi
    simpa [xs] using (hwalk_adj p.val i hi').left
  exact ⟨hnd, hv_not, hcols, hadj_H⟩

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
    imp_of_adj hx (P := fun z => col z = col a ∨ col z = col b) (fun _ _ hxy _ => hxy.right.right)
      (Or.inl rfl)
  -- Verify `col'` remains proper on `G \ {v}` and frees color `col a` on all neighbors of `v`.
  have hcol'_valid : ∀ x y : ↥(S : Set V), G.Adj x.val y.val → col' x ≠ col' y := by
    intro x y hxy
    have hxy_ne : col x ≠ col y := hcol x y hxy
    by_cases hrx : K.Reachable a x <;> by_cases hry : K.Reachable a y
    · simp only [col', ite_eq_left hrx, ite_eq_left hry]
      rcases hcol'_in x hrx with hx | hx <;> rcases hcol'_in y hry with hy | hy
      · exact absurd (hx.trans hy.symm) hxy_ne
      · simp [hx, hy, hab_col.symm]
      · simp [hx, hy, hab_col, hab_col.symm]
      · exact absurd (hx.trans hy.symm) hxy_ne
    · simp only [col', ite_eq_left hrx, ite_eq_right hry]
      have hy_not : ¬ (col y = col a ∨ col y = col b) := fun hy =>
        hry (hrx.trans (SimpleGraph.Adj.reachable (G := K) ⟨hxy, hcol'_in x hrx, hy⟩))
      split_ifs <;> intro h <;> exact hy_not (by simp [h])
    · simp only [col', ite_eq_right hrx, ite_eq_left hry]
      have hx_not : ¬ (col x = col a ∨ col x = col b) := fun hx =>
        hrx (hry.trans (SimpleGraph.Adj.reachable (G := K) ⟨hxy.symm, hcol'_in y hry, hx⟩))
      split_ifs <;> intro h <;> exact hx_not (by simp [h])
    · simp only [col', ite_eq_right hrx, ite_eq_right hry]
      exact hxy_ne
  have hfree : ∀ w : ↥(S : Set V), G.Adj v w.val → col' w ≠ col a := by
    intro w hvw
    by_cases hrw : K.Reachable a w
    · simp only [col', ite_eq_left hrw]
      rcases hcol'_in w hrw with hw | hw
      · simp [hw, hab_col.symm]
      · have hwb : w = b := huniv_col_b w hvw hw
        have hrb : K.Reachable a b := hwb ▸ hrw
        exact absurd hrb hnot_k
    · simp only [col', ite_eq_right hrw]
      intro hwa
      have hwa_eq : w = a := huniv_col w hvw hwa
      have hra : K.Reachable a w := hwa_eq.symm ▸ SimpleGraph.Reachable.refl a
      exact hrw hra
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
      exact ⟨SimpleGraph.Coloring.mk (fun x => hE.elim x) (fun {x} _ => hE.elim x)⟩
    · -- Pick a vertex `v` of degree `≤ 5` and inductively `5`-color `H \ {v}`.
      obtain ⟨v, hdeg_v⟩ :=
        (planar_and_genus_edge_and_degree_bounds H).right.right.left ⟨R, hplan⟩ (by omega)
      let S : Finset W := Finset.univ.erase v
      obtain ⟨R_v, hg_v⟩ := exists_rot_delete_vertex R v
      have hg_v0 : eulerGenus R_v = 0 := by omega
      have hcard_S : Fintype.card ↥(S : Set W) < n := hcard ▸ card_subtype_erase_lt v
      obtain ⟨C_sub⟩ := ih (Fintype.card ↥(S : Set W)) hcard_S (H.induce (S : Set W)) rfl
        ⟨R_v, hg_v0⟩
      let col : ↥(S : Set W) → Fin 5 := fun x => C_sub x
      have hcol : ∀ x y, (H.induce (S : Set W)).Adj x y → col x ≠ col y :=
        fun _ _ h => C_sub.valid h
      let nbrs : Finset ↥(S : Set W) := Finset.univ.filter fun w => H.Adj v w.val
      by_cases hfree : (nbrs.image col).card < 5
      · exact colorable_of_induce_erase_of_card_image_lt C_sub hfree
      · -- All `5` colors appear on `nbrs`, so `deg v = 5` and `col` is injective on `nbrs`.
        have hnbr_card : nbrs.card = H.degree v := card_filter_erase_adj_eq_degree H v
        have himg_le : (nbrs.image col).card ≤ nbrs.card := Finset.card_image_le
        have hnbr5 : nbrs.card = 5 := by omega
        have himg5 : (nbrs.image col).card = 5 := by omega
        have hcol_inj : ∀ x ∈ nbrs, ∀ y ∈ nbrs, col x = col y → x = y := by
          have := (Finset.card_image_iff (s := nbrs) (f := col)).mp (by omega)
          exact fun x hx y hy h => this hx hy h
        -- Order the `5` outgoing darts at `v` cyclically as `R.rot^[0..4] d0`.
        have hnbr_ne : nbrs.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w0, hw0⟩ := hnbr_ne
        let d0 : H.Dart := ⟨(v, w0.val), (Finset.mem_filter.mp hw0).right⟩
        have hfst_i : ∀ k : ℕ, (R.rot^[k] d0).fst = v := by
          intro k
          induction k with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', R.rot_fst, ihm]
        have horb_card : (permOrbitFinset R.rot d0).card = 5 := by
          have hbij : (permOrbitFinset R.rot d0).card = nbrs.card := by
            refine Finset.card_bij
              (fun d hd =>
                have hf : d.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d).mp hd
                  exact hfst_i k
                have ha : H.Adj v d.snd := hf ▸ d.adj
                ⟨d.snd, Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, Finset.mem_univ _⟩⟩)
              (fun d hd => by
                have hf : d.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d).mp hd
                  exact hfst_i k
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ▸ d.adj⟩)
              (fun d₁ hd₁ d₂ hd₂ heq => by
                have hf1 : d₁.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d₁).mp hd₁
                  exact hfst_i k
                have hf2 : d₂.fst = v := by
                  obtain ⟨k, rfl⟩ := (mem_permOrbitFinset_iff R.rot d0 d₂).mp hd₂
                  exact hfst_i k
                exact SimpleGraph.Dart.ext _ _
                  (Prod.ext (hf1.trans hf2.symm) (congrArg Subtype.val heq)))
              (fun w hw => ⟨⟨(v, w.val), (Finset.mem_filter.mp hw).right⟩,
                R.rot_single_orbit d0 _ rfl, Subtype.ext rfl⟩)
          omega
        have hex_p : ∃ p : ℕ, 0 < p ∧ R.rot^[p] d0 = d0 := R.rot.injective.mem_periodicPts d0
        let p := Nat.find hex_p
        have hp : 0 < p ∧ R.rot^[p] d0 = d0 := Nat.find_spec hex_p
        have hp_inj : ∀ i j : ℕ, i < p → j < p → R.rot^[i] d0 = R.rot^[j] d0 → i = j := by
          intro i j hi hj heq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hex_p (m := j - i) (by omega) ⟨by omega,
              R.rot.injective.iterate i (by
                rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
                exact heq.symm)⟩
          · exact Nat.find_min hex_p (m := i - j) (by omega) ⟨by omega,
              R.rot.injective.iterate j (by
                rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
                exact heq)⟩
        have hp_eq5 : p = 5 := by
          have himg : permOrbitFinset R.rot d0 =
              (Finset.univ : Finset (Fin p)).image (fun i => R.rot^[i.val] d0) := by
            ext d
            rw [mem_permOrbitFinset_iff, Finset.mem_image]
            constructor
            · rintro ⟨k, rfl⟩
              exact ⟨⟨k % p, Nat.mod_lt k hp.left⟩, Finset.mem_univ _,
                Function.IsPeriodicPt.iterate_mod_apply hp.right k⟩
            · rintro ⟨i, -, rfl⟩
              exact ⟨i.val, rfl⟩
          have hc : (permOrbitFinset R.rot d0).card = p := by
            rw [himg, Finset.card_image_of_injective _ (fun i j h =>
              Fin.ext (hp_inj i.val j.val i.isLt j.isLt h)), Finset.card_univ, Fintype.card_fin]
          omega
        have hd_inj : ∀ i j : Fin 5, R.rot^[i.val] d0 = R.rot^[j.val] d0 → i = j :=
          fun i j h => Fin.ext (hp_inj i.val j.val (by omega) (by omega) h)
        let v_of (k : Fin 5) : ↥(S : Set W) :=
          have ha : H.Adj v (R.rot^[k.val] d0).snd :=
            hfst_i k.val ▸ (R.rot^[k.val] d0).adj
          ⟨(R.rot^[k.val] d0).snd,
            Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, Finset.mem_univ _⟩⟩
        have hv_mem : ∀ k : Fin 5, v_of k ∈ nbrs := fun k =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst_i k.val ▸ (R.rot^[k.val] d0).adj⟩
        have hv_inj : Function.Injective v_of := fun i j h => by
          apply hd_inj
          exact SimpleGraph.Dart.ext _ _ (Prod.ext ((hfst_i i.val).trans (hfst_i j.val).symm)
            (congrArg Subtype.val h))
        let a0 := v_of 0
        let a1 := v_of 1
        let a2 := v_of 2
        let a3 := v_of 3
        have hcol_ne : ∀ i j : Fin 5, i ≠ j → col (v_of i) ≠ col (v_of j) :=
          fun i j hij h => hij (hv_inj (hcol_inj _ (hv_mem i) _ (hv_mem j) h))
        -- Test Kempe connectivity for the crossing pairs `(a0, a2)` and `(a1, a3)`.
        let K02 := kempeGraph H v col (col a0) (col a2)
        let K13 := kempeGraph H v col (col a1) (col a3)
        by_cases hk02 : K02.Reachable a0 a2
        · by_cases hk13 : K13.Reachable a1 a3
          · exfalso
            obtain ⟨p_raw⟩ := hk02
            obtain ⟨q_raw⟩ := hk13
            obtain ⟨hp_nd, hv_not_p, hp_cols, hp_adj_H⟩ := kempe_path_props col rfl p_raw
            obtain ⟨hq_nd, hv_not_q, hq_cols, hq_adj_H⟩ := kempe_path_props col rfl q_raw
            have hdisj : ∀ x ∈ p_raw.toPath.val.support.map Subtype.val,
                x ∉ q_raw.toPath.val.support.map Subtype.val := by
              intro x hxp hxq
              rcases List.mem_map.mp hxp with ⟨u, hup, rfl⟩
              rcases List.mem_map.mp hxq with ⟨u', huq, hu_eq⟩
              have heq : u = u' := Subtype.ext hu_eq.symm
              subst heq
              rcases hp_cols u hup with h1 | h1 <;> rcases hq_cols u huq with h2 | h2
              · exact hcol_ne 0 1 (by decide) (h1.symm.trans h2)
              · exact hcol_ne 0 3 (by decide) (h1.symm.trans h2)
              · exact hcol_ne 2 1 (by decide) (h1.symm.trans h2)
              · exact hcol_ne 2 3 (by decide) (h1.symm.trans h2)
            exact crossing_kempe_false R hplan d0 (hp_eq5 ▸ hp.right)
              _ _ hp_nd hq_nd hv_not_p hv_not_q hdisj hp_adj_H hq_adj_H
              (by simp [List.head?_eq_getElem?, a0, v_of])
              (by simp [List.getLast?_eq_getElem?, a2, v_of])
              (by simp [List.head?_eq_getElem?, a1, v_of])
              (by simp [List.getLast?_eq_getElem?, a3, v_of])
          · exact kempe_recolor_of_not_reachable col hcol (hcol_ne 1 3 (by decide))
              (fun w hvw hw1 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
                a1 (hv_mem 1) hw1)
              (fun w hvw hw3 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
                a3 (hv_mem 3) hw3) hk13
        · exact kempe_recolor_of_not_reachable col hcol (hcol_ne 0 2 (by decide))
            (fun w hvw hw0 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
              a0 (hv_mem 0) hw0)
            (fun w hvw hw2 => hcol_inj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
              a2 (hv_mem 2) hw2) hk02

/-! ### Positive-genus Heawood map-coloring theorem -/

/-- Computable zero-`Real` Heawood number `heawoodNumber g = ⌊(7 + √(1 + 48 g)) / 2⌋`. -/
@[expose] def heawoodNumber (g : ℕ) : ℕ :=
  (7 + Nat.sqrt (1 + 48 * g)) / 2

/-- Quadratic integer characterization of `heawoodNumber g ≤ h` for all `g, h ≥ 1`. -/
private lemma heawoodNumber_le_iff (g h : ℕ) (hg1 : 1 ≤ g) (hh1 : 1 ≤ h) :
    (heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1)) ∧
    (6 * (h - 1) + 12 * (g - 1) < h * (h - 1) → heawoodNumber g ≤ h) := by
  have hsq_ge7 : 7 ≤ Nat.sqrt (1 + 48 * g) := by
    rw [Nat.le_sqrt]
    omega
  have hH_ge7 : 7 ≤ heawoodNumber g := by
    unfold heawoodNumber
    omega
  have hiff : heawoodNumber g ≤ h ↔ 6 * (h + 1) + 12 * (g - 1) < h * (h + 1) := by
    by_cases hh7 : h < 7
    · constructor
      · intro hle
        omega
      · intro hlt
        nlinarith
    · have hh_ge7 : 7 ≤ h := by omega
      have hstep1 : heawoodNumber g ≤ h ↔ Nat.sqrt (1 + 48 * g) < 2 * h - 5 := by
        unfold heawoodNumber
        omega
      rw [hstep1, Nat.sqrt_lt']
      set g1 := g - 1
      have hg_eq : g = g1 + 1 := by omega
      set m := 2 * h - 5
      have hm_eq : m + 5 = 2 * h := by omega
      rw [hg_eq]
      constructor
      · intro hlt
        nlinarith
      · intro hlt
        nlinarith
  refine ⟨hiff, fun hweak => hiff.mpr ?_⟩
  set g1 := g - 1
  set h1 := h - 1
  have hh_eq : h = h1 + 1 := by omega
  have hh_ge7 : 7 ≤ h := by
    by_contra hlt
    have : h1 ≤ 5 := by omega
    rw [hh_eq] at hweak
    nlinarith
  have hweak' : 6 * h1 + 12 * g1 < h * h1 := hweak
  rw [hh_eq] at hweak' ⊢
  nlinarith

/-- Every nonempty finite graph of Euler genus `≤ g` (`g ≥ 1`) has a vertex of degree strictly
less than any `h ≥ heawoodNumber g`. -/
private lemma exists_degree_lt_of_eulerGenus_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : GraphRotationSystem G) {g h : ℕ}
    (hg1 : 1 ≤ g) (hgle : eulerGenus R ≤ g) (hHg : heawoodNumber g ≤ h) (hV1 : 1 ≤ Fintype.card V) :
    ∃ v : V, G.degree v < h := by
  have hh_ge7 : 7 ≤ h := by
    have : 7 ≤ Nat.sqrt (1 + 48 * g) := by
      rw [Nat.le_sqrt]
      omega
    unfold heawoodNumber at hHg
    omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let S : Finset V := compFinset G v₀
  have hclosed := compFinset_closed G v₀
  have hsp := split_closed_subset R S hclosed
  let G₁ := G.induce (S : Set V)
  let R₁ := restrictClosedRot R S hclosed
  have hG₁_conn : G₁.Connected := connected_induce_compFinset G v₀
  have hg₁ : eulerGenus R₁ ≤ g := by
    have h := hsp.euler_genus
    change eulerGenus R = eulerGenus R₁ + _ at h
    omega
  have hdeg_eq : ∀ u : ↥(S : Set V), G₁.degree u = G.degree u.val := fun u => by
    rw [degree_eq_card_filter_adj, degree_eq_card_filter_adj]
    refine Finset.card_bij (fun w _ => w.val)
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).right⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, (hclosed u.val w (Finset.mem_filter.mp hw).right).mp u.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).right⟩, rfl⟩)
  by_cases hC_le : Fintype.card ↥(S : Set V) ≤ h
  · have hv₀_S : v₀ ∈ (S : Set V) :=
      (mem_compFinset_iff_reachable G v₀ v₀).mpr (SimpleGraph.Reachable.refl _)
    have hlt := G₁.degree_lt_card_verts ⟨v₀, hv₀_S⟩
    rw [hdeg_eq ⟨v₀, hv₀_S⟩] at hlt
    dsimp only at hlt
    exact ⟨v₀, by omega⟩
  · have hC_ge : h + 1 ≤ Fintype.card ↥(S : Set V) := by omega
    have hC3 : 3 ≤ Fintype.card ↥(S : Set V) := by omega
    have hE_bd := (planar_and_genus_edge_and_degree_bounds G₁).right.right.right R₁ g hg1 hg₁
      hG₁_conn hC3
    by_contra hall
    push Not at hall
    have hsum_ge : h * Fintype.card ↥(S : Set V) ≤ ∑ u : ↥(S : Set V), G₁.degree u := by
      calc
        h * Fintype.card ↥(S : Set V) = ∑ _u : ↥(S : Set V), h := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ u : ↥(S : Set V), G₁.degree u :=
          Finset.sum_le_sum fun u _ => by
            rw [hdeg_eq u]
            exact hall u.val
    have hsum_eq : ∑ u : ↥(S : Set V), G₁.degree u = 2 * G₁.edgeFinset.card :=
      G₁.sum_degrees_eq_twice_card_edges
    have hineq : 6 * (h + 1) + 12 * (g - 1) < h * (h + 1) :=
      (heawoodNumber_le_iff g h hg1 (by omega)).left.mp hHg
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
      exact ⟨SimpleGraph.Coloring.mk (fun x => hE.elim x) (fun {x} _ => hE.elim x)⟩
    · obtain ⟨v, hdeg_v⟩ := exists_degree_lt_of_eulerGenus_le H R_H hg1 hg_H hHg (by omega)
      let S : Finset W := Finset.univ.erase v
      obtain ⟨R_v, hg_v⟩ := exists_rot_delete_vertex R_H v
      have hcard_S : Fintype.card ↥(S : Set W) < n := hcard ▸ card_subtype_erase_lt v
      obtain ⟨C_sub⟩ := ih (Fintype.card ↥(S : Set W)) hcard_S (H.induce (S : Set W)) R_v rfl
        (hg_v.trans hg_H)
      let nbrs : Finset ↥(S : Set W) := Finset.univ.filter fun w => H.Adj v w.val
      have hnbr_card : nbrs.card = H.degree v := card_filter_erase_adj_eq_degree H v
      have hfree : (nbrs.image (fun x => C_sub x)).card < h :=
        lt_of_le_of_lt Finset.card_image_le (hnbr_card.symm ▸ hdeg_v)
      exact colorable_of_induce_erase_of_card_image_lt C_sub hfree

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
  have hH_val : ∀ g s : ℕ, s * s ≤ 1 + 48 * g → 1 + 48 * g < (s + 1) * (s + 1) →
      heawoodNumber g = (7 + s) / 2 := by
    intro g s hlo hhi
    unfold heawoodNumber
    have hs : Nat.sqrt (1 + 48 * g) = s := by
      have h1 : s ≤ Nat.sqrt (1 + 48 * g) := Nat.le_sqrt.mpr hlo
      have h2 : Nat.sqrt (1 + 48 * g) < s + 1 := Nat.sqrt_lt.mpr hhi
      omega
    rw [hs]
  have hH1 : heawoodNumber 1 = 7 := hH_val 1 7 (by decide) (by decide)
  have hH2 : heawoodNumber 2 = 8 := hH_val 2 9 (by decide) (by decide)
  have hH3 : heawoodNumber 3 = 9 := hH_val 3 12 (by decide) (by decide)
  refine ⟨heawoodNumber_le_iff,
    fun G _ R g h hg1 hgle hHg =>
      ⟨exists_degree_lt_of_eulerGenus_le G R hg1 hgle hHg,
        colorable_of_eulerGenus_le G R hg1 hgle hHg⟩,
    fun G _ R hle1 => colorable_of_eulerGenus_le G R (g := 1) (h := 7) le_rfl hle1 (le_of_eq hH1),
    hH1, hH2, hH3,
    ⟨SimpleGraph.Coloring.mk id (fun {u v} h => h)⟩, ?_⟩
  rintro ⟨C⟩
  have hlt : Fintype.card (Fin 6) < Fintype.card (Fin 7) := by decide
  obtain ⟨u, v, huv, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin 7 => C x) hlt
  exact C.valid huv hceq

end HeawoodColoring

end Cslib.Combinatorics.PlanarAndRotationSystems
