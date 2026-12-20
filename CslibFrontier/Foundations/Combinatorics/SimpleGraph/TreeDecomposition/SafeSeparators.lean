/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds

/-!
# Safe Separators of Size 0, 1, and 2 for Treewidth

A vertex separator `S` of a finite simple graph `G` is *safe for treewidth* if the **maximum**
treewidth of the completed pieces `G[S ∪ C] + clique(S)` over all connected components `C` of
`G \ S` equals `G.treewidth` (Bodlaender and Koster, *Safe Separators for Treewidth*, Technical
Report UU-CS-2003-027, §2 Definition 4 and Lemma 5).

## Scope and Provenance

* `IsSafeForTreewidth` follows Bodlaender–Koster UU-CS-2003-027, §2 Definition 4.
* `treewidth_le_sup_inducedPlusClique` formalizes the clique-separator gluing upper bound
  (UU-CS-2003-027, §2 Lemma 5).
* `isSafeForTreewidth_of_card_le_one` proves every separator of size `0` or `1` is safe.
* `isSafeForTreewidth_of_card_eq_two` proves every inclusion-minimal 2-separator
  (`∀ x ∈ S, ¬ IsGraphSeparator G {x}`, which for a 2-separator also excludes `∅`) is safe for
  treewidth (Bodlaender–Koster UU-CS-2003-027, §3 Corollary 14), via the helper
  `exists_path_across_component`.

## Main definitions

* `IsGraphSeparator`: `S` disconnects `G` (its complement is nonempty and disconnected).
* `inducedPlusClique`: the induced subgraph on `S ∪ V'` with a clique added on `S`.
* `IsSafeForTreewidth`: the supremum over components `C` of `G \ S` of
  `(inducedPlusClique G S C).treewidth` equals `G.treewidth`.

## Main results

* `treewidth_le_sup_inducedPlusClique`: gluing clique-separator tree decompositions bounds
  `G.treewidth` by the maximum treewidth of `inducedPlusClique G S C` over components `C`.
* `isSafeForTreewidth_of_card_le_one`: every separator of size `0` or `1` is safe for treewidth.
* `isSafeForTreewidth_of_card_eq_two`: every inclusion-minimal separator of size `2` is safe for
  treewidth.
-/
public section

namespace Cslib.SimpleGraph.TreeDecomposition

open _root_.SimpleGraph

section Definitions

variable {V : Type*}

/-- A vertex subset `S` is a **separator** of `G` if `G \ S` is nonempty and not connected. -/
@[expose] def IsGraphSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  (Sᶜ : Set V).Nonempty ∧ ¬ (G.induce Sᶜ).Connected

/-- The graph `G[S ∪ V'] + clique(S)` on vertex subtype `S ∪ V'`: edges of `G` inside `S ∪ V'`
together with all pairs of distinct vertices in `S`. -/
@[expose] def inducedPlusClique (G : SimpleGraph V) (S V' : Set V) : SimpleGraph ↑(S ∪ V') where
  Adj u v := G.Adj u.val v.val ∨ (u.val ∈ S ∧ v.val ∈ S ∧ u.val ≠ v.val)
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨hu, hv, hne⟩
    · exact .inl h.symm
    · exact .inr ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨_, _, hne⟩
    · exact G.loopless.irrefl u.val h
    · exact hne rfl⟩

/-- A separator `S` of a finite graph `G` is **safe for treewidth** if the maximum treewidth
over all connected components `C` of `G \ S` of `G[S ∪ C] + clique(S)` equals `G.treewidth`. -/
@[expose] def IsSafeForTreewidth [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  let _ := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
  (Finset.univ : Finset (G.induce Sᶜ).ConnectedComponent).sup
    (fun C => (inducedPlusClique G S (Subtype.val '' C.supp)).treewidth) = G.treewidth

end Definitions

section SafeSeparators

variable {V : Type*} [Finite V]

/-- Gluing clique-separator tree decompositions: if `S` is a separator of `G`, then
`G.treewidth` is at most the maximum treewidth over components `C` of `G \ S` of
`inducedPlusClique G S C`. -/
theorem treewidth_le_sup_inducedPlusClique (G : SimpleGraph V) (S : Finset V)
    (hsep : IsGraphSeparator G (S : Set V)) :
    G.treewidth ≤
      let _ := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
      (Finset.univ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent).sup
        (fun C => (inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)).treewidth) := by
  classical
  have := Fintype.ofFinite V
  let _ := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  dsimp only
  let Comp := (G.induce (S : Set V)ᶜ).ConnectedComponent
  let W (C : Comp) : Set V := (S : Set V) ∪ Subtype.val '' C.supp
  let H (C : Comp) : SimpleGraph (W C) := inducedPlusClique G (S : Set V) (Subtype.val '' C.supp)
  let M := (Finset.univ : Finset Comp).sup fun C => (H C).treewidth
  have hmem {v : V} (hv : v ∉ S) {C : Comp} :
      v ∈ W C ↔ C = (G.induce (S : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ := by
    simp [W, hv, ConnectedComponent.mem_supp_iff, eq_comm]
  have hD (C : Comp) : ∃ (n : ℕ) (D : (H C).TreeDecomposition (Fin n)) (r : Fin n),
      D.width = (H C).treewidth ∧ ∀ v (hv : v ∈ S), ⟨v, .inl hv⟩ ∈ D.bag r := by
    obtain ⟨n, D, hDw⟩ := exists_width_eq_treewidth (G := H C)
    obtain ⟨r, hr⟩ := D.exists_subset_bag_of_isClique (K := Finset.univ.filter (·.val ∈ S))
      fun u hu v hv huv =>
        .inr ⟨(Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2, mt Subtype.ext huv⟩
    exact ⟨n, D, r, hDw, fun v hv => hr (by simp [hv])⟩
  choose n D root hDw hroot using hD
  let Idx := Option (Σ C : Comp, Fin (n C))
  let p : Idx → Idx
    | none => none
    | some ⟨C, t⟩ => if t = root C then none else some ⟨C, (D C).isTree.parent (root C) t⟩
  let rk : Idx → ℕ
    | none => 0
    | some ⟨C, t⟩ => ((D C).isTree.pathTo (root C) t).length + 1
  have hrk : ∀ x, x ≠ none → rk (p x) < rk x
    | none, hx => absurd rfl hx
    | some ⟨C, t⟩, _ => if ht : t = root C then by simp [p, rk, ht] else by
        simp only [p, rk, ht, ↓reduceIte, ← (D C).isTree.length_pathTo_parent (root C) ht]
        omega
  have hemb (C : Comp) {s t} (h : (D C).tree.Adj s t) :
      (parentGraph p).Adj (some ⟨C, s⟩) (some ⟨C, t⟩) :=
    (parentGraph_adj_of_rank rfl hrk).2 <| (((D C).isTree.adj_iff_parent (root C)).1 h).imp
      (fun ⟨hs, h⟩ => ⟨Option.some_ne_none _, by simp [p, hs, h]⟩)
      fun ⟨ht, h⟩ => ⟨Option.some_ne_none _, by simp [p, ht, h]⟩
  let bag : Idx → Finset V
    | none => S
    | some ⟨C, t⟩ => ((D C).bag t).image Subtype.val
  have hpiece (C : Comp) (w : W C) {s t} (hs : w ∈ (D C).bag s) (ht : w ∈ (D C).bag t) :
      ((parentGraph p).induce {x | w.val ∈ bag x}).Reachable
        ⟨some ⟨C, s⟩, Finset.mem_image_of_mem _ hs⟩ ⟨some ⟨C, t⟩, Finset.mem_image_of_mem _ ht⟩ :=
    ((D C).preconnected_bag w ⟨s, hs⟩ ⟨t, ht⟩).map
      (⟨fun u => ⟨some ⟨C, u⟩, Finset.mem_image_of_mem _ u.property⟩, hemb C⟩ :
        (D C).tree.induce {u | w ∈ (D C).bag u} →g (parentGraph p).induce {x | w.val ∈ bag x})
  let TD : G.TreeDecomposition Idx :=
    { tree := parentGraph p
      isTree := parentGraph_isTree_of_rank rfl hrk
      bag := bag
      exists_mem_bag := fun v =>
        if hv : v ∈ S then ⟨none, hv⟩ else
          let ⟨t, ht⟩ := (D _).exists_mem_bag ⟨v, (hmem hv).2 rfl⟩
          ⟨some ⟨_, t⟩, Finset.mem_image_of_mem _ ht⟩
      exists_adj_mem_bag := fun u v huv =>
        have hlift {a b : V} (ha : a ∉ S) (hab : G.Adj a b) : ∃ x, a ∈ bag x ∧ b ∈ bag x :=
          let hb : b ∈ W ((G.induce (S : Set V)ᶜ).connectedComponentMk ⟨a, ha⟩) :=
            if hbS : b ∈ S then .inl hbS else
              (hmem hbS).2 (ConnectedComponent.sound
                (Adj.reachable (G := G.induce (S : Set V)ᶜ) hab))
          let ⟨t, hta, htb⟩ :=
            (D _).exists_adj_mem_bag (u := ⟨a, (hmem ha).2 rfl⟩) (v := ⟨b, hb⟩) (.inl hab)
          ⟨some ⟨_, t⟩, Finset.mem_image_of_mem _ hta, Finset.mem_image_of_mem _ htb⟩
        if hu : u ∈ S then
          if hv : v ∈ S then ⟨none, hu, hv⟩ else (hlift hv huv.symm).imp fun _ => And.symm
        else hlift hu huv
      preconnected_bag := fun v =>
        if hv : v ∈ S then
          have hto : ∀ x (hx : v ∈ bag x),
              ((parentGraph p).induce {x | v ∈ bag x}).Reachable ⟨x, hx⟩ ⟨none, hv⟩
            | none, _ => .refl _
            | some ⟨C, t⟩, hx => by
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
              exact (hpiece C w hw (hroot C _ hv)).trans <|
                Adj.reachable (G := (parentGraph p).induce _) <|
                  (parentGraph_adj_of_rank rfl hrk).2 (.inl ⟨Option.some_ne_none _, by simp [p]⟩)
          fun ⟨x, hx⟩ ⟨y, hy⟩ => (hto x hx).trans (hto y hy).symm
        else fun
          | ⟨none, hs⟩, _ => absurd hs hv
          | _, ⟨none, ht⟩ => absurd ht hv
          | ⟨some ⟨C, s⟩, hs⟩, ⟨some ⟨C', t⟩, ht⟩ => by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
            obtain ⟨w', hw', hww'⟩ := Finset.mem_image.1 ht
            obtain rfl : C = C' :=
              ((hmem hv).1 w.property).trans ((hmem hv).1 (hww' ▸ w'.property)).symm
            exact hpiece C w hw (Subtype.ext hww' ▸ hw') }
  have hcard (C : Comp) (t : Fin (n C)) : (bag (some ⟨C, t⟩)).card ≤ M + 1 :=
    Finset.card_image_le.trans <| ((D C).card_bag_le t).trans <| hDw C ▸
      Nat.add_le_add_right (Finset.le_sup (f := fun C => (H C).treewidth) (Finset.mem_univ C)) 1
  refine (G.treewidth_le_width TD).trans (TD.width_le_iff.2 fun
    | some ⟨C, t⟩ => hcard C t
    | none => ?_)
  let C₀ := (G.induce (S : Set V)ᶜ).connectedComponentMk hsep.1.to_subtype.some
  exact (Finset.card_le_card fun v hv => Finset.mem_image_of_mem _ (hroot C₀ v hv)).trans
    (hcard C₀ (root C₀))

/-- Every separator of size `0` or `1` is safe for treewidth. -/
theorem isSafeForTreewidth_of_card_le_one (G : SimpleGraph V) (S : Finset V)
    (hcard : S.card ≤ 1) (hsep : IsGraphSeparator G (S : Set V)) :
    IsSafeForTreewidth G (S : Set V) := by
  classical
  have := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  exact le_antisymm (Finset.sup_le fun C _ => SimpleGraph.treewidth_le_of_hom
      ⟨Subtype.val, fun {u v} h => h.elim id fun ⟨hu, hv, hne⟩ =>
        absurd (Finset.card_le_one.1 hcard u.val hu v.val hv) hne⟩ Subtype.val_injective)
    (treewidth_le_sup_inducedPlusClique G S hsep)

omit [Finite V] in
/-- Given distinct vertices `a, b` with `S = {a, b}` such that neither `{a}` nor `{b}` is a
separator of `G`, and any connected component `C` of `G \ S`, there exists a path in `G` from `a`
to `b` whose internal vertices all lie in `C`. -/
theorem exists_path_across_component [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {a b : V}
    (hab : a ≠ b) (hS : S = {a, b}) (C : (G.induce (S : Set V)ᶜ).ConnectedComponent)
    (hno_a : ¬ IsGraphSeparator G {a}) (hno_b : ¬ IsGraphSeparator G {b}) :
    ∃ p : G.Walk a b, p.IsPath ∧
      ∀ x ∈ p.support, x ≠ a → x ≠ b → x ∈ Subtype.val '' C.supp := by
  classical
  have hreach {x y} (hx : x ∈ C.supp) (hxy : (G.induce (S : Set V)ᶜ).Reachable x y) : y ∈ C.supp :=
    (C.mem_supp_iff _).2 ((ConnectedComponent.sound hxy).symm.trans ((C.mem_supp_iff _).1 hx))
  -- Each `s ∈ S = {s, o}` has a neighbour in `C`.
  have hex_adj (s o : V) (hSso : S = {s, o}) (hso : s ≠ o) (hno : ¬ IsGraphSeparator G {o}) :
      ∃ z ∈ C.supp, G.Adj s z.val := by
    by_contra! hnone
    obtain ⟨z₀, hz₀⟩ := C.nonempty_supp
    rw [IsGraphSeparator, not_and, not_not] at hno
    obtain ⟨w⟩ := hno ⟨s, hso⟩
      ⟨z₀.val, fun h => z₀.property (by simp [hSso, Set.mem_singleton_iff.1 h])⟩ ⟨s, hso⟩
    obtain ⟨d, -, ⟨x, hx, hxd⟩, hd⟩ := w.exists_boundary_dart
      {y | y.val ∈ Subtype.val '' C.supp} ⟨z₀, hz₀, rfl⟩ fun ⟨y, _, hy⟩ =>
        y.property (by simp [hSso, hy])
    have hadj : G.Adj x.val d.snd.val := hxd ▸ d.adj
    by_cases hyS : d.snd.val ∈ S
    · exact hnone x hx ((by simpa [hSso, show d.snd.val ≠ o from d.snd.property] using hyS :
        d.snd.val = s) ▸ hadj.symm)
    · exact hd ⟨⟨_, hyS⟩, hreach hx (Adj.reachable (G := G.induce (S : Set V)ᶜ) hadj), rfl⟩
  obtain ⟨za, hzaC, hadj_a⟩ := hex_adj a b hS hab hno_b
  obtain ⟨zb, hzbC, hadj_b⟩ := hex_adj b a (hS.trans (Finset.pair_comm a b)) hab.symm hno_a
  obtain ⟨q⟩ := ConnectedComponent.exact
    (((C.mem_supp_iff _).1 hzaC).trans ((C.mem_supp_iff _).1 hzbC).symm)
  let f := (Embedding.induce (G := G) (S : Set V)ᶜ).toHom
  let q' : G.Walk za.val zb.val := q.map f
  let w : G.Walk a b := .cons hadj_a (q'.concat hadj_b.symm)
  refine ⟨w.toPath, w.toPath.isPath, fun x hx hxa hxb => ?_⟩
  have hxw : x ∈ (Walk.cons hadj_a (q'.concat hadj_b.symm)).support :=
    w.support_toPath_subset_support hx
  rw [Walk.support_cons, Walk.support_concat] at hxw
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, hxa, hxb, false_or, or_false] at hxw
  obtain ⟨y, hyq, rfl⟩ := List.mem_map.1 (Walk.support_map f q ▸ hxw)
  exact ⟨y, hreach hzaC (q.reachable_of_mem_support q.start_mem_support hyq), rfl⟩

/-- Every inclusion-minimal separator of size `2` (a 2-separator `S` containing no 1-separator) is
safe for treewidth (Bodlaender–Koster UU-CS-2003-027, §3 Corollary 14). -/
theorem isSafeForTreewidth_of_card_eq_two (G : SimpleGraph V) (S : Finset V)
    (hcard : S.card = 2) (hsep : IsGraphSeparator G (S : Set V))
    (hmin : ∀ x ∈ S, ¬ IsGraphSeparator G {x}) :
    IsSafeForTreewidth G (S : Set V) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (G.induce (S : Set V)ᶜ).ConnectedComponent
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  refine le_antisymm (Finset.sup_le fun C _ => ?_)
    (treewidth_le_sup_inducedPlusClique G ({a, b} : Finset V) hsep)
  obtain ⟨C₁, hC₁_ne⟩ : ∃ C₁, C₁ ≠ C := by
    by_contra! h
    exact hsep.2 { preconnected := fun _ _ => ConnectedComponent.exact ((h _).trans (h _).symm)
                   nonempty := hsep.1.to_subtype }
  obtain ⟨p, hp_path, hp_supp⟩ := exists_path_across_component G {a, b} hab.symm
      (Finset.pair_comm a b) C₁ (hmin b (by simp)) (hmin a (by simp))
  cases p with
  | nil => exact absurd rfl hab.symm
  | @cons _ u _ hbu r =>
  have hb_not_r : b ∉ r.support := (List.nodup_cons.1 hp_path.support_nodup).1
  have hr_disj_C {x : V} (hx : x ∈ r.support) : x ∉ Subtype.val '' C.supp := fun ⟨y, hy, hyx⟩ =>
    if hxa : y.val = a then y.property (by simp [hxa]) else
      let ⟨y₁, hy₁, hy₁y⟩ :=
        hp_supp y.val (List.mem_cons_of_mem _ (hyx ▸ hx)) (fun h => hb_not_r (h ▸ hyx ▸ hx)) hxa
      hC₁_ne (((C₁.mem_supp_iff _).1 hy₁).symm.trans
        (Subtype.ext hy₁y ▸ (C.mem_supp_iff _).1 hy))
  obtain ⟨m, TD, hTD_w⟩ := exists_width_eq_treewidth (G := G)
  let VC := ↑((({a, b} : Finset V) : Set V) ∪ Subtype.val '' C.supp)
  let φ : V → V := fun x => if x ∈ r.support then a else x
  have hφ_fix (x : VC) : φ x.val = x.val :=
    if hxr : x.val ∈ r.support then (ite_eq_left hxr).trans (x.property.elim
      (fun hxS => (by simpa using hxS : x.val = a ∨ x.val = b).resolve_right
        fun h => hb_not_r (h ▸ hxr))
      fun hxC => absurd hxC (hr_disj_C hxr)).symm
    else ite_eq_right hxr
  have hφa (y : V) : φ y = a ↔ y ∈ r.support := by grind [r.end_mem_support]
  let bagC : Fin m → Finset VC := fun t => ((TD.bag t).image φ).subtype (· ∈ _)
  have hmemφ {x : VC} {t y} (hy : y ∈ TD.bag t) (hφ : φ y = x.val) : x ∈ bagC t :=
    Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, hy, hφ⟩)
  let TDC : (inducedPlusClique G _ _).TreeDecomposition (Fin m) :=
    { tree := TD.tree
      isTree := TD.isTree
      bag := bagC
      exists_mem_bag := fun x =>
        let ⟨t, ht⟩ := TD.exists_mem_bag x.val
        ⟨t, hmemφ ht (hφ_fix x)⟩
      exists_adj_mem_bag := fun x y hxy => hxy.elim
        (fun h => let ⟨t, htx, hty⟩ := TD.exists_adj_mem_bag h
          ⟨t, hmemφ htx (hφ_fix x), hmemφ hty (hφ_fix y)⟩)
        fun ⟨hxS, hyS, _⟩ =>
          let ⟨t, htb, htu⟩ := TD.exists_adj_mem_bag hbu
          have hS_mem {z : VC} (hz : z.val ∈ (({a, b} : Finset V) : Set V)) : z ∈ bagC t :=
            (by simpa using hz : z.val = a ∨ z.val = b).elim
              (fun hz => hmemφ htu (by simp [φ, Walk.start_mem_support, hz]))
              fun hz => hmemφ htb (by simp [φ, hb_not_r, hz])
          ⟨t, hS_mem hxS, hS_mem hyS⟩
      preconnected_bag := fun x => by
        by_cases hxa : x.val = a
        · let P := {t | ∃ y ∈ r.support, y ∈ TD.bag t}
          rw [show {t | x ∈ bagC t} = P from Set.ext fun _ => by simp [P, bagC, hxa, hφa, and_comm]]
          obtain ⟨ta, hta⟩ := TD.exists_mem_bag a
          have hbag {y} (hy : y ∈ r.support) {t₁ t₂} (h₁ : y ∈ TD.bag t₁) (h₂ : y ∈ TD.bag t₂) :
              (TD.tree.induce P).Reachable ⟨t₁, y, hy, h₁⟩ ⟨t₂, y, hy, h₂⟩ :=
            (TD.preconnected_bag y ⟨t₁, h₁⟩ ⟨t₂, h₂⟩).map
              (TD.tree.induceHomOfLE (s' := P) fun _ h => ⟨y, hy, h⟩).toHom
          have hto {u v : V} (w : G.Walk u v) (hw : ∀ y ∈ w.support, y ∈ r.support)
              {t y} (hy : y ∈ w.support) (hyt : y ∈ TD.bag t) {tv} (hv : v ∈ TD.bag tv) :
              (TD.tree.induce P).Reachable ⟨t, y, hw y hy, hyt⟩
                ⟨tv, v, hw v w.end_mem_support, hv⟩ := by
            induction w generalizing t y with
            | nil =>
              obtain rfl := List.mem_singleton.1 hy
              exact hbag (hw _ (by simp)) hyt hv
            | @cons u m _ hum rest ih =>
              obtain ⟨t₀, hu₀, hm₀⟩ := TD.exists_adj_mem_bag hum
              rcases List.mem_cons.1 hy with rfl | hy
              · exact (hbag (hw _ (by simp)) hyt hu₀).trans
                  (ih (fun z hz => hw z (by simp [hz])) rest.start_mem_support hm₀ hv)
              · exact ih (fun z hz => hw z (by simp [hz])) hy hyt hv
          exact fun ⟨_, _, hy₁, ht₁⟩ ⟨_, _, hy₂, ht₂⟩ =>
            (hto r (fun _ h => h) hy₁ ht₁ hta).trans (hto r (fun _ h => h) hy₂ ht₂ hta).symm
        · rw [show {t | x ∈ bagC t} = {t | x.val ∈ TD.bag t} from Set.ext fun t => by
            simp only [Set.mem_ofPred_eq, bagC, Finset.mem_subtype, Finset.mem_image]
            exact ⟨fun ⟨_, hy, hφ⟩ => by grind, fun ht => ⟨x.val, ht, hφ_fix x⟩⟩]
          exact TD.preconnected_bag x.val }
  exact ((inducedPlusClique G _ _).treewidth_le_width TDC).trans <|
    hTD_w ▸ TDC.width_le_iff.2 fun t =>
      (Finset.card_subtype _ _).trans_le <|
        (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (TD.card_bag_le t))

end SafeSeparators

end Cslib.SimpleGraph.TreeDecomposition
