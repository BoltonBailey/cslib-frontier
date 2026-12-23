/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.ErdosRubinTaylor

/-!
# Inductive `(1, 1, 3, 5)` List-Coloring Step after Thomassen and Concrete Witnesses

Purely combinatorial formalization (zero `Real` dependency) of the inductive `(1, 1, 3, 5)`
list-coloring step after `[Thomassen1994]` given a caller-supplied `IsThomassenReducible` witness,
together with concrete `5`-choosability witnesses for wheels `W_n` (`3 ≤ n`), `K_{2, m}`, the
`4`-regular octahedron, and the `5`-regular icosahedron. Neither graph planarity nor outerplanarity
is defined or connected to `IsThomassenReducible` here (#13864).

## Main definitions

* `Cslib.Combinatorics.Choosability.IsThomassenReducible`: inductive closure of the
  chord-gluing and outer-vertex-deletion reductions used as the caller-supplied witness for the
  `(1, 1, 3, 5)` list-coloring step (not a formalization of planarity or outerplanarity; #13864).
* `Cslib.Combinatorics.Choosability.wheelGraph`, `octahedronGraph`, `icosahedronGraph`: explicit
  concrete graphs (octahedron and icosahedron instantiate `IsThomassenReducible`; wheels use
  `3`-degeneracy).

## Main results

* `Cslib.Combinatorics.Choosability.thomassen_reducible_list_colorable`,
  `isChoosable_five_and_boundary_three_of_isThomassenReducible`: inductive `(1, 1, 3, 5)`
  list-coloring step after `[Thomassen1994]` given a caller-supplied `IsThomassenReducible`
  witness (not Thomassen's planar `5`-choosability or outerplanar `3`-choosability theorem).
* `Cslib.Combinatorics.Choosability.wheel_completeBipartite_octahedron_icosahedron_choosable`:
  concrete `5`-choosability witnesses for wheels `W_n` (`3 ≤ n`), `K_{2, m}`, the `4`-regular
  octahedron, and the `5`-regular icosahedron.

## References

* [Thomassen1994]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

universe u

/-- Intermediate inductive predicate for the `(1, 1, 3, 5)` list-coloring step after
`[Thomassen1994]`, closing a vertex set `W` with boundary list `C` under triangle base cases,
chord gluing, and outer-vertex deletion. This is not a definition of planarity or outerplanarity:
neither topological notion is formalized here, and no theorem proves that every planar or
outerplanar graph satisfies `IsThomassenReducible` (#13864). The downstream step theorems
`thomassen_reducible_list_colorable` and
`isChoosable_five_and_boundary_three_of_isThomassenReducible` take an `IsThomassenReducible`
derivation as an explicit caller-supplied witness. -/
inductive IsThomassenReducible {V : Type u} [DecidableEq V] (G : SimpleGraph V) :
    Finset V → List V → Prop
  | triangle (v₀ v₁ v₂ : V) (h₀₁ : v₀ ≠ v₁) (h₀₂ : v₀ ≠ v₂) (h₁₂ : v₁ ≠ v₂) :
      IsThomassenReducible G {v₀, v₁, v₂} [v₀, v₁, v₂]
  | chordGlue {W W₁ W₂ : Finset V} {v₀ v₁ vᵢ vⱼ : V} {rest rest₁ rest₂ : List V}
      (h₁ : IsThomassenReducible G W₁ (v₀ :: v₁ :: rest₁))
      (h₂ : IsThomassenReducible G W₂ (vᵢ :: vⱼ :: rest₂))
      (hC_nodup : (v₀ :: v₁ :: rest).Nodup)
      (hW_union : W₁ ∪ W₂ = W) (hW_inter : W₁ ∩ W₂ = {vᵢ, vⱼ})
      (hadj : G.Adj vᵢ vⱼ) (hsep : ∀ u ∈ W₁ \ {vᵢ, vⱼ}, ∀ w ∈ W₂ \ {vᵢ, vⱼ}, ¬ G.Adj u w)
      (hC₁ : ∀ x ∈ rest₁, x ∈ rest) (hI₁ : ∀ x ∈ W₁, x ∉ (v₀ :: v₁ :: rest₁) →
        x ∈ W ∧ x ∉ (v₀ :: v₁ :: rest))
      (hC₂ : ∀ x ∈ rest₂, x ∈ rest) (hI₂ : ∀ x ∈ W₂, x ∉ (vᵢ :: vⱼ :: rest₂) →
        x ∈ W ∧ x ∉ (v₀ :: v₁ :: rest)) :
      IsThomassenReducible G W (v₀ :: v₁ :: rest)
  | vertexDelete {W' : Finset V} {v₀ v₁ v : V} {tail U : List V}
      (hsub : IsThomassenReducible G W' (v₀ :: v₁ :: tail ++ U.reverse))
      (hv_notMem : v ∉ W') (hC_nodup : (v₀ :: v₁ :: tail ++ [v]).Nodup)
      (hU_nodup : U.Nodup) (hU_sub : ∀ u ∈ U, u ∈ W')
      (hU_disj : ∀ u ∈ U, u ∉ (v₀ :: v₁ :: tail ++ [v]))
      (hNbh : ∀ w ∈ W', G.Adj v w →
        w = v₀ ∨ w = (v₁ :: tail).getLast (List.cons_ne_nil v₁ tail) ∨ w ∈ U) :
      IsThomassenReducible G (insert v W') (v₀ :: v₁ :: tail ++ [v])

private lemma card_erase_two_ge {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) :
    s.card - 2 ≤ ((s.erase a).erase b).card := by
  grind [Finset.card_sub_one_le_card_erase (s := s) (a := a),
    Finset.card_sub_one_le_card_erase (s := s.erase a) (a := b)]

private lemma exists_mem_erase_two {α : Type*} {s : Finset α}
    (hs : 3 ≤ s.card) (a b : α) : ∃ x ∈ s, x ≠ a ∧ x ≠ b := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (by omega) (card_erase_two_ge s a b))
  exact ⟨x, by grind, by grind, by grind⟩

/-- Intermediate inductive `(1, 1, 3, 5)` list-coloring step after `[Thomassen1994]` for a graph
with a caller-supplied `IsThomassenReducible` witness; this is not Thomassen's planar
`5`-choosability theorem, as neither planarity nor the existence of an `IsThomassenReducible`
derivation for planar graphs is formalized here (#13864). -/
theorem thomassen_reducible_list_colorable {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {v₀ v₁ : V} {rest : List V}
    (hNT : IsThomassenReducible G W (v₀ :: v₁ :: rest))
    (L : V → Finset ℕ) {c₀ c₁ : ℕ} (hne : c₀ ≠ c₁) (hc₀ : c₀ ∈ L v₀) (hc₁ : c₁ ∈ L v₁)
    (hOuter : ∀ v ∈ rest, 3 ≤ (L v).card)
    (hInner : ∀ u ∈ W, u ∉ (v₀ :: v₁ :: rest) → 5 ≤ (L u).card) :
    ∃ c : V → ℕ, c v₀ = c₀ ∧ c v₁ = c₁ ∧ (∀ w ∈ W, c w ∈ L w) ∧
      ∀ u ∈ W, ∀ w ∈ W, G.Adj u w → c u ≠ c w := by
  suffices ∀ {W C}, IsThomassenReducible G W C → ∀ {v₀ v₁ rest}, C = v₀ :: v₁ :: rest →
      v₀ ∈ W ∧ v₁ ∈ W ∧ ∀ (L : V → Finset ℕ) {c₀ c₁ : ℕ}, c₀ ≠ c₁ → c₀ ∈ L v₀ → c₁ ∈ L v₁ →
        (∀ v ∈ rest, 3 ≤ (L v).card) → (∀ u ∈ W, u ∉ v₀ :: v₁ :: rest → 5 ≤ (L u).card) →
        ∃ c : V → ℕ, c v₀ = c₀ ∧ c v₁ = c₁ ∧ (∀ w ∈ W, c w ∈ L w) ∧
          ∀ u ∈ W, ∀ w ∈ W, G.Adj u w → c u ≠ c w from
    (this hNT rfl).2.2 L hne hc₀ hc₁ hOuter hInner
  intro W C h
  induction h with
  | triangle a b d hab had hbd =>
    rintro _ _ _ ⟨⟩
    refine ⟨by simp, by simp, fun L c₀ c₁ hne hc₀ hc₁ hOuter _ => ?_⟩
    obtain ⟨c₂, hc₂, h20, h21⟩ := exists_mem_erase_two (hOuter d List.mem_cons_self) c₀ c₁
    refine ⟨fun x => if x = a then c₀ else if x = b then c₁ else c₂, by grind, by grind,
      fun w hw => by grind, fun u hu w hw huw => by grind [G.ne_of_adj huw]⟩
  | @chordGlue W W₁ W₂ a b vi vj rest' rest₁ rest₂ _ _ _ hW_union hW_inter hadj hsep
      hC₁ hI₁ hC₂ hI₂ ih₁ ih₂ =>
    rintro _ _ _ ⟨⟩
    have ⟨ha1, hb1, hcol1⟩ := ih₁ rfl
    refine ⟨hW_union ▸ Finset.mem_union_left _ ha1, hW_union ▸ Finset.mem_union_left _ hb1,
      fun L c₀ c₁ hne hc₀ hc₁ hOuter hInner => ?_⟩
    obtain ⟨cf1, h1a, h1b, h1m, h1adj⟩ := hcol1 L hne hc₀ hc₁ (fun v hv => hOuter v (hC₁ v hv))
      (fun u hu1 huC1 => hInner u (hI₁ u hu1 huC1).1 (hI₁ u hu1 huC1).2)
    have hsub : ({vi, vj} : Finset V) ⊆ W₁ := hW_inter ▸ Finset.inter_subset_left
    obtain ⟨cf2, h2i, h2j, h2m, h2adj⟩ := (ih₂ rfl).2.2 L
      (h1adj vi (hsub (by simp)) vj (hsub (by simp)) hadj)
      (h1m vi (hsub (by simp))) (h1m vj (hsub (by simp))) (fun v hv => hOuter v (hC₂ v hv))
      (fun u hu2 huC2 => hInner u (hI₂ u hu2 huC2).1 (hI₂ u hu2 huC2).2)
    let c : V → ℕ := fun x => if x ∈ W₁ then cf1 x else cf2 x
    have hc2 {x} (hx2 : x ∈ W₂) : c x = cf2 x := if hx1 : x ∈ W₁ then by
        have : x ∈ ({vi, vj} : Finset V) := hW_inter ▸ Finset.mem_inter.2 ⟨hx1, hx2⟩
        grind
      else by simp [c, hx1]
    refine ⟨c, by simp [c, ha1, h1a], by simp [c, hb1, h1b],
      fun w hw => (Finset.mem_union.1 (hW_union.symm ▸ hw)).elim
        (fun h => by simpa [c, h] using h1m w h) (fun h => hc2 h ▸ h2m w h),
      fun u hu w hw huw => ?_⟩
    by_cases hboth : u ∈ W₁ ∧ w ∈ W₁
    · simpa [c, hboth.1, hboth.2] using h1adj u hboth.1 w hboth.2 huw
    · have h2 {x y} (hx1 : x ∈ W₁) (hy2 : y ∈ W₂) (hy1 : y ∉ W₁) (hxy : G.Adj x y) : x ∈ W₂ :=
        by_contra fun hx2 => hsep x (by grind) y (by grind) hxy
      have hu2 : u ∈ W₂ := if h : u ∈ W₁ then h2 h (by grind) (by grind) huw else by grind
      have hw2 : w ∈ W₂ := if h : w ∈ W₁ then h2 h (by grind) (by grind) huw.symm else by grind
      exact hc2 hu2 ▸ hc2 hw2 ▸ h2adj u hu2 w hw2 huw
  | @vertexDelete W' a b v tail U _ hv_notMem hC_nodup _ hU_sub hU_disj hNbh ih =>
    rintro _ _ _ ⟨⟩
    have ⟨ha', hb', hcol'⟩ := ih rfl
    refine ⟨Finset.mem_insert_of_mem ha', Finset.mem_insert_of_mem hb',
      fun L c₀ c₁ hne hc₀ hc₁ hOuter hInner => ?_⟩
    have hLv3 : 3 ≤ (L v).card := hOuter v (by simp)
    obtain ⟨ca, hca_mem, hca_ne0, _⟩ := exists_mem_erase_two hLv3 c₀ c₀
    obtain ⟨cb, hcb_mem, hcb_ne0, hcb_ne_a⟩ := exists_mem_erase_two hLv3 c₀ ca
    let L' : V → Finset ℕ := fun x => if x ∈ U then ((L x).erase ca).erase cb else L x
    have hnotU (x) (hx : x ∈ a :: b :: tail ++ [v]) : x ∉ U := fun h => hU_disj x h hx
    have hne_v {x} (hx : x ∈ W') : x ≠ v := fun h => hv_notMem (h ▸ hx)
    obtain ⟨c', h'a, h'b, h'm, h'adj⟩ := hcol' L' hne
      (by simpa [L', hnotU a (by simp)] using hc₀) (by simpa [L', hnotU b (by simp)] using hc₁)
      (fun x hx => (List.mem_append.1 hx).elim
        (fun ht => by simpa [L', hnotU x (by simp [ht])] using hOuter x (by simp [ht]))
        fun hU => by
          have hxU := List.mem_reverse.1 hU
          have := hInner x (Finset.mem_insert_of_mem (hU_sub x hxU)) (hU_disj x hxU)
          grind [card_erase_two_ge (L x) ca cb])
      (fun u huW' huC' => by
        simpa [L', show u ∉ U from fun h => huC' (by simp [h])] using
          hInner u (Finset.mem_insert_of_mem huW') fun h => by
            have := hne_v huW'
            simp only [List.append_eq, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false] at huC' h
            tauto)
    let cv : ℕ := if c' ((b :: tail).getLast (List.cons_ne_nil b tail)) = ca then cb else ca
    let c : V → ℕ := fun x => if x = v then cv else c' x
    have hcv_ne {w} (hwW' : w ∈ W') (hvw : G.Adj v w) : cv ≠ c' w := by
      have := h'm w hwW'
      rcases hNbh w hwW' hvw with rfl | rfl | hwU <;> grind
    refine ⟨c, by simp [c, hne_v ha', h'a], by simp [c, hne_v hb', h'b],
      fun w hw => (Finset.mem_insert.1 hw).elim (fun h => by grind) fun hwW' => by
        have hw := h'm w hwW'
        by_cases hwU : w ∈ U <;> simp only [L', hwU, ↓reduceIte] at hw <;> grind [hne_v hwW'],
      fun u hu w hw huw => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | huW' <;>
      rcases Finset.mem_insert.1 hw with rfl | hwW'
    · exact absurd huw (G.loopless.irrefl _)
    · simpa [c, hne_v hwW'] using hcv_ne hwW' huw
    · simpa [c, hne_v huW'] using (hcv_ne huW' huw.symm).symm
    · simpa [c, hne_v huW', hne_v hwW'] using h'adj u huW' w hwW' huw

/-- Intermediate step after `[Thomassen1994]`, not Thomassen's planar `5`-choosability or
outerplanar `3`-choosability theorem: given a caller-supplied witness
`IsThomassenReducible G' Finset.univ C`, every spanning subgraph `G ≤ G'` is `5`-choosable, and
is `3`-choosable when every vertex lies on the boundary list `C`. Neither planarity nor
outerplanarity is defined or proved to imply `IsThomassenReducible` here (#13864). -/
theorem isChoosable_five_and_boundary_three_of_isThomassenReducible
    {V : Type u} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (hle : G ≤ G') {C : List V}
    (hNT : IsThomassenReducible G' Finset.univ C) :
    IsChoosable G 5 ∧ ((∀ w : V, w ∈ C) → IsChoosable G 3) := by
  obtain ⟨v₀, v₁, rest, rfl⟩ : ∃ v₀ v₁ rest, C = v₀ :: v₁ :: rest := by
    generalize (Finset.univ : Finset V) = W at hNT
    cases hNT <;> exact ⟨_, _, _, rfl⟩
  have hfrom {k : ℕ} (hk : 3 ≤ k) (hIn : ∀ u, u ∉ v₀ :: v₁ :: rest → 5 ≤ k) :
      IsChoosable G k := fun L hL => by
    obtain ⟨c₀, hc₀, _, _⟩ := exists_mem_erase_two (hk.trans (hL v₀)) 0 0
    obtain ⟨c₁, hc₁, hne, _⟩ := exists_mem_erase_two (hk.trans (hL v₁)) c₀ c₀
    obtain ⟨c, _, _, hm, ha⟩ := thomassen_reducible_list_colorable hNT L hne.symm hc₀ hc₁
      (fun v _ => hk.trans (hL v)) fun u _ hu => (hIn u hu).trans (hL u)
    exact ⟨c, fun v => hm v (by simp), fun u v h => ha u (by simp) v (by simp) (hle h)⟩
  exact ⟨hfrom (by omega) fun _ _ => le_rfl,
    fun hAll => hfrom le_rfl fun u h => absurd (hAll u) h⟩

/-- Wheel graph `W_n` on `Option (Fin n)` with hub `none` and rim `cycleGraph n`. -/
@[expose] def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (SimpleGraph.cycleGraph n).Adj i j
  symm := ⟨fun x y => by cases x <;> cases y <;> simp [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

/-- `4`-regular octahedron graph `K_{2,2,2}` on `Fin 6`. -/
@[expose] def octahedronGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val + 3 ≠ j.val ∧ j.val + 3 ≠ i.val
  symm := ⟨fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₁.symm, h₃, h₂⟩⟩
  loopless := ⟨fun _ ⟨h₁, _, _⟩ => h₁ rfl⟩

private instance : DecidableRel octahedronGraph.Adj := fun i j => by
  unfold octahedronGraph
  infer_instance

/-- `5`-regular icosahedron graph (`12` vertices, `30` edges) on `Fin 12`. -/
@[expose] def icosahedronGraph : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel fun i j =>
    (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 5) ∨
    (i.val = 11 ∧ 6 ≤ j.val ∧ j.val ≤ 10) ∨
    (1 ≤ i.val ∧ i.val ≤ 5 ∧ j.val = 1 + i.val % 5) ∨
    (6 ≤ i.val ∧ i.val ≤ 10 ∧ j.val = 6 + (i.val - 5) % 5) ∨
    (1 ≤ i.val ∧ i.val ≤ 5 ∧ (j.val = i.val + 5 ∨ j.val = 6 + (i.val + 3) % 5))

/-- Computable decidability of adjacency for `icosahedronGraph`. -/
instance instDecidableRelIcosahedronGraphAdj : DecidableRel icosahedronGraph.Adj := fun i j => by
  unfold icosahedronGraph SimpleGraph.fromRel
  infer_instance

private lemma thomassen_glueTri {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {vᵢ vⱼ : V} {rest₂ : List V}
    (v₀ v₁ v₂ vout : V) (rest : List V)
    (h₂ : IsThomassenReducible G (W.erase vout) (vᵢ :: vⱼ :: rest₂))
    (h : v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      (v₀ :: v₁ :: rest).Nodup ∧ ({v₀, v₁, v₂} : Finset V) ∪ W.erase vout = W ∧
      ({v₀, v₁, v₂} : Finset V) ∩ W.erase vout = {vᵢ, vⱼ} ∧ G.Adj vᵢ vⱼ ∧
      (∀ u ∈ ({v₀, v₁, v₂} : Finset V) \ {vᵢ, vⱼ}, ∀ w ∈ (W.erase vout) \ {vᵢ, vⱼ}, ¬ G.Adj u w) ∧
      v₂ ∈ rest ∧ (∀ x ∈ rest₂, x ∈ rest) ∧
      (∀ x ∈ W.erase vout, x ∉ (vᵢ :: vⱼ :: rest₂) → x ∈ W ∧ x ∉ (v₀ :: v₁ :: rest)) := by
      repeat first | refine ⟨by decide, ?_⟩ | decide) :
    IsThomassenReducible G W (v₀ :: v₁ :: rest) := by
  rcases h with ⟨h₀₁, h₀₂, h₁₂, hnodup, hunion, hinter, hadj, hsep, hv₂, hC₂, hI₂⟩
  exact IsThomassenReducible.chordGlue (IsThomassenReducible.triangle v₀ v₁ v₂ h₀₁ h₀₂ h₁₂) h₂
    hnodup hunion hinter hadj hsep (fun _ hx => List.mem_singleton.1 hx ▸ hv₂)
    (fun x hx hnot => by simp_all) hC₂ hI₂

private lemma thomassen_delVert {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {v₀ v₁ : V} (v : V) (tail U : List V)
    (hsub : IsThomassenReducible G (W.erase v) (v₀ :: v₁ :: tail ++ U.reverse))
    (h : v ∈ W ∧ (v₀ :: v₁ :: tail ++ [v]).Nodup ∧
      U.Nodup ∧ (∀ u ∈ U, u ∈ W.erase v) ∧ (∀ u ∈ U, u ∉ (v₀ :: v₁ :: tail ++ [v])) ∧
      (∀ w ∈ W.erase v, G.Adj v w →
        w = v₀ ∨ w = (v₁ :: tail).getLast (List.cons_ne_nil v₁ tail) ∨ w ∈ U) := by
      repeat first | refine ⟨by decide, ?_⟩ | decide) :
    IsThomassenReducible G W (v₀ :: v₁ :: tail ++ [v]) := by
  rcases h with ⟨hv, hC, hU, hUsub, hUdisj, hNbh⟩
  rw [← Finset.insert_erase hv]
  exact IsThomassenReducible.vertexDelete hsub (Finset.notMem_erase v W) hC hU hUsub hUdisj hNbh

private lemma thomassen_tri {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    (v₀ v₁ v₂ : V) (h : ({v₀, v₁, v₂} : Finset V) = W ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ := by
      repeat first | refine ⟨by decide, ?_⟩ | decide) :
    IsThomassenReducible G W [v₀, v₁, v₂] :=
  h.1 ▸ IsThomassenReducible.triangle v₀ v₁ v₂ h.2.1 h.2.2.1 h.2.2.2

/-- Concrete `5`-choosability witnesses for four specific graphs and families, not a general
planar `5`-choosability theorem: the `4`-regular octahedron and `5`-regular icosahedron via
explicit `IsThomassenReducible` derivations (after `[Thomassen1994]`), wheels `W_n` (`3 ≤ n`)
directly from their `3`-degeneracy (`4`-choosability), and `K_{2, m}` directly from its
`3`-choosability. Planarity is not defined or used here (#13864). -/
theorem wheel_completeBipartite_octahedron_icosahedron_choosable :
    (∀ n : ℕ, 3 ≤ n → IsChoosable (wheelGraph n) 5) ∧
    (∀ m : ℕ, IsChoosable (completeBipartiteGraph (Fin 2) (Fin m)) 5) ∧
    IsChoosable octahedronGraph 5 ∧
    ((∀ v : Fin 12, icosahedronGraph.degree v = 5) ∧ IsChoosable icosahedronGraph 5) := by
  refine ⟨fun n hn => ?_, fun m => ?_, ?_, by decide, ?_⟩
  · classical
    have : NeZero n := ⟨by omega⟩
    have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    refine (isChoosable_of_degenerate (wheelGraph n) (Option.elim · 0 (·.val + 1))
      (fun | none, none, _ => rfl | some _, some _, h => congrArg some (Fin.ext (Nat.succ.inj h)))
      (d := 3) fun
        | none => by simp
        | some i => (Finset.card_le_card (t := {none, some (i - 1), some (i + 1)}) fun
            | none, _ => by simp
            | some j, hu => by
              have hj : j = i - 1 ∨ j = i + 1 :=
                ((SimpleGraph.cycleGraph_adj').1 (Finset.mem_filter.1 hu).2.1).imp
                  (fun h => eq_sub_of_add_eq' (eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))).symm)
                  (fun h => by simpa [add_comm] using eq_add_of_sub_eq (Fin.ext (h.trans h1.symm)))
              grind).trans Finset.card_le_three).mono fun _ => by decide
  · by_cases hm : 4 ≤ m
    · exact (bipCompleteGraph_two_four_and_three_three_exact.1 m hm).1.mono fun _ => by decide
    · exact ((bipCompleteGraph_isChoosable_iff_lt_pow 2 m).2.2 (by omega)).mono fun _ => by decide
  · exact (isChoosable_five_and_boundary_three_of_isThomassenReducible le_rfl (show
      IsThomassenReducible octahedronGraph Finset.univ [0, 1, 2] from
      thomassen_delVert 2 [] [4, 3] (thomassen_delVert 4 [3] [5]
        (thomassen_glueTri 0 1 5 0 [3, 5] (thomassen_tri 1 5 3))))).1
  · exact (isChoosable_five_and_boundary_three_of_isThomassenReducible le_rfl (show
      IsThomassenReducible icosahedronGraph Finset.univ [0, 1, 2] from
      thomassen_delVert 2 [] [3, 7, 6] (thomassen_delVert 3 [6, 7] [4, 8]
        (thomassen_delVert 4 [6, 7, 8] [5, 9] (thomassen_glueTri 0 1 5 0 [6, 7, 8, 9, 5]
          (thomassen_delVert 6 [9, 8, 7] [10, 11] (thomassen_glueTri 1 5 10 1 [9, 8, 7, 11, 10]
            (thomassen_glueTri 5 10 9 5 [11, 7, 8, 9] (thomassen_glueTri 9 10 11 10 [11, 7, 8]
              (thomassen_glueTri 9 11 8 9 [7, 8] (thomassen_tri 11 8 7))))))))))).1

end Cslib.Combinatorics.Choosability
