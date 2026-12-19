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

private def IsThomassenColoring {V : Type u} (G : SimpleGraph V) (W : Finset V) (a b : V)
    (L : V → Finset ℕ) (c₀ c₁ : ℕ) (c : V → ℕ) : Prop :=
  c a = c₀ ∧ c b = c₁ ∧ (∀ w ∈ W, c w ∈ L w) ∧ ∀ u ∈ W, ∀ w ∈ W, G.Adj u w → c u ≠ c w

private lemma isThomassenReducible_head_mem {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {v₀ v₁ : V} {rest : List V}
    (hNT : IsThomassenReducible G W (v₀ :: v₁ :: rest)) : v₀ ∈ W ∧ v₁ ∈ W := by
  generalize hC : (v₀ :: v₁ :: rest) = C at hNT
  induction hNT generalizing v₀ v₁ rest with
  | triangle _ _ _ _ _ _ =>
    cases hC
    exact ⟨by simp, by simp⟩
  | chordGlue _ _ _ hW_union _ _ _ _ _ _ _ ih₁ _ =>
    cases hC
    have ⟨h0, h1⟩ := ih₁ rfl
    rw [← hW_union]
    exact ⟨Finset.mem_union_left _ h0, Finset.mem_union_left _ h1⟩
  | vertexDelete _ _ _ _ _ _ _ ih =>
    cases hC
    have ⟨h0, h1⟩ := ih rfl
    exact ⟨Finset.mem_insert_of_mem h0, Finset.mem_insert_of_mem h1⟩

private lemma isThomassenReducible_exists_cons_cons {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {C : List V} (hNT : IsThomassenReducible G W C) :
    ∃ v₀ v₁ : V, ∃ rest : List V, C = v₀ :: v₁ :: rest ∧ v₀ ≠ v₁ := by
  cases hNT with
  | triangle v₀ v₁ v₂ h₀₁ _ _ => exact ⟨v₀, v₁, [v₂], rfl, h₀₁⟩
  | chordGlue _ _ hC_nodup _ _ _ _ _ _ _ _ =>
    exact ⟨_, _, _, rfl, fun h => (List.nodup_cons.1 hC_nodup).left (h ▸ List.mem_cons_self)⟩
  | vertexDelete _ _ hC_nodup _ _ _ _ =>
    exact ⟨_, _, _, rfl, fun h => (List.nodup_cons.1 hC_nodup).left (h ▸ List.mem_cons_self)⟩

private lemma card_erase_two_ge {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) :
    s.card - 2 ≤ ((s.erase a).erase b).card := by
  have h1 := Finset.pred_card_le_card_erase (s := s) (a := a)
  have h2 := Finset.pred_card_le_card_erase (s := s.erase a) (a := b)
  omega

private lemma exists_mem_erase_two {α : Type*} {s : Finset α}
    (hs : 3 ≤ s.card) (a b : α) : ∃ x ∈ s, x ≠ a ∧ x ≠ b := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < ((s.erase a).erase b).card by
    have := card_erase_two_ge s a b
    omega)
  have ⟨hxb, hx'⟩ := Finset.mem_erase.1 hx
  have ⟨hxa, hxs⟩ := Finset.mem_erase.1 hx'
  exact ⟨x, hxs, hxa, hxb⟩

private lemma thomassen_triangle_step {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {L : V → Finset ℕ} {c₀ c₁ : ℕ} (hne : c₀ ≠ c₁) (hc₀ : c₀ ∈ L a) (hc₁ : c₁ ∈ L b)
    (h3 : 3 ≤ (L d).card) :
    ∃ c : V → ℕ, IsThomassenColoring G {a, b, d} a b L c₀ c₁ c := by
  obtain ⟨c₂, hc₂_mem, hc₂_ne0, hc₂_ne1⟩ := exists_mem_erase_two h3 c₀ c₁
  let c : V → ℕ := fun x => if x = a then c₀ else if x = b then c₁ else c₂
  refine ⟨c, by simp [c], by simp [c, hab.symm], fun w hw => ?_, fun u hu w hw huw => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [c, hab.symm, had.symm, hbd.symm, hc₀, hc₁, hc₂_mem]
  · have hne_uw : u ≠ w := G.ne_of_adj huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne_uw
      | simp [c, hab.symm, had.symm, hbd.symm, hne, hne.symm, hc₂_ne0, hc₂_ne0.symm,
          hc₂_ne1, hc₂_ne1.symm]

private lemma thomassen_chordGlue_step {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W W₁ W₂ : Finset V} {a b vi vj : V} {L : V → Finset ℕ} {c₀ c₁ : ℕ}
    (ha1 : a ∈ W₁) (hb1 : b ∈ W₁) (hW_union : W₁ ∪ W₂ = W) (hW_inter : W₁ ∩ W₂ = {vi, vj})
    (hsep : ∀ u ∈ W₁ \ {vi, vj}, ∀ w ∈ W₂ \ {vi, vj}, ¬ G.Adj u w) {cf1 cf2 : V → ℕ}
    (hcf1 : IsThomassenColoring G W₁ a b L c₀ c₁ cf1)
    (hcf2 : IsThomassenColoring G W₂ vi vj L (cf1 vi) (cf1 vj) cf2) :
    ∃ c : V → ℕ, IsThomassenColoring G W a b L c₀ c₁ c := by
  let c : V → ℕ := fun x => if x ∈ W₁ then cf1 x else cf2 x
  have hc_on2 (x) (hx2 : x ∈ W₂) : c x = cf2 x := by
    dsimp only [c]
    split_ifs with hx1
    · have hxint : x ∈ ({vi, vj} : Finset V) := hW_inter ▸ Finset.mem_inter.2 ⟨hx1, hx2⟩
      rcases Finset.mem_insert.1 hxint with rfl | hxj
      · exact hcf2.left.symm
      · rw [Finset.mem_singleton.1 hxj]
        exact hcf2.right.left.symm
    · rfl
  refine ⟨c, by simp [c, ha1, hcf1.left], by simp [c, hb1, hcf1.right.left], fun w hw => ?_,
    fun u hu w hw huw => ?_⟩
  · rcases Finset.mem_union.1 (hW_union.symm ▸ hw) with hw1 | hw2
    · simp [c, hw1, hcf1.right.right.left w hw1]
    · rw [hc_on2 w hw2]
      exact hcf2.right.right.left w hw2
  · rw [← hW_union] at hu hw
    have hmem_W2 {x y : V} (hx1 : x ∈ W₁) (hy2 : y ∈ W₂) (hy1 : y ∉ W₁) (hxy : G.Adj x y) :
        x ∈ W₂ := by_contra fun hx2 =>
      hsep x (Finset.mem_sdiff.2 ⟨hx1, fun h =>
          hx2 (Finset.mem_inter.1 (hW_inter.symm ▸ h)).right⟩)
        y (Finset.mem_sdiff.2 ⟨hy2, fun h =>
          hy1 (Finset.mem_inter.1 (hW_inter.symm ▸ h)).left⟩) hxy
    by_cases hboth : u ∈ W₁ ∧ w ∈ W₁
    · simpa [c, hboth.left, hboth.right] using hcf1.right.right.right u hboth.left w hboth.right huw
    · have ⟨hu2, hw2⟩ : u ∈ W₂ ∧ w ∈ W₂ := by
        by_cases hu1 : u ∈ W₁
        · have hw1 : w ∉ W₁ := fun h => hboth ⟨hu1, h⟩
          have hw2 : w ∈ W₂ := (Finset.mem_union.1 hw).resolve_left hw1
          exact ⟨hmem_W2 hu1 hw2 hw1 huw, hw2⟩
        · have hu2 : u ∈ W₂ := (Finset.mem_union.1 hu).resolve_left hu1
          by_cases hw1 : w ∈ W₁
          · exact ⟨hu2, hmem_W2 hw1 hu2 hu1 huw.symm⟩
          · exact ⟨hu2, (Finset.mem_union.1 hw).resolve_left hw1⟩
      rw [hc_on2 u hu2, hc_on2 w hw2]
      exact hcf2.right.right.right u hu2 w hw2 huw

private lemma thomassen_vertexDelete_lists {V : Type u} [DecidableEq V]
    {W' : Finset V} {a b v : V} {tail U : List V} {L : V → Finset ℕ} {c₀ c₁ ca cb : ℕ}
    (hv_notMem : v ∉ W') (hU_sub : ∀ u ∈ U, u ∈ W')
    (hU_disj : ∀ u ∈ U, u ∉ (a :: b :: tail ++ [v]))
    (hc₀ : c₀ ∈ L a) (hc₁ : c₁ ∈ L b)
    (hOuter : ∀ x ∈ tail ++ [v], 3 ≤ (L x).card)
    (hInner : ∀ u ∈ insert v W', u ∉ (a :: b :: tail ++ [v]) → 5 ≤ (L u).card) :
    let L' : V → Finset ℕ := fun x => if x ∈ U then ((L x).erase ca).erase cb else L x
    c₀ ∈ L' a ∧ c₁ ∈ L' b ∧ (∀ x ∈ tail ++ U.reverse, 3 ≤ (L' x).card) ∧
      ∀ u ∈ W', u ∉ a :: b :: tail ++ U.reverse → 5 ≤ (L' u).card := by
  intro L'
  have ha_notU : a ∉ U := fun h => hU_disj a h List.mem_cons_self
  have hb_notU : b ∉ U := fun h => hU_disj b h (List.mem_cons_of_mem a List.mem_cons_self)
  refine ⟨by simpa [L', ha_notU] using hc₀, by simpa [L', hb_notU] using hc₁, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hxtail | hxUrev
    · have hxnotU : x ∉ U := fun h =>
        hU_disj x h (List.mem_cons_of_mem a (List.mem_cons_of_mem b
          (List.mem_append.2 (Or.inl hxtail))))
      simpa [L', hxnotU] using hOuter x (List.mem_append.2 (Or.inl hxtail))
    · have hxU : x ∈ U := List.mem_reverse.1 hxUrev
      have hx5 := hInner x (Finset.mem_insert_of_mem (hU_sub x hxU)) (hU_disj x hxU)
      have := card_erase_two_ge (L x) ca cb
      simp only [L', hxU, ↓reduceIte]
      omega
  · intro u huW' huC'
    have hunotU : u ∉ U := fun huU =>
      huC' (by simp [huU])
    have hune_v : u ≠ v := fun hEq => hv_notMem (hEq ▸ huW')
    have hunotC : u ∉ a :: b :: tail ++ [v] := fun hmem => by
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl | htail | rfl
      · exact huC' List.mem_cons_self
      · exact huC' (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact huC' (by simp [htail])
      · exact hune_v rfl
    simpa [L', hunotU] using hInner u (Finset.mem_insert_of_mem huW') hunotC

private lemma thomassen_vertexDelete_extend {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W' : Finset V} {a b v : V} {tail U : List V} {L : V → Finset ℕ} {c₀ c₁ ca cb : ℕ}
    (hv_notMem : v ∉ W') (hC_nodup : (a :: b :: tail ++ [v]).Nodup)
    (hNbh : ∀ w ∈ W', G.Adj v w →
      w = a ∨ w = (b :: tail).getLast (List.cons_ne_nil b tail) ∨ w ∈ U)
    (hca_ne0 : ca ≠ c₀) (hca_mem : ca ∈ L v)
    (hcb_ne0 : cb ≠ c₀) (hcb_ne_a : cb ≠ ca) (hcb_mem : cb ∈ L v) {c' : V → ℕ}
    (hc' : IsThomassenColoring G W' a b
      (fun x => if x ∈ U then ((L x).erase ca).erase cb else L x) c₀ c₁ c') :
    ∃ c : V → ℕ, IsThomassenColoring G (insert v W') a b L c₀ c₁ c := by
  let wlast : V := (b :: tail).getLast (List.cons_ne_nil b tail)
  let cv : ℕ := if c' wlast = ca then cb else ca
  let c : V → ℕ := Function.update c' v cv
  have ha_ne_v : a ≠ v := fun h => (List.nodup_cons.1 hC_nodup).left (by simp [h])
  have hb_ne_v : b ≠ v := fun h => (List.nodup_cons.1 (List.nodup_cons.1 hC_nodup).right).left
    (by simp [h])
  have hcv_mem : cv ∈ L v := by
    dsimp only [cv]
    split_ifs <;> assumption
  have hcv_ne (w) (hwW' : w ∈ W') (hvw : G.Adj v w) : cv ≠ c' w := by
    rcases hNbh w hwW' hvw with rfl | rfl | hwU
    · rw [hc'.left]
      dsimp only [cv]
      split_ifs <;> assumption
    · dsimp only [cv, wlast]
      split_ifs with h
      · exact h ▸ hcb_ne_a
      · exact Ne.symm h
    · have hcw := hc'.right.right.left w hwW'
      simp only [hwU, ↓reduceIte, Finset.mem_erase] at hcw
      dsimp only [cv]
      split_ifs
      · exact hcw.left.symm
      · exact hcw.right.left.symm
  refine ⟨c, by simp [c, ha_ne_v, hc'.left], by simp [c, hb_ne_v, hc'.right.left],
    fun w hw => ?_, fun u hu w hw huw => ?_⟩
  · rcases Finset.mem_insert.1 hw with rfl | hwW'
    · simpa [c] using hcv_mem
    · have hw_ne : w ≠ v := fun h => hv_notMem (h ▸ hwW')
      have hcw := hc'.right.right.left w hwW'
      simp only [c, Function.update_of_ne hw_ne]
      dsimp only at hcw
      split_ifs at hcw
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcw)
      · exact hcw
  · by_cases huv : u = v <;> by_cases hwv : w = v
    · rw [huv, hwv] at huw
      exact absurd huw (G.loopless.irrefl v)
    · subst huv
      have hwW' : w ∈ W' := (Finset.mem_insert.1 hw).resolve_left hwv
      simpa [c, hwv] using hcv_ne w hwW' huw
    · subst hwv
      have huW' : u ∈ W' := (Finset.mem_insert.1 hu).resolve_left huv
      simpa [c, huv] using (hcv_ne u huW' huw.symm).symm
    · have huW' : u ∈ W' := (Finset.mem_insert.1 hu).resolve_left huv
      have hwW' : w ∈ W' := (Finset.mem_insert.1 hw).resolve_left hwv
      simpa [c, huv, hwv] using hc'.right.right.right u huW' w hwW' huw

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
  generalize hC : (v₀ :: v₁ :: rest) = C at hNT
  induction hNT generalizing v₀ v₁ rest L c₀ c₁ with
  | triangle a b d hab had hbd =>
    cases hC
    exact thomassen_triangle_step hab had hbd hne hc₀ hc₁ (hOuter d List.mem_cons_self)
  | @chordGlue W W₁ W₂ a b vi vj rest' rest₁ rest₂ h₁ _ _ hW_union hW_inter hadj hsep
      hC₁ hI₁ hC₂ hI₂ ih₁ ih₂ =>
    cases hC
    obtain ⟨cf1, hcf1⟩ := ih₁ L hne hc₀ hc₁ (fun v hv => hOuter v (hC₁ v hv))
      (fun u hu1 huC1 => hInner u (hI₁ u hu1 huC1).left (hI₁ u hu1 huC1).right) rfl
    have hvi1 : vi ∈ W₁ :=
      (Finset.mem_inter.1 (hW_inter.symm ▸ Finset.mem_insert_self vi {vj})).left
    have hvj1 : vj ∈ W₁ := (Finset.mem_inter.1
      (hW_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self vj))).left
    obtain ⟨cf2, hcf2⟩ := ih₂ L (hcf1.right.right.right vi hvi1 vj hvj1 hadj)
      (hcf1.right.right.left vi hvi1) (hcf1.right.right.left vj hvj1)
      (fun v hv => hOuter v (hC₂ v hv))
      (fun u hu2 huC2 => hInner u (hI₂ u hu2 huC2).left (hI₂ u hu2 huC2).right) rfl
    have ⟨ha1, hb1⟩ := isThomassenReducible_head_mem h₁
    exact thomassen_chordGlue_step ha1 hb1 hW_union hW_inter hsep hcf1 hcf2
  | @vertexDelete W' a b v tail U _ hv_notMem hC_nodup _ hU_sub hU_disj hNbh ih =>
    cases hC
    have hLv3 : 3 ≤ (L v).card := hOuter v (List.mem_append.2 (Or.inr List.mem_cons_self))
    obtain ⟨ca, hca_mem, hca_ne0, _⟩ := exists_mem_erase_two hLv3 c₀ c₀
    obtain ⟨cb, hcb_mem, hcb_ne0, hcb_ne_a⟩ := exists_mem_erase_two hLv3 c₀ ca
    have ⟨hc₀', hc₁', hOuter', hInner'⟩ :=
      thomassen_vertexDelete_lists (ca := ca) (cb := cb) hv_notMem hU_sub hU_disj
        hc₀ hc₁ hOuter hInner
    obtain ⟨c', hc'⟩ := ih _ hne hc₀' hc₁' hOuter' hInner' rfl
    exact thomassen_vertexDelete_extend hv_notMem hC_nodup hNbh
      hca_ne0 hca_mem hcb_ne0 hcb_ne_a hcb_mem hc'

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
  obtain ⟨v₀, v₁, rest, rfl, _⟩ := isThomassenReducible_exists_cons_cons hNT
  have hfrom {k : ℕ} (hk : 3 ≤ k)
      (hIn : ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) →
        ∀ u ∈ (Finset.univ : Finset V), u ∉ v₀ :: v₁ :: rest → 5 ≤ (L u).card) :
      IsChoosable G k := fun L hL => by
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.1
      (lt_of_lt_of_le (show 0 < k by omega) (hL v₀))
    obtain ⟨c₁, hc₁, hc₁_ne, _⟩ := exists_mem_erase_two (hk.trans (hL v₁)) c₀ c₀
    obtain ⟨c, _, _, hcmem, hcadj⟩ := thomassen_reducible_list_colorable hNT L hc₁_ne.symm hc₀ hc₁
      (fun v _ => hk.trans (hL v)) (hIn L hL)
    exact ⟨c, fun v => hcmem v (Finset.mem_univ v),
      fun u v huv => hcadj u (Finset.mem_univ u) v (Finset.mem_univ v) (hle huv)⟩
  exact ⟨hfrom (by omega) fun _ hL u _ _ => hL u,
    fun hAll => hfrom le_rfl fun _ _ u _ huC => absurd (hAll u) huC⟩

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

private lemma wheelGraph_isChoosable_five (n : ℕ) (hn : 3 ≤ n) :
    IsChoosable (wheelGraph n) 5 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  let rank : Option (Fin n) → ℕ | none => 0 | some i => i.val + 1
  have hInj : Function.Injective rank
    | none, none, _ => rfl
    | some _, some _, h => congrArg some (Fin.ext (Nat.succ.inj h))
  refine (isChoosable_of_degenerate (wheelGraph n) rank hInj (d := 3) fun v => ?_).mono
    fun _ => by decide
  rcases v with _ | i
  · simp [rank]
  · have hsub : (Finset.univ.filter fun u : Option (Fin n) =>
        (wheelGraph n).Adj (some i) u ∧ rank u < rank (some i)) ⊆
        {none, some (i - 1), some (i + 1)} := fun u hu => by
      rcases u with _ | j
      · simp
      · have hadj := (SimpleGraph.cycleGraph_adj').1 (Finset.mem_filter.1 hu).right.left
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Option.some.injEq]
        rcases hadj with h | h
        · exact Or.inl (eq_sub_of_add_eq' (eq_add_of_sub_eq (Fin.ext (h.trans h1val.symm))).symm)
        · exact Or.inr (by simpa [add_comm] using eq_add_of_sub_eq (Fin.ext (h.trans h1val.symm)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_three

private lemma thomassen_glueTri {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W W₂ : Finset V} {vᵢ vⱼ : V} {rest₂ : List V}
    (v₀ v₁ v₂ : V) (rest : List V)
    (h₂ : IsThomassenReducible G W₂ (vᵢ :: vⱼ :: rest₂))
    (h : v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      (v₀ :: v₁ :: rest).Nodup ∧ ({v₀, v₁, v₂} : Finset V) ∪ W₂ = W ∧
      ({v₀, v₁, v₂} : Finset V) ∩ W₂ = {vᵢ, vⱼ} ∧ G.Adj vᵢ vⱼ ∧
      (∀ u ∈ ({v₀, v₁, v₂} : Finset V) \ {vᵢ, vⱼ}, ∀ w ∈ W₂ \ {vᵢ, vⱼ}, ¬ G.Adj u w) ∧
      v₂ ∈ rest ∧ (∀ x ∈ rest₂, x ∈ rest) ∧
      (∀ x ∈ W₂, x ∉ (vᵢ :: vⱼ :: rest₂) → x ∈ W ∧ x ∉ (v₀ :: v₁ :: rest)) := by
      repeat first | refine ⟨by decide, ?_⟩ | decide) :
    IsThomassenReducible G W (v₀ :: v₁ :: rest) := by
  rcases h with ⟨h₀₁, h₀₂, h₁₂, hnodup, hunion, hinter, hadj, hsep, hv₂, hC₂, hI₂⟩
  exact IsThomassenReducible.chordGlue (IsThomassenReducible.triangle v₀ v₁ v₂ h₀₁ h₀₂ h₁₂) h₂
    hnodup hunion hinter hadj hsep (fun _ hx => List.mem_singleton.1 hx ▸ hv₂)
    (fun x hx hnot => by simp_all) hC₂ hI₂

private lemma thomassen_delVert {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W W' : Finset V} {v₀ v₁ : V} (v : V) (tail U : List V)
    (hsub : IsThomassenReducible G W' (v₀ :: v₁ :: tail ++ U.reverse))
    (h : insert v W' = W ∧ v ∉ W' ∧ (v₀ :: v₁ :: tail ++ [v]).Nodup ∧
      U.Nodup ∧ (∀ u ∈ U, u ∈ W') ∧ (∀ u ∈ U, u ∉ (v₀ :: v₁ :: tail ++ [v])) ∧
      (∀ w ∈ W', G.Adj v w →
        w = v₀ ∨ w = (v₁ :: tail).getLast (List.cons_ne_nil v₁ tail) ∨ w ∈ U) := by
      repeat first | refine ⟨by decide, ?_⟩ | decide) :
    IsThomassenReducible G W (v₀ :: v₁ :: tail ++ [v]) := by
  rcases h with ⟨hW, hv, hC, hU, hUsub, hUdisj, hNbh⟩
  rw [← hW]
  exact IsThomassenReducible.vertexDelete hsub hv hC hU hUsub hUdisj hNbh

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
  refine ⟨wheelGraph_isChoosable_five, fun m => ?_, ?_, by decide, ?_⟩
  · by_cases hm : 4 ≤ m
    · exact (bipCompleteGraph_two_four_and_three_three_exact.left m hm).left.mono fun _ => by decide
    · exact ((bipCompleteGraph_isChoosable_iff_lt_pow 2 m).right.2 (by omega)).mono
        fun _ => by decide
  · exact (isChoosable_five_and_boundary_three_of_isThomassenReducible le_rfl (show
      IsThomassenReducible octahedronGraph Finset.univ [0, 1, 2] from
      thomassen_delVert (2 : Fin 6) [] [4, 3]
        (thomassen_delVert (W := ({0, 1, 3, 4, 5} : Finset (Fin 6))) 4 [3] [5]
          (thomassen_glueTri (W := ({0, 1, 3, 5} : Finset (Fin 6))) 0 1 5 [3, 5]
            (IsThomassenReducible.triangle (1 : Fin 6) 5 3
              (by decide) (by decide) (by decide)))))).left
  · exact (isChoosable_five_and_boundary_three_of_isThomassenReducible le_rfl (show
      IsThomassenReducible icosahedronGraph Finset.univ [0, 1, 2] from
      thomassen_delVert (2 : Fin 12) [] [3, 7, 6]
        (thomassen_delVert (W := ({0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
          3 [6, 7] [4, 8]
          (thomassen_delVert (W := ({0, 1, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
            4 [6, 7, 8] [5, 9]
            (thomassen_glueTri (W := ({0, 1, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
              0 1 5 [6, 7, 8, 9, 5]
              (thomassen_delVert (W := ({1, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
                6 [9, 8, 7] [10, 11]
                (thomassen_glueTri (W := ({1, 5, 7, 8, 9, 10, 11} : Finset (Fin 12)))
                  1 5 10 [9, 8, 7, 11, 10]
                  (thomassen_glueTri (W := ({5, 7, 8, 9, 10, 11} : Finset (Fin 12)))
                    5 10 9 [11, 7, 8, 9]
                    (thomassen_glueTri (W := ({7, 8, 9, 10, 11} : Finset (Fin 12)))
                      9 10 11 [11, 7, 8]
                      (thomassen_glueTri (W := ({7, 8, 9, 11} : Finset (Fin 12)))
                        9 11 8 [7, 8]
                        (IsThomassenReducible.triangle (11 : Fin 12) 8 7
                          (by decide) (by decide) (by decide)))))))))))).left

end Cslib.Combinatorics.Choosability
