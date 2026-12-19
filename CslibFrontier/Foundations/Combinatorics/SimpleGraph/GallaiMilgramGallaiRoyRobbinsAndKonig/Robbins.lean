/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiRoy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Finset.Powerset

/-!
# Robbins's Strong Orientation Theorem

Proves H. E. Robbins's (1939) theorem (`robbins_strong_orientation_iff`): a finite simple graph
admits a strongly connected orientation iff it is connected (or empty) and bridgeless, using
ear augmentation along a `SimpleGraph.Walk.IsPath`.

## Main results

* `Cslib.Combinatorics.GallaiMilgramRobbins.robbins_strong_orientation_iff`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.GallaiMilgramRobbins

universe u

/-- Directed edges traversed along a walk `p`. -/
private def WalkDir {V : Type u} {H : SimpleGraph V} : ∀ {u v : V}, H.Walk u v → V → V → Prop
  | _, _, .nil, _, _ => False
  | _, _, .cons (u := u) (v := v) _ p, a, b => (a = u ∧ b = v) ∨ WalkDir p a b

private theorem walkDir_adj {V : Type u} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} {a b : V} (h : WalkDir p a b) : H.Adj a b := by
  induction p with
  | nil => exact False.elim h
  | cons huv _ ih => exact h.elim (fun ⟨rfl, rfl⟩ => huv) ih

private theorem walkDir_mem_support {V : Type u} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} {a b : V} (h : WalkDir p a b) : a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => exact False.elim h
  | cons _ p' ih =>
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ p'.start_mem_support⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h').left, List.mem_cons_of_mem _ (ih h').right⟩

private theorem walkDir_asym {V : Type u} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) {a b : V} (h1 : WalkDir p a b) : ¬ WalkDir p b a := by
  induction p with
  | nil => exact False.elim h1
  | cons huv p' ih =>
    have hu_not : _ ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).left
    intro h2
    rcases h1 with ⟨rfl, rfl⟩ | h1' <;> rcases h2 with ⟨hba, hab⟩ | h2'
    · exact H.ne_of_adj huv hba.symm
    · exact hu_not (walkDir_mem_support h2').right
    · exact hu_not (hba ▸ (walkDir_mem_support h1').right)
    · exact ih hp.of_cons h1' h2'

private theorem walkDir_reach {V : Type u} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) {w : V} (hw : w ∈ p.support) :
    Relation.ReflTransGen (WalkDir p) u w ∧ Relation.ReflTransGen (WalkDir p) w v := by
  induction p generalizing w with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨.refl, .refl⟩
  | cons _ p' ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨.refl, .head (Or.inl ⟨rfl, rfl⟩)
        (Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _ (ih p'.start_mem_support).right)⟩
    · exact ⟨.head (Or.inl ⟨rfl, rfl⟩)
        (Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _ (ih hw').left),
        Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _ (ih hw').right⟩

private theorem exists_ear_walk {V : Type u} {H : SimpleGraph V}
    {S : Finset V} {a b : V} (p : H.Walk a b) (hp : p.IsPath) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ (z : V) (q : H.Walk a z), q.IsPath ∧ z ∈ S ∧
      (∀ w ∈ q.support, w ∈ p.support) ∧ ∀ w ∈ q.support, w ∈ S → w = z := by
  classical
  induction p with
  | nil => exact absurd hb ha
  | @cons u v _ huv p' ih =>
    by_cases hv : v ∈ S
    · refine ⟨v, .cons huv .nil,
        SimpleGraph.Walk.IsPath.cons .nil (by simp [H.ne_of_adj huv]), hv,
        fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ List.mem_cons_self)
          (fun hw' => List.mem_cons_of_mem _ (List.mem_singleton.mp hw' ▸ p'.start_mem_support)),
        fun w hw hwS => (List.mem_cons.mp hw).elim (fun h => absurd (h ▸ hwS) ha)
          List.mem_singleton.mp⟩
    · obtain ⟨z, q, hq, hzS, hqsub, hqout⟩ := ih hp.of_cons hv hb
      have hu_not : u ∉ q.support := fun hu =>
        (List.nodup_cons.mp hp.support_nodup).left (hqsub u hu)
      exact ⟨z, .cons huv q, SimpleGraph.Walk.IsPath.cons hq hu_not, hzS,
        fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ List.mem_cons_self)
          (fun hw' => List.mem_cons_of_mem _ (hqsub w hw')),
        fun w hw hwS => (List.mem_cons.mp hw).elim (fun h => absurd (h ▸ hwS) ha)
          (fun hw' => hqout w hw' hwS)⟩

/-- A strongly connected orientation of the induced subgraph of `G` on `S`. -/
private def IsStrongOrientedSub {V : Type u} (G : SimpleGraph V) (S : Finset V)
    (D : V → V → Prop) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, (G.Adj x y ↔ D x y ∨ D y x) ∧ ¬ (D x y ∧ D y x)) ∧
    ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D a b) x y

private theorem complete_sub_orientation {V : Type u} [Finite V] {G : SimpleGraph V}
    {base : V → V → Prop} (hadj : ∀ a b, base a b → G.Adj a b)
    (hasym : ∀ a b, base a b → ¬ base b a) :
    ∃ D : V → V → Prop, IsGraphOrientation G D ∧ ∀ a b, base a b → D a b := by
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨enum⟩ := Fintype.truncEquivFin V
  let D (a b : V) : Prop := base a b ∨ (G.Adj a b ∧ ¬ base a b ∧ ¬ base b a ∧ enum a < enum b)
  refine ⟨D, ⟨fun a b => ⟨fun hab => ?_, ?_⟩, ?_⟩, fun _ _ => Or.inl⟩
  · by_cases h1 : base a b
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : base b a
      · exact Or.inr (Or.inl h2)
      · rcases lt_or_gt_of_ne (fun h => G.ne_of_adj hab (enum.injective h)) with hlt | hgt
        · exact Or.inl (Or.inr ⟨hab, h1, h2, hlt⟩)
        · exact Or.inr (Or.inr ⟨hab.symm, h2, h1, hgt⟩)
  · rintro ((h | ⟨hab, _⟩) | (h | ⟨hba, _⟩))
    · exact hadj a b h
    · exact hab
    · exact (hadj b a h).symm
    · exact hba.symm
  · rintro a b ⟨h1 | ⟨_, _, hnb1, hlt1⟩, h2 | ⟨_, _, hnb2, hlt2⟩⟩
    · exact hasym a b h1 h2
    · exact hnb2 h1
    · exact hnb1 h2
    · exact lt_asymm hlt1 hlt2

private theorem extend_strong_orientation {V : Type u} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {DS : V → V → Prop}
    (hDS : IsStrongOrientedSub G S DS) {x y z : V} (hxS : x ∈ S) (hyS : y ∉ S) (hxy : G.Adj x y)
    (q : (G.deleteEdges {s(x, y)}).Walk y z) (hq : q.IsPath) (hzS : z ∈ S)
    (hqout : ∀ w ∈ q.support, w ∈ S → w = z) :
    ∃ DS', IsStrongOrientedSub G (S ∪ q.support.toFinset) DS' := by
  let S' : Finset V := S ∪ q.support.toFinset
  let earStep (a b : V) : Prop := (a = x ∧ b = y) ∨ WalkDir q a b
  have hear_adj (a b : V) (h : earStep a b) : G.Adj a b :=
    h.elim (fun ⟨rfl, rfl⟩ => hxy)
      (fun hw => (SimpleGraph.deleteEdges_adj.mp (walkDir_adj hw)).left)
  have hear_notS (a b : V) : earStep a b → ¬ (a ∈ S ∧ b ∈ S) := by
    rintro (⟨rfl, rfl⟩ | hw) ⟨haS, hbS⟩
    · exact hyS hbS
    · have ha := hqout a (walkDir_mem_support hw).left haS
      have hb := hqout b (walkDir_mem_support hw).right hbS
      have hadj := hear_adj a b (Or.inr hw)
      rw [ha, hb] at hadj
      exact G.loopless.irrefl z hadj
  have hear_asym (a b : V) (h1 : earStep a b) (h2 : earStep b a) : False := by
    rcases h1 with ⟨rfl, rfl⟩ | h1' <;> rcases h2 with ⟨hbx, hay⟩ | h2'
    · exact hyS (hbx ▸ hxS)
    · exact (SimpleGraph.deleteEdges_adj.mp (walkDir_adj h2')).right Sym2.eq_swap
    · subst hbx
      subst hay
      exact (SimpleGraph.deleteEdges_adj.mp (walkDir_adj h1')).right Sym2.eq_swap
    · exact walkDir_asym hq h1' h2'
  let base (a b : V) : Prop := (a ∈ S ∧ b ∈ S ∧ DS a b) ∨ earStep a b
  obtain ⟨DS', hDS'_or, hbase_sub⟩ := complete_sub_orientation (G := G) (base := base)
    (fun a b h => h.elim (fun ⟨ha, hb, hD⟩ => (hDS.left a ha b hb).left.mpr (Or.inl hD))
      (hear_adj a b))
    (fun a b h1 h2 => by
      rcases h1 with ⟨haS, hbS, h1⟩ | h1 <;> rcases h2 with ⟨hbS', haS', h2⟩ | h2
      · exact (hDS.left a haS b hbS).right ⟨h1, h2⟩
      · exact hear_notS b a h2 ⟨hbS, haS⟩
      · exact hear_notS a b h1 ⟨haS', hbS'⟩
      · exact hear_asym a b h1 h2)
  let step' (a b : V) : Prop := a ∈ S' ∧ b ∈ S' ∧ DS' a b
  have hS_to_S (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : Relation.ReflTransGen step' a b :=
    Relation.ReflTransGen.mono (fun _ _ h =>
      ⟨Finset.mem_union_left _ h.left, Finset.mem_union_left _ h.right.left,
        hbase_sub _ _ (Or.inl h)⟩) a b (hDS.right a ha b hb)
  have hq_to_step' {a b : V} (h : WalkDir q a b) : step' a b :=
    ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (walkDir_mem_support h).left),
      Finset.mem_union_right _ (List.mem_toFinset.mpr (walkDir_mem_support h).right),
      hbase_sub _ _ (Or.inr (Or.inr h))⟩
  have hxy_step' : step' x y :=
    ⟨Finset.mem_union_left _ hxS,
      Finset.mem_union_right _ (List.mem_toFinset.mpr q.start_mem_support),
      hbase_sub _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hfrom_x (w : V) (hw : w ∈ S') : Relation.ReflTransGen step' x w :=
    (Finset.mem_union.mp hw).elim (hS_to_S x hxS w) fun hwm =>
      .head hxy_step' (Relation.ReflTransGen.mono (fun _ _ => hq_to_step') _ _
        (walkDir_reach q (List.mem_toFinset.mp hwm)).left)
  have hto_z (w : V) (hw : w ∈ S') : Relation.ReflTransGen step' w z :=
    (Finset.mem_union.mp hw).elim (fun hwS => hS_to_S w hwS z hzS) fun hwm =>
      Relation.ReflTransGen.mono (fun _ _ => hq_to_step') _ _
        (walkDir_reach q (List.mem_toFinset.mp hwm)).right
  exact ⟨DS', fun a _ b _ => ⟨hDS'_or.left a b, hDS'_or.right a b⟩,
    fun a ha b hb => (hto_z a ha).trans ((hS_to_S z hzS x hxS).trans (hfrom_x b hb))⟩

private theorem exists_boundary_edge {V : Type u} {G : SimpleGraph V}
    {S : Finset V} {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  classical
  induction p with
  | nil => exact absurd ha hb
  | @cons a c _ hac p' ih =>
    by_cases hc : c ∈ S
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hac⟩

private theorem not_isBridge_of_strong_orient {V : Type u} {G : SimpleGraph V} {D : V → V → Prop}
    (hor : IsGraphOrientation G D) (hstrong : ∀ u v : V, Relation.ReflTransGen D u v)
    {a b : V} (hDab : D a b) : ¬ G.IsBridge s(a, b) := by
  intro hbr
  have hdel : ∀ {x : V}, Relation.ReflTransGen D x a → (G.deleteEdges {s(a, b)}).Reachable x a := by
    intro x h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl a
    | @head u v huv _ ih =>
      by_cases hua : u = a
      · subst u
        exact .refl a
      · refine SimpleGraph.Reachable.trans ?_ ih
        refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
          ⟨(hor.left u v).mpr (Or.inl huv), ?_⟩)
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨hua', _⟩ | ⟨hub, hva⟩)
        · exact hua hua'
        · exact hor.right a b ⟨hDab, hub ▸ hva ▸ huv⟩
  exact (G.isBridge_iff.mp hbr) (hdel (hstrong b a)).symm

/-- **Robbins's strong orientation theorem (1939):** a finite simple graph admits a strongly
connected orientation iff it is connected (or empty) and bridgeless. -/
theorem robbins_strong_orientation_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    (∃ D : V → V → Prop, IsGraphOrientation G D ∧ ∀ u v : V, Relation.ReflTransGen D u v) ↔
      (G.Connected ∨ IsEmpty V) ∧ ∀ e : Sym2 V, ¬ G.IsBridge e := by
  have : Fintype V := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨D, hor, hstrong⟩
    have hreach (u v : V) : G.Reachable u v := by
      induction hstrong u v with
      | refl => exact .refl u
      | tail _ hbc ih => exact ih.trans ((hor.left _ _).mpr (Or.inl hbc)).reachable
    refine ⟨?_, fun e he => ?_⟩
    · by_cases hemp : IsEmpty V
      · exact Or.inr hemp
      · rw [not_isEmpty_iff] at hemp
        exact Or.inl ⟨hreach⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases (hor.left u v).mp (he.reachable_iff_adj.mp (hreach u v)) with hDuv | hDvu
      · exact not_isBridge_of_strong_orient hor hstrong hDuv he
      · exact not_isBridge_of_strong_orient hor hstrong hDvu (Sym2.eq_swap ▸ he)
  · rintro ⟨hconn | hemp, hnobridge⟩
    · rcases hconn.nonempty with ⟨v₀⟩
      let Good (S : Finset V) : Prop := v₀ ∈ S ∧ ∃ D, IsStrongOrientedSub G S D
      let Goods := (Finset.univ : Finset V).powerset.filter Good
      have hGoods_ne : Goods.Nonempty := ⟨{v₀}, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_singleton_self v₀,
          fun _ _ => False,
          ⟨fun x hx y hy => by
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
              exact ⟨⟨fun h => absurd h (G.loopless.irrefl v₀),
                fun h => h.elim False.elim False.elim⟩, And.left⟩,
            fun x hx y hy => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩⟩⟩
      obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Goods Finset.card hGoods_ne
      rcases (Finset.mem_filter.mp hS_mem).right with ⟨hv₀S, DS, hDS⟩
      by_cases hSuniv : S = Finset.univ
      · exact ⟨DS, ⟨fun u v => (hDS.left u (hSuniv ▸ Finset.mem_univ u) v
              (hSuniv ▸ Finset.mem_univ v)).left,
            fun u v => (hDS.left u (hSuniv ▸ Finset.mem_univ u) v
              (hSuniv ▸ Finset.mem_univ v)).right⟩,
          fun u v => Relation.ReflTransGen.mono (fun _ _ h => h.right.right) u v
            (hDS.right u (hSuniv ▸ Finset.mem_univ u) v (hSuniv ▸ Finset.mem_univ v))⟩
      · exfalso
        obtain ⟨u_out, hu_out⟩ : ∃ u : V, u ∉ S :=
          by_contra fun hall => hSuniv (Finset.eq_univ_iff_forall.mpr (by simpa using hall))
        obtain ⟨w⟩ := hconn v₀ u_out
        obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_boundary_edge w hv₀S hu_out
        obtain ⟨q_walk⟩ := (SimpleGraph.isBridge_iff.not.mp (hnobridge s(x, y)) |> not_not.mp).symm
        obtain ⟨z, q, hq, hzS, _, hqout⟩ :=
          exists_ear_walk q_walk.toPath.val q_walk.toPath.property hyS hxS
        obtain ⟨DS', hDS'⟩ := extend_strong_orientation hDS hxS hyS hxy q hq hzS hqout
        have hle := hS_max (S ∪ q.support.toFinset) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_union_left _ hv₀S, DS', hDS'⟩)
        have hlt : S.card < (S ∪ q.support.toFinset).card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => hyS
            (heq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr q.start_mem_support))⟩)
        omega
    · exact ⟨fun _ _ => False, ⟨fun u => hemp.elim u, fun u => hemp.elim u⟩, fun u => hemp.elim u⟩

end Cslib.Combinatorics.GallaiMilgramRobbins
