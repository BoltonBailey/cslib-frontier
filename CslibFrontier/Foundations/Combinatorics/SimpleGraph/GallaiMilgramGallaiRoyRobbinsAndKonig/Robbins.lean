/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiRoy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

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
    {p : H.Walk u v} {a b : V} : WalkDir p a b → H.Adj a b :=
  match p with
  | .nil => False.elim
  | .cons huv _ => fun h => h.elim (fun ⟨rfl, rfl⟩ => huv) walkDir_adj

private theorem walkDir_mem_support {V : Type u} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} {a b : V} (h : WalkDir p a b) : a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => exact h.elim
  | cons _ p' ih =>
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ p'.start_mem_support⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h').1, List.mem_cons_of_mem _ (ih h').2⟩

private theorem walkDir_asym {V : Type u} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) {a b : V} (h1 : WalkDir p a b) : ¬ WalkDir p b a := by
  induction p with
  | nil => exact h1.elim
  | cons huv p' ih =>
    intro h2
    rcases h1 with ⟨rfl, rfl⟩ | h1' <;> rcases h2 with ⟨hba, _⟩ | h2'
    · exact H.ne_of_adj huv hba.symm
    · exact (List.nodup_cons.mp hp.support_nodup).1 (walkDir_mem_support h2').2
    · exact (List.nodup_cons.mp hp.support_nodup).1 (hba ▸ (walkDir_mem_support h1').2)
    · exact ih hp.of_cons h1' h2'

private theorem walkDir_reach {V : Type u} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) {w : V} (hw : w ∈ p.support) :
    Relation.ReflTransGen (WalkDir p) u w ∧ Relation.ReflTransGen (WalkDir p) w v := by
  induction p generalizing w with
  | nil => exact List.mem_singleton.mp hw ▸ ⟨.refl, .refl⟩
  | cons _ p' ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨.refl, .head (.inl ⟨rfl, rfl⟩)
        (Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _ (ih p'.start_mem_support).2)⟩
    · exact ⟨.head (.inl ⟨rfl, rfl⟩)
        (Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _ (ih hw').1),
        Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _ (ih hw').2⟩

private theorem exists_ear_walk {V : Type u} {H : SimpleGraph V}
    {S : Finset V} {a b : V} (p : H.Walk a b) (hp : p.IsPath) (hb : b ∈ S) :
    ∃ (z : V) (q : H.Walk a z), q.IsPath ∧ z ∈ S ∧
      (∀ w ∈ q.support, w ∈ p.support) ∧ ∀ w ∈ q.support, w ∈ S → w = z := by
  by_cases ha : a ∈ S
  · exact ⟨a, .nil, .nil, ha, fun _ hw => List.mem_singleton.mp hw ▸ p.start_mem_support,
      fun _ hw _ => List.mem_singleton.mp hw⟩
  · cases p with
    | nil => exact absurd hb ha
    | cons huv p' =>
      obtain ⟨z, q, hq, hzS, hsub, hout⟩ := exists_ear_walk p' hp.of_cons hb
      exact ⟨z, .cons huv q, .cons hq fun hu => (List.nodup_cons.mp hp.support_nodup).1 (hsub _ hu),
        hzS, fun _ hw => (List.mem_cons.mp hw).elim (· ▸ List.mem_cons_self)
          fun hw' => List.mem_cons_of_mem _ (hsub _ hw'),
        fun _ hw hwS => (List.mem_cons.mp hw).elim (fun h => absurd (h ▸ hwS) ha) (hout _ · hwS)⟩

/-- A strongly connected orientation of the induced subgraph of `G` on `S`. -/
private def IsStrongOrientedSub {V : Type u} (G : SimpleGraph V) (S : Finset V)
    (D : V → V → Prop) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, (G.Adj x y ↔ D x y ∨ D y x) ∧ ¬ (D x y ∧ D y x)) ∧
    ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D a b) x y

private theorem extend_strong_orientation {V : Type u} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {DS : V → V → Prop}
    (hDS : IsStrongOrientedSub G S DS) {x y z : V} (hxS : x ∈ S) (hyS : y ∉ S) (hxy : G.Adj x y)
    (q : (G.deleteEdges {s(x, y)}).Walk y z) (hq : q.IsPath) (hzS : z ∈ S)
    (hqout : ∀ w ∈ q.support, w ∈ S → w = z) :
    ∃ DS', IsStrongOrientedSub G (S ∪ q.support.toFinset) DS' := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨enum⟩ := Fintype.truncEquivFin V
  let S' : Finset V := S ∪ q.support.toFinset
  let base (a b : V) : Prop := (a ∈ S ∧ b ∈ S ∧ DS a b) ∨ (a = x ∧ b = y) ∨ WalkDir q a b
  have hq_notS {a b : V} (hw : WalkDir q a b) (haS : a ∈ S) (hbS : b ∈ S) : False :=
    G.ne_of_adj (SimpleGraph.deleteEdges_adj.mp (walkDir_adj hw)).1
      ((hqout a (walkDir_mem_support hw).1 haS).trans (hqout b (walkDir_mem_support hw).2 hbS).symm)
  have hbase_adj {a b} (h : base a b) : G.Adj a b := h.elim
    (fun ⟨ha, hb, hD⟩ => (hDS.1 _ ha _ hb).1.mpr (.inl hD))
    (fun h => h.elim (fun ⟨rfl, rfl⟩ => hxy)
      fun hw => (SimpleGraph.deleteEdges_adj.mp (walkDir_adj hw)).1)
  have hbase_asym {a b} (h1 : base a b) (h2 : base b a) : False := by
    rcases h1 with ⟨ha, hb, h1⟩ | ⟨rfl, rfl⟩ | h1' <;>
      rcases h2 with ⟨hb', ha', h2⟩ | ⟨hbx, hay⟩ | h2'
    · exact (hDS.1 _ ha _ hb).2 ⟨h1, h2⟩
    · exact hyS (hay ▸ ha)
    · exact hq_notS h2' hb ha
    · exact hyS hb'
    · exact hyS (hbx ▸ hxS)
    · exact (SimpleGraph.deleteEdges_adj.mp (walkDir_adj h2')).2 Sym2.eq_swap
    · exact hq_notS h1' ha' hb'
    · exact (SimpleGraph.deleteEdges_adj.mp (walkDir_adj (hbx ▸ hay ▸ h1'))).2 Sym2.eq_swap
    · exact walkDir_asym hq h1' h2'
  let DS' (a b : V) : Prop := base a b ∨ (G.Adj a b ∧ ¬ base a b ∧ ¬ base b a ∧ enum a < enum b)
  let step' (a b : V) : Prop := a ∈ S' ∧ b ∈ S' ∧ DS' a b
  have hS_to_S {a b} (ha : a ∈ S) (hb : b ∈ S) : Relation.ReflTransGen step' a b :=
    Relation.ReflTransGen.mono (fun _ _ h =>
      ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, .inl (.inl h)⟩)
      a b (hDS.2 a ha b hb)
  have hq_reach {a b} (h : Relation.ReflTransGen (WalkDir q) a b) :
      Relation.ReflTransGen step' a b :=
    Relation.ReflTransGen.mono (fun _ _ hw =>
      ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr (walkDir_mem_support hw).1),
        Finset.mem_union_right _ (List.mem_toFinset.mpr (walkDir_mem_support hw).2),
        .inl (.inr (.inr hw))⟩) a b h
  exact ⟨DS', fun a _ b _ =>
    ⟨⟨fun hab => (em (base a b)).elim (fun h => .inl (.inl h)) fun h1 =>
        (em (base b a)).elim (fun h => .inr (.inl h)) fun h2 =>
          (lt_or_gt_of_ne fun h => G.ne_of_adj hab (enum.injective h)).elim
            (fun hlt => .inl (.inr ⟨hab, h1, h2, hlt⟩))
            fun hgt => .inr (.inr ⟨hab.symm, h2, h1, hgt⟩),
      fun h => h.elim (fun h => h.elim hbase_adj (·.1)) fun h => (h.elim hbase_adj (·.1)).symm⟩,
      fun ⟨h1, h2⟩ => h1.elim (fun h1 => h2.elim (hbase_asym h1) (·.2.2.1 h1))
        fun h1 => h2.elim (h1.2.2.1 ·) fun h2 => lt_asymm h1.2.2.2 h2.2.2.2⟩,
    fun a ha b hb => ((Finset.mem_union.mp ha).elim (hS_to_S · hzS) fun hwm =>
      hq_reach (walkDir_reach q (List.mem_toFinset.mp hwm)).2).trans
      ((hS_to_S hzS hxS).trans ((Finset.mem_union.mp hb).elim (hS_to_S hxS) fun hwm =>
        .head ⟨Finset.mem_union_left _ hxS,
          Finset.mem_union_right _ (List.mem_toFinset.mpr q.start_mem_support),
          .inl (.inr (.inl ⟨rfl, rfl⟩))⟩
          (hq_reach (walkDir_reach q (List.mem_toFinset.mp hwm)).1)))⟩

private theorem not_isBridge_of_strong_orient {V : Type u} {G : SimpleGraph V} {D : V → V → Prop}
    (hor : IsGraphOrientation G D) (hstrong : ∀ u v : V, Relation.ReflTransGen D u v)
    {a b : V} (hDab : D a b) : ¬ G.IsBridge s(a, b) := fun hbr => by
  have hdel : ∀ {x}, Relation.ReflTransGen D x a →
      (G.deleteEdges {s(a, b)}).Reachable x a := fun h => by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl a
    | @head u v huv _ ih =>
      exact (em (u = a)).elim (· ▸ .refl _) fun hua =>
        (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
          ⟨(hor.1 u v).mpr (.inl huv), fun h => (Sym2.eq_iff.mp h).elim
            (fun ⟨h1, _⟩ => hua h1) fun ⟨h1, h2⟩ => hor.2 _ _ ⟨hDab, h1 ▸ h2 ▸ huv⟩⟩)).trans ih
  exact (G.isBridge_iff.mp hbr) (hdel (hstrong b a)).symm

/-- **Robbins's strong orientation theorem (1939):** a finite simple graph admits a strongly
connected orientation iff it is connected (or empty) and bridgeless. -/
theorem robbins_strong_orientation_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    (∃ D : V → V → Prop, IsGraphOrientation G D ∧ ∀ u v : V, Relation.ReflTransGen D u v) ↔
      (G.Connected ∨ IsEmpty V) ∧ ∀ e : Sym2 V, ¬ G.IsBridge e := by
  have := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨D, hor, hstrong⟩
    have hreach (u v : V) : G.Reachable u v := by
      induction hstrong u v with
      | refl => exact .refl u
      | tail _ hbc ih => exact ih.trans ((hor.1 _ _).mpr (.inl hbc)).reachable
    refine ⟨(isEmpty_or_nonempty V).elim .inr fun _ => .inl ⟨hreach⟩, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact ((hor.1 u v).mp (he.reachable_iff_adj.mp (hreach u v))).elim
        (fun h => not_isBridge_of_strong_orient hor hstrong h he)
        fun h => not_isBridge_of_strong_orient hor hstrong h (Sym2.eq_swap ▸ he)
  · rintro ⟨hconn | hemp, hnobridge⟩
    · rcases hconn.nonempty with ⟨v₀⟩
      let Goods := (Finset.univ : Finset V).powerset.filter fun S =>
        v₀ ∈ S ∧ ∃ D, IsStrongOrientedSub G S D
      obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Goods Finset.card
        ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.mem_singleton_self v₀, fun _ _ => False,
          by simp [IsStrongOrientedSub, Relation.ReflTransGen.refl]⟩⟩
      rcases (Finset.mem_filter.mp hS_mem).2 with ⟨hv₀S, DS, hDS⟩
      by_cases hSuniv : S = Finset.univ
      · subst hSuniv
        exact ⟨DS, ⟨fun u v => (hDS.1 u (Finset.mem_univ _) v (Finset.mem_univ _)).1,
            fun u v => (hDS.1 u (Finset.mem_univ _) v (Finset.mem_univ _)).2⟩,
          fun u v => Relation.ReflTransGen.mono (fun _ _ h => h.2.2) u v
            (hDS.2 u (Finset.mem_univ _) v (Finset.mem_univ _))⟩
      · obtain ⟨u_out, hu_out⟩ := not_forall.mp fun hall => hSuniv (Finset.eq_univ_of_forall hall)
        obtain ⟨w⟩ := hconn v₀ u_out
        obtain ⟨d, -, hxS, hyS⟩ := w.exists_boundary_dart (S : Set V) hv₀S hu_out
        obtain ⟨q_walk⟩ := not_not.mp (SimpleGraph.isBridge_iff.not.mp (hnobridge d.edge))
        obtain ⟨z, q, hq, hzS, _, hqout⟩ :=
          exists_ear_walk q_walk.reverse.toPath.val q_walk.reverse.toPath.property hxS
        obtain ⟨DS', hDS'⟩ := extend_strong_orientation hDS hxS hyS d.adj q hq hzS hqout
        exact absurd (hS_max _ (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
              Finset.mem_union_left _ hv₀S, DS', hDS'⟩))
          (Finset.card_lt_card (s := S) (t := S ∪ q.support.toFinset)
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => hyS
              (heq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr q.start_mem_support))⟩)).not_ge
    · exact ⟨fun _ _ => False, ⟨fun u => hemp.elim u, fun u => hemp.elim u⟩, fun u => hemp.elim u⟩

end Cslib.Combinatorics.GallaiMilgramRobbins
