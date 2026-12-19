/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph

/-!
# Internal Multigraph Connectivity, Forest, Cut, and Partition Lemmas

Shared internal scaffolding for `JaegerFlowsVeblenTaitAndPetersenTwoFactors`: walk induction,
connected components, forest insertion/acyclicity, fundamental paths, cut-partition identities,
bridge characterization, and multigraph edge doubling. Imported privately by sibling submodules
and never re-exported publicly from the umbrella barrel.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal

open scoped BigOperators
open Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

/-! ### 1. Walks, reachability stabilization, and connected components -/

private theorem multiWalkIn_ind {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {P : Fin n → Fin n → Prop} (hrefl : ∀ x, P x x)
    (hstep : ∀ {x w y}, P x w → MultiEdgeAdj G F w y → P x y)
    {d : ℕ} {u v : Fin n} (h : MultiWalkIn G F d u v) : P u v := by
  induction d generalizing v with
  | zero => exact h ▸ hrefl u
  | succ _ ih => exact h.elim ih fun ⟨_, hw, hadj⟩ => hstep (ih hw) hadj

/-- Induction principle for `MultiEdgeConn`. -/
theorem multiEdgeConn_ind {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {P : Fin n → Fin n → Prop} (hrefl : ∀ x, P x x)
    (hstep : ∀ {x w y}, P x w → MultiEdgeAdj G F w y → P x y)
    {u v : Fin n} (h : MultiEdgeConn G F u v) : P u v :=
  multiWalkIn_ind hrefl hstep h

private theorem multiWalkIn_mono_steps {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {u v : Fin n} (h : MultiWalkIn G F d₁ u v) :
    MultiWalkIn G F d₂ u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem multiWalkIn_mono_edges {n m : ℕ} {G : FinLoopMultigraph n m}
    {F₁ F₂ : Finset (Fin m)} (hsub : F₁ ⊆ F₂) {d : ℕ} {u v : Fin n}
    (h : MultiWalkIn G F₁ d u v) : MultiWalkIn G F₂ d u v := by
  induction d generalizing v with
  | zero => exact h
  | succ _ ih =>
    exact h.elim (fun h => Or.inl (ih h)) fun ⟨w, hw, e, he, hend⟩ =>
      Or.inr ⟨w, ih hw, e, hsub he, hend⟩

private theorem multiWalkIn_trans {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {d₁ d₂ : ℕ} {u w v : Fin n} (h₁ : MultiWalkIn G F d₁ u w) (h₂ : MultiWalkIn G F d₂ w v) :
    MultiWalkIn G F (d₁ + d₂) u v := by
  induction d₂ generalizing v with
  | zero =>
    change w = v at h₂
    subst h₂
    simpa only [Nat.add_zero] using h₁
  | succ _ ih =>
    exact h₂.elim (fun h => Or.inl (ih h)) fun ⟨x, hx, hadj⟩ => Or.inr ⟨x, ih hx, hadj⟩

private theorem multiWalkIn_symm {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {d : ℕ} {u v : Fin n} (h : MultiWalkIn G F d u v) : MultiWalkIn G F d v u := by
  induction d generalizing u v with
  | zero => exact h.symm
  | succ _ ih =>
    rcases h with h | ⟨w, hw, e, he, hend⟩
    · exact Or.inl (ih h)
    · simpa only [Nat.add_comm] using
        multiWalkIn_trans (d₁ := 1) (Or.inr ⟨v, rfl, e, he, hend.symm⟩) (ih hw)

private theorem multiWalkIn_stabilizes {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (d : ℕ) (u v : Fin n) (h : MultiWalkIn G F d u v) : MultiEdgeConn G F u v := by
  by_cases hle : d ≤ n
  · exact multiWalkIn_mono_steps hle h
  · let R (t : ℕ) : Finset (Fin n) := Finset.univ.filter (MultiWalkIn G F t u)
    have hRsub (t : ℕ) : R t ⊆ R (t + 1) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hx).right⟩
    have hex : ∃ t < n, R t = R (t + 1) := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ t ≤ n, t + 1 ≤ (R t).card := by
        intro t ht
        induction t with
        | zero => exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        | succ t iht =>
          have hc := Finset.card_lt_card (lt_of_le_of_ne (hRsub t) (hno t (by omega)))
          have := iht (by omega)
          omega
      have hbound : (R n).card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (R n)
      have := hgrow n le_rfl
      omega
    rcases hex with ⟨t, ht, heq⟩
    have hstab : ∀ k, R (t + k) ⊆ R t := by
      intro k
      induction k with
      | zero => exact Finset.Subset.rfl
      | succ k ih =>
        intro x hx
        rw [heq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp hx).right with h1 | ⟨w, hw, hadj⟩
        · exact Or.inl
            (Finset.mem_filter.mp (ih (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))).right
        · exact Or.inr ⟨w,
            (Finset.mem_filter.mp (ih (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))).right,
            hadj⟩
    have hv : v ∈ R (t + (d - t)) := by
      rw [show t + (d - t) = d by omega]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact multiWalkIn_mono_steps (le_of_lt ht) (Finset.mem_filter.mp (hstab (d - t) hv)).right

/-- Reflexivity of `MultiEdgeConn`. -/
theorem multiEdgeConn_refl {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u : Fin n) : MultiEdgeConn G F u u :=
  multiWalkIn_mono_steps (Nat.zero_le n) rfl

/-- Symmetry of `MultiEdgeConn`. -/
theorem multiEdgeConn_symm {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeConn G F u v) : MultiEdgeConn G F v u :=
  multiWalkIn_symm h

/-- Transitivity of `MultiEdgeConn`. -/
theorem multiEdgeConn_trans {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u w v : Fin n} (h₁ : MultiEdgeConn G F u w) (h₂ : MultiEdgeConn G F w v) :
    MultiEdgeConn G F u v :=
  multiWalkIn_stabilizes G F (n + n) u v (multiWalkIn_trans h₁ h₂)

/-- Connectivity from single-edge adjacency. -/
theorem multiEdgeConn_of_adj {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeAdj G F u v) : MultiEdgeConn G F u v :=
  multiWalkIn_stabilizes G F 1 u v (Or.inr ⟨u, rfl, h⟩)

private theorem multiEdgeConn_of_mem {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {e : Fin m} (he : e ∈ F) : MultiEdgeConn G F (G.tail e) (G.head e) :=
  multiEdgeConn_of_adj ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

/-- Monotonicity of `MultiEdgeConn` under edge-set inclusion. -/
theorem multiEdgeConn_mono {n m : ℕ} {G : FinLoopMultigraph n m} {F₁ F₂ : Finset (Fin m)}
    (hsub : F₁ ⊆ F₂) {u v : Fin n} (h : MultiEdgeConn G F₁ u v) : MultiEdgeConn G F₂ u v :=
  multiWalkIn_mono_edges hsub h

/-- Connected component of `v` in `F`. -/
def multiComp {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => MultiEdgeConn G F v u

private theorem mem_multiComp_self {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : v ∈ multiComp G F v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, multiEdgeConn_refl G F v⟩

/-- Canonical minimum-vertex representative of the connected component of `v`. -/
def multiCompRep {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : Fin n :=
  (multiComp G F v).min' ⟨v, mem_multiComp_self G F v⟩

/-- Set of canonical minimum-vertex component representatives. -/
def compReps {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ u : Fin n, MultiEdgeConn G F v u → v ≤ u

private theorem multiCompRep_conn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : MultiEdgeConn G F v (multiCompRep G F v) :=
  (Finset.mem_filter.mp (Finset.min'_mem (multiComp G F v) ⟨v, mem_multiComp_self G F v⟩)).right

private theorem multiCompRep_le {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    {v u : Fin n} (h : MultiEdgeConn G F v u) : multiCompRep G F v ≤ u :=
  Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Every component representative lies in `compReps`. -/
theorem multiCompRep_mem_compReps {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : multiCompRep G F v ∈ compReps G F :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hu =>
    multiCompRep_le G F (multiEdgeConn_trans (multiCompRep_conn G F v) hu)⟩

/-- Connected vertices share the same component representative. -/
theorem multiCompRep_eq_of_conn {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeConn G F u v) : multiCompRep G F u = multiCompRep G F v :=
  le_antisymm
    (multiCompRep_le G F (multiEdgeConn_trans h (multiCompRep_conn G F v)))
    (multiCompRep_le G F (multiEdgeConn_trans (multiEdgeConn_symm h) (multiCompRep_conn G F u)))

/-- Component representatives coincide iff the vertices are connected. -/
theorem multiCompRep_eq_iff {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} : multiCompRep G F u = multiCompRep G F v ↔ MultiEdgeConn G F u v :=
  ⟨fun h => multiEdgeConn_trans (multiCompRep_conn G F u)
    (h ▸ multiEdgeConn_symm (multiCompRep_conn G F v)), multiCompRep_eq_of_conn⟩

/-- Membership in `compReps` characterizes fixed points of `multiCompRep`. -/
theorem mem_compReps_iff {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {v : Fin n} : v ∈ compReps G F ↔ multiCompRep G F v = v :=
  ⟨fun hv => le_antisymm (multiCompRep_le G F (multiEdgeConn_refl G F v))
    ((Finset.mem_filter.mp hv).right _ (multiCompRep_conn G F v)),
   fun h => h ▸ multiCompRep_mem_compReps G F v⟩

/-- `multiCompCount G F` equals `(compReps G F).card`. -/
theorem multiCompCount_eq_card_compReps {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) : multiCompCount G F = (compReps G F).card := by
  rfl

/-- The empty edge set has `n` connected components. -/
theorem multiCompCount_empty {n m : ℕ} (G : FinLoopMultigraph n m) :
    multiCompCount G ∅ = n := by
  have hconn (u v : Fin n) : MultiEdgeConn G ∅ u v ↔ u = v :=
    ⟨multiEdgeConn_ind (fun _ => rfl) fun _ ⟨_, he, _⟩ => absurd he (Finset.notMem_empty _),
     fun h => h ▸ multiEdgeConn_refl G ∅ u⟩
  have hfilt : compReps G ∅ = Finset.univ := by
    ext v
    simp only [compReps, Finset.mem_filter, Finset.mem_univ, true_and, hconn]
    exact ⟨fun _ => trivial, fun _ _ h => h ▸ le_rfl⟩
  rw [multiCompCount_eq_card_compReps, hfilt, Finset.card_univ, Fintype.card_fin]

/-- Any nonempty vertex set has at least one connected component. -/
theorem multiCompCount_pos {n m : ℕ} (hn : 1 ≤ n) (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) : 1 ≤ multiCompCount G F :=
  Finset.card_pos.mpr ⟨multiCompRep G F ⟨0, hn⟩, multiCompRep_mem_compReps G F ⟨0, hn⟩⟩

/-- Every component count is at most `n`. -/
theorem multiCompCount_le {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    multiCompCount G F ≤ n := by
  simpa only [multiCompCount_eq_card_compReps, Fintype.card_fin] using
    Finset.card_le_univ (compReps G F)

/-- A single connected component connects every pair of vertices. -/
theorem multiEdgeConn_of_compCount_eq_one {n m : ℕ} {G : FinLoopMultigraph n m}
    {S : Finset (Fin m)} (h1 : multiCompCount G S = 1) (u v : Fin n) :
    MultiEdgeConn G S u v := by
  rw [multiCompCount_eq_card_compReps] at h1
  rcases Finset.card_eq_one.mp h1 with ⟨r, hr⟩
  have hu := Finset.mem_singleton.mp (hr ▸ multiCompRep_mem_compReps G S u)
  have hv := Finset.mem_singleton.mp (hr ▸ multiCompRep_mem_compReps G S v)
  exact multiCompRep_eq_iff.mp (hu.trans hv.symm)

/-- If distinct vertices `u ≠ v` are connected in `F`, then some edge of `F` is incident to `u`. -/
theorem exists_incident_of_conn_ne {n m : ℕ} {G : FinLoopMultigraph n m}
    {F : Finset (Fin m)} {u v : Fin n} (hconn : MultiEdgeConn G F u v) (hne : u ≠ v) :
    ∃ e ∈ F, G.tail e = u ∨ G.head e = u := by
  refine multiEdgeConn_ind (P := fun x y => x ≠ y → ∃ e ∈ F, G.tail e = x ∨ G.head e = x)
    (fun _ h => absurd rfl h) (fun {x w _} ih ⟨e, heF, hend⟩ _ => ?_) hconn hne
  by_cases hxw : x = w
  · subst hxw
    exact hend.elim (fun ⟨ht, _⟩ => ⟨e, heF, Or.inl ht⟩) (fun ⟨_, hh⟩ => ⟨e, heF, Or.inr hh⟩)
  · exact ih hxw

/-! ### 2. Edge insertion, component-count drop, forests, and fundamental paths -/

/-- Reachability after inserting one edge `e`. -/
theorem multiEdgeConn_insert_iff {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (e : Fin m) (x y : Fin n) :
    MultiEdgeConn G (insert e F) x y ↔
      MultiEdgeConn G F x y ∨
        (MultiEdgeConn G F x (G.tail e) ∧ MultiEdgeConn G F (G.head e) y) ∨
        (MultiEdgeConn G F x (G.head e) ∧ MultiEdgeConn G F (G.tail e) y) := by
  constructor
  · intro h
    refine multiEdgeConn_ind
      (P := fun a b => MultiEdgeConn G F a b ∨
        (MultiEdgeConn G F a (G.tail e) ∧ MultiEdgeConn G F (G.head e) b) ∨
        (MultiEdgeConn G F a (G.head e) ∧ MultiEdgeConn G F (G.tail e) b))
      (fun a => Or.inl (multiEdgeConn_refl G F a))
      (fun {a w b} ih ⟨e', he', hend⟩ => ?_) h
    rcases Finset.mem_insert.mp he' with rfl | he'F
    · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        first
        | exact Or.inl h1
        | exact Or.inr (Or.inl ⟨h1, multiEdgeConn_refl G F _⟩)
        | exact Or.inr (Or.inr ⟨h1, multiEdgeConn_refl G F _⟩)
    · have hadj := multiEdgeConn_of_adj ⟨e', he'F, hend⟩
      exact ih.elim (fun h1 => Or.inl (multiEdgeConn_trans h1 hadj)) fun h' => h'.elim
        (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1, multiEdgeConn_trans h2 hadj⟩))
        (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1, multiEdgeConn_trans h2 hadj⟩))
  · have hsub := Finset.subset_insert e F
    have he := multiEdgeConn_of_mem (G := G) (Finset.mem_insert_self e F)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact multiEdgeConn_mono hsub h
    · exact multiEdgeConn_trans (multiEdgeConn_mono hsub h1)
        (multiEdgeConn_trans he (multiEdgeConn_mono hsub h2))
    · exact multiEdgeConn_trans (multiEdgeConn_mono hsub h1)
        (multiEdgeConn_trans (multiEdgeConn_symm he) (multiEdgeConn_mono hsub h2))

private theorem multiCompCount_insert_of_conn {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (e : Fin m) (hc : MultiEdgeConn G F (G.tail e) (G.head e)) :
    multiCompCount G (insert e F) = multiCompCount G F := by
  have heq (x y : Fin n) : MultiEdgeConn G (insert e F) x y ↔ MultiEdgeConn G F x y := by
    rw [multiEdgeConn_insert_iff]
    exact ⟨fun h => h.elim id fun h' => h'.elim
      (fun ⟨h1, h2⟩ => multiEdgeConn_trans h1 (multiEdgeConn_trans hc h2))
      (fun ⟨h1, h2⟩ => multiEdgeConn_trans h1 (multiEdgeConn_trans (multiEdgeConn_symm hc) h2)),
      Or.inl⟩
  simp only [multiCompCount, heq]

private theorem multiCompCount_insert_of_not_conn {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (e : Fin m) (hnc : ¬ MultiEdgeConn G F (G.tail e) (G.head e)) :
    multiCompCount G (insert e F) + 1 = multiCompCount G F := by
  have hstep : ∀ {a b : Fin n}, a ∈ compReps G F → b ∈ compReps G F → a < b →
      ((MultiEdgeConn G F a (G.tail e) ∧ MultiEdgeConn G F b (G.head e)) ∨
        (MultiEdgeConn G F a (G.head e) ∧ MultiEdgeConn G F b (G.tail e))) →
      multiCompCount G (insert e F) + 1 = multiCompCount G F := by
    intro a b ha hb hlt hab
    have hEq : compReps G (insert e F) = (compReps G F).erase b := by
      ext x
      simp only [Finset.mem_erase]
      constructor
      · intro hx
        have hxF : x ∈ compReps G F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu =>
          (Finset.mem_filter.mp hx).right u (multiEdgeConn_mono (Finset.subset_insert e F) hu)⟩
        refine ⟨fun hxb => ?_, hxF⟩
        subst hxb
        have hba : MultiEdgeConn G (insert e F) x a := (multiEdgeConn_insert_iff G F e x a).mpr
          (hab.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h2, multiEdgeConn_symm h1⟩))
            (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h2, multiEdgeConn_symm h1⟩)))
        exact not_lt_of_ge ((Finset.mem_filter.mp hx).right a hba) hlt
      · rintro ⟨hxb, hxF⟩
        have hrep : ∀ {w z : Fin n}, w ∈ compReps G F →
            MultiEdgeConn G F x z → MultiEdgeConn G F w z → x = w := fun hw hxz hwz => by
          have h := multiCompRep_eq_of_conn (multiEdgeConn_trans hxz (multiEdgeConn_symm hwz))
          rwa [mem_compReps_iff.mp hxF, mem_compReps_iff.mp hw] at h
        have hle_via : ∀ {u z₁ z₂ : Fin n}, MultiEdgeConn G F x z₁ → MultiEdgeConn G F a z₁ →
            MultiEdgeConn G F b z₂ → MultiEdgeConn G F z₂ u → x ≤ u := fun h1 ha1 hb2 h2 =>
          hrep ha h1 ha1 ▸ le_trans (le_of_lt hlt)
            ((Finset.mem_filter.mp hb).right _ (multiEdgeConn_trans hb2 h2))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
        rcases (multiEdgeConn_insert_iff G F e x u).mp hu with hu | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (Finset.mem_filter.mp hxF).right u hu
        · exact hab.elim (fun ⟨ha1, hb2⟩ => hle_via h1 ha1 hb2 h2)
            (fun ⟨_, hb1⟩ => absurd (hrep hb h1 hb1) hxb)
        · exact hab.elim (fun ⟨_, hb2⟩ => absurd (hrep hb h1 hb2) hxb)
            (fun ⟨ha2, hb1⟩ => hle_via h1 ha2 hb1 h2)
    rw [multiCompCount_eq_card_compReps, multiCompCount_eq_card_compReps, hEq]
    exact Finset.card_erase_add_one hb
  rcases lt_or_gt_of_ne (fun h => hnc (multiCompRep_eq_iff.mp h)) with hlt | hgt
  · exact hstep (multiCompRep_mem_compReps G F _) (multiCompRep_mem_compReps G F _) hlt
      (Or.inl ⟨multiEdgeConn_symm (multiCompRep_conn G F _),
        multiEdgeConn_symm (multiCompRep_conn G F _)⟩)
  · exact hstep (multiCompRep_mem_compReps G F _) (multiCompRep_mem_compReps G F _) hgt
      (Or.inr ⟨multiEdgeConn_symm (multiCompRep_conn G F _),
        multiEdgeConn_symm (multiCompRep_conn G F _)⟩)

private theorem le_card_add_multiCompCount {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) : n ≤ F.card + multiCompCount G F := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.card_empty, multiCompCount_empty, zero_add]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases hc : MultiEdgeConn G s (G.tail e) (G.head e)
    · rw [multiCompCount_insert_of_conn G s e hc]
      omega
    · have := multiCompCount_insert_of_not_conn G s e hc
      omega

/-- Forest characterization for inserting a new edge `e ∉ F`. -/
theorem isMultiForest_insert_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∉ F) :
    IsMultiForest G (insert e F) ↔
      IsMultiForest G F ∧ ¬ MultiEdgeConn G F (G.tail e) (G.head e) := by
  unfold IsMultiForest
  rw [Finset.card_insert_of_notMem he]
  have hle := le_card_add_multiCompCount G F
  by_cases hc : MultiEdgeConn G F (G.tail e) (G.head e)
  · rw [multiCompCount_insert_of_conn G F e hc]
    exact ⟨fun h => by omega, fun ⟨_, hnc⟩ => absurd hc hnc⟩
  · have := multiCompCount_insert_of_not_conn G F e hc
    exact ⟨fun h => ⟨by omega, hc⟩, fun ⟨h, _⟩ => by omega⟩

/-- Every edge of a forest disconnects its endpoints upon deletion. -/
theorem isMultiForest_acyclic {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    (hF : IsMultiForest G F) {e : Fin m} (he : e ∈ F) :
    ¬ MultiEdgeConn G (F.erase e) (G.tail e) (G.head e) := by
  rw [← Finset.insert_erase he] at hF
  exact ((isMultiForest_insert_iff G (Finset.notMem_erase e F)).mp hF).right

/-- Any subset of a forest is a forest. -/
theorem isMultiForest_subset {n m : ℕ} {G : FinLoopMultigraph n m}
    {F₁ F₂ : Finset (Fin m)} (hF₂ : IsMultiForest G F₂) (hsub : F₁ ⊆ F₂) :
    IsMultiForest G F₁ := by
  have haux (D : Finset (Fin m)) : Disjoint F₁ D → IsMultiForest G (F₁ ∪ D) →
      IsMultiForest G F₁ := by
    induction D using Finset.induction_on with
    | empty => simpa only [Finset.union_empty] using fun _ h => h
    | insert e s he ih =>
      intro hdisj hfor
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert] at hfor
      have hnot : e ∉ F₁ ∪ s := fun h => (Finset.mem_union.mp h).elim hdisj.left he
      exact ih hdisj.right ((isMultiForest_insert_iff G hnot).mp hfor).left
  exact haux (F₂ \ F₁) Finset.disjoint_sdiff ((Finset.union_sdiff_of_subset hsub).symm ▸ hF₂)

/-- Unique minimal connecting edge subset (fundamental path) between `u` and `v` in a forest `I`. -/
@[expose] def fundPath {n m : ℕ} (G : FinLoopMultigraph n m) (I : Finset (Fin m))
    (u v : Fin n) : Finset (Fin m) :=
  I.filter fun y => ¬ MultiEdgeConn G (I.erase y) u v

/-- `fundPath G I u v` connects `u` and `v` and is inclusion-minimal with that property. -/
theorem fundPath_spec {n m : ℕ} {G : FinLoopMultigraph n m} {I : Finset (Fin m)}
    (hI : IsMultiForest G I) {u v : Fin n} (huv : MultiEdgeConn G I u v) :
    MultiEdgeConn G (fundPath G I u v) u v ∧
      ∀ y ∈ fundPath G I u v, ¬ MultiEdgeConn G ((fundPath G I u v).erase y) u v := by
  let cands := I.powerset.filter fun K => MultiEdgeConn G K u v
  rcases Finset.exists_min_image cands Finset.card
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, huv⟩⟩ with ⟨K, hKc, hKmin⟩
  have hKsub : K ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hKc).left
  have hKconn : MultiEdgeConn G K u v := (Finset.mem_filter.mp hKc).right
  have hKmin_er : ∀ y ∈ K, ¬ MultiEdgeConn G (K.erase y) u v := fun y hyK hc => by
    have hle := hKmin (K.erase y) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset y K).trans hKsub), hc⟩)
    have hlt := Finset.card_erase_lt_of_mem hyK
    omega
  have hKeq : K = fundPath G I u v := by
    refine Finset.Subset.antisymm (fun y hyK => Finset.mem_filter.mpr ⟨hKsub hyK, fun hIy => ?_⟩)
      fun y hyP => by
        by_contra hyK
        have hsub : K ⊆ I.erase y := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxy => hyK (hxy ▸ hx), hKsub hx⟩
        exact (Finset.mem_filter.mp hyP).right (multiEdgeConn_mono hsub hKconn)
    have hins : MultiEdgeConn G (insert y (K.erase y)) u v := by rwa [Finset.insert_erase hyK]
    have hsub_er := Finset.erase_subset_erase y hKsub
    rcases (multiEdgeConn_insert_iff G (K.erase y) y u v).mp hins with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hKmin_er y hyK h0
    · exact isMultiForest_acyclic hI (hKsub hyK)
        (multiEdgeConn_trans (multiEdgeConn_symm (multiEdgeConn_mono hsub_er h1))
          (multiEdgeConn_trans hIy (multiEdgeConn_symm (multiEdgeConn_mono hsub_er h2))))
    · exact isMultiForest_acyclic hI (hKsub hyK)
        (multiEdgeConn_trans (multiEdgeConn_mono hsub_er h2)
          (multiEdgeConn_trans (multiEdgeConn_symm hIy) (multiEdgeConn_mono hsub_er h1)))
  exact hKeq ▸ ⟨hKconn, hKmin_er⟩

/-! ### 3. Cut, edge-partition, bridge, and spanning-tree-packing helpers -/

/-- Set of edges of `G` with both endpoints inside `S`. -/
def subEdgeSet {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e => G.tail e ∈ S ∧ G.head e ∈ S

/-- Membership in `subEdgeSet`. -/
@[scoped grind =]
theorem mem_subEdgeSet {n m : ℕ} {G : FinLoopMultigraph n m} {S : Finset (Fin n)} {e : Fin m} :
    e ∈ subEdgeSet G S ↔ G.tail e ∈ S ∧ G.head e ∈ S := by
  simp only [subEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `cutMultiEdgeSet`. -/
@[scoped grind =]
theorem mem_cutMultiEdgeSet {n m : ℕ} {G : FinLoopMultigraph n m} {S : Finset (Fin n)} {e : Fin m} :
    e ∈ cutMultiEdgeSet G S ↔ (G.tail e ∈ S ∧ G.head e ∉ S) ∨ (G.tail e ∉ S ∧ G.head e ∈ S) := by
  simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An edge not crossing cut `S` has both endpoints on the same side of `S`. -/
theorem tail_mem_iff_head_mem_of_not_cut {n m : ℕ} {G : FinLoopMultigraph n m}
    {S : Finset (Fin n)} {e : Fin m} (h : e ∉ cutMultiEdgeSet G S) :
    G.tail e ∈ S ↔ G.head e ∈ S := by
  grind

/-- Complementing the vertex set preserves `cutMultiEdgeSet`. -/
theorem cutMultiEdgeSet_sdiff_univ {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n)) :
    cutMultiEdgeSet G (Finset.univ \ S) = cutMultiEdgeSet G S := by
  ext e
  simp only [mem_cutMultiEdgeSet, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, or_comm]

/-- Complementing the vertex set preserves `cutMultiEdgeCount`. -/
theorem cutMultiEdgeCount_sdiff_univ {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n)) :
    cutMultiEdgeCount G (Finset.univ \ S) = cutMultiEdgeCount G S :=
  congrArg Finset.card (cutMultiEdgeSet_sdiff_univ G S)

/-- Every edge belongs to `subEdgeSet G S`, `subEdgeSet G (univ \ S)`, or `cutMultiEdgeSet G S`. -/
theorem edge_mem_partition_by_cut {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n))
    (e : Fin m) :
    e ∈ subEdgeSet G S ∨ e ∈ subEdgeSet G (Finset.univ \ S) ∨ e ∈ cutMultiEdgeSet G S := by
  grind

/-- `subEdgeSet G S` is disjoint from `cutMultiEdgeSet G S`. -/
theorem disjoint_subEdgeSet_cut {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n)) :
    Disjoint (subEdgeSet G S) (cutMultiEdgeSet G S) :=
  Finset.disjoint_left.mpr fun _ _ _ => by grind

/-- `subEdgeSet G S ∪ cutMultiEdgeSet G S` is disjoint from `subEdgeSet G (univ \ S)`. -/
theorem disjoint_union_cut_compl {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n)) :
    Disjoint (subEdgeSet G S ∪ cutMultiEdgeSet G S) (subEdgeSet G (Finset.univ \ S)) :=
  Finset.disjoint_left.mpr fun _ _ _ => by grind

/-- `subEdgeSet G S ∪ cutMultiEdgeSet G S ∪ subEdgeSet G (univ \ S) = univ`. -/
theorem union_cut_compl_eq_univ {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n)) :
    (subEdgeSet G S ∪ cutMultiEdgeSet G S) ∪ subEdgeSet G (Finset.univ \ S) = Finset.univ := by
  ext e
  grind

private theorem isBridgeMultiEdge_iff_not_conn {n m : ℕ} (G : FinLoopMultigraph n m) (e : Fin m) :
    IsBridgeMultiEdge G e ↔ ¬ MultiEdgeConn G (Finset.univ.erase e) (G.tail e) (G.head e) := by
  unfold IsBridgeMultiEdge
  have hins : insert e (Finset.univ.erase e) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ e)
  by_cases hc : MultiEdgeConn G (Finset.univ.erase e) (G.tail e) (G.head e)
  · have heq := multiCompCount_insert_of_conn G (Finset.univ.erase e) e hc
    rw [hins] at heq
    rw [heq]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd hc h⟩
  · have hdec := multiCompCount_insert_of_not_conn G (Finset.univ.erase e) e hc
    rw [hins] at hdec
    exact ⟨fun _ => hc, fun _ => by omega⟩

/-- A multigraph is bridgeless iff no vertex cut has size `1`. -/
theorem isBridgelessMulti_iff_cut_ne_one {n m : ℕ} (G : FinLoopMultigraph n m) :
    IsBridgelessMulti G ↔ ∀ S : Finset (Fin n), cutMultiEdgeCount G S ≠ 1 := by
  constructor
  · intro hbr S hcard
    rcases Finset.card_eq_one.mp hcard with ⟨e, heS⟩
    have hpres : ∀ u v, MultiEdgeConn G (Finset.univ.erase e) u v → (u ∈ S ↔ v ∈ S) := fun u v =>
      multiEdgeConn_ind (P := fun a b => a ∈ S ↔ b ∈ S) (fun _ => Iff.rfl)
        (fun {x w y} ih ⟨x', hx', hend⟩ => by
          have hxx := tail_mem_iff_head_mem_of_not_cut (G := G) (S := S) (e := x') (by
            rw [heS, Finset.mem_singleton]
            exact (Finset.mem_erase.mp hx').left)
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih.trans hxx
          · exact ih.trans hxx.symm)
    refine hbr e ((isBridgeMultiEdge_iff_not_conn G e).mpr fun hc => ?_)
    have hiff := hpres _ _ hc
    have hcut := mem_cutMultiEdgeSet.mp (heS ▸ Finset.mem_singleton_self e)
    tauto
  · intro hne1 e hbr
    have hnc := (isBridgeMultiEdge_iff_not_conn G e).mp hbr
    set S := multiComp G (Finset.univ.erase e) (G.tail e)
    have hcut : cutMultiEdgeSet G S = {e} := by
      ext x
      simp only [mem_cutMultiEdgeSet, Finset.mem_singleton]
      refine ⟨fun hx => by_contra fun hxe => ?_, fun h => h ▸
        Or.inl ⟨mem_multiComp_self G _ _, fun h' => hnc (Finset.mem_filter.mp h').right⟩⟩
      have hconn_x := multiEdgeConn_of_mem (G := G) (Finset.mem_erase.mpr ⟨hxe, Finset.mem_univ x⟩)
      rcases hx with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          multiEdgeConn_trans (Finset.mem_filter.mp ht).right hconn_x⟩)
      · exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          multiEdgeConn_trans (Finset.mem_filter.mp hh).right (multiEdgeConn_symm hconn_x)⟩)
    exact hne1 S (by
      unfold cutMultiEdgeCount
      rw [hcut, Finset.card_singleton])

/-- A spanning tree crosses any vertex partition `P` in at least `P.card - 1` edges. -/
theorem tree_cross_ge_of_partition {n m : ℕ} {G : FinLoopMultigraph n m}
    {T : Finset (Fin m)} (hT : IsMultiSpanningTree G T)
    {P : Finset (Finset (Fin n))} (hP : IsFinVertPartition n P) :
    P.card - 1 ≤ (T ∩ crossMultiEdgeSet G P).card := by
  rcases hP with ⟨hPne, hPdisj, _⟩
  set F := T \ crossMultiEdgeSet G P
  have hF_same : ∀ u v, MultiEdgeConn G F u v → ∀ B ∈ P, u ∈ B → v ∈ B := fun u v h =>
    multiEdgeConn_ind (P := fun a b => ∀ B ∈ P, a ∈ B → b ∈ B) (fun _ _ _ hu => hu)
      (fun {x w y} ih ⟨e, heF, hend⟩ B hBP hxB => by
        have hwB := ih B hBP hxB
        have heNotCr : e ∉ crossMultiEdgeSet G P := (Finset.mem_sdiff.mp heF).right
        simp only [crossMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
          not_forall, not_not] at heNotCr
        rcases heNotCr with ⟨B', hB'P, htB', hhB'⟩
        have huniq : ∀ z, z ∈ B → z ∈ B' → B = B' := fun z hzB hzB' => by_contra fun hne =>
          Finset.disjoint_left.mp (hPdisj B hBP B' hB'P hne) hzB hzB'
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (huniq _ hwB htB') ▸ hhB'
        · exact (huniq _ hwB hhB') ▸ htB') h
  let f : {B : Finset (Fin n) // B ∈ P} → Fin n := fun B => B.val.min' (hPne B.val B.property)
  have hfinj : Function.Injective f := fun B₁ B₂ hEq => Subtype.ext <| by_contra fun hne =>
    let hm1 : f B₁ ∈ B₁.val := Finset.min'_mem _ _
    let hm2 : f B₂ ∈ B₂.val := Finset.min'_mem _ _
    Finset.disjoint_left.mp (hPdisj B₁.val B₁.property B₂.val B₂.property hne) hm1 (hEq ▸ hm2)
  have hcomp_ge : P.card ≤ multiCompCount G F := by
    rw [multiCompCount_eq_card_compReps, ← Fintype.card_coe P, ← Finset.card_univ,
      ← Finset.card_image_of_injective Finset.univ hfinj]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨B, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu =>
      Finset.min'_le B.val u (hF_same (f B) u hu B.val B.property (Finset.min'_mem _ _))⟩
  have hF_for : IsMultiForest G F := isMultiForest_subset hT.left Finset.sdiff_subset
  have hsplit : (T ∩ crossMultiEdgeSet G P).card + F.card = T.card :=
    Finset.card_inter_add_card_sdiff T (crossMultiEdgeSet G P)
  have hT_for := hT.left
  have hT_comp := hT.right
  unfold IsMultiForest at hF_for hT_for
  omega

/-- The connected components of an edge set `A` form a vertex partition of size `multiCompCount G A`
whose crossing edges all lie outside `A`. -/
theorem compPartition_spec {n m : ℕ} (G : FinLoopMultigraph n m) (A : Finset (Fin m)) :
    let P := (compReps G A).image (fun r => multiComp G A r)
    IsFinVertPartition n P ∧ P.card = multiCompCount G A ∧
      crossMultiEdgeSet G P ⊆ Finset.univ \ A := by
  dsimp only
  set P := (compReps G A).image (fun r => multiComp G A r)
  refine ⟨⟨fun B hB => ?_, fun B₁ hB₁ B₂ hB₂ hne => ?_, fun v => ?_⟩, ?_, fun e he => ?_⟩
  · rcases Finset.mem_image.mp hB with ⟨r, _, rfl⟩
    exact ⟨r, mem_multiComp_self G A r⟩
  · rcases Finset.mem_image.mp hB₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨r₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => hne ?_
    have h12 := multiEdgeConn_trans (Finset.mem_filter.mp hv1).right
      (multiEdgeConn_symm (Finset.mem_filter.mp hv2).right)
    ext u
    simp only [multiComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => multiEdgeConn_trans (multiEdgeConn_symm h12) h,
      fun h => multiEdgeConn_trans h12 h⟩
  · exact ⟨multiComp G A (multiCompRep G A v),
      Finset.mem_image_of_mem _ (multiCompRep_mem_compReps G A v),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, multiEdgeConn_symm (multiCompRep_conn G A v)⟩⟩
  · rw [multiCompCount_eq_card_compReps]
    refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ hEq => ?_
    have h := multiCompRep_eq_of_conn
      (Finset.mem_filter.mp (hEq ▸ mem_multiComp_self G A r₁)).right
    rw [mem_compReps_iff.mp hr₁, mem_compReps_iff.mp hr₂] at h
    exact h.symm
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heA => ?_⟩
    set r := multiCompRep G A (G.tail e)
    exact (Finset.mem_filter.mp he).right (multiComp G A r)
      (Finset.mem_image_of_mem _ (multiCompRep_mem_compReps G A (G.tail e)))
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, multiEdgeConn_symm (multiCompRep_conn G A _)⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         multiEdgeConn_trans (multiEdgeConn_symm (multiCompRep_conn G A _))
           (multiEdgeConn_of_mem heA)⟩⟩

/-- Handshaking double-counting identity across a vertex partition `P`. -/
theorem sum_cutMultiEdgeCount_eq_two_mul_cross {n m : ℕ} (G : FinLoopMultigraph n m)
    {P : Finset (Finset (Fin n))} (hP : IsFinVertPartition n P) :
    (∑ B ∈ P, cutMultiEdgeCount G B) = 2 * crossMultiEdgeCount G P := by
  rcases hP with ⟨_, hPdisj, hPcov⟩
  unfold cutMultiEdgeCount crossMultiEdgeCount
  have h1 : ∀ B ∈ P, (cutMultiEdgeSet G B).card =
      ∑ e : Fin m, if e ∈ cutMultiEdgeSet G B then 1 else 0 := fun B _ => by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 (e : Fin m) : (∑ B ∈ P, if e ∈ cutMultiEdgeSet G B then 1 else 0) =
      if e ∈ crossMultiEdgeSet G P then 2 else 0 := by
    rcases hPcov (G.tail e) with ⟨Bt, hBtP, hte⟩
    rcases hPcov (G.head e) with ⟨Bh, hBhP, hhe⟩
    have huniq {v : Fin n} {Bv : Finset (Fin n)} (hBv : Bv ∈ P) (hv : v ∈ Bv) :
        ∀ B ∈ P, v ∈ B ↔ B = Bv := fun B hB =>
      ⟨fun h => by_contra fun hne => Finset.disjoint_left.mp (hPdisj B hB Bv hBv hne) h hv,
       fun h => h ▸ hv⟩
    by_cases hsame : Bt = Bh
    · have hnotCr : e ∉ crossMultiEdgeSet G P := by
        simp only [crossMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          not_not]
        exact ⟨Bt, hBtP, hte, hsame ▸ hhe⟩
      rw [ite_eq_right_iff.mpr fun h => absurd h hnotCr]
      refine Finset.sum_eq_zero fun B hB => ite_eq_right_iff.mpr fun hcut => ?_
      have := huniq hBtP hte B hB
      have := huniq hBhP hhe B hB
      grind
    · have hCr : e ∈ crossMultiEdgeSet G P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun B hB ⟨htB, hhB⟩ => hsame (((huniq hBtP hte B hB).mp htB).symm.trans
          ((huniq hBhP hhe B hB).mp hhB))⟩
      have hfilt : P.filter (fun B => e ∈ cutMultiEdgeSet G B) = {Bt, Bh} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hBP, hcut⟩ => ?_, fun h => h.elim (fun h => h ▸ ⟨hBtP, ?_⟩)
          (fun h => h ▸ ⟨hBhP, ?_⟩)⟩
        · have := huniq hBtP hte B hBP
          have := huniq hBhP hhe B hBP
          grind
        · have := huniq hBhP hhe Bt hBtP
          grind
        · have := huniq hBtP hte Bh hBhP
          grind
      rw [ite_eq_left_iff.mpr fun h => absurd hCr h, ← Finset.card_filter, hfilt,
        Finset.card_pair hsame]
  rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, smul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.mul_comm]

/-! ### 4. Edge-doubled multigraph for Jaeger's 8-flow theorem -/

/-- Edge-doubled multigraph `2G`, duplicating every edge of `G` twice. -/
def doubleMulti {n m : ℕ} (G : FinLoopMultigraph n m) : FinLoopMultigraph n (2 * m) where
  tail k := G.tail ⟨k.val / 2, by omega⟩
  head k := G.head ⟨k.val / 2, by omega⟩

/-- Doubling every edge doubles every vertex-cut size. -/
theorem cutMultiEdgeCount_doubleMulti {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) :
    cutMultiEdgeCount (doubleMulti G) S = 2 * cutMultiEdgeCount G S := by
  unfold cutMultiEdgeCount
  have hcard : ((Finset.univ : Finset (Fin 2)) ×ˢ cutMultiEdgeSet G S).card =
      (cutMultiEdgeSet (doubleMulti G) S).card :=
    Finset.card_bij (fun p _ => (⟨2 * p.snd.val + p.fst.val, by omega⟩ : Fin (2 * m)))
      (fun p hp => by
        have hdiv : (⟨(2 * p.snd.val + p.fst.val) / 2, by omega⟩ : Fin m) = p.snd :=
          Fin.ext <| by
            dsimp only
            omega
        simpa only [mem_cutMultiEdgeSet, doubleMulti, hdiv] using
          mem_cutMultiEdgeSet.mp (Finset.mem_product.mp hp).right)
      (fun p₁ _ p₂ _ hEq => by
        have hv : 2 * p₁.snd.val + p₁.fst.val = 2 * p₂.snd.val + p₂.fst.val := congrArg Fin.val hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun k hk => ⟨(⟨k.val % 2, Nat.mod_lt _ (by omega)⟩, ⟨k.val / 2, by omega⟩),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          mem_cutMultiEdgeSet.mpr (by simpa only [doubleMulti] using mem_cutMultiEdgeSet.mp hk)⟩,
        Fin.ext <| by
          dsimp only
          omega⟩)
  rw [← hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Projecting a spanning tree of `doubleMulti G` down to `G` yields a spanning tree of `G`. -/
theorem isMultiSpanningTree_image_double {n m : ℕ} (G : FinLoopMultigraph n m)
    {T : Finset (Fin (2 * m))} (hT : IsMultiSpanningTree (doubleMulti G) T) :
    IsMultiSpanningTree G (T.image fun k => (⟨k.val / 2, by omega⟩ : Fin m)) := by
  let proj : Fin (2 * m) → Fin m := fun k => ⟨k.val / 2, by omega⟩
  have hinj : Set.InjOn proj (T : Set (Fin (2 * m))) := fun k₁ hk₁ k₂ hk₂ hEq => by
    by_contra hne
    exact isMultiForest_acyclic hT.left hk₁ <| by
      have ht : (doubleMulti G).tail k₁ = (doubleMulti G).tail k₂ := congrArg G.tail hEq
      have hh : (doubleMulti G).head k₁ = (doubleMulti G).head k₂ := congrArg G.head hEq
      rw [ht, hh]
      exact multiEdgeConn_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hk₂⟩)
  have hadj (u v : Fin n) : MultiEdgeAdj G (T.image proj) u v ↔
      MultiEdgeAdj (doubleMulti G) T u v :=
    ⟨fun ⟨_, he, hend⟩ => by
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      exact ⟨k, hk, hend⟩,
     fun ⟨k, hk, hend⟩ => ⟨proj k, Finset.mem_image_of_mem proj hk, hend⟩⟩
  have hwalk (d : ℕ) (u v : Fin n) : MultiWalkIn G (T.image proj) d u v ↔
      MultiWalkIn (doubleMulti G) T d u v := by
    induction d generalizing v with
    | zero => exact Iff.rfl
    | succ d ih => simp only [MultiWalkIn, ih, hadj]
  have hcomp : multiCompCount G (T.image proj) = multiCompCount (doubleMulti G) T := by
    unfold multiCompCount MultiEdgeConn
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwalk]
  refine ⟨?_, hcomp.trans hT.right⟩
  unfold IsMultiForest
  rw [Finset.card_image_of_injOn hinj, hcomp]
  exact hT.left

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal
