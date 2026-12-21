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

/-- Reflexivity of `MultiEdgeConn`. -/
theorem multiEdgeConn_refl {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u : Fin n) : MultiEdgeConn G F u u :=
  multiWalkIn_mono_steps (Nat.zero_le n) rfl

/-- Connectivity from single-edge adjacency. -/
theorem multiEdgeConn_of_adj {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeAdj G F u v) : MultiEdgeConn G F u v :=
  multiWalkIn_mono_steps (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt))
    (Or.inr ⟨u, rfl, h⟩)

private theorem multiEdgeConn_of_mem {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {e : Fin m} (he : e ∈ F) : MultiEdgeConn G F (G.tail e) (G.head e) :=
  multiEdgeConn_of_adj ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

/-- Transitivity of `MultiEdgeConn`. -/
theorem multiEdgeConn_trans {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u w v : Fin n} (h₁ : MultiEdgeConn G F u w) (h₂ : MultiEdgeConn G F w v) :
    MultiEdgeConn G F u v := by
  let R (t : ℕ) : Finset (Fin n) := Finset.univ.filter (MultiWalkIn G F t u)
  have ⟨t, ht, heq⟩ : ∃ t < n, R t = R (t + 1) := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ t ≤ n, t + 1 ≤ (R t).card := Nat.rec
      (fun _ => Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      fun t ih ht => Nat.succ_le_of_lt <| (ih (by omega)).trans_lt <| Finset.card_lt_card <|
        lt_of_le_of_ne (fun _ hx => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hx).right⟩) (hno t (by omega))
    have := (hgrow n le_rfl).trans (Finset.card_le_univ (R n))
    simp only [Fintype.card_fin] at this; omega
  have hcl {a b} (h : MultiEdgeConn G F a b) (ha : a ∈ R t) : b ∈ R t :=
    multiEdgeConn_ind (P := fun x y => x ∈ R t → y ∈ R t) (fun _ => id)
      (fun ih hadj hx => heq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr ⟨_, (Finset.mem_filter.mp (ih hx)).right, hadj⟩⟩) h ha
  exact multiWalkIn_mono_steps ht.le (Finset.mem_filter.mp (hcl h₂ (hcl h₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, multiWalkIn_mono_steps (Nat.zero_le t) rfl⟩)))).right

/-- Symmetry of `MultiEdgeConn`. -/
theorem multiEdgeConn_symm {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeConn G F u v) : MultiEdgeConn G F v u :=
  multiEdgeConn_ind (P := fun a b => MultiEdgeConn G F b a) (multiEdgeConn_refl G F)
    (fun ih ⟨e, he, hend⟩ => multiEdgeConn_trans (multiEdgeConn_of_adj ⟨e, he, hend.symm⟩) ih) h

/-- Monotonicity of `MultiEdgeConn` under edge-set inclusion. -/
theorem multiEdgeConn_mono {n m : ℕ} {G : FinLoopMultigraph n m} {F₁ F₂ : Finset (Fin m)}
    (hsub : F₁ ⊆ F₂) {u v : Fin n} (h : MultiEdgeConn G F₁ u v) : MultiEdgeConn G F₂ u v :=
  multiEdgeConn_ind (P := fun a b => MultiEdgeConn G F₂ a b) (multiEdgeConn_refl G F₂)
    (fun ih ⟨e, he, hend⟩ => multiEdgeConn_trans ih (multiEdgeConn_of_adj ⟨e, hsub he, hend⟩)) h

/-- Connected component of `v` in `F`. -/
def multiComp {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => MultiEdgeConn G F v u

private theorem mem_multiComp {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {v u : Fin n} : u ∈ multiComp G F v ↔ MultiEdgeConn G F v u := by
  simp only [multiComp, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_multiComp_self {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : v ∈ multiComp G F v :=
  mem_multiComp.mpr (multiEdgeConn_refl G F v)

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
  mem_multiComp.mp (Finset.min'_mem (multiComp G F v) ⟨v, mem_multiComp_self G F v⟩)

private theorem multiCompRep_le {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    {v u : Fin n} (h : MultiEdgeConn G F v u) : multiCompRep G F v ≤ u :=
  Finset.min'_le _ u (mem_multiComp.mpr h)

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
  simp [multiCompCount, hconn]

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
  exact multiCompRep_eq_iff.mp
    ((Finset.mem_singleton.mp (hr ▸ multiCompRep_mem_compReps G S u)).trans
      (Finset.mem_singleton.mp (hr ▸ multiCompRep_mem_compReps G S v)).symm)

/-- If distinct vertices `u ≠ v` are connected in `F`, then some edge of `F` is incident to `u`. -/
theorem exists_incident_of_conn_ne {n m : ℕ} {G : FinLoopMultigraph n m}
    {F : Finset (Fin m)} {u v : Fin n} (hconn : MultiEdgeConn G F u v) (hne : u ≠ v) :
    ∃ e ∈ F, G.tail e = u ∨ G.head e = u :=
  multiEdgeConn_ind (P := fun x y => x ≠ y → ∃ e ∈ F, G.tail e = x ∨ G.head e = x)
    (fun _ h => absurd rfl h) (fun {x w _} ih ⟨e, heF, hend⟩ _ =>
      if hxw : x = w then ⟨e, heF, hxw ▸ hend.imp And.left And.right⟩ else ih hxw) hconn hne

/-! ### 2. Edge insertion, component-count drop, forests, and fundamental paths -/

/-- Reachability after inserting one edge `e`. -/
theorem multiEdgeConn_insert_iff {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (e : Fin m) (x y : Fin n) :
    MultiEdgeConn G (insert e F) x y ↔
      MultiEdgeConn G F x y ∨
        (MultiEdgeConn G F x (G.tail e) ∧ MultiEdgeConn G F (G.head e) y) ∨
        (MultiEdgeConn G F x (G.head e) ∧ MultiEdgeConn G F (G.tail e) y) := by
  let r := multiCompRep G F
  refine ⟨fun h => ?_, ?_⟩
  · simp only [← multiCompRep_eq_iff]
    refine multiEdgeConn_ind (P := fun a b => r a = r b ∨
        (r a = r (G.tail e) ∧ r (G.head e) = r b) ∨ (r a = r (G.head e) ∧ r (G.tail e) = r b))
      (fun _ => Or.inl rfl) (fun ih ⟨e', he', hend⟩ => ?_) h
    rcases Finset.mem_insert.mp he' with rfl | he'F
    · grind
    · grind [multiCompRep_eq_of_conn (multiEdgeConn_of_adj ⟨e', he'F, hend⟩)]
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact multiEdgeConn_mono (Finset.subset_insert e F) h
    all_goals
      exact multiCompRep_eq_iff.mp <| by
        grind [multiCompRep_eq_of_conn (multiEdgeConn_of_mem (G := G) (Finset.mem_insert_self e F)),
          multiCompRep_eq_of_conn (multiEdgeConn_mono (Finset.subset_insert e F) h1),
          multiCompRep_eq_of_conn (multiEdgeConn_mono (Finset.subset_insert e F) h2)]

private theorem multiCompCount_insert {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (e : Fin m) :
    multiCompCount G (insert e F) +
        (if MultiEdgeConn G F (G.tail e) (G.head e) then 0 else 1) =
      multiCompCount G F := by
  by_cases hc : MultiEdgeConn G F (G.tail e) (G.head e)
  · simp only [hc, ↓reduceIte, add_zero]
    exact congrArg Finset.card <| Finset.filter_congr fun _ _ => forall_congr' fun _ =>
      imp_congr_left <| (multiEdgeConn_insert_iff G F e _ _).trans <| by
        simp only [← multiCompRep_eq_iff]; grind [multiCompRep_eq_of_conn hc]
  · simp only [hc, ↓reduceIte]
    let r := multiCompRep G F
    set a := min (r (G.tail e)) (r (G.head e))
    set b := max (r (G.tail e)) (r (G.head e))
    have hne : r (G.tail e) ≠ r (G.head e) := fun h => hc (multiCompRep_eq_iff.mp h)
    have hrep : a ∈ compReps G F ∧ b ∈ compReps G F := by grind [multiCompRep_mem_compReps]
    have hins (x u : Fin n) : MultiEdgeConn G (insert e F) x u ↔
        r x = r u ∨ (r x = a ∧ r u = b) ∨ (r x = b ∧ r u = a) := by
      rw [multiEdgeConn_insert_iff]
      simp only [← multiCompRep_eq_iff]; grind
    rw [multiCompCount_eq_card_compReps, multiCompCount_eq_card_compReps,
      show compReps G (insert e F) = (compReps G F).erase b from Finset.ext fun x => by
        simp only [compReps, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hins]
        exact ⟨fun hx => ⟨fun hxb => by
            have := hx a (Or.inr (Or.inr ⟨(congrArg r hxb).trans (mem_compReps_iff.mp hrep.right),
              mem_compReps_iff.mp hrep.left⟩))
            grind, fun u hu => hx u (Or.inl (multiCompRep_eq_of_conn hu))⟩,
          fun ⟨hxb, hx⟩ u hu => by
            have hfx := mem_compReps_iff.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            grind [multiCompRep_le G F (multiEdgeConn_refl G F u)]⟩]
    exact Finset.card_erase_add_one hrep.right

private theorem card_add_multiCompCount_mono {n m : ℕ} (G : FinLoopMultigraph n m)
    {F₁ F₂ : Finset (Fin m)} (hsub : F₁ ⊆ F₂) :
    F₁.card + multiCompCount G F₁ ≤ F₂.card + multiCompCount G F₂ :=
  (Finset.union_sdiff_of_subset hsub) ▸ Finset.induction_on
    (motive := fun D => Disjoint F₁ D →
      F₁.card + multiCompCount G F₁ ≤ (F₁ ∪ D).card + multiCompCount G (F₁ ∪ D))
    (F₂ \ F₁) (by simp) (fun e s he ih hdisj => by
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert, Finset.card_insert_of_notMem (by simp [hdisj.left, he])]
      have := ih hdisj.right
      have := multiCompCount_insert G (F₁ ∪ s) e
      split_ifs at this <;> omega) Finset.disjoint_sdiff

/-- Forest characterization for inserting a new edge `e ∉ F`. -/
theorem isMultiForest_insert_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∉ F) :
    IsMultiForest G (insert e F) ↔
      IsMultiForest G F ∧ ¬ MultiEdgeConn G F (G.tail e) (G.head e) := by
  have hle := card_add_multiCompCount_mono G (Finset.empty_subset F)
  have hins := multiCompCount_insert G F e
  simp only [IsMultiForest, Finset.card_empty, multiCompCount_empty, zero_add,
    Finset.card_insert_of_notMem he] at hle ⊢
  split_ifs at hins <;> grind

/-- Every edge of a forest disconnects its endpoints upon deletion. -/
theorem isMultiForest_acyclic {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    (hF : IsMultiForest G F) {e : Fin m} (he : e ∈ F) :
    ¬ MultiEdgeConn G (F.erase e) (G.tail e) (G.head e) :=
  ((isMultiForest_insert_iff G (Finset.notMem_erase e F)).mp
    (by rwa [Finset.insert_erase he])).right

/-- Any subset of a forest is a forest. -/
theorem isMultiForest_subset {n m : ℕ} {G : FinLoopMultigraph n m}
    {F₁ F₂ : Finset (Fin m)} (hF₂ : IsMultiForest G F₂) (hsub : F₁ ⊆ F₂) :
    IsMultiForest G F₁ := by
  have h1 := card_add_multiCompCount_mono G (Finset.empty_subset F₁)
  have h2 := card_add_multiCompCount_mono G hsub
  simp only [IsMultiForest, Finset.card_empty, multiCompCount_empty, zero_add] at h1 hF₂ ⊢; omega

/-- Unique minimal connecting edge subset (fundamental path) between `u` and `v` in a forest `I`. -/
@[expose] def fundPath {n m : ℕ} (G : FinLoopMultigraph n m) (I : Finset (Fin m))
    (u v : Fin n) : Finset (Fin m) :=
  I.filter fun y => ¬ MultiEdgeConn G (I.erase y) u v

/-- `fundPath G I u v` connects `u` and `v` and is inclusion-minimal with that property. -/
theorem fundPath_spec {n m : ℕ} {G : FinLoopMultigraph n m} {I : Finset (Fin m)}
    (hI : IsMultiForest G I) {u v : Fin n} (huv : MultiEdgeConn G I u v) :
    MultiEdgeConn G (fundPath G I u v) u v ∧
      ∀ y ∈ fundPath G I u v, ¬ MultiEdgeConn G ((fundPath G I u v).erase y) u v := by
  rcases Finset.exists_min_image (I.powerset.filter fun K => MultiEdgeConn G K u v) Finset.card
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, huv⟩⟩ with ⟨K, hKc, hKmin⟩
  rcases Finset.mem_filter.mp hKc with ⟨hKp, hKconn⟩
  have hKsub : K ⊆ I := Finset.mem_powerset.mp hKp
  have hKmin_er (y : Fin m) (hyK : y ∈ K) (hc : MultiEdgeConn G (K.erase y) u v) : False :=
    not_lt_of_ge (hKmin (K.erase y) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset y K).trans hKsub), hc⟩))
      (Finset.card_erase_lt_of_mem hyK)
  have hKeq : K = fundPath G I u v := Finset.Subset.antisymm
    (fun y hyK => Finset.mem_filter.mpr ⟨hKsub hyK, fun hIy => by
      have hsub := Finset.erase_subset_erase y hKsub
      rcases (multiEdgeConn_insert_iff G (K.erase y) y u v).mp (by rwa [Finset.insert_erase hyK])
        with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hKmin_er y hyK h0
      all_goals
        exact isMultiForest_acyclic hI (hKsub hyK) <| multiCompRep_eq_iff.mp <| by
          grind [multiCompRep_eq_of_conn (multiEdgeConn_mono hsub h1),
            multiCompRep_eq_of_conn (multiEdgeConn_mono hsub h2), multiCompRep_eq_of_conn hIy]⟩)
    fun y hyP => by_contra fun hyK => (Finset.mem_filter.mp hyP).right <|
      multiEdgeConn_mono (F₂ := I.erase y)
        (fun x hx => Finset.mem_erase.mpr ⟨fun hxy => hyK (hxy ▸ hx), hKsub hx⟩) hKconn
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
  have hins := Finset.insert_erase (Finset.mem_univ e) ▸
    multiCompCount_insert G (Finset.univ.erase e) e
  unfold IsBridgeMultiEdge
  split_ifs at hins <;> grind

/-- A multigraph is bridgeless iff no vertex cut has size `1`. -/
theorem isBridgelessMulti_iff_cut_ne_one {n m : ℕ} (G : FinLoopMultigraph n m) :
    IsBridgelessMulti G ↔ ∀ S : Finset (Fin n), cutMultiEdgeCount G S ≠ 1 :=
  ⟨fun hbr S hcard => (Finset.card_eq_one.mp hcard).elim fun e heS =>
      hbr e ((isBridgeMultiEdge_iff_not_conn G e).mpr fun hc => by
        have hiff := multiEdgeConn_ind (P := fun a b => a ∈ S ↔ b ∈ S) (fun _ => Iff.rfl)
          (fun ih ⟨x', hx', hend⟩ => by
            have : x' ∉ cutMultiEdgeSet G S := by
              simpa only [heS, Finset.mem_singleton] using (Finset.mem_erase.mp hx').left
            grind) hc
        have : e ∈ cutMultiEdgeSet G S := heS ▸ Finset.mem_singleton_self e
        grind),
    fun hne1 e hbr => hne1 (multiComp G (Finset.univ.erase e) (G.tail e))
      (Finset.card_eq_one.mpr ⟨e, Finset.ext fun x => by
        have hnc := (isBridgeMultiEdge_iff_not_conn G e).mp hbr
        simp only [mem_cutMultiEdgeSet, mem_multiComp, Finset.mem_singleton, ← multiCompRep_eq_iff]
        exact ⟨fun hx => by_contra fun hxe => by
            grind [multiCompRep_eq_of_conn (multiEdgeConn_of_mem (G := G)
              (Finset.mem_erase.mpr ⟨hxe, Finset.mem_univ x⟩))],
          fun h => h.symm ▸ Or.inl ⟨rfl, fun h' => hnc (multiCompRep_eq_iff.mp h')⟩⟩⟩)⟩

private theorem mem_partition_eq_iff {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsFinVertPartition n P) {v : Fin n} {Bv : Finset (Fin n)} (hBv : Bv ∈ P)
    (hv : v ∈ Bv) {B : Finset (Fin n)} (hB : B ∈ P) : v ∈ B ↔ B = Bv :=
  ⟨fun h => by_contra fun hne => Finset.disjoint_left.mp (hP.right.left B hB Bv hBv hne) h hv,
   fun h => h ▸ hv⟩

/-- A spanning tree crosses any vertex partition `P` in at least `P.card - 1` edges. -/
theorem tree_cross_ge_of_partition {n m : ℕ} {G : FinLoopMultigraph n m}
    {T : Finset (Fin m)} (hT : IsMultiSpanningTree G T)
    {P : Finset (Finset (Fin n))} (hP : IsFinVertPartition n P) :
    P.card - 1 ≤ (T ∩ crossMultiEdgeSet G P).card := by
  set F := T \ crossMultiEdgeSet G P
  have hF_same {u v : Fin n} (h : MultiEdgeConn G F u v) : ∀ B ∈ P, u ∈ B → v ∈ B :=
    multiEdgeConn_ind (P := fun a b => ∀ B ∈ P, a ∈ B → b ∈ B) (fun _ _ _ hu => hu)
      (fun ih ⟨e, heF, hend⟩ B hBP hxB => by
        rcases (by simpa only [crossMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
            not_forall, not_not, exists_prop] using (Finset.mem_sdiff.mp heF).right :
            ∃ B', B' ∈ P ∧ G.tail e ∈ B' ∧ G.head e ∈ B') with ⟨B', hB'P, htB', hhB'⟩
        exact (mem_partition_eq_iff hP hB'P
            (hend.elim (fun h => h.left ▸ htB') (fun h => h.right ▸ hhB')) hBP).mp (ih B hBP hxB) ▸
          hend.elim (fun h => h.right ▸ hhB') (fun h => h.left ▸ htB')) h
  have hcomp_ge : P.card ≤ multiCompCount G F := by
    rw [multiCompCount_eq_card_compReps, ← Finset.card_attach]
    exact Finset.card_le_card_of_injOn (fun B => B.val.min' (hP.left B.val B.property))
      (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu =>
        Finset.min'_le _ u (hF_same hu B.val B.property (Finset.min'_mem _ _))⟩)
      (fun B₁ _ B₂ _ hEq => Subtype.ext <|
        (mem_partition_eq_iff hP B₂.property (Finset.min'_mem _ _) B₁.property).mp
          (by dsimp only at hEq; exact hEq ▸ Finset.min'_mem _ _))
  have hF_for : F.card + multiCompCount G F = n := isMultiForest_subset hT.left Finset.sdiff_subset
  have hT_for : T.card + multiCompCount G T = n := hT.left
  have hsplit : (T ∩ crossMultiEdgeSet G P).card + F.card = T.card :=
    Finset.card_inter_add_card_sdiff T _
  have := hT.right
  omega

/-- The connected components of an edge set `A` form a vertex partition of size `multiCompCount G A`
whose crossing edges all lie outside `A`. -/
theorem compPartition_spec {n m : ℕ} (G : FinLoopMultigraph n m) (A : Finset (Fin m)) :
    let P := (compReps G A).image (fun r => multiComp G A r)
    IsFinVertPartition n P ∧ P.card = multiCompCount G A ∧
      crossMultiEdgeSet G P ⊆ Finset.univ \ A :=
  ⟨⟨fun _ hB => (Finset.mem_image.mp hB).elim fun r ⟨_, hr⟩ => ⟨r, hr ▸ mem_multiComp_self G A r⟩,
    fun _ hB₁ _ hB₂ hne => (Finset.mem_image.mp hB₁).elim fun _ ⟨_, h1⟩ =>
      (Finset.mem_image.mp hB₂).elim fun _ ⟨_, h2⟩ => h1 ▸ h2 ▸
        Finset.disjoint_left.mpr fun _ hv1 hv2 => hne <| h1 ▸ h2 ▸ Finset.ext fun _ => by
          simp only [mem_multiComp, ← multiCompRep_eq_iff] at hv1 hv2 ⊢; grind,
    fun v => ⟨multiComp G A (multiCompRep G A v),
      Finset.mem_image_of_mem _ (multiCompRep_mem_compReps G A v),
      mem_multiComp.mpr (multiEdgeConn_symm (multiCompRep_conn G A v))⟩⟩,
    (multiCompCount_eq_card_compReps G A).symm ▸ Finset.card_image_of_injOn
      fun r₁ hr₁ r₂ hr₂ hEq => by
        grind [mem_compReps_iff.mp hr₁, mem_compReps_iff.mp hr₂,
          multiCompRep_eq_of_conn (mem_multiComp.mp (hEq ▸ mem_multiComp_self G A r₁))],
    fun e he => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heA =>
      (Finset.mem_filter.mp he).right _
        (Finset.mem_image_of_mem _ (multiCompRep_mem_compReps G A (G.tail e)))
        ⟨mem_multiComp.mpr (multiEdgeConn_symm (multiCompRep_conn G A _)),
         mem_multiComp.mpr (multiEdgeConn_trans (multiEdgeConn_symm (multiCompRep_conn G A _))
           (multiEdgeConn_of_mem heA))⟩⟩⟩

/-- Handshaking double-counting identity across a vertex partition `P`. -/
theorem sum_cutMultiEdgeCount_eq_two_mul_cross {n m : ℕ} (G : FinLoopMultigraph n m)
    {P : Finset (Finset (Fin n))} (hP : IsFinVertPartition n P) :
    (∑ B ∈ P, cutMultiEdgeCount G B) = 2 * crossMultiEdgeCount G P := by
  unfold cutMultiEdgeCount crossMultiEdgeCount
  rw [Finset.sum_congr rfl fun B _ => show (cutMultiEdgeSet G B).card =
        ∑ e : Fin m, if e ∈ cutMultiEdgeSet G B then 1 else 0 from by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter],
    Finset.sum_comm, Finset.sum_congr rfl fun e _ => show
      (∑ B ∈ P, if e ∈ cutMultiEdgeSet G B then 1 else 0) =
        if e ∈ crossMultiEdgeSet G P then 2 else 0 from by
      rcases hP.right.right (G.tail e) with ⟨Bt, hBtP, hte⟩
      rcases hP.right.right (G.head e) with ⟨Bh, hBhP, hhe⟩
      rw [← Finset.card_filter]
      split_ifs with hc
      · have hne : Bt ≠ Bh := fun h => (Finset.mem_filter.mp hc).right Bt hBtP ⟨hte, h ▸ hhe⟩
        rw [show P.filter (fun B => e ∈ cutMultiEdgeSet G B) = {Bt, Bh} by
          ext B
          grind [mem_partition_eq_iff hP hBtP hte, mem_partition_eq_iff hP hBhP hhe],
          Finset.card_pair hne]
      · have heq : Bt = Bh := by_contra fun hne => hc <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun B hB ⟨ht, hh⟩ => by
            grind [mem_partition_eq_iff hP hBtP hte hB, mem_partition_eq_iff hP hBhP hhe hB]⟩
        exact Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun B hB => by
          grind [mem_partition_eq_iff hP hBtP hte hB, mem_partition_eq_iff hP hBhP hhe hB],
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.mul_comm]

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
  conv_rhs => rw [← Fintype.card_fin 2, ← Finset.card_univ, ← Finset.card_product]
  refine (Finset.card_bij (fun p _ => (⟨2 * p.snd.val + p.fst.val, by omega⟩ : Fin (2 * m)))
    (fun p hp => by
      simpa only [mem_cutMultiEdgeSet, doubleMulti,
        show (⟨(2 * p.snd.val + p.fst.val) / 2, by omega⟩ : Fin m) = p.snd from
          Fin.ext (by dsimp only; omega)] using (Finset.mem_product.mp hp).right)
    (fun p₁ _ p₂ _ h => Prod.ext (Fin.ext (by grind [congrArg Fin.val h]))
      (Fin.ext (by grind [congrArg Fin.val h])))
    (fun k hk => ⟨((⟨k.val % 2, by omega⟩ : Fin 2), (⟨k.val / 2, by omega⟩ : Fin m)),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        by simpa only [mem_cutMultiEdgeSet, doubleMulti] using hk⟩,
      Fin.ext (by dsimp only; omega)⟩)).symm

/-- Projecting a spanning tree of `doubleMulti G` down to `G` yields a spanning tree of `G`. -/
theorem isMultiSpanningTree_image_double {n m : ℕ} (G : FinLoopMultigraph n m)
    {T : Finset (Fin (2 * m))} (hT : IsMultiSpanningTree (doubleMulti G) T) :
    IsMultiSpanningTree G (T.image fun k => (⟨k.val / 2, by omega⟩ : Fin m)) := by
  let proj : Fin (2 * m) → Fin m := fun k => ⟨k.val / 2, by omega⟩
  have hinj : Set.InjOn proj T := fun k₁ hk₁ k₂ hk₂ hEq => by_contra fun hne =>
    isMultiForest_acyclic hT.left hk₁ <| (congrArg G.tail hEq) ▸ (congrArg G.head hEq) ▸
      multiEdgeConn_of_mem (G := doubleMulti G) (Finset.mem_erase.mpr ⟨Ne.symm hne, hk₂⟩)
  have hwalk : ∀ d u v, MultiWalkIn G (T.image proj) d u v ↔ MultiWalkIn (doubleMulti G) T d u v :=
    Nat.rec (fun _ _ => Iff.rfl) fun _ ih _ _ => by
      simp only [MultiWalkIn, ih, MultiEdgeAdj, Finset.mem_image]
      exact or_congr_right (exists_congr fun _ => and_congr_right fun _ =>
        ⟨fun ⟨_, ⟨k, hk, rfl⟩, h⟩ => ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ => ⟨proj k, ⟨k, hk, rfl⟩, h⟩⟩)
  have hcomp : multiCompCount G (T.image proj) = multiCompCount (doubleMulti G) T :=
    congrArg Finset.card <| Finset.filter_congr fun _ _ => forall_congr' fun _ => by
      simp only [MultiEdgeConn, hwalk]
  exact (⟨by simpa only [IsMultiForest, Finset.card_image_of_injOn hinj, hcomp] using hT.left,
    hcomp.trans hT.right⟩ : IsMultiSpanningTree G (T.image proj))

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal
