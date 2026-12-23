/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite edge-indexed multigraphs, rank–nullity, and deletion–contraction

Defines finite edge-indexed multigraphs (`EdgeGraph`) with ordered endpoints permitting self-loops
and parallel edges, together with undirected connectivity (`EdgeAdj`, `WalkSteps`, `EdgeConn`),
connected components (`compCount`), graphic matroid rank (`edgeRank`) and nullity (`edgeNullity`),
edge classification (`IsLoop`, `IsBridge`, `IsOrdinary`), and the multigraph operations
`deleteEdge`, `contractEdge`, `edgeDisjointUnion`, and `flipOrient`.

Establishes the rank–nullity deletion and contraction identities used by the Tutte polynomial,
Crapo spanning-forest activity, Whitney NBC, Tutte flows, and Stanley reciprocity modules.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.EdgeGraph`: finite edge-indexed multigraph with ordered
  endpoints `ends : E → V × V`.
* `Cslib.Combinatorics.TuttePolynomial.EdgeAdj`, `WalkSteps`, `EdgeConn`, `connSetoid`:
  undirected adjacency, fixed-length walks, connectivity, and component setoid induced by an edge
  subset `A : Finset E`.
* `Cslib.Combinatorics.TuttePolynomial.compCount`, `edgeRank`, `edgeNullity`: connected component
  count, graphic matroid rank `|V| - compCount G A`, and nullity `|A| - edgeRank G A`.
* `Cslib.Combinatorics.TuttePolynomial.IsLoop`, `IsBridge`, `IsOrdinary`: loop, bridge, and
  ordinary edge predicates.
* `Cslib.Combinatorics.TuttePolynomial.deleteEdge`, `contractEdge`, `edgeDisjointUnion`,
  `flipOrient`: deletion `G \ e`, contraction `G / e`, disjoint union `G₁ ⊔ G₂`, and orientation
  reversal.
* `Cslib.Combinatorics.TuttePolynomial.liftDelSet`: embedding of edge subsets of `G \ e` into `G`.

## Main results

* `Cslib.Combinatorics.TuttePolynomial.edgeConn_insert_iff`: connectivity characterization under
  inserting a single edge.
* `Cslib.Combinatorics.TuttePolynomial.edgeRank_insert`,
  `Cslib.Combinatorics.TuttePolynomial.edgeRank_mono`: single-edge rank updates and monotonicity.
* `Cslib.Combinatorics.TuttePolynomial.edgeRank_deleteEdge`,
  `Cslib.Combinatorics.TuttePolynomial.edgeRank_contractEdge`: graphic matroid rank under edge
  deletion and contraction.
* `Cslib.Combinatorics.TuttePolynomial.edgeConn_singleton_iff`: connectivity induced by a single
  edge `{e}`.

## Implementation notes

* All connectivity and rank–nullity definitions carry computable `Decidable` instances, with
  `instDecidableEdgeConn` proved by bounding shortest walk length below `Fintype.card V` via the
  pigeonhole principle (`edgeConn_iff_exists_walkSteps_lt_card`).
* Edge contraction `contractEdge G e` identifies the endpoints of `e` in
  `Quotient (connSetoid G {e})`, keeping vertex and edge types in the same universe `u` so
  deletion–contraction induction works uniformly without universe lifts.
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

/-- Finite edge-indexed multigraph on vertex type `V` and edge type `E`, with ordered endpoints
`ends e` (allowing self-loops `(ends e).fst = (ends e).snd` and parallel edges). -/
structure EdgeGraph (V : Type u) (E : Type u) where
  /-- Ordered endpoint pair `(tail, head)` of each edge. -/
  ends : E → V × V

variable {V V₁ V₂ E E₁ E₂ : Type u}

/-- Undirected adjacency induced by an edge subset `A : Finset E`. -/
@[expose] def EdgeAdj (G : EdgeGraph V E) (A : Finset E) (u v : V) : Prop :=
  ∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)

instance instDecidableEdgeAdj [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) : Decidable (EdgeAdj G A u v) :=
  inferInstanceAs (Decidable (∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)))

/-- Existence of an undirected walk of exact length `k` using edges in `A`. -/
@[expose] def WalkSteps (G : EdgeGraph V E) (A : Finset E) :
    ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, WalkSteps G A k u w ∧ EdgeAdj G A w v

instance instDecidableWalkSteps [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ∀ k u v, Decidable (WalkSteps G A k u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | k + 1, _, _ =>
    letI := instDecidableWalkSteps G A k
    Fintype.decidableExistsFintype

/-- Undirected connectivity relation induced by edge subset `A`. -/
@[expose] def EdgeConn (G : EdgeGraph V E) (A : Finset E) (u v : V) : Prop :=
  Relation.EqvGen (EdgeAdj G A) u v

section WalkDecidability

private theorem walkSteps_trans {G : EdgeGraph V E} {A : Finset E} {k₁ k₂ : ℕ} {a b c : V}
    (h₁ : WalkSteps G A k₁ a b) (h₂ : WalkSteps G A k₂ b c) :
    WalkSteps G A (k₁ + k₂) a c := by
  induction k₂ generalizing c with
  | zero => exact (show b = c from h₂) ▸ h₁
  | succ k₂ ih =>
    rcases h₂ with ⟨z, hz, hzc⟩
    exact ⟨z, ih hz, hzc⟩

private theorem walkSteps_symm {G : EdgeGraph V E} {A : Finset E} {k : ℕ} {a b : V}
    (hw : WalkSteps G A k a b) : WalkSteps G A k b a := by
  induction k generalizing b with
  | zero => exact hw.symm
  | succ k ih =>
    rcases hw with ⟨w, hw, e, he, hwb⟩
    have h1 : WalkSteps G A 1 b w := ⟨b, rfl, e, he, hwb.symm⟩
    simpa only [Nat.add_comm] using walkSteps_trans h1 (ih hw)

private theorem walkSteps_to_fin_path {G : EdgeGraph V E} {A : Finset E} {k : ℕ} {a b : V}
    (hw : WalkSteps G A k a b) :
    ∃ f : Fin (k + 1) → V, f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, EdgeAdj G A (f i.castSucc) (f i.succ) := by
  induction k generalizing b with
  | zero =>
    obtain rfl : a = b := hw
    exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
  | succ k ih =>
    rcases hw with ⟨w, hw, hwb⟩
    obtain ⟨f, h0, hlast, hstep⟩ := ih hw
    refine ⟨Fin.snoc f b, by simp [Fin.snoc, h0], by simp [Fin.snoc], fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [Fin.snoc, hlast] using hwb
    | cast j => simpa [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hstep j

private theorem walkSteps_slice {G : EdgeGraph V E} {A : Finset E} {k : ℕ}
    (f : Fin (k + 1) → V)
    (hstep : ∀ i : Fin k, EdgeAdj G A (f i.castSucc) (f i.succ))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    WalkSteps G A (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [WalkSteps]
    · rw [show b + 1 - a = (b - a) + 1 by omega]
      exact ⟨f ⟨b, by omega⟩, ih (by omega) (by omega), hstep ⟨b, by omega⟩⟩

/-- Two vertices are connected in `(V, A)` iff they are joined by a walk of length `< |V|`. -/
private theorem edgeConn_iff_exists_walkSteps_lt_card [Fintype V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) :
    EdgeConn G A u v ↔ ∃ k ∈ range (Fintype.card V), WalkSteps G A k u v := by
  constructor
  · intro h
    have hex : ∃ k, WalkSteps G A k u v := by
      induction h with
      | rel a b hab => exact ⟨1, a, rfl, hab⟩
      | refl a => exact ⟨0, rfl⟩
      | symm _ _ _ ih => exact ih.imp fun _ => walkSteps_symm
      | trans _ _ _ _ _ ih1 ih2 =>
        obtain ⟨k₁, h₁⟩ := ih1
        obtain ⟨k₂, h₂⟩ := ih2
        exact ⟨k₁ + k₂, walkSteps_trans h₁ h₂⟩
    obtain ⟨k, hk⟩ := hex
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hlt : k < Fintype.card V
      · exact ⟨k, mem_range.mpr hlt, hk⟩
      · obtain ⟨f, h0, hlast, hstep⟩ := walkSteps_to_fin_path hk
        have hcard : Fintype.card V < Fintype.card (Fin (k + 1)) := by
          rw [Fintype.card_fin]
          omega
        obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        wlog hij : i < j generalizing i j
        · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
        have hw1 : WalkSteps G A i.val u (f i) := by
          simpa [h0] using walkSteps_slice f hstep (a := 0) (b := i.val) (Nat.zero_le _) (by omega)
        have hw2 : WalkSteps G A (k - j.val) (f i) v := by
          simpa [hfij, ← hlast, Fin.last] using
            walkSteps_slice f hstep (a := j.val) (b := k) (by omega) le_rfl
        exact ih (i.val + (k - j.val)) (by omega) (walkSteps_trans hw1 hw2)
  · rintro ⟨k, _, hk⟩
    clear ‹k ∈ range (Fintype.card V)›
    induction k generalizing v with
    | zero => exact (show u = v from hk) ▸ Relation.EqvGen.refl u
    | succ k ih =>
      rcases hk with ⟨w, hw, hwv⟩
      exact Relation.EqvGen.trans _ _ _ (ih w hw) (Relation.EqvGen.rel _ _ hwv)

end WalkDecidability

instance instDecidableEdgeConn [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) : Decidable (EdgeConn G A u v) :=
  decidable_of_iff (∃ k ∈ range (Fintype.card V), WalkSteps G A k u v)
    (by exact (edgeConn_iff_exists_walkSteps_lt_card G A u v).symm)

/-- Connected-component equivalence relation on `V` induced by `A`. -/
@[expose] def connSetoid (G : EdgeGraph V E) (A : Finset E) : Setoid V where
  r := EdgeConn G A
  iseqv := Relation.EqvGen.equivalence _

instance instDecidableRelConnSetoid [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : DecidableRel (connSetoid G A).r :=
  instDecidableEdgeConn G A

/-- Number of connected components of `(V, A)`. -/
@[expose] def compCount [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  Fintype.card (Quotient (connSetoid G A))

/-- Graphic matroid rank `|V| - compCount G A` of an edge subset `A`. -/
@[expose, scoped grind =] def edgeRank [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  Fintype.card V - compCount G A

/-- Nullity `|A| - edgeRank G A` of an edge subset `A`. -/
@[expose] def edgeNullity [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  A.card - edgeRank G A

/-- An edge `e` is a self-loop when its two endpoints coincide. -/
@[expose, scoped grind =] def IsLoop (G : EdgeGraph V E) (e : E) : Prop :=
  (G.ends e).fst = (G.ends e).snd

/-- An edge `e` is a bridge (isthmus / coloop) when deleting `e` disconnects its endpoints. -/
@[expose, scoped grind =] def IsBridge [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (e : E) : Prop :=
  ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd

/-- An edge `e` is ordinary when it is neither a loop nor a bridge. -/
structure IsOrdinary [Fintype E] [DecidableEq E] (G : EdgeGraph V E) (e : E) : Prop where
  /-- The edge is not a self-loop. -/
  not_loop : ¬ IsLoop G e
  /-- The edge is not a bridge. -/
  not_bridge : ¬ IsBridge G e

scoped grind_pattern IsOrdinary.not_loop => IsOrdinary G e

/-- Edge deletion `G \ e`, keeping vertices `V` and restricting to edges `{e' : E // e' ≠ e}`. -/
@[expose] def deleteEdge (G : EdgeGraph V E) (e : E) : EdgeGraph V {e' : E // e' ≠ e} where
  ends e' := G.ends e'.val

/-- Endpoints of an edge in `deleteEdge G e`. -/
@[simp, scoped grind =] theorem deleteEdge_ends (G : EdgeGraph V E) (e : E)
    (e' : {e' : E // e' ≠ e}) : (deleteEdge G e).ends e' = G.ends e'.val := rfl

/-- Edge contraction `G / e`, identifying the endpoints of `e` in `Quotient (connSetoid G {e})`. -/
@[expose] def contractEdge (G : EdgeGraph V E) (e : E) :
    EdgeGraph (Quotient (connSetoid G {e})) {e' : E // e' ≠ e} where
  ends e' := (Quotient.mk _ (G.ends e'.val).fst, Quotient.mk _ (G.ends e'.val).snd)

/-- Endpoints of an edge in `contractEdge G e`. -/
@[simp, scoped grind =] theorem contractEdge_ends (G : EdgeGraph V E) (e : E)
    (e' : {e' : E // e' ≠ e}) :
    (contractEdge G e).ends e' =
      (Quotient.mk (connSetoid G {e}) (G.ends e'.val).fst,
       Quotient.mk (connSetoid G {e}) (G.ends e'.val).snd) := rfl

/-- Disjoint union `G₁ ⊔ G₂` of two edge-indexed multigraphs. -/
@[expose] def edgeDisjointUnion (G₁ : EdgeGraph V₁ E₁) (G₂ : EdgeGraph V₂ E₂) :
    EdgeGraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  ends
    | Sum.inl e₁ => (Sum.inl (G₁.ends e₁).fst, Sum.inl (G₁.ends e₁).snd)
    | Sum.inr e₂ => (Sum.inr (G₂.ends e₂).fst, Sum.inr (G₂.ends e₂).snd)

/-- Endpoints of a left edge in `edgeDisjointUnion G₁ G₂`. -/
@[simp, scoped grind =] theorem edgeDisjointUnion_ends_inl (G₁ : EdgeGraph V₁ E₁)
    (G₂ : EdgeGraph V₂ E₂) (e₁ : E₁) :
    (edgeDisjointUnion G₁ G₂).ends (Sum.inl e₁) =
      (Sum.inl (G₁.ends e₁).fst, Sum.inl (G₁.ends e₁).snd) := rfl

/-- Endpoints of a right edge in `edgeDisjointUnion G₁ G₂`. -/
@[simp, scoped grind =] theorem edgeDisjointUnion_ends_inr (G₁ : EdgeGraph V₁ E₁)
    (G₂ : EdgeGraph V₂ E₂) (e₂ : E₂) :
    (edgeDisjointUnion G₁ G₂).ends (Sum.inr e₂) =
      (Sum.inr (G₂.ends e₂).fst, Sum.inr (G₂.ends e₂).snd) := rfl

/-- Reverse the orientation of edges selected by `s : E → Bool`. -/
@[expose] def flipOrient (G : EdgeGraph V E) (s : E → Bool) : EdgeGraph V E where
  ends e := if s e then ((G.ends e).snd, (G.ends e).fst) else G.ends e

/-- Endpoints of an edge in `flipOrient G s`. -/
@[simp, scoped grind =] theorem flipOrient_ends (G : EdgeGraph V E) (s : E → Bool) (e : E) :
    (flipOrient G s).ends e = if s e then ((G.ends e).snd, (G.ends e).fst) else G.ends e := rfl

/-! ### Core Rank–Nullity, Deletion, and Contraction Infrastructure -/

section RankNullity

/-- Connectivity is monotone in the edge subset. -/
theorem edgeConn_mono {G : EdgeGraph V E} {A B : Finset E} (hAB : A ⊆ B)
    {u v : V} (h : EdgeConn G A u v) : EdgeConn G B u v :=
  Relation.EqvGen.mono (fun _ _ ⟨e, he, hends⟩ => ⟨e, hAB he, hends⟩) _ _ h

/-- Endpoints of an edge in `A` are connected in `(V, A)`. -/
theorem edgeConn_of_mem {G : EdgeGraph V E} {A : Finset E} {e : E} (he : e ∈ A) :
    EdgeConn G A (G.ends e).fst (G.ends e).snd :=
  Relation.EqvGen.rel _ _ ⟨e, he, Or.inl Prod.mk.eta.symm⟩

/-- Two multigraphs on the same vertex type with identical connectivity have the same component
count. -/
theorem compCount_eq_of_edgeConn_iff [Fintype V] [DecidableEq V]
    {G₁ : EdgeGraph V E₁} {G₂ : EdgeGraph V E₂} {A₁ : Finset E₁} {A₂ : Finset E₂}
    (h : ∀ a b : V, EdgeConn G₁ A₁ a b ↔ EdgeConn G₂ A₂ a b) :
    compCount G₁ A₁ = compCount G₂ A₂ :=
  Fintype.card_congr
    { toFun := Quotient.lift (Quotient.mk (connSetoid G₂ A₂)) fun a b hab =>
        Quotient.sound ((h a b).mp hab)
      invFun := Quotient.lift (Quotient.mk (connSetoid G₁ A₁)) fun a b hab =>
        Quotient.sound ((h a b).mpr hab)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- In the empty edge set, two vertices are connected iff they are equal. -/
@[simp, scoped grind =] theorem edgeConn_empty_iff (G : EdgeGraph V E) (u v : V) :
    EdgeConn G ∅ u v ↔ u = v :=
  ⟨Relation.eqvGen_le (r := EdgeAdj G ∅) (r' := Eq)
      (fun _ _ ⟨e, he, _⟩ => absurd he (notMem_empty e)) u v,
   fun h => h ▸ Relation.EqvGen.refl u⟩

/-- The empty edge set has `Fintype.card V` connected components. -/
@[simp, scoped grind =] theorem compCount_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    compCount G ∅ = Fintype.card V := by
  classical
  refine Fintype.card_congr
    { toFun := Quotient.lift id fun a b h => (edgeConn_empty_iff G a b).mp h
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }

/-- Removing one element `e` from a finite type `E` decreases its cardinality by `1`. -/
theorem card_subtype_ne [Fintype E] [DecidableEq E] (e : E) :
    Fintype.card {e' : E // e' ≠ e} + 1 = Fintype.card E := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  omega

/-- The empty edge set has graphic matroid rank `0`. -/
@[simp, scoped grind =] theorem edgeRank_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    edgeRank G ∅ = 0 := by
  classical
  grind

/-- Inserting an edge `e` merges the connected components of its two endpoints. -/
theorem edgeConn_insert_iff [DecidableEq E] (G : EdgeGraph V E) (A : Finset E) (e : E)
    (a b : V) :
    EdgeConn G (insert e A) a b ↔
      EdgeConn G A a b ∨
      (EdgeConn G A a (G.ends e).fst ∧ EdgeConn G A (G.ends e).snd b) ∨
      (EdgeConn G A a (G.ends e).snd ∧ EdgeConn G A (G.ends e).fst b) := by
  let q := Quotient.mk (connSetoid G A)
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  have hq : ∀ x y, EdgeConn G A x y ↔ q x = q y := fun _ _ =>
    (Quotient.eq (r := connSetoid G A)).symm
  simp only [hq]
  let R : V → V → Prop := fun x y =>
    q x = q y ∨ (q x = q u ∧ q v = q y) ∨ (q x = q v ∧ q u = q y)
  have : IsEquiv V R :=
    { refl := fun _ => Or.inl rfl
      symm := fun _ _ _ => by grind
      trans := fun _ _ _ _ _ => by grind }
  constructor
  · refine Relation.eqvGen_le (r := EdgeAdj G (insert e A)) (r' := R) ?_ a b
    rintro x y ⟨f, hf, hends⟩
    rcases mem_insert.mp hf with rfl | hfA
    · rcases hends with h1 | h2
      · simp only [Prod.ext_iff] at h1
        exact Or.inr (Or.inl ⟨by rw [← h1.1], by rw [← h1.2]⟩)
      · simp only [Prod.ext_iff] at h2
        exact Or.inr (Or.inr ⟨by rw [← h2.2], by rw [← h2.1]⟩)
    · exact Or.inl (Quotient.sound (s := connSetoid G A)
        (Relation.EqvGen.rel x y ⟨f, hfA, hends⟩))
  · intro h
    let q' := Quotient.mk (connSetoid G (insert e A))
    have huv : q' u = q' v :=
      Quotient.sound (s := connSetoid G (insert e A)) (edgeConn_of_mem (mem_insert_self e A))
    have hlift : ∀ x y, q x = q y → q' x = q' y := fun _ _ hxy =>
      Quotient.sound (s := connSetoid G (insert e A))
        (edgeConn_mono (subset_insert e A) (Quotient.exact (s := connSetoid G A) hxy))
    exact Quotient.exact (s := connSetoid G (insert e A)) (show q' a = q' b by grind)

/-- Inserting an edge whose endpoints are already connected preserves `compCount`. -/
@[scoped grind =] theorem compCount_insert_of_conn [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E)
    (hconn : EdgeConn G A (G.ends e).fst (G.ends e).snd) :
    compCount G (insert e A) = compCount G A := by
  refine compCount_eq_of_edgeConn_iff fun a b => ?_
  rw [edgeConn_insert_iff]
  let q := Quotient.mk (connSetoid G A)
  have hq : ∀ x y, EdgeConn G A x y ↔ q x = q y := fun _ _ =>
    (Quotient.eq (r := connSetoid G A)).symm
  have hquv : q (G.ends e).fst = q (G.ends e).snd := Quotient.sound (s := connSetoid G A) hconn
  simp only [hq]
  grind

/-- Inserting an edge between distinct components decreases `compCount` by `1`. -/
private theorem compCount_insert_of_not_conn [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E)
    (hnot : ¬ EdgeConn G A (G.ends e).fst (G.ends e).snd) :
    compCount G (insert e A) + 1 = compCount G A := by
  let q := Quotient.mk (connSetoid G A)
  have hne : q (G.ends e).fst ≠ q (G.ends e).snd :=
    fun h => hnot (Quotient.exact (s := connSetoid G A) h)
  let toSub : Quotient (connSetoid G (insert e A)) →
      {x : Quotient (connSetoid G A) // x ≠ q (G.ends e).snd} :=
    Quotient.lift
      (fun a => if h : q a = q (G.ends e).snd then ⟨q (G.ends e).fst, hne⟩ else ⟨q a, h⟩)
      fun a b hab => by
        rcases (edgeConn_insert_iff G A e a b).mp hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [show q a = q b from Quotient.sound (s := connSetoid G A) h]
        · simp only [show q a = q (G.ends e).fst from Quotient.sound (s := connSetoid G A) h1,
            show q b = q (G.ends e).snd from (Quotient.sound (s := connSetoid G A) h2).symm,
            hne, ↓reduceDIte]
        · simp only [show q a = q (G.ends e).snd from Quotient.sound (s := connSetoid G A) h1,
            show q b = q (G.ends e).fst from (Quotient.sound (s := connSetoid G A) h2).symm,
            hne, ↓reduceDIte]
  let ofSub : {x : Quotient (connSetoid G A) // x ≠ q (G.ends e).snd} →
      Quotient (connSetoid G (insert e A)) :=
    fun s => Quotient.lift (Quotient.mk (connSetoid G (insert e A)))
      (fun _ _ h => Quotient.sound (s := connSetoid G (insert e A))
        (edgeConn_mono (subset_insert e A) h)) s.val
  have hequiv : Quotient (connSetoid G (insert e A)) ≃
      {x : Quotient (connSetoid G A) // x ≠ q (G.ends e).snd} :=
    { toFun := toSub
      invFun := ofSub
      left_inv := fun x => Quotient.inductionOn x fun a => by
        simp only [toSub, ofSub, Quotient.lift_mk]
        split_ifs with ha
        · exact Quotient.sound (s := connSetoid G (insert e A))
            ((edgeConn_insert_iff G A e (G.ends e).fst a).mpr
              (Or.inr (Or.inl ⟨Relation.EqvGen.refl _,
                Relation.EqvGen.symm _ _ (Quotient.exact (s := connSetoid G A) ha)⟩)))
        · rfl
      right_inv := fun ⟨x, hx⟩ => Quotient.inductionOn x (fun a ha => by
        simp only [toSub, ofSub, Quotient.lift_mk, q] at ha ⊢
        simp only [ha, ↓reduceDIte]) hx }
  change Fintype.card (Quotient (connSetoid G (insert e A))) + 1 = Fintype.card _
  rw [Fintype.card_congr hequiv]
  exact card_subtype_ne (q (G.ends e).snd)

local grind_pattern compCount_insert_of_not_conn => compCount G (insert e A)

/-- Every edge subset has at most `Fintype.card V` connected components. -/
theorem compCount_le_card [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : compCount G A ≤ Fintype.card V := by
  classical
  induction A using Finset.induction_on with
  | empty => grind
  | insert e A _ ih =>
    by_cases hc : EdgeConn G A (G.ends e).fst (G.ends e).snd <;> grind

scoped grind_pattern compCount_le_card => compCount G A

/-- Rank update when inserting a single edge `e`. -/
@[scoped grind =] theorem edgeRank_insert [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E) :
    edgeRank G (insert e A) =
      if EdgeConn G A (G.ends e).fst (G.ends e).snd then edgeRank G A else edgeRank G A + 1 := by
  split_ifs with hc <;> grind

/-- Graphic matroid rank of `A` is bounded above by `A.card`. -/
theorem edgeRank_le_card [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : edgeRank G A ≤ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => grind
  | insert e A he ih =>
    rw [edgeRank_insert, card_insert_of_notMem he]
    split_ifs <;> omega

scoped grind_pattern edgeRank_le_card => edgeRank G A

/-- Graphic matroid rank is monotone with respect to subset inclusion. -/
theorem edgeRank_mono [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) {A B : Finset E} (hAB : A ⊆ B) : edgeRank G A ≤ edgeRank G B := by
  classical
  rw [← union_sdiff_of_subset hAB]
  generalize B \ A = D
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    rw [union_insert, edgeRank_insert]
    split_ifs <;> omega

/-- Every edge subset has rank at most `edgeRank G univ`. -/
theorem edgeRank_le_univ [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : edgeRank G A ≤ edgeRank G univ :=
  edgeRank_mono G (subset_univ A)

scoped grind_pattern edgeRank_le_univ => edgeRank G A

/-- Embedding of edge subsets `Finset {e' : E // e' ≠ e}` of `G \ e` into `Finset E`. -/
@[expose] def liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) : Finset E :=
  B.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `liftDelSet`. -/
theorem mem_liftDelSet_iff {e : E} {B : Finset {e' : E // e' ≠ e}} {y : E} :
    y ∈ liftDelSet B ↔ ∃ x ∈ B, x.val = y := by
  simp only [liftDelSet, mem_map, Function.Embedding.coeFn_mk]

/-- Membership of a lifted non-deleted edge in `liftDelSet B`. -/
@[simp, scoped grind =] theorem val_mem_liftDelSet_iff {e : E} {B : Finset {e' : E // e' ≠ e}}
    {x : {e' : E // e' ≠ e}} : x.val ∈ liftDelSet B ↔ x ∈ B := by
  simp only [liftDelSet, mem_map, Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right]

/-- The deleted edge `e` never belongs to `liftDelSet B`. -/
@[simp] theorem not_mem_liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) :
    e ∉ liftDelSet B := by
  simp only [liftDelSet, mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨⟨e', he'⟩, _, h⟩
  exact he' h

/-- `liftDelSet` preserves cardinality. -/
@[simp, scoped grind =] theorem card_liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) :
    (liftDelSet B).card = B.card :=
  card_map _

/-- `liftDelSet` commutes with `Finset.erase`. -/
@[simp, scoped grind =] theorem liftDelSet_erase [DecidableEq E] {e : E}
    (B : Finset {e' : E // e' ≠ e}) (x : {e' : E // e' ≠ e}) :
    liftDelSet (B.erase x) = (liftDelSet B).erase x.val :=
  Finset.map_erase _ _ _

/-- `liftDelSet` commutes with `insert`. -/
@[simp, scoped grind =] theorem liftDelSet_insert [DecidableEq E] {e : E}
    (B : Finset {e' : E // e' ≠ e}) (x : {e' : E // e' ≠ e}) :
    liftDelSet (insert x B) = insert x.val (liftDelSet B) :=
  Finset.map_insert _ _ _

/-- `liftDelSet` maps `univ` of `{e' : E // e' ≠ e}` to `univ.erase e`. -/
@[simp, scoped grind =] theorem liftDelSet_univ [Fintype E] [DecidableEq E] (e : E) :
    liftDelSet (univ : Finset {e' : E // e' ≠ e}) = univ.erase e := by
  ext x
  simp only [liftDelSet, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_erase,
    and_true]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Adjacency in `deleteEdge G e` matches adjacency in `G` on `liftDelSet B`. -/
private theorem edgeAdj_deleteEdge_iff (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeAdj (deleteEdge G e) B a b ↔ EdgeAdj G (liftDelSet B) a b := by
  simp only [EdgeAdj, deleteEdge_ends, liftDelSet, mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨f, hf, hends⟩ => ⟨f.val, ⟨f, hf, rfl⟩, hends⟩,
    fun ⟨_, ⟨f', hf', rfl⟩, hends⟩ => ⟨f', hf', hends⟩⟩

/-- Connectivity in `deleteEdge G e` matches connectivity in `G` on `liftDelSet B`. -/
@[simp, scoped grind =] theorem edgeConn_deleteEdge_iff (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeConn (deleteEdge G e) B a b ↔ EdgeConn G (liftDelSet B) a b :=
  ⟨Relation.EqvGen.mono (fun x y h => (edgeAdj_deleteEdge_iff G e B x y).mp h) a b,
   Relation.EqvGen.mono (fun x y h => (edgeAdj_deleteEdge_iff G e B x y).mpr h) a b⟩

/-- Component count in `deleteEdge G e` equals component count in `G` on `liftDelSet B`. -/
@[local grind =] private theorem compCount_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    compCount (deleteEdge G e) B = compCount G (liftDelSet B) :=
  compCount_eq_of_edgeConn_iff (edgeConn_deleteEdge_iff G e B)

/-- Rank in `deleteEdge G e` equals rank in `G` on `liftDelSet B`. -/
@[simp, scoped grind =] theorem edgeRank_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    edgeRank (deleteEdge G e) B = edgeRank G (liftDelSet B) := by
  classical
  grind

/-- Connectivity in `contractEdge G e` matches connectivity in `G` on `insert e (liftDelSet B)`. -/
private theorem edgeConn_contractEdge_iff [DecidableEq E] (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeConn (contractEdge G e) B (Quotient.mk (connSetoid G {e}) a)
        (Quotient.mk (connSetoid G {e}) b) ↔
      EdgeConn G (insert e (liftDelSet B)) a b := by
  let q := Quotient.mk (connSetoid G {e})
  let qG := Quotient.mk (connSetoid G (insert e (liftDelSet B)))
  let qC := Quotient.mk (connSetoid (contractEdge G e) B)
  constructor
  · intro h
    let φ : Quotient (connSetoid G {e}) → Quotient (connSetoid G (insert e (liftDelSet B))) :=
      Quotient.lift qG fun x y hxy =>
        Quotient.sound (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) hxy)
    have hφ : ∀ x y, EdgeConn (contractEdge G e) B x y → φ x = φ y :=
      Relation.eqvGen_le (r := EdgeAdj (contractEdge G e) B) (r' := fun x y => φ x = φ y)
        (by
          rintro x y ⟨f, hf, h1 | h2⟩
          · simp only [contractEdge_ends, Prod.mk.injEq] at h1
            rw [← h1.1, ← h1.2]
            exact Quotient.sound (edgeConn_of_mem
              (mem_insert_of_mem (val_mem_liftDelSet_iff.mpr hf)))
          · simp only [contractEdge_ends, Prod.mk.injEq] at h2
            rw [← h2.2, ← h2.1]
            exact (Quotient.sound
              (edgeConn_of_mem (mem_insert_of_mem (val_mem_liftDelSet_iff.mpr hf)))).symm)
    exact Quotient.exact (hφ (q a) (q b) h)
  · intro h
    have hψ : ∀ x y, EdgeConn G (insert e (liftDelSet B)) x y → qC (q x) = qC (q y) :=
      Relation.eqvGen_le (r := EdgeAdj G (insert e (liftDelSet B)))
        (r' := fun x y => qC (q x) = qC (q y))
        (by
          rintro x y ⟨f, hf, hends⟩
          rcases mem_insert.mp hf with rfl | hfB
          · exact congrArg qC
              (Quotient.sound (Relation.EqvGen.rel x y ⟨f, mem_singleton_self f, hends⟩))
          · rcases mem_liftDelSet_iff.mp hfB with ⟨f', hf', rfl⟩
            refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨f', hf', ?_⟩)
            rcases hends with h1 | h2
            · simp only [Prod.ext_iff] at h1
              exact Or.inl (by simp [q, h1.1, h1.2])
            · simp only [Prod.ext_iff] at h2
              exact Or.inr (by simp [q, h2.1, h2.2]))
    exact Quotient.exact (hψ a b h)

/-- Component count in `contractEdge G e` equals component count in `G` on
`insert e (liftDelSet B)`. -/
@[local grind =] private theorem compCount_contractEdge [Fintype V] [DecidableEq V]
    [DecidableEq E] (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    compCount (contractEdge G e) B = compCount G (insert e (liftDelSet B)) :=
  Fintype.card_congr
    { toFun := Quotient.lift
        (Quotient.lift (Quotient.mk (connSetoid G (insert e (liftDelSet B))))
          fun _ _ h => Quotient.sound
            (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) h))
        fun x y h => Quotient.inductionOn₂ x y (fun a b hab =>
          Quotient.sound ((edgeConn_contractEdge_iff G e B a b).mp hab)) h
      invFun := Quotient.lift
        (fun a => Quotient.mk (connSetoid (contractEdge G e) B) (Quotient.mk (connSetoid G {e}) a))
        fun a b h => Quotient.sound ((edgeConn_contractEdge_iff G e B a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun x => Quotient.inductionOn x fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- Contracting a non-loop edge reduces the vertex count by `1`. -/
theorem card_contractEdge_vertices [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    Fintype.card (Quotient (connSetoid G {e})) + 1 = Fintype.card V := by
  classical
  have h1 := compCount_insert_of_not_conn G ∅ e (by grind)
  rw [insert_empty_eq, compCount_empty] at h1
  exact h1

/-- Rank in `contractEdge G e` is `1` less than rank in `G` on `insert e (liftDelSet B)`. -/
theorem edgeRank_contractEdge [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) (B : Finset {e' : E // e' ≠ e}) :
    edgeRank (contractEdge G e) B + 1 = edgeRank G (insert e (liftDelSet B)) := by
  have := card_contractEdge_vertices G hnl
  grind

/-- Endpoints of a self-loop are connected in every edge subset. -/
theorem edgeConn_of_isLoop {G : EdgeGraph V E} {A : Finset E} {e : E} (h : IsLoop G e) :
    EdgeConn G A (G.ends e).fst (G.ends e).snd :=
  h ▸ Relation.EqvGen.refl _

scoped grind_pattern edgeConn_of_isLoop => EdgeConn G A (G.ends e).fst (G.ends e).snd

/-- Connectivity in a singleton edge set `{e}` identifies only the endpoints of `e`. -/
theorem edgeConn_singleton_iff (G : EdgeGraph V E) (e : E) (a b : V) :
    EdgeConn G {e} a b ↔
      a = b ∨ (a = (G.ends e).fst ∧ b = (G.ends e).snd) ∨
        (a = (G.ends e).snd ∧ b = (G.ends e).fst) := by
  classical
  have h := edgeConn_insert_iff G ∅ e a b
  simp only [insert_empty_eq, edgeConn_empty_iff] at h
  grind

/-- `liftDelSet` is injective. -/
theorem liftDelSet_injective {e : E} :
    Function.Injective (liftDelSet (e := e)) := fun B₁ B₂ h => by
  ext ⟨x, hx⟩
  simpa [liftDelSet, hx] using Finset.ext_iff.mp h x

/-- `fun B => insert e (liftDelSet B)` is injective. -/
theorem insert_liftDelSet_injective [DecidableEq E] {e : E} :
    Function.Injective (fun B : Finset {e' : E // e' ≠ e} => insert e (liftDelSet B)) :=
  fun B₁ B₂ h => by
    ext ⟨x, hx⟩
    simpa [liftDelSet, hx] using Finset.ext_iff.mp h x

/-- Filtering `A` into `{e' : E // e' ≠ e}` recovers `A` via `liftDelSet` when `e ∉ A`. -/
theorem liftDelSet_filter_of_notMem [Fintype E] [DecidableEq E]
    {e : E} {A : Finset E} (heA : e ∉ A) :
    liftDelSet (univ.filter fun y : {e' : E // e' ≠ e} => y.val ∈ A) = A := by
  ext x
  simp only [mem_liftDelSet_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, fun hxe => heA (hxe ▸ hx)⟩, hx, rfl⟩⟩

/-- Filtering `A` into `{e' : E // e' ≠ e}` recovers `A` via `insert e ∘ liftDelSet` when
`e ∈ A`. -/
theorem insert_liftDelSet_filter_of_mem [Fintype E] [DecidableEq E]
    {e : E} {A : Finset E} (heA : e ∈ A) :
    insert e (liftDelSet (univ.filter fun y : {e' : E // e' ≠ e} => y.val ∈ A)) = A := by
  ext x
  simp only [mem_insert, mem_liftDelSet_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.elim (fun h => h ▸ heA) (fun ⟨_, hy, hxy⟩ => hxy ▸ hy),
    fun hx => if hxe : x = e then Or.inl hxe else Or.inr ⟨⟨x, hxe⟩, hx, rfl⟩⟩

/-- Deleting a non-bridge preserves full graphic rank. -/
@[scoped grind =] theorem edgeRank_deleteEdge_univ_of_edgeConn [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : EdgeGraph V E) {e : E}
    (hc : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd) :
    edgeRank (deleteEdge G e) univ = edgeRank G univ := by
  have h := edgeRank_insert G (univ.erase e) e
  rw [insert_erase (mem_univ e)] at h
  grind

/-- Deleting a bridge decreases full rank by `1`. -/
theorem edgeRank_deleteEdge_univ_of_isBridge [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) :
    edgeRank G univ = edgeRank (deleteEdge G e) univ + 1 := by
  have h := edgeRank_insert G (univ.erase e) e
  rw [insert_erase (mem_univ e)] at h
  grind

scoped grind_pattern edgeRank_deleteEdge_univ_of_isBridge => edgeRank (deleteEdge G e) univ

/-- If `e` is a bridge, no subset of `G \ e` connects its endpoints. -/
theorem not_edgeConn_liftDelSet_of_isBridge [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) (B : Finset {e' : E // e' ≠ e}) :
    ¬ EdgeConn G (liftDelSet B) (G.ends e).fst (G.ends e).snd := by
  have hsub : liftDelSet B ⊆ univ.erase e := by
    rw [← liftDelSet_univ e]
    exact map_subset_map.mpr (subset_univ B)
  exact fun hc => hbr (edgeConn_mono hsub hc)

/-- Contracting a non-loop edge decreases full rank by `1`. -/
theorem edgeRank_contractEdge_univ [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    edgeRank (contractEdge G e) univ + 1 = edgeRank G univ := by
  have h1 := edgeRank_contractEdge G hnl (univ : Finset {e' : E // e' ≠ e})
  rwa [liftDelSet_univ, insert_erase (mem_univ e)] at h1

scoped grind_pattern edgeRank_contractEdge_univ => edgeRank (contractEdge G e) univ

end RankNullity

end Cslib.Combinatorics.TuttePolynomial
