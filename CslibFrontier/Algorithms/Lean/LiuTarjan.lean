/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Tactic.FinsetCard

/-!
# Liu–Tarjan S on finite parent maps

Starting from flat labels, Algorithm S [LiuTarjan2022], §3, hooks each root to the least
neighboring root or itself. Repeated simultaneous shortcuts flatten the
resulting forest. The paper tests after each shortcut whether any parent
changed. Here a fixed number of shortcuts suffices for flattening since
further shortcuts on a flat forest are identities.

The edge relation may list one or both directions. The components are its
equivalence closure, so self-loops and duplicate occurrences are harmless.
The two convergence lemmas adapt the root-count and distance arguments
from the proof of Theorem 6 in §4.1. They bound the rounds needed to reach
the component partition. The PRAM implementation separately charges reads,
writes and a crossing test, including the initial test on a graph of
diameter zero.

## Main results

* `round_iterate_ker` identifies the partition after `2 * ⌈log₂ n⌉` rounds
  from any parent map satisfying the component and order invariants.
* `round_iterate_ker_of_diameter` gives the same partition from the identity
  after any number of rounds at least the largest component diameter *d*.

Together these give `O(min(d, log n))` rounds from the identity.

## References

* [LiuTarjan2022], Algorithm S in §3 and the proof of Theorem 6 in §4.1.
-/

public section

namespace Cslib.Algorithms.LiuTarjan

open Function Relation

variable {n : ℕ}

local notation "Vertex" => Fin n

/-- Every parent is at most its child and remains in its graph component. -/
structure ParentInvariant (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex) : Prop where
  /-- A strict parent link decreases the vertex number. -/
  decreases (v : Vertex) : parent v ≤ v
  /-- Parent links can only join vertices in the same component. -/
  connected (v : Vertex) : EqvGen edge v (parent v)

/-- An undirected input edge offers the parent at one endpoint to the parent
at the other endpoint. -/
@[expose] def Proposes (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex)
    (target candidate : Vertex) : Prop :=
  ∃ a b, (edge a b ∨ edge b a) ∧ parent a = target ∧ parent b = candidate

open scoped Classical in
private noncomputable def candidates (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex)
    (v : Vertex) : Finset Vertex :=
  insert (parent v) (Finset.univ.filter (Proposes edge parent v))

private theorem mem_candidates {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    {v c : Vertex} : c ∈ candidates edge parent v ↔ c = parent v ∨ Proposes edge parent v c := by
  classical
  simp [candidates]

/-- Simultaneous parent-connect. Each target keeps the least proposal, including
its current parent as a candidate. -/
noncomputable def hook (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex)
    (v : Vertex) : Vertex :=
  (candidates edge parent v).min' ⟨parent v, mem_candidates.mpr (.inl rfl)⟩

/-- The hook implements the minimum over the old parent and the edge proposals. -/
theorem hook_isLeast (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex) (v : Vertex) :
    IsLeast {c | c = parent v ∨ Proposes edge parent v c} (hook edge parent v) := by
  constructor
  · exact mem_candidates.mp (Finset.min'_mem _ _)
  · intro c hc
    exact Finset.min'_le _ _ (mem_candidates.mpr hc)

/-- The old parent is always an available candidate, so a hook can only decrease it. -/
theorem hook_le_parent (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex) (v : Vertex) :
    hook edge parent v ≤ parent v :=
  (hook_isLeast edge parent v).2 (.inl rfl)

private theorem hook_le_proposal {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    {v c : Vertex} (h : Proposes edge parent v c) : hook edge parent v ≤ c :=
  (hook_isLeast edge parent v).2 (.inr h)

private theorem ParentInvariant.hook {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) : ParentInvariant edge (hook edge parent) where
  decreases v := (hook_le_parent edge parent v).trans (h.decreases v)
  connected v := by
    rcases (hook_isLeast edge parent v).1 with eq | ⟨a, b, e, ha, hb⟩
    · rw [eq]
      exact h.connected v
    · have ab : EqvGen edge a b :=
        e.elim (.rel _ _) (fun h => .symm _ _ (.rel _ _ h))
      rw [← hb, ← ha]
      exact .trans _ _ _ (.symm _ _ (h.connected a)) (.trans _ _ _ ab (h.connected b))

private theorem hook_of_nonroot {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (flat : ∀ v, parent (parent v) = parent v) {v : Vertex} (h : parent v ≠ v) :
    hook edge parent v = parent v := by
  rcases (hook_isLeast edge parent v).1 with eq | ⟨a, _, _, ha, _⟩
  · exact eq
  · exact (h (ha ▸ flat a)).elim

/-- One synchronous shortcut reads and installs the old grandparent. -/
@[expose] def shortcut (parent : Vertex → Vertex) (v : Vertex) : Vertex :=
  parent (parent v)

/-- After k shortcuts, each vertex points 2^k steps along its original parent path. -/
theorem shortcut_iterate (parent : Vertex → Vertex) (k : ℕ) :
    shortcut^[k] parent = parent^[2 ^ k] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, pow_succ, Nat.mul_two, iterate_add]
    rfl

-- The first step can increase a vertex number. The rest of the path is decreasing.
private theorem iterate_parent_fixed {parent : Vertex → Vertex}
    (h : ∀ v, parent (parent v) ≤ parent v) (k : ℕ) (v : Vertex) (hv : (parent v).val < k) :
    parent (parent^[k] v) = parent^[k] v := by
  induction k generalizing v with
  | zero => exact (Nat.not_lt_zero _ hv).elim
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases fixed : parent (parent v) = parent v
    · rw [iterate_fixed fixed]
      exact fixed
    · have lower : parent (parent v) < parent v := lt_of_le_of_ne (h v) fixed
      exact ih _ (lt_of_lt_of_le (show (parent (parent v)).val < (parent v).val from lower)
        (Nat.le_of_lt_succ hv))

private theorem ParentInvariant.iterate {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) (k : ℕ) : ParentInvariant edge (parent^[k]) where
  decreases := Function.iterate_le_id_of_le_id h.decreases k
  connected v := by
    induction k with
    | zero => exact .refl v
    | succ k ih =>
      rw [iterate_succ_apply']
      exact .trans _ _ _ ih (h.connected _)

/-- The prescribed number of shortcuts reaches a fixed parent at each vertex. -/
private theorem flatten_fixed {parent : Vertex → Vertex}
    (h : ∀ v, parent (parent v) ≤ parent v) (v : Vertex) :
    parent (shortcut^[Nat.clog 2 n] parent v) = shortcut^[Nat.clog 2 n] parent v := by
  rw [shortcut_iterate]
  exact iterate_parent_fixed h _ _
    ((parent v).isLt.trans_le (Nat.le_pow_clog (b := 2) (by decide) n))

/-- One round hooks roots, then flattens the new parent forest. -/
@[expose] noncomputable def round (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex) :
    Vertex → Vertex :=
  shortcut^[Nat.clog 2 n] (hook edge parent)

/-- Hooking followed by flattening preserves order and component membership. -/
theorem ParentInvariant.round {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) : ParentInvariant edge (round edge parent) := by
  rw [LiuTarjan.round, shortcut_iterate]
  exact h.hook.iterate _

-- Every hook value is an old parent, including those selected by edge proposals.
private theorem hook_decreases_on_range {edge : Vertex → Vertex → Prop}
    {parent : Vertex → Vertex} (h : ∀ v, parent (parent v) ≤ parent v) (v : Vertex) :
    hook edge parent (hook edge parent v) ≤ hook edge parent v := by
  apply (hook_le_parent edge parent _).trans
  rcases (hook_isLeast edge parent v).1 with eq | ⟨_, b, _, _, eq⟩
  · rw [eq]
    exact h v
  · rw [← eq]
    exact h b

private theorem round_flat {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ∀ v, parent (parent v) ≤ parent v) (v : Vertex) :
    round edge parent (round edge parent v) = round edge parent v := by
  have hf := flatten_fixed (hook_decreases_on_range (edge := edge) h) v
  change hook edge parent (round edge parent v) = round edge parent v at hf
  change shortcut^[Nat.clog 2 n] (hook edge parent) (round edge parent v) = _
  rw [shortcut_iterate]
  exact iterate_fixed hf _

private theorem round_le_hook {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) (v : Vertex) :
    round edge parent v ≤ hook edge parent v := by
  rw [round, shortcut_iterate, ← Nat.succ_pred_eq_of_pos (Nat.two_pow_pos (Nat.clog 2 n)),
    iterate_succ_apply]
  exact Function.iterate_le_id_of_le_id h.hook.decreases _ _

private theorem round_le_parent {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) (v : Vertex) : round edge parent v ≤ parent v :=
  (round_le_hook h v).trans (hook_le_parent edge parent v)

/-- Flattening keeps every class of an initially flat parent map together. -/
private theorem round_parent {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) (flat : ∀ v, parent (parent v) = parent v)
    (v : Vertex) : round edge parent (parent v) = round edge parent v := by
  by_cases fixed : parent v = v
  · rw [fixed]
  · have same := hook_of_nonroot (edge := edge) flat fixed
    rw [← same]
    have hf := flatten_fixed (fun x => h.hook.decreases (hook edge parent x)) v
    simp only [round, shortcut_iterate] at hf ⊢
    rw [← iterate_succ_apply, iterate_succ_apply', hf]

/-- A parent map that stays in each component and identifies every input edge
has one label per component. -/
theorem ker_eq_of_edges {α : Type*} {edge : α → α → Prop} {parent : α → α}
    (connected : ∀ v, EqvGen edge v (parent v)) (same : ∀ ⦃a b⦄, edge a b → parent a = parent b) :
    Setoid.ker parent = EqvGen.setoid edge := by
  refine le_antisymm ?_ (Setoid.eqvGen_le fun _ _ e => same e)
  intro a b eq
  change parent a = parent b at eq
  exact EqvGen.trans _ _ _ (connected a) (.symm _ _ (eq ▸ connected b))

open scoped Classical in
private noncomputable def roots (edge : Vertex → Vertex → Prop) (parent : Vertex → Vertex)
    (representative : Vertex) : Finset Vertex :=
  Finset.univ.filter fun v => EqvGen edge v representative ∧ parent v = v

private theorem mem_roots {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    {x z : Vertex} : x ∈ roots edge parent z ↔ EqvGen edge x z ∧ parent x = x := by
  classical
  simp [roots]

private theorem mem_roots_of_round {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) {x z : Vertex} (hx : x ∈ roots edge (round edge parent) z) :
    x ∈ roots edge parent z := by
  obtain ⟨conn, fix⟩ := mem_roots.mp hx
  have lower := round_le_parent h x
  rw [fix] at lower
  exact mem_roots.mpr ⟨conn, le_antisymm (h.decreases x) lower⟩

private theorem exists_crossing {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    {a b : Vertex} (conn : EqvGen edge a b) (diff : parent a ≠ parent b) :
    ∃ u v, (edge u v ∨ edge v u) ∧ parent u = parent a ∧ parent v ≠ parent a := by
  by_contra! absent
  have same : EqvGen.setoid edge ≤ Setoid.ker (fun v => parent v = parent a) :=
    Setoid.eqvGen_le fun u v e => propext ⟨absent u v (.inl e), absent v u (.inr e)⟩
  have eq : (parent a = parent a) = (parent b = parent a) := same conn
  exact diff (Eq.mp eq rfl).symm

-- Each root that persists through both rounds owns a distinct neighbor
-- eliminated by the first hook. Its hook target certifies the injection.
private theorem exists_eliminated_neighbor {edge : Vertex → Vertex → Prop}
    {parent : Vertex → Vertex} (h : ParentInvariant edge parent)
    (flat : ∀ v, parent (parent v) = parent v) {x z : Vertex}
    (many : 1 < (roots edge parent z).card)
    (survives : x ∈ roots edge (round edge (round edge parent)) z) :
    ∃ y, y ∈ roots edge parent z \ roots edge (round edge (round edge parent)) z ∧
      hook edge parent y = x := by
  let next := round edge parent
  have first := mem_roots_of_round h.round survives
  have prev := mem_roots_of_round h first
  obtain ⟨other, inClass, different⟩ := Finset.exists_mem_ne many x
  obtain ⟨otherConn, otherRoot⟩ := mem_roots.mp inClass
  obtain ⟨xConn, xRoot⟩ := mem_roots.mp prev
  have conn : EqvGen edge x other := .trans _ _ _ xConn (.symm _ _ otherConn)
  have diff : parent x ≠ parent other := by rwa [xRoot, otherRoot, ne_comm]
  obtain ⟨a, b, ab, ha, hb⟩ := exists_crossing conn diff
  rw [xRoot] at ha hb
  let y := parent b
  have nextX : next x = x := (mem_roots.mp first).2
  have nextA : next a = x :=
    (round_parent h flat a).symm.trans ((congrArg next ha).trans nextX)
  have xLeY : x ≤ y :=
    nextX ▸ (round_le_hook h x).trans (hook_le_proposal ⟨a, b, ab, ha, rfl⟩)
  have xLtY : x < y := lt_of_le_of_ne xLeY hb.symm
  have hooksTo : hook edge parent y ≤ x :=
    hook_le_proposal ⟨b, a, ab.symm, rfl, ha⟩
  have nextB : next b ≤ hook edge parent y :=
    (round_parent h flat b).symm.le.trans (round_le_hook h y)
  have secondX : x ≤ next b := by
    have fix := (mem_roots.mp survives).2
    exact fix ▸ (round_le_hook h.round x).trans
      (hook_le_proposal ⟨a, b, ab, nextA, rfl⟩)
  have toX := le_antisymm hooksTo (secondX.trans nextB)
  have hyConn : EqvGen edge y z := by
    have cross := symmGen_le_eqvGen edge a b ab
    exact .trans _ _ _ (.symm _ _ (h.connected b))
      (.trans _ _ _ (.symm _ _ cross) (.trans _ _ _ (ha ▸ h.connected a) xConn))
  refine ⟨y, Finset.mem_sdiff.mpr ⟨mem_roots.mpr ⟨hyConn, flat b⟩, ?_⟩, toX⟩
  intro persists
  have fix := (mem_roots.mp (mem_roots_of_round h.round persists)).2
  exact xLtY.not_ge (fix ▸ (round_le_hook h y).trans toX.le)

private theorem twice_round_roots {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) (flat : ∀ v, parent (parent v) = parent v) (z : Vertex) :
    2 * ((roots edge (round edge (round edge parent)) z).card - 1) ≤
      (roots edge parent z).card - 1 := by
  let old := roots edge parent z
  let new := roots edge (round edge (round edge parent)) z
  have subset : new ⊆ old := fun _ hx => mem_roots_of_round h (mem_roots_of_round h.round hx)
  change 2 * (new.card - 1) ≤ old.card - 1
  by_cases few : old.card ≤ 1
  · finset_card [old, new]
  · have covers : new ⊆ (old \ new).image (hook edge parent) :=
      fun _ hx => Finset.mem_image.mpr (exists_eliminated_neighbor h flat (Nat.lt_of_not_ge few) hx)
    finset_card [old, new, (old \ new).image (hook edge parent)]

/-- Successive rounds preserve decreasing parents within each component. -/
theorem round_iterate_invariant {edge : Vertex → Vertex → Prop}
    {parent : Vertex → Vertex} (h : ParentInvariant edge parent) (k : ℕ) :
    ParentInvariant edge ((round edge)^[k] parent) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact ih.round

/-- Starting from a flat parent map, every completed round again has flat labels.
The representative of a class need not be its smallest vertex. -/
theorem round_iterate_flat {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (flat : ∀ v, parent (parent v) = parent v) (k : ℕ) (v : Vertex) :
    (round edge)^[k] parent ((round edge)^[k] parent v) = (round edge)^[k] parent v := by
  induction k generalizing parent with
  | zero => exact flat v
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih (round_flat (fun x => (flat x).le))

private theorem roots_iterate_bound {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) (flat : ∀ v, parent (parent v) = parent v)
    (k : ℕ) (z : Vertex) :
    2 ^ k * ((roots edge ((round edge)^[2 * k] parent) z).card - 1) ≤
      (roots edge parent z).card - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have bound := twice_round_roots (round_iterate_invariant h (2 * k))
      (round_iterate_flat (edge := edge) flat (2 * k)) z
    rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, iterate_add_apply]
    simpa only [pow_succ, Nat.mul_assoc, iterate_succ_apply', iterate_zero, id_eq] using
      (Nat.mul_le_mul_left (2 ^ k) bound).trans ih

/-- With at most two roots in each component, one last hook settles every edge.
If two roots survive, both old roots are fixed, so each is below the other. -/
private theorem ker_round_of_two {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) (flat : ∀ v, parent (parent v) = parent v)
    (few : ∀ z, (roots edge parent z).card ≤ 2) :
    Setoid.ker (round edge parent) = EqvGen.setoid edge := by
  apply ker_eq_of_edges h.round.connected
  intro a b ab
  let next := round edge parent
  have ha : EqvGen edge (parent a) a := .symm _ _ (h.connected a)
  have hb : EqvGen edge (parent b) a := .symm _ _ (.trans _ _ _ (.rel _ _ ab) (h.connected b))
  by_contra ne
  have many : 1 < (roots edge next a).card :=
    Finset.one_lt_card_iff.mpr ⟨next a, next b,
      mem_roots.mpr ⟨.symm _ _ (h.round.connected a), round_flat (fun x => (flat x).le) a⟩,
      mem_roots.mpr ⟨.symm _ _ (.trans _ _ _ (.rel _ _ ab) (h.round.connected b)),
        round_flat (fun x => (flat x).le) b⟩, ne⟩
  have same : roots edge next a = roots edge parent a :=
    Finset.eq_of_subset_of_card_le (fun _ hx => mem_roots_of_round h hx) ((few a).trans many)
  have fix (v : Vertex) (hv : EqvGen edge (parent v) a) : next (parent v) = parent v := by
    have root : parent v ∈ roots edge parent a := mem_roots.mpr ⟨hv, flat v⟩
    rw [← same] at root
    exact (mem_roots.mp root).2
  apply ne
  rw [← round_parent h flat a, ← round_parent h flat b]
  have left := (round_le_hook h (parent a)).trans (hook_le_proposal ⟨a, b, .inl ab, rfl, rfl⟩)
  have right := (round_le_hook h (parent b)).trans (hook_le_proposal ⟨b, a, .inr ab, rfl, rfl⟩)
  exact le_antisymm (left.trans_eq (fix b hb).symm) (right.trans_eq (fix a ha).symm)

/-- A convergence lemma after the two-round halving argument in [LiuTarjan2022], Theorem 6.
The first round flattens any decreasing forest respecting the components. After
all but the last round at most two roots remain in each component. -/
theorem round_iterate_ker {edge : Vertex → Vertex → Prop} {parent : Vertex → Vertex}
    (h : ParentInvariant edge parent) :
    Setoid.ker ((round edge)^[2 * Nat.clog 2 n] parent) = EqvGen.setoid edge := by
  have pow := Nat.le_pow_clog (b := 2) (by decide) n
  cases k : Nat.clog 2 n with
  | zero =>
    rw [k, pow_zero] at pow
    apply ker_eq_of_edges (round_iterate_invariant h _).connected
    intro a b _
    exact Fin.ext (by omega)
  | succ m =>
    rw [k, pow_succ] at pow
    rw [Nat.mul_succ, iterate_succ_apply', iterate_succ_apply]
    have flat := round_flat (edge := edge) (fun v => h.decreases (parent v))
    apply ker_round_of_two (round_iterate_invariant h.round _)
      (round_iterate_flat flat _)
    intro z
    have total := (roots edge (round edge parent) z).card_le_univ
    rw [Fintype.card_fin] at total
    have bound := roots_iterate_bound h.round flat m z
    by_contra! more
    have large := Nat.mul_le_mul_left (2 ^ m)
      (show 2 ≤ (roots edge ((round edge)^[2 * m] (round edge parent)) z).card - 1 by omega)
    have pos : 0 < n := Nat.zero_lt_of_lt z.isLt
    omega

/-- Maximum diameter of a connected component after forgetting edge directions.
Unreachable pairs have distance zero. -/
noncomputable def maxComponentDiameter (edge : Vertex → Vertex → Prop) : ℕ :=
  Finset.univ.sup fun p : Vertex × Vertex => (SimpleGraph.fromRel edge).dist p.1 p.2

/-- Bounding the maximum component diameter is equivalent to a pointwise distance bound. -/
theorem maxComponentDiameter_le_iff (edge : Vertex → Vertex → Prop) (k : ℕ) :
    maxComponentDiameter edge ≤ k ↔ ∀ a b, (SimpleGraph.fromRel edge).dist a b ≤ k := by
  simp only [maxComponentDiameter, Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]

private theorem eqvGen_of_walk {edge : Vertex → Vertex → Prop} {a b : Vertex}
    (p : (SimpleGraph.fromRel edge).Walk a b) : EqvGen edge a b := by
  induction p with
  | nil => exact .refl _
  | cons step _ ih => exact .trans _ _ _ (symmGen_le_eqvGen edge _ _ step.2) ih

private theorem reachable_of_eqvGen {edge : Vertex → Vertex → Prop} {a b : Vertex}
    (h : EqvGen edge a b) : (SimpleGraph.fromRel edge).Reachable a b := by
  apply (show EqvGen.setoid edge ≤ (SimpleGraph.fromRel edge).reachableSetoid from ?_) h
  apply Setoid.eqvGen_le
  intro u v actual
  rcases eq_or_ne u v with rfl | ne
  · exact .rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj edge u v).2 ⟨ne, .inl actual⟩)

private theorem round_iterate_antitone {edge : Vertex → Vertex → Prop} (v : Vertex) :
    Antitone (fun k : ℕ => (round edge)^[k] id v) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [iterate_succ_apply']
  exact round_le_parent (round_iterate_invariant ⟨fun _ => le_rfl, EqvGen.refl⟩ k) v

private theorem round_iterate_on_walk {edge : Vertex → Vertex → Prop} {a root : Vertex}
    (minRoot : ∀ v, EqvGen edge root v → root ≤ v) (p : (SimpleGraph.fromRel edge).Walk a root) :
    (round edge)^[p.length] id a = root := by
  induction p with
  | nil => rfl
  | @cons a b root step tail ih =>
    let parent := (round edge)^[tail.length] id
    have initial : ParentInvariant edge id := ⟨fun _ => le_rfl, EqvGen.refl⟩
    have valid : ParentInvariant edge parent := round_iterate_invariant initial _
    have flat := round_iterate_flat (edge := edge) (parent := id) (fun _ => rfl) tail.length
    have along : EqvGen edge a root := eqvGen_of_walk (.cons step tail)
    have proposal : Proposes edge parent (parent a) root := ⟨a, b, step.2, rfl, ih minRoot⟩
    rw [SimpleGraph.Walk.length_cons, iterate_succ_apply']
    apply le_antisymm
    · rw [← round_parent valid flat a]
      exact (round_le_hook valid _).trans (hook_le_proposal proposal)
    · exact minRoot _ (.trans _ _ _ (.symm _ _ along) (valid.round.connected a))

/-- A convergence lemma after the distance argument in [LiuTarjan2022], Theorem 6.
From identity labels, each hook-and-flatten round propagates the component
minimum one distance layer further. Once the round count reaches the maximum
component diameter the labels identify components. -/
theorem round_iterate_ker_of_diameter (edge : Vertex → Vertex → Prop) (k : ℕ)
    (diameter : maxComponentDiameter edge ≤ k) :
    Setoid.ker ((round edge)^[k] id) = EqvGen.setoid edge := by
  classical
  have valid : ParentInvariant edge ((round edge)^[k] id) :=
    round_iterate_invariant ⟨fun _ => le_rfl, EqvGen.refl⟩ _
  apply ker_eq_of_edges valid.connected
  intro a b ab
  let component := Finset.univ.filter fun v => EqvGen edge a v
  have nonempty : component.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩⟩
  let root := component.min' nonempty
  have rootMem : EqvGen edge a root := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have least (v : Vertex) (conn : EqvGen edge root v) : root ≤ v :=
    component.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .trans _ _ _ rootMem conn⟩)
  have label (v : Vertex) (conn : EqvGen edge v root) : (round edge)^[k] id v = root := by
    obtain ⟨p, length⟩ := (reachable_of_eqvGen conn).exists_walk_length_eq_dist
    have distance := (maxComponentDiameter_le_iff edge k).mp diameter v root
    apply le_antisymm
    · exact (round_iterate_antitone v (length.trans_le distance)).trans_eq
        (round_iterate_on_walk least p)
    · exact least _ (.trans _ _ _ (.symm _ _ conn) (valid.connected v))
  exact (label a rootMem).trans (label b (.trans _ _ _ (.symm _ _ (.rel _ _ ab)) rootMem)).symm

end Cslib.Algorithms.LiuTarjan
