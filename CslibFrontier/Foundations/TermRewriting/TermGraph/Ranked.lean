/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph
public import CslibFrontier.Foundations.TermRewriting.TermGraph.Correspondence

/-!
# The ranked graph of a term table

We retain Frontier's row encoding of the labelled graphs described in
[DworkKanellakisMitchell1984], §§2.1–2.2. A well-formed table has an intrinsic
vertex type and total argument maps. This view lets the same quotient construction
handle both the encoded problem and arbitrary lists of equations.

Row correspondence relates children in matching slots. Ranked decomposition
requires matching constructors. On homogeneous classes these conditions agree.

## Main results

* `WellFormed.clashFree_iff`: a clash-free closure characterizes the existence of a
  homogeneous correspondence equivalence on rows containing all the requests.
* `Valid.term_eq_readback`: relabelling the readback by row names recovers the original terms.
-/

public section

namespace Cslib.TermRewriting.TermGraph

open RankedTermGraph

variable {S : Type*} [Inhabited S] {G : TermGraph S}

namespace WellFormed

variable (wf : G.WellFormed)

/-- A table as a ranked graph. Variable vertices are identified by their indices. -/
def toRanked (wf : G.WellFormed) : RankedTermGraph (language S) (Fin G.rows.length) where
  node x := if (G.row x).isVar then .var
    else .app (arity := G.arity x) (G.row x).name
      (fun i => ⟨G.child x i, wf.closed x x.isLt i i.isLt⟩)

theorem toRanked_var {x : Fin G.rows.length} (hx : (G.row x).isVar = true) :
    wf.toRanked.node x = .var := by
  simp [toRanked, hx]

theorem toRanked_app {x : Fin G.rows.length} (hx : (G.row x).isVar = false) :
    wf.toRanked.node x = .app (arity := G.arity x) (G.row x).name
      (fun i => ⟨G.child x i, wf.closed x x.isLt i i.isLt⟩) := by
  simp [toRanked, hx]

private theorem app_slots {x : Fin G.rows.length} {n : ℕ} {f : (language S).Functions n}
    {xs : Fin n → Fin G.rows.length} (h : wf.toRanked.node x = .app f xs) :
    (G.row x).isVar = false ∧ G.arity x = n ∧ (G.row x).name = f ∧
      ∀ i, (xs i).val = G.child x i := by
  cases e : (G.row x).isVar with
  | true => rw [wf.toRanked_var e] at h; cases h
  | false =>
    rw [wf.toRanked_app e] at h
    cases h
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem relate_slot {s : Setoid (Fin G.rows.length)}
    (closed : wf.toRanked.ChildClosed s) (free : wf.toRanked.ClashFree s)
    {x y : Fin G.rows.length} {n m : ℕ} {f : (language S).Functions n}
    {g : (language S).Functions m} {xs : Fin n → Fin G.rows.length}
    {ys : Fin m → Fin G.rows.length} (hx : wf.toRanked.node x = .app f xs)
    (hy : wf.toRanked.node y = .app g ys) (r : s x y) (i : ℕ) (hi : i < n) (hj : i < m) :
    s (xs ⟨i, hi⟩) (ys ⟨i, hj⟩) := by
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj (free hx hy r)
  exact closed hx hy r ⟨i, hi⟩

/-- Every correspondence equivalence is closed under matching constructors. -/
theorem childClosed_of_correspondence {R : ℕ → ℕ → Prop} {s : Setoid (Fin G.rows.length)}
    (view : ∀ x y : Fin G.rows.length, R x y ↔ s x y) (corr : G.IsCorrespondence R) :
    wf.toRanked.ChildClosed s := by
  intro x y n f xs ys hx hy r i
  obtain ⟨_, nx, _, ex⟩ := wf.app_slots hx
  obtain ⟨_, ny, _, ey⟩ := wf.app_slots hy
  apply (view _ _).mp
  rw [ex, ey]
  exact corr (a := (x, y)) (b := (G.child x i, G.child y i))
    ⟨x.isLt, y.isLt, i, nx.symm ▸ i.isLt, ny.symm ▸ i.isLt, rfl⟩ ((view x y).mpr r)

/-- On vertices, a homogeneous correspondence equivalence is exactly a clash-free
downward equivalence. Homogeneity matters since a raw table step can follow matching
slots even through different heads. -/
theorem correspondence_iff {R : ℕ → ℕ → Prop} {s : Setoid (Fin G.rows.length)}
    (view : ∀ x y : Fin G.rows.length, R x y ↔ s x y) :
    G.IsCorrespondence R ∧ G.Homogeneous R ↔
      wf.toRanked.ChildClosed s ∧ wf.toRanked.ClashFree s := by
  constructor
  · rintro ⟨corr, hom⟩
    constructor
    · exact wf.childClosed_of_correspondence view corr
    · intro x y n m f g xs ys hx hy r
      obtain ⟨fx, nx, ex, _⟩ := wf.app_slots hx
      obtain ⟨fy, ny, ey, _⟩ := wf.app_slots hy
      obtain ⟨_, name, arity⟩ := hom _ x.isLt _ y.isLt ((view x y).mpr r) fx fy
      exact Sigma.ext (nx.symm.trans (arity.trans ny)) (heq_of_eq (ex.symm.trans (name.trans ey)))
  rintro ⟨closed, free⟩
  constructor
  · rintro ⟨x, y⟩ _ ⟨hx, hy, i, hi, hj, rfl⟩ r
    exact (view _ _).mpr (wf.relate_slot closed free
      (wf.toRanked_app (wf.func_of_slot hx hi)) (wf.toRanked_app (wf.func_of_slot hy hj))
      ((view ⟨x, hx⟩ ⟨y, hy⟩).mp r) i hi hj)
  · intro x hx y hy r fx fy
    have eq := free (wf.toRanked_app fx) (wf.toRanked_app fy) ((view ⟨x, hx⟩ ⟨y, hy⟩).mp r)
    exact ⟨fx.trans fy.symm, eq_of_heq (Sigma.mk.inj eq).2, (Sigma.mk.inj eq).1⟩

end WellFormed

/-- Restrict the support of a vertex equivalence to valid row numbers. -/
def onRows (G : TermGraph S) (s : Setoid (Fin G.rows.length)) (x y : ℕ) : Prop :=
  ∃ hx hy, s ⟨x, hx⟩ ⟨y, hy⟩

omit [Inhabited S] in
@[simp] theorem onRows_iff (s : Setoid (Fin G.rows.length)) (x y : Fin G.rows.length) :
    G.onRows s x y ↔ s x y :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.isLt, y.isLt, h⟩⟩

/-- In the absence of clashes, the ranked closure is the least equivalence on the
vertices containing the requests and fixed under table correspondence closure. -/
theorem WellFormed.closure_isLeast (wf : G.WellFormed)
    (requests : List (Fin G.rows.length × Fin G.rows.length))
    (free : wf.toRanked.ClashFree (wf.toRanked.closure requests)) :
    IsLeast {R : ℕ → ℕ → Prop | Equivalence (fun x y : Fin G.rows.length => R x y) ∧
      G.correspondenceClosure R = R ∧ ∀ e ∈ requests, R e.1 e.2}
      (G.onRows (wf.toRanked.closure requests)) := by
  let s := wf.toRanked.closure requests
  have view := onRows_iff (G := G) s
  have corr := ((wf.correspondence_iff view).mpr
    ⟨wf.toRanked.closure_childClosed requests, free⟩).1
  constructor
  · refine ⟨?_, (G.correspondenceClosure_eq_iff _).mpr corr, fun ⟨x, y⟩ e =>
      (view x y).mpr (closure_request e)⟩
    simpa only [onRows_iff] using s.iseqv
  rintro R ⟨eqv, fixed, req⟩ x y ⟨hx, hy, r⟩
  let t : Setoid (Fin G.rows.length) := ⟨_, eqv⟩
  have corr := (G.correspondenceClosure_eq_iff _).mp fixed
  exact closure_le (s := t) (fun {_ _} e => req _ e)
    (wf.childClosed_of_correspondence (R := R) (fun _ _ => Iff.rfl) corr) r

/-- The unrestricted criterion stated entirely on rows. The witness can be chosen
to be the least correspondence equivalence generated by the requests. -/
theorem WellFormed.clashFree_iff (wf : G.WellFormed)
    (requests : List (Fin G.rows.length × Fin G.rows.length)) :
    wf.toRanked.ClashFree (wf.toRanked.closure requests) ↔
      ∃ R : ℕ → ℕ → Prop, Equivalence (fun x y : Fin G.rows.length => R x y) ∧
        G.IsCorrespondence R ∧ G.Homogeneous R ∧ ∀ e ∈ requests, R e.1 e.2 := by
  constructor
  · intro free
    obtain ⟨eqv, _, req⟩ := (wf.closure_isLeast requests free).1
    obtain ⟨corr, hom⟩ := (wf.correspondence_iff (onRows_iff _)).mpr
      ⟨wf.toRanked.closure_childClosed requests, free⟩
    exact ⟨_, eqv, corr, hom, req⟩
  rintro ⟨R, eqv, corr, hom, req⟩
  let s : Setoid (Fin G.rows.length) := ⟨_, eqv⟩
  obtain ⟨closed, free⟩ := (wf.correspondence_iff (R := R) (s := s)
    (fun _ _ => Iff.rfl)).mp ⟨corr, hom⟩
  exact fun {_ _ _ _ _ _ _ _} hx hy r =>
    free hx hy (closure_le (fun {_ _} e => req _ e) closed r)

namespace Valid

variable (h : G.Valid)

/-- The ranked graph of a valid table permits recursion along arguments. -/
theorem wellFounded_toRanked : WellFounded h.toRanked.Child := by
  apply wellFounded_child
  constructor
  intro x path
  apply h.acyclic.irrefl x
  apply Relation.transGen_swap.mp
  refine Relation.TransGen.lift Fin.val (p := flip G.Edge) ?_ _ _ path
  rintro _ y ⟨_, _, _, hy, i, rfl⟩
  obtain ⟨_, n, _, args⟩ := h.toWellFormed.app_slots hy
  exact ⟨y.isLt, i, n.symm ▸ i.isLt, (args i).symm⟩

/-- Table terms name variables by their labels. Ranked readback names them by vertex. -/
theorem term_eq_readback {x : ℕ} (hx : x < G.rows.length) :
    h.term x = (h.toRanked.readback h.wellFounded_toRanked ⟨x, hx⟩).relabel
      (fun i : Fin G.rows.length => (G.row i).name) := by
  induction x, hx using h.induction with
  | step y hy ih =>
    rw [h.term_eq hy]
    split
    next hv => rw [readback_var (h.toRanked_var hv)]; rfl
    next hf =>
      rw [readback_app (h.toRanked_app (Bool.eq_false_iff.mpr hf))]
      exact congrArg (FirstOrder.Language.Term.func (G.row y).name) (funext fun i => ih i i.isLt)

end Valid
end Cslib.TermRewriting.TermGraph
