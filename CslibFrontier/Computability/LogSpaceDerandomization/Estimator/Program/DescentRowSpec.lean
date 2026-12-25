/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentPre

/-!
# The specifications of the row procedures

The step and predecessor procedures call the row procedures at the node that the node register
holds (`PositionDescent.RowHyp`, `PositionDescent.PreRowHyp`). Here each row procedure gets a
specification of its own, to be combined with `Turing.CounterProgram.WithCalls.Spec.pick`: at a
legal state in a layout `Rb f` whose values `f` the global registers hold themselves, on the
numbers that the step or predecessor procedure passes at the node, it ends as that hypothesis
says, within the budget of the row and group of the node. The hypotheses at a node then follow
from the specifications of the row procedures at the global registers with that node, which is
what an induction over the nodes provides.

## Main definitions

* `PositionDescent.heldNode`: the node whose packing the node register holds.
* `PositionDescent.rowSpec`: the specification of a row procedure from its arguments, its
  postcondition and its budget at a node.
* `PositionDescent.admitsSpec`: the specification of the start test.
* `PositionDescent.routeSpec`, `PositionDescent.childSpec`, …, `PositionDescent.uncloseSpec`:
  the specifications of the other row procedures.
* `PositionDescent.RowSel`: the row procedures of a program are specified by them.

## Main results

* `PositionDescent.rowHyp_of_holdsAt`, `PositionDescent.preRowHyp_of_holdsAt`: the hypotheses on
  the row procedures at a node, from their specifications there.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

namespace PositionDescent

variable {ρ σ : Type}

open scoped Classical in
variable (D : PositionDescent ρ σ) (root : ρ) in
/-- The node whose packing with base `B` the node register `node` of `g` holds, or `.done []`. -/
noncomputable def heldNode (B node : ℕ) (g : List ℕ) : Node :=
  if h : ∃ k, g.getD node 0 = D.pk root B k then h.choose else .done []

theorem heldNode_eq {D : PositionDescent ρ σ} {root : ρ} {B node : ℕ} {g : List ℕ} {k : Node}
    (hB : 7 ≤ B) (h : g.getD node 0 = D.pk root B k) : D.heldNode root B node g = k := by
  have hex : ∃ k', g.getD node 0 = D.pk root B k' := ⟨k, h⟩
  simp only [heldNode, dite_eq_left_of_eq_true (eq_true hex)]
  exact pk_injective hB (hex.choose_spec.symm.trans h)

variable (D : PositionDescent ρ σ) (root : ρ) in
/-- **The specification of a row procedure.** At a legal state `(x, k)` in the layout `Rb` with
the values of the global registers themselves, with the node `k` in the register `node`, on
arguments `args` with `ok k args`: the postcondition `Q` in that layout, within the budget
`n k args`. -/
noncomputable def rowSpec (Lb : σ → Prop) (Rb : (ℕ → ℕ) → List ℕ → σ → Prop) (node B : ℕ)
    (ok : Node → List ℕ → Prop)
    (Q : (List ℕ → σ → Prop) → σ → Node → List ℕ → List ℕ → List ℕ → ℕ → Prop)
    (n : Node → List ℕ → ℕ) : Spec where
  pre _ g args := ∃ x k, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) ∧
    D.Legal root Lb (x, k) ∧ ok k args
  post _ g args g' v := ∀ x k, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) →
    D.Legal root Lb (x, k) → ok k args → Q (Rb (g.getD · 0)) x k args g g' v
  need _ g args := n (D.heldNode root B node g) args

variable (D : PositionDescent ρ σ) in
/-- **The specification of the start test** on `[i]`, at a state `x` in the layout `Rb` with the
values of the global registers themselves, at a port `i` of the root, with global registers of
width at most `G`: the registers stay and the value is the start test, within the budget `n`. -/
def admitsSpec (Lb : σ → Prop) (Rb : (ℕ → ℕ) → List ℕ → σ → Prop) (G n : ℕ) : Spec where
  pre _ g args := ∃ x i, args = [i] ∧ Rb (g.getD · 0) g x ∧ Lb x ∧ i < D.ports ∧ width g ≤ G
  post _ g args g' v := ∀ x, Rb (g.getD · 0) g x → g' = g ∧ v = (D.admits x (args.getD 0 0)).toNat
  need _ _ _ := n

/-- A move in one layout is a move in every layout that contains it. -/
theorem Moved.mono {Rb₁ Rb₂ : List ℕ → σ → Prop} {node : ℕ} {g g' : List ℕ} {v : ℕ}
    {m : Option (ℕ × σ)} (h : Moved Rb₁ node g g' v m) (hRb : ∀ y, Rb₁ g' y → Rb₂ g' y) :
    Moved Rb₂ node g g' v m := by
  rcases m with _ | ⟨u, y⟩
  · exact h
  · exact ⟨hRb y h.1, h.2⟩

section Call

variable {D : PositionDescent ρ σ} {root : ρ} {sel : ℕ → Spec} {P : WithCalls} {w : List Bool}
  {W G : ℕ} {Lb : σ → Prop} {Rb : (ℕ → ℕ) → List ℕ → σ → Prop} {Rb' : List ℕ → σ → Prop}
  {node B : ℕ}

/-- **A call of a row procedure** that meets its specification `rowSpec` under `Spec.pick`, at a
legal state in a layout `Rb'` that is the layout `Rb` of the values of the global registers. -/
theorem rowSpec_call {ok : Node → List ℕ → Prop}
    {Q : (List ℕ → σ → Prop) → σ → Node → List ℕ → List ℕ → List ℕ → ℕ → Prop}
    {n : Node → List ℕ → ℕ} {p N : ℕ} {g args : List ℕ} {x : σ} {k : Node}
    {Q' : List ℕ → ℕ → Prop} (hB : 7 ≤ B) (hsel : sel p = D.rowSpec root Lb Rb node B ok Q n)
    (hH : (sel p).HoldsAt P w W G p g args) (hRb : Rb' g x → Rb (g.getD · 0) g x)
    (hR : EdgeR Rb' node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k)) (hok : ok k args)
    (hn : n k args ≤ N) (hQ : ∀ g' v, Q (Rb (g.getD · 0)) x k args g g' v → Q' g' v) :
    (Spec.pick sel).Call P w W G p g args N Q' := by
  rw [Spec.pick_call, hsel]
  rw [hsel] at hH
  have hR' : EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) := ⟨hRb hR.1, hR.2⟩
  refine ⟨hH, ⟨x, k, hR', hz, hok⟩, ?_, fun g' v h => hQ g' v (h x k hR' hz hok)⟩
  change n (D.heldNode root B node g) args ≤ N
  rwa [heldNode_eq hB hR.2]

end Call

/-! ### The row procedures -/

section Specs

variable (D : PositionDescent ρ σ) (root : ρ) (Lb : σ → Prop) (Rb : (ℕ → ℕ) → List ℕ → σ → Prop)
  (node B : ℕ)

/-- The specification of the route, on `[ℓ, o]` at a walk node: its code. -/
noncomputable def routeSpec (nRoute : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B (fun k args => ∃ rs ℓ o, k = .walk rs ℓ o ∧ args = [ℓ, o])
    (fun _ x k _ g g' v => ∀ rs ℓ o, k = .walk rs ℓ o →
      g' = g ∧ v = routeCode ((D.row root rs).bind fun c => D.route c x ℓ o))
    fun k _ => match k with | .walk rs ℓ _ => nRoute rs ℓ | _ => 0

/-- The specification of the child test, on `[ℓ, e]` at a chosen node: its code. -/
noncomputable def childSpec (nRow : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B (fun k args => ∃ rs ℓ e, k = .chosen rs ℓ e ∧ args = [ℓ, e])
    (fun _ _ k _ g g' v => ∀ rs ℓ e, k = .chosen rs ℓ e →
      g' = g ∧ v = D.childCode (D.lineAt root rs ℓ e))
    fun k _ => match k with | .chosen rs ℓ _ => nRow rs ℓ | _ => 0

/-- The specification of the move of a line, on `[ℓ, e]` at a chosen node. -/
noncomputable def upSpec (nRow : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B (fun k args => ∃ rs ℓ e, k = .chosen rs ℓ e ∧ args = [ℓ, e])
    (fun Rb₀ x k _ g g' v => ∀ rs ℓ e, k = .chosen rs ℓ e →
      Moved Rb₀ node g g' v ((D.lineAt root rs ℓ e).bind fun l => l.move.up l.port x))
    fun k _ => match k with | .chosen rs ℓ _ => nRow rs ℓ | _ => 0

/-- The specification of the final map with the terminal test, on `[r.code, r.term]` at an
arrived or finished node with the record `r`. -/
noncomputable def closeSpec (nRow : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B
    (fun k args => ∃ rs r, (k = .arrived rs r ∨ k = .done (r :: rs)) ∧ args = [r.code, r.term])
    (fun Rb₀ x k _ g g' v => ∀ rs r, (k = .arrived rs r ∨ k = .done (r :: rs)) →
      Moved Rb₀ node g g' v (((D.lineAt root rs r.code r.term).bind fun l =>
        (l.post x).filter l.fits).map ((0, ·))))
    fun k _ => match k with
      | .arrived rs r => nRow rs r.code
      | .done (r :: rs) => nRow rs r.code
      | _ => 0

/-- The specification of the undone move of a line, on `[ℓ, e, u, ch, d]` at an arrived node or
at the first walk node of a child row. -/
noncomputable def backSpec (nRow : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B
    (fun k args => ∃ rs rc ch d, ((k = .arrived rs rc ∧ ch = 1 ∧ d = 0) ∨
      (∃ o, k = .walk (rc :: rs) 0 o ∧ ch = o + 2 ∧ d = 1)) ∧
        args = [rc.code, rc.term, rc.token, ch, d])
    (fun Rb₀ x k _ g g' v => ∀ rs rc ch d, ((k = .arrived rs rc ∧ ch = 1 ∧ d = 0) ∨
      (∃ o, k = .walk (rc :: rs) 0 o ∧ ch = o + 2 ∧ d = 1)) →
        Moved Rb₀ node g g' v ((D.backAt root rs rc.code rc.term rc.token ch x).map ((0, ·))))
    fun k _ => match k with
      | .arrived rs rc => nRow rs rc.code
      | .walk (rc :: rs) 0 _ => nRow rs rc.code
      | _ => 0

/-- The specification of the inverse route, on `[ℓ, routeCode r]` at a later walk node or a
chosen node, within the budget of the route of the group `ℓ`. -/
noncomputable def routeBackSpec (nRoute : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B
    (fun k args => ∃ rs ℓ r, ((∃ o, k = .walk rs (ℓ + 1) o ∧ r = .inl o) ∨
      (∃ e, k = .chosen rs ℓ e ∧ r = .inr e)) ∧ args = [ℓ, routeCode (some r)])
    (fun _ x k _ g g' v => ∀ rs ℓ r, ((∃ o, k = .walk rs (ℓ + 1) o ∧ r = .inl o) ∨
      (∃ e, k = .chosen rs ℓ e ∧ r = .inr e)) →
        g' = g ∧ v = (D.routeBackAt root rs ℓ r x).elim 0 (· + 1))
    fun k _ => match k with
      | .walk rs (ℓ + 1) _ => nRoute rs ℓ
      | .chosen rs ℓ _ => nRoute rs ℓ
      | _ => 0

/-- The specification of the bounds of a pop node, on `[ℓ, m]` at a finished or pop node. -/
noncomputable def popOkSpec (nRow : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B
    (fun k args => ∃ rs ℓ m, ((k = .done rs ∧ ℓ = 0 ∧ m = 1) ∨
      (∃ n b, b < 2 ∧ k = .pop rs ℓ n ∧ m = 2 * n + b) ∨
        (∃ ℓ₀ n, n < 2 ∧ k = .pop rs ℓ₀ n ∧ ℓ = ℓ₀ + 1 ∧ m = 1)) ∧ args = [ℓ, m])
    (fun _ _ k args g g' v => ∀ ℓ m, args = [ℓ, m] →
      g' = g ∧ v = (D.popOk root k.records ℓ m).toNat)
    fun k args => nRow k.records (args.getD 0 0)

/-- The specification of the undone final map, on `[ℓ, n, leaf]` at a pop node. -/
noncomputable def uncloseSpec (nRow : List Record → ℕ → ℕ) : Spec :=
  D.rowSpec root Lb Rb node B
    (fun k args => ∃ (rs : List Record) (ℓ n : ℕ) (leaf : Bool), k = .pop rs ℓ n ∧
      args = [ℓ, n, leaf.toNat])
    (fun Rb₀ x k args g g' v => ∀ rs ℓ n (leaf : Bool), k = .pop rs ℓ n →
      args = [ℓ, n, leaf.toNat] →
        Moved Rb₀ node g g' v ((D.uncloseAt root rs ℓ n leaf x).map ((0, ·))))
    fun k _ => match k with | .pop rs ℓ _ => nRow rs ℓ | _ => 0

/-- **The row procedures are specified** by their specifications under `sel`, in the layout `Rb`
with the node in the register `a.node`, within the budgets `nRow` and `nRoute`. -/
structure RowSel (sel : ℕ → Spec) (a : PreIdx) (G : ℕ) (nRow nRoute : List Record → ℕ → ℕ) :
    Prop where
  admits : sel a.admits = D.admitsSpec Lb Rb G (nRow [] 0)
  route : sel a.route = D.routeSpec root Lb Rb a.node B nRoute
  child : sel a.child = D.childSpec root Lb Rb a.node B nRow
  up : sel a.up = D.upSpec root Lb Rb a.node B nRow
  close : sel a.close = D.closeSpec root Lb Rb a.node B nRow
  back : sel a.back = D.backSpec root Lb Rb a.node B nRow
  routeBack : sel a.routeBack = D.routeBackSpec root Lb Rb a.node B nRoute
  popOk : sel a.popOk = D.popOkSpec root Lb Rb a.node B nRow
  unclose : sel a.unclose = D.uncloseSpec root Lb Rb a.node B nRow

end Specs

/-- The route meets its specification trivially at global registers whose node register holds
a node that is not a walk: its precondition asks for a walk node there. -/
theorem routeSpec_holdsAt_of_not_walk {D : PositionDescent ρ σ} {root : ρ} {Lb : σ → Prop}
    {Rb : (ℕ → ℕ) → List ℕ → σ → Prop} {node B : ℕ} {P : WithCalls} {w : List Bool} {W G : ℕ}
    {nRoute : List Record → ℕ → ℕ} (hB : 7 ≤ B) {p : ℕ} {g args : List ℕ} {k : Node}
    (hk : g.getD node 0 = D.pk root B k) (hw : ∀ rs ℓ o, k ≠ .walk rs ℓ o) :
    (D.routeSpec root Lb Rb node B nRoute).HoldsAt P w W G p g args := by
  rintro ⟨x, k', hR, -, rs, ℓ, o, rfl, -⟩
  exact absurd (pk_injective hB (hk.symm.trans hR.2)) (hw rs ℓ o)

/-- The inverse route meets its specification trivially at global registers whose node register
holds a node that is neither a later walk node nor a chosen node: its precondition asks for one of
these there. -/
theorem routeBackSpec_holdsAt_of_not {D : PositionDescent ρ σ} {root : ρ} {Lb : σ → Prop}
    {Rb : (ℕ → ℕ) → List ℕ → σ → Prop} {node B : ℕ} {P : WithCalls} {w : List Bool} {W G : ℕ}
    {nRoute : List Record → ℕ → ℕ} (hB : 7 ≤ B) {p : ℕ} {g args : List ℕ} {k : Node}
    (hk : g.getD node 0 = D.pk root B k) (hw : ∀ rs ℓ o, k ≠ .walk rs (ℓ + 1) o)
    (hc : ∀ rs ℓ e, k ≠ .chosen rs ℓ e) :
    (D.routeBackSpec root Lb Rb node B nRoute).HoldsAt P w W G p g args := by
  rintro ⟨x, k', hR, -, rs, ℓ, r, (⟨o, rfl, -⟩ | ⟨e, rfl, -⟩), -⟩
  · exact absurd (pk_injective hB (hk.symm.trans hR.2)) (hw rs ℓ o)
  · exact absurd (pk_injective hB (hk.symm.trans hR.2)) (hc rs ℓ e)

section Guard

variable {D : PositionDescent ρ σ} {root : ρ} {Lb : σ → Prop}
  {Rb : (ℕ → ℕ) → List ℕ → σ → Prop} {node B : ℕ} {p : ℕ} {g args : List ℕ} {J : List ℕ → Prop}

/-- A row procedure is specified only at global registers with a property `J` that every state
of the layout has. -/
private theorem rowSpec_guard (hRb : ∀ {f g x}, Rb f g x → J g) {ok : Node → List ℕ → Prop}
    {Q : (List ℕ → σ → Prop) → σ → Node → List ℕ → List ℕ → List ℕ → ℕ → Prop}
    {n : Node → List ℕ → ℕ} (h : (D.rowSpec root Lb Rb node B ok Q n).pre p g args) : J g := by
  obtain ⟨x, k, hR, -⟩ := h
  exact hRb hR.1

/-- The start test is specified only at global registers with a property `J` that every state
of the layout has. -/
private theorem admitsSpec_guard (hRb : ∀ {f g x}, Rb f g x → J g) {G n : ℕ}
    (h : (D.admitsSpec Lb Rb G n).pre p g args) : J g := by
  obtain ⟨x, i, -, hR, -⟩ := h
  exact hRb hR

/-- **The row procedures are specified only in their layout**: their preconditions hold only at
global registers with a property `J` that every state of the layout has. -/
theorem RowSel.guard {sel : ℕ → Spec} {a : PreIdx} {G : ℕ} {nRow nRoute : List Record → ℕ → ℕ}
    (hs : D.RowSel root Lb Rb B sel a G nRow nRoute) (hRb : ∀ {f g x}, Rb f g x → J g) {q : ℕ}
    (hq : q ∈ [a.admits, a.route, a.child, a.up, a.close, a.back, a.routeBack, a.popOk,
      a.unclose]) (h : (sel q).pre p g args) : J g := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hs.admits] at h
    exact admitsSpec_guard hRb h
  · rw [hs.route] at h
    exact rowSpec_guard hRb h
  · rw [hs.child] at h
    exact rowSpec_guard hRb h
  · rw [hs.up] at h
    exact rowSpec_guard hRb h
  · rw [hs.close] at h
    exact rowSpec_guard hRb h
  · rw [hs.back] at h
    exact rowSpec_guard hRb h
  · rw [hs.routeBack] at h
    exact rowSpec_guard hRb h
  · rw [hs.popOk] at h
    exact rowSpec_guard hRb h
  · rw [hs.unclose] at h
    exact rowSpec_guard hRb h

end Guard

/-! ### The hypotheses at a node -/

section Hyp

variable {D : PositionDescent ρ σ} {root : ρ} {sel : ℕ → Spec} {P : WithCalls} {w : List Bool}
  {W G : ℕ} {Lb : σ → Prop} {Rb : (ℕ → ℕ) → List ℕ → σ → Prop} {Rb' : List ℕ → σ → Prop}
  {B : ℕ} {nRow nRoute : List Record → ℕ → ℕ} {k : Node} {a : PreIdx}
  (hB : 7 ≤ B) (hs : D.RowSel root Lb Rb B sel a G nRow nRoute)
  (hRb : ∀ {g x}, Rb' g x → Rb (g.getD · 0) g x)
  (hmv : ∀ {g g' x y}, Rb' g x → Rb (g.getD · 0) g' y → Rb' g' y)
include hB hs hRb hmv

omit hB hmv in
/-- A call of the start test that meets its specification. -/
private theorem admits_call (hA : ∀ g args, (sel a.admits).HoldsAt P w W G a.admits g args)
    {g : List ℕ} {x : σ} {i : ℕ} (hb : Rb' g x) (hx : Lb x) (hi : i < D.ports)
    (hg : width g ≤ G) :
    (Spec.pick sel).Call P w W G a.admits g [i] (nRow [] 0) fun g' v =>
      g' = g ∧ v = (D.admits x i).toNat := by
  rw [Spec.pick_call, hs.admits]
  have hH' := hA g [i]
  rw [hs.admits] at hH'
  exact ⟨hH', ⟨x, i, rfl, hRb hb, hx, hi, hg⟩, le_rfl, fun g' v h => h x (hRb hb)⟩

/-- **The hypotheses on the row procedures of the step at a node**, from their specifications
(`PositionDescent.RowSel`): the start test meets its specification, and the others meet theirs
at the global registers that hold a state with the node `k` in the layout `Rb'`. The layout `Rb'`
is the layout `Rb` of the values of the global registers, and contains the moves in the
latter. -/
theorem rowHyp_of_holdsAt (hA : ∀ g args, (sel a.admits).HoldsAt P w W G a.admits g args)
    (hH : ∀ p ∈ [a.route, a.child, a.up, a.close], ∀ g args x,
      EdgeR Rb' a.node (D.pk root B) g (x, k) → (sel p).HoldsAt P w W G p g args) :
    D.RowHyp root (Spec.pick sel) P w W G Lb Rb' a.toDescentIdx B nRow nRoute k where
  admits {g x i} _ hb hx hi hg := admits_call hs hRb hA hb hx hi hg
  route {g x rs ℓ o} hk hR hz := by
    subst hk
    exact rowSpec_call hB hs.route (hH _ (by simp) g _ x hR) hRb hR hz ⟨rs, ℓ, o, rfl, rfl⟩
      le_rfl fun _ _ h => h rs ℓ o rfl
  child {g x rs ℓ e} hk hR hz := by
    subst hk
    exact rowSpec_call hB hs.child (hH _ (by simp) g _ x hR) hRb hR hz ⟨rs, ℓ, e, rfl, rfl⟩
      le_rfl fun _ _ h => h rs ℓ e rfl
  up {g x rs ℓ e} hk hR hz := by
    subst hk
    exact rowSpec_call hB hs.up (hH _ (by simp) g _ x hR) hRb hR hz ⟨rs, ℓ, e, rfl, rfl⟩
      le_rfl fun _ _ h => (h rs ℓ e rfl).mono fun _ hy => hmv hR.1 hy
  close {g x rs r} hk hR hz := by
    refine rowSpec_call hB hs.close (hH _ (by simp) g _ x hR) hRb hR hz ⟨rs, r, hk, rfl⟩ ?_
      fun _ _ h => (h rs r hk).mono fun _ hy => hmv hR.1 hy
    rcases hk with rfl | rfl <;> exact le_rfl

/-- **The hypotheses on the row procedures of the predecessor step at a node**, from their
specifications, as in `PositionDescent.rowHyp_of_holdsAt`. -/
theorem preRowHyp_of_holdsAt (hA : ∀ g args, (sel a.admits).HoldsAt P w W G a.admits g args)
    (hH : ∀ p ∈ [a.back, a.routeBack, a.popOk, a.unclose], ∀ g args x,
      EdgeR Rb' a.node (D.pk root B) g (x, k) → (sel p).HoldsAt P w W G p g args) :
    D.PreRowHyp root (Spec.pick sel) P w W G Lb Rb' a B nRow nRoute k where
  admits {g x i} _ hb hx hi hg := admits_call hs hRb hA hb hx hi hg
  back {g x rs rc ch d} hk hR hz := by
    refine rowSpec_call hB hs.back (hH _ (by simp) g _ x hR) hRb hR hz ⟨rs, rc, ch, d, hk, rfl⟩
      ?_ fun _ _ h => (h rs rc ch d hk).mono fun _ hy => hmv hR.1 hy
    rcases hk with ⟨rfl, -⟩ | ⟨o, rfl, -⟩ <;> exact le_rfl
  routeBack {g x rs ℓ r} hk hR hz := by
    refine rowSpec_call hB hs.routeBack (hH _ (by simp) g _ x hR) hRb hR hz ⟨rs, ℓ, r, hk, rfl⟩
      ?_ fun _ _ h => h rs ℓ r hk
    rcases hk with ⟨o, rfl, -⟩ | ⟨e, rfl, -⟩ <;> exact le_rfl
  popOk {g x rs ℓ m} hk hR hz := by
    have hrs : k.records = rs := by
      rcases hk with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ <;> rfl
    refine rowSpec_call hB hs.popOk (hH _ (by simp) g _ x hR) hRb hR hz ⟨rs, ℓ, m, hk, rfl⟩
      (by simp [hrs]) fun _ _ h => ?_
    simpa [hrs] using h ℓ m rfl
  unclose {g x rs ℓ n leaf} hk hR hz := by
    subst hk
    exact rowSpec_call hB hs.unclose (hH _ (by simp) g _ x hR) hRb hR hz
      ⟨rs, ℓ, n, leaf, rfl, rfl⟩ le_rfl fun _ _ h => (h rs ℓ n leaf rfl rfl).mono
        fun _ hy => hmv hR.1 hy

end Hyp

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
