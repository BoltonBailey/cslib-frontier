/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStepNeed
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# The predecessor step of the descent tour as a procedure

The edge procedure of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.edgeHyp`) calls a
*predecessor procedure* on the number `i` of a candidate: it replaces the state held in the global
registers by its predecessor with index `i`, if there is one, and else changes nothing. For the
descent of a position (`PositionDescent`) this file gives that procedure.

A predecessor of the descent tour is a candidate (`PositionDescent.cand`) that is a legal node,
has index `i` and from which the forward step reproduces the state. The procedure does not save
the cursor: it makes every check that does not move the cursor first, and the candidates that move
the cursor (`PositionDescent.back`, `PositionDescent.unclose`) are made by row procedures that
check, before they move, that the forward step from the moved cursor reproduces the old one
(`PositionDescent.backAt`, `PositionDescent.uncloseAt`). So a failed check never moves the cursor.
The checks that depend on the rows — the inverse route with its forward check
(`PositionDescent.routeBackAt`) and the bounds of a pop node (`PositionDescent.popOk`) — are row
procedures too (`PositionDescent.PreRowHyp`); the checks that depend only on the node are made by
the procedure. On a legal state these checks are exactly the filter of the tour, one lemma per
kind of node.

The frame discipline is that of the step: a row procedure is called with the node in its register,
gets only the numbers that name its group and line (and, for the undone move at the first walk
node of a child row, the number of records to skip), and restores the node register; the procedure
clears the node from its local registers across the call (`PositionDescent.rowCall`). So while it
calls a row procedure, the local registers hold only the number of the candidate and numbers that
name the group (`PositionDescent.sPre`), and its need has the form of that of the step
(`PositionDescent.pre_need_le`).

## Main definitions

* `PositionDescent.PreRowHyp`: the hypotheses on the row procedures of the predecessor step.
* `PositionDescent.preBody`: the predecessor procedure.

## Main results

* `PositionDescent.pre_triple`, `PositionDescent.PrePost.edgeOK`: the predecessor procedure makes
  the predecessor step of the tour.
* `PositionDescent.pre_need_le`: the need of the predecessor procedure, by the budget of the root.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] getD_write_self
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

namespace PositionDescent

variable {ρ σ : Type} (D : PositionDescent ρ σ) (root : ρ)

/-! ### The checks of the row procedures -/

open Classical in
/-- The cursor before the move of the line of term `e` of group code `ℓ`, at the moved cursor `x`
and with the token `u`, if the move from it reproduces `x` with token `u` and the child of the
line has the code `ch` (`PositionDescent.childCode`). -/
noncomputable def backAt (rs : List Record) (ℓ e u ch : ℕ) (x : σ) : Option σ :=
  (D.lineAt root rs ℓ e).bind fun l => ((l.move.down u x).map Prod.snd).filter fun px =>
    decide (l.move.up l.port px = some (u, x) ∧ D.childCode (some l) = ch)

/-- The number of the list before the group with code `ℓ` from which the route reaches `r`, if it
is below the bound of the group. -/
def routeBackAt (rs : List Record) (ℓ : ℕ) (r : ℕ ⊕ ℕ) (x : σ) : Option ℕ :=
  (D.row root rs).bind fun c => (D.routeBack c x ℓ r).filter fun o =>
    decide (D.route c x ℓ o = some r ∧ o < D.ordinals c ℓ)

/-- The bounds of a pop node with group code `ℓ` and digits `n` in the row of the records. -/
def popOk (rs : List Record) (ℓ n : ℕ) : Bool :=
  ((D.row root rs).map fun c =>
    decide (ℓ < D.groups c ∧ n ≤ Nat.pair (D.terms c ℓ) D.tokens + 1)).getD false

open Classical in
/-- The cursor before the final map of the record of group code `ℓ` with digits `n`, at the
endpoint `y`, if the final map and the terminal test from it reproduce `y`, the record is within
the bounds of its row, and the line has a child unless `leaf`. -/
noncomputable def uncloseAt (rs : List Record) (ℓ n : ℕ) (leaf : Bool) (y : σ) : Option σ :=
  (D.row root rs).bind fun c => (D.line c ℓ (Record.unpack ℓ n).term).bind fun l =>
    (l.postBack y).filter fun x => decide ((l.post x).filter l.fits = some y ∧
      D.RecordOk c (Record.unpack ℓ n) ∧ (leaf = true ∨ l.child.isSome))

/-! ### The predecessors of the tour by the checks -/

variable {D root} {Lb : σ → Prop}

/-- A filter on one value by a decided predicate, by an equivalent proposition. -/
private theorem filter_some_of_iff {α : Type} {a : α} {Q : α → Prop} {inst : DecidablePred Q}
    {P : Prop} [Decidable P] (h : Q a ↔ P) :
    (some a).filter (fun z => @decide (Q z) (inst z)) = if P then some a else none := by
  by_cases hP : P
  · simp [Option.filter_some, h.mpr hP, hP]
  · have : ¬ Q a := fun hq => hP (h.mp hq)
    simp [Option.filter_some, this, hP]

private theorem pre_walk_nil {x : σ} {o : ℕ} :
    (D.tour root).pre (x, .walk [] 0 o) 0 =
      if o < D.ports ∧ D.admits x o = true then some (x, .start o) else none := by
  simp only [tour, cand]
  by_cases h : D.admits x o = true <;> by_cases ho : o < D.ports <;>
    simp [Option.filter, step, idx, NodeLegal, h, ho]

open Classical in
/-- The filter of the tour on the candidates of an inverse route. -/
private theorem filter_route {rs : List Record} {c : ρ} {ℓ : ℕ} {r : ℕ ⊕ ℕ} {x : σ}
    {y : σ × Node} (hs : D.Stack root rs) (hc : D.row root rs = some c) (hℓ : ℓ < D.groups c)
    (hy : ∀ o', D.step root (x, .walk rs ℓ o') = some y ↔ D.route c x ℓ o' = some r) :
    ((D.routeBack c x ℓ r).map fun o => (x, Node.walk rs ℓ o)).filter (fun z =>
      decide (D.step root z = some y ∧ idx z.2 = 0 ∧ D.NodeLegal root z.2)) =
      (D.routeBackAt root rs ℓ r x).map (x, .walk rs ℓ ·) := by
  simp only [routeBackAt, hc, Option.bind_some]
  cases D.routeBack c x ℓ r with
  | none => simp
  | some o' =>
    have e : (D.step root (x, .walk rs ℓ o') = some y ∧ idx (Node.walk rs ℓ o') = 0 ∧
        D.NodeLegal root (.walk rs ℓ o')) ↔ (D.route c x ℓ o' = some r ∧ o' < D.ordinals c ℓ) := by
      simp only [hy, idx, true_and, NodeLegal, hs, hc, Option.some.injEq, exists_eq_left', hℓ]
    simp only [Option.map_some, Option.filter_some]
    split_ifs with h1 h2 h2 <;>
      simp only [decide_eq_true_eq] at h1 h2 <;> first | rfl | (exfalso; tauto)

open Classical in
/-- The filter of the tour on the candidate of an undone move. -/
private theorem filter_back {rs : List Record} {ℓ e u ch : ℕ} {l : DescentLine ρ σ} {x : σ}
    {y : σ × Node} (hl : D.lineAt root rs ℓ e = some l)
    (hleg : D.NodeLegal root (.chosen rs ℓ e))
    (hy : ∀ x', D.step root (x', .chosen rs ℓ e) = some y ↔
      (l.move.up l.port x' = some (u, x) ∧ D.childCode (some l) = ch)) :
    (D.back root rs ⟨ℓ, e, u⟩ x).filter (fun z =>
      decide (D.step root z = some y ∧ idx z.2 = 0 ∧ D.NodeLegal root z.2)) =
      (D.backAt root rs ℓ e u ch x).map (·, .chosen rs ℓ e) := by
  simp only [back, backAt, hl, Option.bind_some]
  cases l.move.down u x with
  | none => simp
  | some px =>
    obtain ⟨p, x'⟩ := px
    have e : (D.step root (x', .chosen rs ℓ e) = some y ∧ idx (Node.chosen rs ℓ e) = 0 ∧
        D.NodeLegal root (.chosen rs ℓ e)) ↔
        (l.move.up l.port x' = some (u, x) ∧ D.childCode (some l) = ch) := by
      simp only [hy, idx, hleg, and_true]
    simp only [Option.map_some, Option.filter_some]
    split_ifs with h1 h2 h2 <;>
      simp only [decide_eq_true_eq] at h1 h2 <;> first | rfl | (exfalso; tauto)

private theorem pre_walk_succ {rs : List Record} {ℓ o : ℕ}
    (hy : D.NodeLegal root (.walk rs (ℓ + 1) o))
    {x : σ} : (D.tour root).pre (x, .walk rs (ℓ + 1) o) 0 =
      (D.routeBackAt root rs ℓ (.inl o) x).map (x, .walk rs ℓ ·) := by
  obtain ⟨hs, c, hc, hℓ, -⟩ := hy
  simp only [tour, cand, hc, Option.bind_some]
  refine filter_route hs hc (by omega) fun o' => ?_
  simp only [step, hc, Option.bind_some]
  cases D.route c x ℓ o' with
  | none => simp
  | some r => cases r <;> simp

private theorem pre_chosen {rs : List Record} {ℓ e : ℕ} (hy : D.NodeLegal root (.chosen rs ℓ e))
    {x : σ} : (D.tour root).pre (x, .chosen rs ℓ e) 0 =
      (D.routeBackAt root rs ℓ (.inr e) x).map (x, .walk rs ℓ ·) := by
  obtain ⟨hs, c, hc, hℓ, -⟩ := hy
  simp only [tour, cand, hc, Option.bind_some]
  refine filter_route hs hc hℓ fun o' => ?_
  simp only [step, hc, Option.bind_some]
  cases D.route c x ℓ o' with
  | none => simp
  | some r => cases r <;> simp

private theorem pre_arrived {rs : List Record} {rc : Record}
    (hy : D.NodeLegal root (.arrived rs rc))
    {x : σ} : (D.tour root).pre (x, .arrived rs rc) 0 =
      (D.backAt root rs rc.code rc.term rc.token 1 x).map (·, .chosen rs rc.code rc.term) := by
  obtain ⟨hs, c, hc, hrc⟩ := hy
  simp only [tour, cand]
  cases hl : D.lineAt root rs rc.code rc.term with
  | none => simp [back, backAt, hl]
  | some l =>
    refine filter_back hl ⟨hs, c, hc, hrc.1, hrc.2.1⟩ fun x' => ?_
    simp only [step, hl, Option.bind_some, childCode]
    cases hu : l.move.up l.port x' with
    | none => simp
    | some tx =>
      obtain ⟨t, y⟩ := tx
      cases hch : l.child with
      | none =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Node.arrived.injEq,
          true_and, Record.eq_iff]
        tauto
      | some cq =>
        obtain ⟨c', q⟩ := cq
        simp only [Option.map_some]
        split_ifs <;> simp

private theorem pre_walk_cons {rc : Record} {rs : List Record} {o : ℕ}
    (hy : D.NodeLegal root (.walk (rc :: rs) 0 o)) {x : σ} :
    (D.tour root).pre (x, .walk (rc :: rs) 0 o) 0 =
      (D.backAt root rs rc.code rc.term rc.token (o + 2) x).map
        (·, .chosen rs rc.code rc.term) := by
  obtain ⟨hs, c', hc', -, ho⟩ := hy
  obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc'
  obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
  simp only [tour, cand]
  refine filter_back hl ⟨hs.1, c, hc, (hs.2 c hc).1, (hs.2 c hc).2.1⟩ fun x' => ?_
  simp only [step, hl, Option.bind_some, childCode, hq]
  cases hu : l.move.up l.port x' with
  | none => simp
  | some tx =>
    obtain ⟨t, y⟩ := tx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Node.walk.injEq,
      List.cons.injEq, Record.eq_iff, true_and, and_true]
    split_ifs with hqo
    · simp only [Nat.add_right_cancel_iff]
      tauto
    · simp only [and_false, iff_false]
      rintro ⟨-, -, rfl⟩
      exact hqo ho

private theorem popOk_iff {rs : List Record} {ℓ n : ℕ} : D.popOk root rs ℓ n = true ↔
    ∃ c, D.row root rs = some c ∧ ℓ < D.groups c ∧ n ≤ Nat.pair (D.terms c ℓ) D.tokens + 1 := by
  unfold popOk
  cases D.row root rs <;> simp

private theorem pop_legal {rs : List Record} {ℓ n : ℕ} (hs : D.Stack root rs) (hn : 0 < n) :
    D.NodeLegal root (.pop rs ℓ n) ↔ D.popOk root rs ℓ n = true := by
  rw [popOk_iff]
  simp only [NodeLegal, hs, hn, true_and]

private theorem pre_done {rs : List Record} (hy : D.NodeLegal root (.done rs)) {y : σ} :
    (D.tour root).pre (y, .done rs) 0 =
      if D.popOk root rs 0 1 then some (y, .pop rs 0 1) else none := by
  simp only [tour, cand]
  refine filter_some_of_iff ?_
  simp only [step, idx, pop_legal hy.1 Nat.one_pos]
  simp

private theorem pre_pop_digit {rs : List Record} {ℓ n b : ℕ} (hy : D.NodeLegal root (.pop rs ℓ n))
    (hb : b < 2) {y : σ} : (D.tour root).pre (y, .pop rs ℓ n) b =
      if D.popOk root rs ℓ (2 * n + b) then some (y, .pop rs ℓ (2 * n + b)) else none := by
  obtain ⟨hs, c, hc, hℓ, hn, -⟩ := hy
  have hst : D.step root (y, .pop rs ℓ (2 * n + b)) = some (y, .pop rs ℓ n) := by
    simp only [step, show 2 ≤ 2 * n + b by omega, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
      Node.pop.injEq, true_and]
    omega
  have hidx : idx (.pop rs ℓ (2 * n + b)) = b := by
    simp only [idx, show 2 ≤ 2 * n + b by omega, ↓reduceIte]
    omega
  have hcand : D.cand root (y, .pop rs ℓ n) b = some (y, .pop rs ℓ (2 * n + b)) := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [cand]
  simp only [tour, hcand]
  refine filter_some_of_iff ?_
  simp only [hst, hidx, pop_legal hs (show 0 < 2 * n + b by omega)]
  simp

private theorem pre_pop_up {rs : List Record} {ℓ n : ℕ} (hy : D.NodeLegal root (.pop rs ℓ n))
    {y : σ} :
    (D.tour root).pre (y, .pop rs ℓ n) 2 =
      if n < 2 ∧ D.popOk root rs (ℓ + 1) 1 then some (y, .pop rs (ℓ + 1) 1) else none := by
  obtain ⟨hs, c, hc, hℓ, hn, -⟩ := hy
  simp only [tour, cand]
  refine filter_some_of_iff ?_
  simp only [step, idx, pop_legal hs Nat.one_pos]
  simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Option.some.injEq, Prod.mk.injEq, Node.pop.injEq, true_and]
  exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

open Classical in
private theorem pre_pop_unclose {rs : List Record} {ℓ n : ℕ} (hy : D.NodeLegal root (.pop rs ℓ n))
    (leaf : Bool) {y : σ} : (D.tour root).pre (y, .pop rs ℓ n) (if leaf then 3 else 4) =
      (D.uncloseAt root rs ℓ n leaf y).map
        (·, if leaf then .arrived rs (Record.unpack ℓ n) else .done (Record.unpack ℓ n :: rs)) := by
  obtain ⟨hs, c, hc, hℓ, hn, -⟩ := hy
  set rc := Record.unpack ℓ n with hrc
  have hpack : rc.pack = n := by
    simp only [hrc, Record.unpack, Record.pack, Nat.pair_unpair]
    omega
  have hcode : rc.code = ℓ := rfl
  have hcand : D.cand root (y, .pop rs ℓ n) (if leaf then 3 else 4) =
      D.unclose root rs ℓ n leaf y := by cases leaf <;> rfl
  simp only [tour, hcand, unclose, uncloseAt, lineAt, hc, Option.bind_some]
  cases hl : D.line c ℓ rc.term with
  | none => simp
  | some l =>
    simp only [Option.bind_some]
    cases l.postBack y with
    | none => simp
    | some x =>
      have e : (D.step root (x, if leaf then .arrived rs rc else .done (rc :: rs)) =
            some (y, .pop rs ℓ n) ∧
          idx (if leaf then Node.arrived rs rc else .done (rc :: rs)) = (if leaf then 3 else 4) ∧
          D.NodeLegal root (if leaf then .arrived rs rc else .done (rc :: rs))) ↔
          ((l.post x).filter l.fits = some y ∧ D.RecordOk c rc ∧
            (leaf = true ∨ l.child.isSome)) := by
        have hcl : D.close root rs rc x = ((l.post x).filter l.fits).map (·, .pop rs ℓ n) := by
          simp [close, lineAt, hcode, hc, hl, hpack]
        have hst : D.step root (x, if leaf then .arrived rs rc else .done (rc :: rs)) =
            D.close root rs rc x := by cases leaf <;> rfl
        have hcl' : D.close root rs rc x = some (y, .pop rs ℓ n) ↔
            (l.post x).filter l.fits = some y := by
          rw [hcl]
          cases (l.post x).filter l.fits <;> simp
        rw [hst, hcl']
        cases leaf with
        | true =>
          simp only [↓reduceIte, idx, true_and, NodeLegal, hs, hc, Option.some.injEq,
            exists_eq_left', true_or, and_true]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, idx, true_and, NodeLegal, Stack, hs, hc,
            Option.some.injEq, forall_eq', false_or, row, Option.bind_some, hcode, hl]
          cases l.child <;> simp
      simp only [Option.map_some]
      refine (filter_some_of_iff (Q := fun z => D.step root z = some (y, .pop rs ℓ n) ∧
        idx z.2 = (if leaf then 3 else 4) ∧ D.NodeLegal root z.2) e).trans ?_
      by_cases h : (l.post x).filter l.fits = some y ∧ D.RecordOk c rc ∧
          (leaf = true ∨ l.child.isSome)
      · rw [ite_eq_left h, Option.filter_some, ite_eq_left (decide_eq_true h)]
        rfl
      · rw [ite_eq_right h, Option.filter_some, ite_eq_right (fun h' => h (of_decide_eq_true h'))]
        rfl

/-! ### The row procedures of the predecessor step -/

/-- The numbers of the procedures and primitives that the predecessor procedure uses besides those
of the step. -/
structure PreIdx extends DescentIdx where
  /-- The undone move of a line with its forward check, on `[ℓ, e, u, ch, d]`. -/
  back : ℕ
  /-- The inverse route with its forward check, on `[ℓ, routeCode r]`. -/
  routeBack : ℕ
  /-- The bounds of a pop node, on `[ℓ, n]`. -/
  popOk : ℕ
  /-- The undone final map with its forward check, on `[ℓ, n, leaf]`. -/
  unclose : ℕ
  /-- A primitive that computes the halves of `Nat.unpair`: the first one if its second argument
  is `0`, else the second one. -/
  unpair : ℕ

variable (D root) in
/-- **The hypotheses on the row procedures of the predecessor step at the node `k`.** As for the
step (`PositionDescent.RowHyp`), a row procedure is called at a legal state held in the global
registers, with the node `k` in its register, gets only the numbers that name its group and line,
and restores the node register. Each is assumed only at the nodes and arguments that the
predecessor procedure passes, which are numbers of the node or small constants. Its row is that of
the records of `k`, except for the undone move of a line at the first walk node of a child row,
whose row is that of the records below the top one: the undone move gets the number `d` of
records to skip, a constant. Each meets its specification `S` within the budget `nRow rs ℓ` at the
records `rs` of its row and the group code `ℓ`, except the inverse route, which may run the
route of its group and gets the budget `nRoute rs ℓ`. Each ends as the checks say: the procedures
that may move the cursor move it only if the forward step from the moved cursor reproduces `x`.
The predecessor step at the first walk node of the root runs the start test (`admits`), as the
step at a start node does (`PositionDescent.RowHyp.admits`). -/
structure PreRowHyp (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ) (Lb : σ → Prop)
    (Rb' : List ℕ → σ → Prop) (a : PreIdx) (B : ℕ) (nRow nRoute : List Record → ℕ → ℕ)
    (k : Node) : Prop where
  admits {g : List ℕ} {x : σ} {i : ℕ} : k = .walk [] 0 i → Rb' g x → Lb x → i < D.ports →
    width g ≤ G →
    S.Call P w W G a.admits g [i] (nRow [] 0) fun g' v => g' = g ∧ v = (D.admits x i).toNat
  back {g : List ℕ} {x : σ} {rs : List Record} {rc : Record} {ch d : ℕ} :
    (k = .arrived rs rc ∧ ch = 1 ∧ d = 0) ∨ (∃ o, k = .walk (rc :: rs) 0 o ∧ ch = o + 2 ∧ d = 1) →
    EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) →
    S.Call P w W G a.back g [rc.code, rc.term, rc.token, ch, d] (nRow rs rc.code) fun g' v =>
      Moved Rb' a.node g g' v ((D.backAt root rs rc.code rc.term rc.token ch x).map ((0, ·)))
  routeBack {g : List ℕ} {x : σ} {rs : List Record} {ℓ : ℕ} {r : ℕ ⊕ ℕ} :
    (∃ o, k = .walk rs (ℓ + 1) o ∧ r = .inl o) ∨ (∃ e, k = .chosen rs ℓ e ∧ r = .inr e) →
    EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) →
    S.Call P w W G a.routeBack g [ℓ, routeCode (some r)] (nRoute rs ℓ) fun g' v =>
      g' = g ∧ v = (D.routeBackAt root rs ℓ r x).elim 0 (· + 1)
  popOk {g : List ℕ} {x : σ} {rs : List Record} {ℓ m : ℕ} :
    (k = .done rs ∧ ℓ = 0 ∧ m = 1) ∨ (∃ n b, b < 2 ∧ k = .pop rs ℓ n ∧ m = 2 * n + b) ∨
      (∃ ℓ₀ n, n < 2 ∧ k = .pop rs ℓ₀ n ∧ ℓ = ℓ₀ + 1 ∧ m = 1) →
    EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) →
    S.Call P w W G a.popOk g [ℓ, m] (nRow rs ℓ) fun g' v =>
      g' = g ∧ v = (D.popOk root rs ℓ m).toNat
  unclose {g : List ℕ} {x : σ} {rs : List Record} {ℓ n : ℕ} {leaf : Bool} :
    k = .pop rs ℓ n → EdgeR Rb' a.node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) →
    S.Call P w W G a.unclose g [ℓ, n, leaf.toNat] (nRow rs ℓ) fun g' v =>
      Moved Rb' a.node g g' v ((D.uncloseAt root rs ℓ n leaf x).map ((0, ·)))

/-- The binary digits of the numbers that the predecessor procedure passes to a row procedure at
a node: its own numbers, and the record that a walk node at the start of a child row pushed. -/
def Node.preBits : Node → ℕ
  | .walk (r :: _) 0 o => Nat.size o + r.bits
  | .done _ => 0
  | k => k.own

private theorem Node.walk_own_le_preBits (rs : List Record) (ℓ o : ℕ) :
    (Node.walk rs ℓ o).own ≤ (Node.walk rs ℓ o).preBits := by
  cases rs <;> cases ℓ <;> simp [Node.own, Node.preBits]

variable (D) in
/-- The binary digits of each local register of the predecessor procedure while it calls a row
procedure: the numbers that it passes, a tag, the number of the candidate and a token. -/
def sPre (k : Node) : ℕ := 2 * k.preBits + Nat.size D.tokens + 8

variable (D root) in
/-- The binary digits of the local registers of the predecessor procedure at a node; they bound
those of the step procedure too (`PositionDescent.sz`). -/
noncomputable def szPre (B : ℕ) (k : Node) : ℕ :=
  9 * Nat.size (D.pk root B k) + 16 * Nat.size (D.bnd root k) + 4 * Nat.size B + 64 +
    2 * k.preBits + k.callBits

/-- The budget of the row procedure that the predecessor procedure calls at a node and a number of
a candidate: `nRoute` for the inverse route, `nRow` for the others. -/
def preNeed (nRow nRoute : List Record → ℕ → ℕ) : Node → ℕ → ℕ
  | .walk [] 0 _, _ => nRow [] 0
  | .walk (r :: rs) 0 _, _ => nRow rs r.code
  | .walk rs (ℓ + 1) _, _ => nRoute rs ℓ
  | .chosen rs ℓ _, _ => nRoute rs ℓ
  | .arrived rs r, _ => nRow rs r.code
  | .done rs, _ => nRow rs 0
  | .pop rs ℓ _, i => if i = 2 then nRow rs (ℓ + 1) else nRow rs ℓ
  | .start _, _ => 0

/-! ### The predecessor procedure -/

section Body

variable (a : PreIdx) (B ports : ℕ)

/-- The start with the port in register `12`: its bound and its start test. -/
def preStart : Stmt :=
  .ite (.reg 12) (.const ports)
    (.seq (rowCall a.toDescentIdx B 13 a.admits [.reg 12])
      (.ite (.reg 13) (.const 1) noStep
        (.seq (.store a.node (.mul (.const (2 * B * B)) (.reg 12))) (.assign 0 (.const 1)))))
    noStep

/-- The chosen node before the move of the record in registers `5`, `6`, `7`, with the child code
`ch`, skipping `d` records; its records are those behind the first `dc` numbers of register `4`. -/
def preBack (dc d : ℕ) (ch : Expr) : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.back [.reg 5, .reg 6, .reg 7, ch, .const d])
    (.ite (.reg 13) (.const 1) noStep
      (.seq (.prim 10 a.drop [.const dc, .reg 4])
        (build a.toDescentIdx B [.const 2, .reg 5, .reg 6] (.reg 10) (.const 2) (.const 0)
          (.const 0))))

/-- The walk node before the route at the group code in register `5`, to the route value `r`; its
records are those behind the first two numbers of register `4`. -/
def preRoute (r : Expr) : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.routeBack [.reg 5, r])
    (.ite (.reg 13) (.const 1) noStep
      (.seq (.prim 7 a.drop [.const 2, .reg 4])
        (build a.toDescentIdx B [.const 1, .reg 5, .sub (.reg 13) (.const 1)] (.reg 7) (.const 2)
          (.const 0) (.const 0))))

/-- The pop node with the group code in register `5` and the digits in register `6`, if it is
within the bounds; its records are those behind the first `dc` numbers of register `4`. -/
def prePop (dc : ℕ) : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.popOk [.reg 5, .reg 6])
    (.ite (.reg 13) (.const 1) noStep
      (.seq (.prim 7 a.drop [.const dc, .reg 4])
        (build a.toDescentIdx B [.const 5, .reg 5, .reg 6] (.reg 7) (.const 6)
          (popIdxE (.reg 5) (.reg 6)) (.const 0))))

/-- The arrived leaf (candidate `3`) or the finished child row (candidate `4`) before the final
map of the record with group code in register `5` and digits in register `6`; its records are
those behind the first two numbers of register `4`. -/
def preUnclose : Stmt :=
  .seq (rowCall a.toDescentIdx B 13 a.unclose [.reg 5, .reg 6, .sub (.const 4) (.reg 0)])
    (.ite (.reg 13) (.const 1) noStep
      (.seq (.prim 7 a.drop [.const 2, .reg 4])
        (.seq (.prim 8 a.unpair [.sub (.reg 6) (.const 1), .const 0])
          (.seq (.prim 10 a.unpair [.sub (.reg 6) (.const 1), .const 1])
            (.ite (.reg 0) (.const 4)
              (build a.toDescentIdx B [.const 3, .reg 5, .reg 8, .reg 10] (.reg 7) (.const 2)
                (.const 3) (.const 0))
              (build a.toDescentIdx B [.const 4, .reg 5, .reg 8, .reg 10] (.reg 7) (.const 2)
                (.const 4) (.const 0)))))))

/-- The undone move of the top record at the first walk node of a child row: read the record behind
the group code and the ordinal in register `4`, and skip it. -/
def preUndo : Stmt :=
  .seq (.prim 5 a.nth [.const 2, .reg 4]) (.seq (.prim 6 a.nth [.const 3, .reg 4])
    (.seq (.prim 7 a.nth [.const 4, .reg 4]) (preBack a B 5 1 (.add (.reg 12) (.const 2)))))

/-- At a walk node: the start, the undone move of the last record, or the inverse route. The
records are tested in register `14`, which is cleared before a call. -/
def preWalk : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 12 a.nth [.const 1, .reg 4])
    (.ite (.reg 5) (.const 1)
      (.seq (.prim 14 a.drop [.const 2, .reg 4])
        (.ite (.reg 14) (.const 1) (preStart a B ports)
          (.seq (.assign 14 (.const 0)) (preUndo a B))))
      (.seq (.assign 5 (.sub (.reg 5) (.const 1)))
        (preRoute a B (.add (.mul (.const 2) (.reg 12)) (.const 1))))))

/-- At a chosen node: the inverse route. -/
def preChosen : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (preRoute a B (.add (.mul (.const 2) (.reg 6)) (.const 2))))

/-- At a pop node: a longer digit string (candidates `0`, `1`), the next group code
(candidate `2`), or the undone final map (candidates `3`, `4`). -/
def prePopNode : Stmt :=
  .seq (.prim 5 a.nth [.const 0, .reg 4]) (.seq (.prim 6 a.nth [.const 1, .reg 4])
    (.ite (.reg 0) (.const 2)
      (.seq (.assign 6 (.add (.mul (.const 2) (.reg 6)) (.reg 0))) (prePop a B 2))
      (.ite (.reg 0) (.const 3)
        (.ite (.reg 6) (.const 2)
          (.seq (.assign 5 (.add (.reg 5) (.const 1))) (.seq (.assign 6 (.const 1))
            (prePop a B 2)))
          noStep)
        (preUnclose a B))))

/-- **The predecessor procedure**: load the node, and dispatch on its tag. -/
def preBody : Stmt :=
  .seq (.load 1 a.node) (.ite (.mod (.reg 1) (.const B)) (.const 1) noStep
    (.seq (.assign 2 (.div (.reg 1) (.const (2 * B * B * B))))
      (.seq (.prim 3 a.nth [.const 0, .reg 2]) (.seq (.prim 4 a.drop [.const 1, .reg 2])
        (.ite (.reg 3) (.const 2) (.ite (.reg 3) (.const 1) noStep (preWalk a B ports))
          (.ite (.reg 3) (.const 3) (preChosen a B)
            (.ite (.reg 3) (.const 4) (readRecord a.toDescentIdx (preBack a B 3 0 (.const 1)))
              (.ite (.reg 3) (.const 5)
                (.seq (.assign 5 (.const 0)) (.seq (.assign 6 (.const 1)) (prePop a B 0)))
                (.ite (.reg 3) (.const 6) (prePopNode a B) noStep)))))))))

end Body

variable (D root) in
/-- The end of the predecessor procedure from the global registers `g` at the state `z` and the
candidate `i`: the predecessor of the tour in the global registers with value `1`, or no change
and value `0`. -/
def PrePost (Rb' : List ℕ → σ → Prop) (node B : ℕ) (g : List ℕ) (z : σ × Node) (i : ℕ)
    (y : List ℕ × List ℕ) : Prop :=
  ((D.tour root).pre z i).elim (y.1 = g ∧ y.2.getD 0 0 = 0) fun z' =>
    EdgeR Rb' node (D.pk root B) y.1 z' ∧ y.2.getD 0 0 = 1

/-- With a unique cursor and an injective packing, the end of the predecessor procedure is the
predecessor step of `Turing.CounterProgram.WithCalls.Tour.EdgeOK`. -/
theorem PrePost.edgeOK {Rb' : List ℕ → σ → Prop} {node B : ℕ} (hB : 7 ≤ B)
    (hu : ∀ {g x x'}, Rb' g x → Rb' g x' → x = x') {start : ℕ → Node} {sink : Node}
    {port' : Node → ℕ} {g : List ℕ} {z : σ × Node} {i : ℕ} {y : List ℕ × List ℕ}
    (hR : EdgeR Rb' node (D.pk root B) g z) (h : D.PrePost root Rb' node B g z i y) :
    EdgeOK (D.tour root) (EdgeR Rb' node (D.pk root B)) (EdgeRb Rb' node) start sink port' 1 i
      g y.1 (y.2.getD 0 0) := fun z' hR' => by
  rwa [EdgeR.unique hu (pk_injective hB) hR' hR]


/-! ### Bounds -/

/-- The numbers of a node other than a start are at most its packing. -/
private theorem le_pk_of_mem {B : ℕ} (hB : 7 ≤ B) {k : Node} (hk : ∀ j, k ≠ .start j) {v : ℕ}
    (hv : v ∈ k.nums) : v ≤ D.pk root B k := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rw [← Nums.nth_enc j _ hj]
  exact (Nums.nth_le _ _).trans (enc_le_pk hB hk)

/-- The ordinal of an inverse route is below the bound of its group. -/
private theorem routeBackAt_le {rs : List Record} {ℓ o : ℕ} {r : ℕ ⊕ ℕ} {x : σ}
    (h : D.routeBackAt root rs ℓ r x = some o) :
    ∃ c, D.row root rs = some c ∧ o < D.ordinals c ℓ := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
  simp only [decide_eq_true_eq] at h
  exact ⟨c, hc, h.2⟩

/-- The frame of a call and the numbers that the predecessor procedure stores fit in its local
registers. -/
private theorem szPre_bound {B : ℕ} (k : Node) :
    D.sPre k ≤ D.szPre root B k ∧
      9 * Nat.size (D.pk root B k + D.bnd root k) + 36 ≤ D.szPre root B k := by
  have h1 := Nat.size_add_le (D.pk root B k) (D.bnd root k)
  have h2 : Nat.size D.tokens ≤ Nat.size (D.bnd root k) :=
    Nat.size_le_size (D.tokens_le_bnd root k)
  simp only [sPre, szPre]
  omega

/-! ### The predecessor procedure makes the predecessor step -/

section Pre

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ}
  {Rb' : List ℕ → σ → Prop} {a : PreIdx} {B : ℕ} {nRow nRoute : List Record → ℕ → ℕ}
  {nS : ℕ} {k₀ : Node} (hv : D.Valid root Lb)
  (hpr : D.PreRowHyp root S P w W G Lb Rb' a B nRow nRoute k₀) (hB : 7 ≤ B)
  (hnth : PrimComputes P a.nth Nums.nth) (hdrop : PrimComputes P a.drop Nums.drop)
  (hcons : PrimComputes P a.cons Nums.cons)
  (hunpair : PrimComputes P a.unpair fun v b => if b = 0 then v.unpair.1 else v.unpair.2)
  (hRbw : ∀ {g x v}, Rb' g x → Rb' (write g a.node v) x)
  (hfit : ∀ {g z}, EdgeR Rb' a.node (D.pk root B) g z → D.Legal root Lb z → width g ≤ G)

include hfit in
/-- **No predecessor**: the global registers stay, and the value is `0`. -/
private theorem tPreNone {g r : List ℕ} {x : σ} {k : Node} {i : ℕ}
    (hW : 16 * (2 * D.szPre root B k + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k))
    (hr : Small 16 (D.szPre root B k) r) (hnone : (D.tour root).pre (x, k) i = none) :
    P.Triple w W G nS (· = (g, r)) noStep (D.PrePost root Rb' a.node B g (x, k) i) :=
  Triple.assign_of_small (c := 16) (hW) (hfit hR hz) hr (by omega)
    (by simp) fun _ => by
    simp [PrePost, hnone]

include hdrop hfit in
/-- **A check by a row procedure** into register `13`, called with the frame of the predecessor
procedure (`PositionDescent.sPre`): the value `0` means no predecessor, and else `st` goes on. -/
private theorem tCheck {g r : List ℕ} {x : σ} {k : Node} {i p m : ℕ} {args : List Expr}
    {vals : List ℕ}
    {R : List ℕ → ℕ → Prop} {st : Stmt} (hW : 16 * (2 * D.szPre root B k + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k))
    (hz : D.Legal root Lb (x, k)) (hargs : args.map (·.eval (cleared r)) = vals)
    (hC : S.Call P w W G p g vals m R) (hr : Small 16 (D.szPre root B k) r)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) r)
    (hn : 16 * (2 * D.sPre k + 1) + 1 + m ≤ nS)
    (hk : ∀ g' v, R g' v → (g' = g ∧ v = 0 ∧ (D.tour root).pre (x, k) i = none) ∨
      (g'.getD a.node 0 = g.getD a.node 0 ∧ width g' ≤ G ∧ 0 < v ∧ v < 2 ^ D.szPre root B k ∧
        (Small 16 (D.szPre root B k) (write r 13 v) →
          P.Triple w W G nS (· = (g', write r 13 v)) st
            (D.PrePost root Rb' a.node B g (x, k) i)))) :
    P.Triple w W G nS (· = (g, r))
      (.seq (rowCall a.toDescentIdx B 13 p args) (.ite (.reg 13) (.const 1) noStep st))
      (D.PrePost root Rb' a.node B g (x, k) i) := by
  have hg := hfit hR hz
  refine tRowCall hW (szPre_bound (D := D) (root := root) (B := B) k).1 hdrop hargs hC hg
    hr hN hn (by omega) (by omega) (by omega) (by omega) fun g' v hRv => ?_
  rcases hk g' v hRv with ⟨rfl, rfl, hnone⟩ | ⟨hnode, hg', hv0, hv, hk⟩
  · exact ⟨rfl, hg, by simp, fun hr' =>
      Triple.ite_of_lt (by simp) (tPreNone hfit hW hR hz hr' hnone)⟩
  · exact ⟨hnode, hg', hv, fun hr' =>
      Triple.ite_of_ge (by simpa using Nat.one_le_of_lt hv0) (hk hr')⟩

include hv hcons hRbw hfit in
/-- **A predecessor that stores the node** `k'` at the cursor `y` of the global registers `g'`
(`PositionDescent.tStore`): at most four numbers, each at most `2 * U + 7`, in front of a base at
most `U`, for `U` the packing and the bound of the node. -/
private theorem tPreStore {g g' r : List ℕ} {x : σ} {k : Node} {i : ℕ} {y : σ} {k' : Node}
    {vs : List Expr}
    {base c ix f : Expr} (hW : 16 * (2 * D.szPre root B k + 1) ≤ W)
    (hz : D.Legal root Lb (x, k)) (hi : i < nc k)
    (hpre : (D.tour root).pre (x, k) i = some (y, k')) (hb' : Rb' g' y) (hg' : width g' ≤ G)
    (hr : Small 16 (D.szPre root B k) r) (h9 : ∀ e ∈ c :: ix :: f :: vs, No9 e r)
    (hvs : ∀ v ∈ vs, v.eval r ≤ 2 * (D.pk root B k + D.bnd root k) + 7)
    (hlen : vs.length ≤ 4) (hE : base.eval r ≤ D.pk root B k + D.bnd root k)
    (hpk : c.eval r + B * (ix.eval r + B * (f.eval r + 2 * (B *
      consAll (vs.map (·.eval r)) (base.eval r)))) = D.pk root B k') :
    P.Triple w W G nS (· = (g', r)) (build a.toDescentIdx B vs base c ix f)
      (D.PrePost root Rb' a.node B g (x, k) i) := by
  have hsU := (szPre_bound (D := D) (root := root) (B := B) k).2
  have hl := Nat.mul_le_mul_right (2 * (Nat.size (D.pk root B k + D.bnd root k) + 3) + 3) hlen
  exact tStore hcons hRbw hfit (s := D.szPre root B k) (hW) (by omega)
    ((sound hv).pre_legal hz hi hpre) hb' hg' hr h9
    (fun v hv => lt_len_three (hvs v hv) le_rfl) (lt_of_le_len hE le_rfl) (by omega) hpk
    fun _ h => by simp [PrePost, hpre, store_next hRbw hb', h]

include hv hpr hdrop hcons hRbw hfit in
/-- **The walk node before an inverse route** of group code `ℓ` to the route value `r`, with the
records `rs` behind the first two numbers of register `4`. -/
private theorem preRoute_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {ℓ : ℕ} {r : ℕ ⊕ ℕ}
    {g rr : List ℕ} {rE : Expr} (hW : 16 * (2 * D.szPre root B k + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k))
    (hz : D.Legal root Lb (x, k)) (hk₀ : k₀ = k) (hi : i < nc k)
    (hr : Small 16 (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h5 : rr.getD 5 0 = ℓ) (hrE : rE.eval (cleared rr) = routeCode (some r))
    (h4 : Nums.drop 2 (rr.getD 4 0) = recEnc rs)
    (hk : (∃ o, k = .walk rs (ℓ + 1) o ∧ r = .inl o) ∨ (∃ e, k = .chosen rs ℓ e ∧ r = .inr e))
    (hpre : (D.tour root).pre (x, k) i = (D.routeBackAt root rs ℓ r x).map (x, .walk rs ℓ ·))
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRoute rs ℓ ≤ nS)
    (hob : ∀ o, D.routeBackAt root rs ℓ r x = some o → o ≤ D.bnd root k)
    (hℓb : ℓ ≤ D.pk root B k) (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (preRoute a B rE)
      (D.PrePost root Rb' a.node B g (x, k) i) := by
  subst k₀
  have hsU := (szPre_bound (D := D) (root := root) (B := B) k).2
  have hg := hfit hR hz
  refine tCheck hdrop hfit hW (vals := [ℓ, routeCode (some r)]) hR hz
    (by simp only [List.map_cons, List.map_nil, hrE]; simp [cleared, getD_write, h5])
    (hpr.routeBack hk hR hz) hr hN hneed ?_
  rintro g' v ⟨rfl, rfl⟩
  cases hrb : D.routeBackAt root rs ℓ r x with
  | none => exact Or.inl ⟨rfl, rfl, by rw [hpre, hrb]; rfl⟩
  | some o =>
    have ho := hob o hrb
    refine Or.inr ⟨rfl, hg, by simp, lt_len_three (U := D.pk root B k + D.bnd root k)
      (by simp only [Option.elim]; omega) (by omega), fun hr' => ?_⟩
    refine tDrop hW hdrop hg hr' (i := 7) (by omega) fun hr₇ => ?_
    refine tPreStore hv hcons hRbw hfit hW hz hi (by rw [hpre, hrb]; rfl) hR.1 hg hr₇
      (by simp [No9, getD_write]) ?_ (by simp) (by simp [getD_write, h4]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h5, Option.elim]
      omega
    · rw [pk_eq (k := .walk rs ℓ o) (c := 2) (i := 0) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h5, h4, consAll, Node.nums, Nums.enc, recEnc]

include hv hpr hdrop hcons hRbw hfit in
/-- **The pop node** of group code `ℓ` and digits `m`, if it is within the bounds of its row, with
the records `rs` behind the first `dc` numbers of register `4`. -/
private theorem prePop_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {ℓ m : ℕ} {g rr : List ℕ}
    {dc : ℕ}
    (hW : 16 * (2 * D.szPre root B k + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k)) (hk₀ : k₀ = k)
    (hi : i < nc k) (hr : Small 16 (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h5 : rr.getD 5 0 = ℓ) (h6 : rr.getD 6 0 = m)
    (h4 : Nums.drop dc (rr.getD 4 0) = recEnc rs)
    (hk : (k = .done rs ∧ ℓ = 0 ∧ m = 1) ∨ (∃ n b, b < 2 ∧ k = .pop rs ℓ n ∧ m = 2 * n + b) ∨
      (∃ ℓ₀ n, n < 2 ∧ k = .pop rs ℓ₀ n ∧ ℓ = ℓ₀ + 1 ∧ m = 1))
    (hpre : (D.tour root).pre (x, k) i =
      if D.popOk root rs ℓ m then some (x, .pop rs ℓ m) else none)
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRow rs ℓ ≤ nS)
    (hℓb : ℓ ≤ D.pk root B k + 1) (hmb : m ≤ 2 * D.pk root B k + 1)
    (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (prePop a B dc) (D.PrePost root Rb' a.node B g (x, k) i) := by
  subst k₀
  have hsU := (szPre_bound (D := D) (root := root) (B := B) k).2
  have hg := hfit hR hz
  refine tCheck hdrop hfit hW (vals := [ℓ, m]) hR hz (by simp [cleared, getD_write, h5, h6])
    (hpr.popOk hk hR hz) hr hN hneed ?_
  rintro g' v ⟨rfl, rfl⟩
  cases hok : D.popOk root rs ℓ m with
  | false => exact Or.inl ⟨rfl, rfl, by rw [hpre, hok]; rfl⟩
  | true =>
    refine Or.inr ⟨rfl, hg, by simp, lt_len_three (U := D.pk root B k + D.bnd root k)
      (by simp) (by omega), fun hr' => ?_⟩
    refine tDrop hW hdrop hg hr' (i := 7) (by omega) fun hr₇ => ?_
    refine tPreStore hv hcons hRbw hfit hW hz hi (by rw [hpre, hok]; rfl) hR.1 hg hr₇
      (by simp [No9, getD_write, popIdxE, bigE]) ?_ (by simp) (by simp [getD_write, h4]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h5, h6]
      omega
    · rw [pk_eq (k := .pop rs ℓ m) (c := 6) (i := idx (.pop rs ℓ m)) (f := 0) (by simp) rfl rfl
        rfl, popIdxE_eval (rs := rs)]
      simp [getD_write, h5, h6, h4, consAll, Node.nums, Nums.enc, recEnc]

include hv hpr hdrop hcons hRbw hfit in
/-- **The chosen node before an undone move** of the record `rc` in registers `5`, `6`, `7`, with
the child code `chv`, skipping `d` records; the records `rs` of the chosen node are those behind
the first `dc` numbers of register `4`. -/
private theorem preBack_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {rc : Record}
    {chE : Expr} {chv dc d : ℕ} {g rr : List ℕ}
    (hW : 16 * (2 * D.szPre root B k + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k)) (hk₀ : k₀ = k)
    (hi : i < nc k) (hr : Small 16 (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h5 : rr.getD 5 0 = rc.code) (h6 : rr.getD 6 0 = rc.term) (h7 : rr.getD 7 0 = rc.token)
    (h4 : Nums.drop dc (rr.getD 4 0) = recEnc rs)
    (hk : (k = .arrived rs rc ∧ chv = 1 ∧ d = 0) ∨
      (∃ o, k = .walk (rc :: rs) 0 o ∧ chv = o + 2 ∧ d = 1))
    (hch : chE.eval (cleared rr) = chv)
    (hpre : (D.tour root).pre (x, k) i =
      (D.backAt root rs rc.code rc.term rc.token chv x).map (·, .chosen rs rc.code rc.term))
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRow rs rc.code ≤ nS)
    (hcb : rc.code ≤ D.pk root B k) (htb : rc.term ≤ D.pk root B k)
    (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (preBack a B dc d chE)
      (D.PrePost root Rb' a.node B g (x, k) i) := by
  subst k₀
  have hsU := (szPre_bound (D := D) (root := root) (B := B) k).2
  refine tCheck hdrop hfit hW (vals := [rc.code, rc.term, rc.token, chv, d]) hR hz
    (by simp only [List.map_cons, List.map_nil, hch]; simp [cleared, getD_write, h5, h6, h7])
    (hpr.back hk hR hz) hr hN hneed fun g' v hm => ?_
  cases hb : D.backAt root rs rc.code rc.term rc.token chv x with
  | none =>
    simp only [hb, Option.map_none, Moved] at hm
    exact Or.inl ⟨hm.1, hm.2, by rw [hpre, hb]; rfl⟩
  | some px =>
    simp only [hb, Option.map_some, Moved] at hm
    obtain ⟨hb', hnode, rfl⟩ := hm
    have hpre' : (D.tour root).pre (x, k) i = some (px, .chosen rs rc.code rc.term) := by
      rw [hpre, hb]
      rfl
    have hz' := (sound hv).pre_legal hz hi hpre'
    have hg' := hfit (z := (px, k)) ⟨hb', by rw [hnode]; exact hR.2⟩ ⟨hz'.1, hz.2⟩
    refine Or.inr ⟨hnode, hg', by simp, lt_len_three (U := D.pk root B k + D.bnd root k)
      (by simp) (by omega), fun hr' => ?_⟩
    refine tDrop hW hdrop hg' hr' (i := 10) (by omega) fun hr₁₀ => ?_
    refine tPreStore hv hcons hRbw hfit hW hz hi hpre' hb' hg' hr₁₀
      (by simp [No9, getD_write]) ?_ (by simp) (by simp [getD_write, h4]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h5, h6]
      omega
    · rw [pk_eq (k := .chosen rs rc.code rc.term) (c := 2) (i := 0) (f := 0) (by simp) rfl rfl
        rfl]
      simp [getD_write, h5, h6, h4, consAll, Node.nums, Nums.enc, recEnc]

/-- A primitive that computes a half of `Nat.unpair` of the expression `e`. -/
private theorem tUnpair {s n : ℕ} {g r : List ℕ} {st : Stmt} {Q : List ℕ × List ℕ → Prop}
    (hW : 16 * (2 * s + 1) ≤ W)
    (hunpair : PrimComputes P a.unpair fun v b => if b = 0 then v.unpair.1 else v.unpair.2)
    {i b : ℕ} {e : Expr} (hg : width g ≤ G) (hr : Small 16 s r) (hi : i < 16)
    (hv : e.eval r < 2 ^ s)
    (k : Small 16 s (write r i (if b = 0 then (e.eval r).unpair.1 else (e.eval r).unpair.2)) →
      P.Triple w W G n (· = (g, write r i
        (if b = 0 then (e.eval r).unpair.1 else (e.eval r).unpair.2))) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i a.unpair [e, .const b]) st) Q := by
  have he : (P.prim a.unpair).f ([e, .const b].map (·.eval r), w) =
      if b = 0 then (e.eval r).unpair.1 else (e.eval r).unpair.2 := by
    simp [hunpair]
  refine Triple.prim_seq_of_small (c := 16) hW hg hr hi (he ▸ lt_of_le_of_lt ?_ hv) (he ▸ k)
  split_ifs
  · exact Nat.unpair_left_le _
  · exact Nat.unpair_right_le _

include hv hpr hdrop hcons hunpair hRbw hfit in
/-- **The arrived leaf or the finished child row before an undone final map** of the record with
group code `ℓ` and digits `n` (candidate `3` for a leaf, else `4`), with the records `rs` behind
the first two numbers of register `4`. -/
private theorem preUnclose_case {k : Node} {x : σ} {i : ℕ} {rs : List Record} {ℓ n : ℕ}
    {g rr : List ℕ} (hW : 16 * (2 * D.szPre root B k + 1) ≤ W)
    (leaf : Bool) (hleaf : i = if leaf then 3 else 4)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, k)) (hz : D.Legal root Lb (x, k)) (hk₀ : k₀ = k)
    (hi : i < nc k) (hr : Small 16 (D.szPre root B k) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre k) rr)
    (h0 : rr.getD 0 0 = i) (h5 : rr.getD 5 0 = ℓ) (h6 : rr.getD 6 0 = n)
    (h4 : Nums.drop 2 (rr.getD 4 0) = recEnc rs) (hk : k = .pop rs ℓ n)
    (hpre : (D.tour root).pre (x, k) i = (D.uncloseAt root rs ℓ n leaf x).map
      (·, if leaf then .arrived rs (Record.unpack ℓ n) else .done (Record.unpack ℓ n :: rs)))
    (hneed : 16 * (2 * D.sPre k + 1) + 1 + nRow rs ℓ ≤ nS)
    (hℓb : ℓ ≤ D.pk root B k) (hnb : n ≤ D.pk root B k) (hrsb : recEnc rs ≤ D.pk root B k) :
    P.Triple w W G nS (· = (g, rr)) (preUnclose a B) (D.PrePost root Rb' a.node B g (x, k) i) := by
  subst k₀
  have hsU := (szPre_bound (D := D) (root := root) (B := B) k).2
  have hlt {v : ℕ} (h : v ≤ 2 * (D.pk root B k + D.bnd root k) + 7) :
      v < 2 ^ D.szPre root B k :=
    lt_len_three h (by omega)
  refine tCheck hdrop hfit hW (vals := [ℓ, n, leaf.toNat]) hR hz
    (by cases leaf <;> simp [cleared, getD_write, h0, h5, h6, hleaf])
    (hpr.unclose hk hR hz) hr hN hneed fun g' v hm => ?_
  cases hb : D.uncloseAt root rs ℓ n leaf x with
  | none =>
    simp only [hb, Option.map_none, Moved] at hm
    exact Or.inl ⟨hm.1, hm.2, by rw [hpre, hb]; rfl⟩
  | some x' =>
    simp only [hb, Option.map_some, Moved] at hm
    obtain ⟨hb', hnode, rfl⟩ := hm
    set rc := Record.unpack ℓ n with hrc
    have hpre' : (D.tour root).pre (x, k) i =
        some (x', if leaf then .arrived rs rc else .done (rc :: rs)) := by
      rw [hpre, hb]
      rfl
    have hg' := hfit (z := (x', k)) ⟨hb', by rw [hnode]; exact hR.2⟩
      ⟨((sound hv).pre_legal hz hi hpre').1, hz.2⟩
    refine Or.inr ⟨hnode, hg', by simp, hlt (by simp), fun hr' => ?_⟩
    refine tDrop hW hdrop hg' hr' (i := 7) (by omega) fun hr₇ =>
      tUnpair hW hunpair hg' hr₇ (i := 8) (b := 0) (by omega)
        (hlt (by simp [getD_write, h6]; omega)) fun hr₈ =>
      tUnpair hW hunpair hg' hr₈ (i := 10) (b := 1) (by omega)
        (hlt (by simp [getD_write, h6]; omega)) fun hr₁₀ => ?_
    simp only [Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h6, one_ne_zero] at hr₁₀ ⊢
    have hte : (Nat.unpair (n - 1)).1 ≤ n := (Nat.unpair_left_le _).trans (Nat.sub_le _ _)
    have hto : (Nat.unpair (n - 1)).2 ≤ n := (Nat.unpair_right_le _).trans (Nat.sub_le _ _)
    have hbuild (c : ℕ) (hc : c ≤ 4) := tPreStore hv hcons hRbw hfit hW (g := g) (nS := nS)
      (w := w) hz hi
      hpre' hb' hg' hr₁₀ (vs := [.const c, .reg 5, .reg 8, .reg 10]) (base := .reg 7)
      (c := .const 2) (ix := .const c) (f := .const 0) (by simp [No9, getD_write]) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h5]
        omega) (by simp)
      (by simp [getD_write, h4]; omega)
    cases leaf with
    | true =>
      refine Triple.ite_of_lt (by simp [getD_write, h0, hleaf]) (hbuild 3 (by omega) ?_)
      simp only [↓reduceIte]
      rw [pk_eq (k := .arrived rs rc) (c := 2) (i := 3) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h4, consAll, Node.nums, Nums.enc, recEnc, h5, hrc, Record.unpack]
    | false =>
      refine Triple.ite_of_ge (by simp [getD_write, h0, hleaf]) (hbuild 4 le_rfl ?_)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [pk_eq (k := .done (rc :: rs)) (c := 2) (i := 4) (f := 0) (by simp) rfl rfl rfl]
      simp [getD_write, h4, consAll, Node.nums, Nums.enc, recEnc, recNums, h5, hrc,
        Record.unpack]

include hv hpr hdrop hRbw hfit in
/-- **The start** at the first walk node of the root row, with the port `o` in register `12`: its
bound and its start test. -/
private theorem preStart_case {x : σ} {o : ℕ} {g rr : List ℕ}
    (hW : 16 * (2 * D.szPre root B (.walk [] 0 o) + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .walk [] 0 o))
    (hz : D.Legal root Lb (x, .walk [] 0 o)) (hk₀ : k₀ = .walk [] 0 o)
    (hr : Small 16 (D.szPre root B (.walk [] 0 o)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.walk [] 0 o)) rr) (h12 : rr.getD 12 0 = o)
    (hneed : 16 * (2 * D.sPre (.walk [] 0 o) + 1) + 1 + nRow [] 0 ≤ nS) :
    P.Triple w W G nS (· = (g, rr)) (preStart a B D.ports)
      (D.PrePost root Rb' a.node B g (x, .walk [] 0 o) 0) := by
  subst k₀
  have hg := hfit hR hz
  have hpre := pre_walk_nil (D := D) (root := root) (x := x) (o := o)
  unfold preStart
  by_cases ho : o < D.ports
  swap
  · exact Triple.ite_of_ge (by simpa [h12] using ho)
      (tPreNone hfit hW hR hz hr (by simp [hpre, ho]))
  refine Triple.ite_of_lt (by simpa [h12] using ho) ?_
  refine tCheck hdrop hfit hW (vals := [o]) hR hz (by simp [cleared, getD_write, h12])
    (hpr.admits rfl hR.1 hz.1 ho hg) hr hN hneed ?_
  rintro g' v ⟨rfl, rfl⟩
  cases hadm : D.admits x o with
  | false => exact Or.inl ⟨rfl, by simp, by simp [hpre, hadm]⟩
  | true =>
    have hpre' : (D.tour root).pre (x, .walk [] 0 o) 0 = some (x, .start o) := by
      simp [hpre, hadm, ho]
    have hpk : (Expr.mul (.const (2 * B * B)) (.reg 12)).eval (write rr 13 true.toNat) =
        D.pk root B (.start o) := by
      simp only [Expr.eval, getD_write, Nat.reduceEqDiff, ↓reduceIte, h12, pk_start]
      ring
    have hg' := hfit (store_next hRbw hR.1) ((sound hv).pre_legal hz (by simp [tour, nc]) hpre')
    have h1 : 1 < 2 ^ D.szPre root B (.walk [] 0 o) := Nat.one_lt_two_pow (by simp [szPre])
    refine Or.inr ⟨rfl, hg, by simp, by simpa using h1, fun hr' => ?_⟩
    refine Triple.store_seq_of_small (c := 16) hW hg (by rwa [hpk]) hr'
      (Triple.assign_of_small (c := 16) hW (by rwa [hpk]) hr' (by omega)
        (by simpa using h1) fun _ => ?_)
    rw [hpk]
    simp [PrePost, hpre', store_next hRbw hR.1]

include hv hpr hB hnth hdrop hcons hRbw hfit in
/-- **The undone move at the first walk node of a child row**, with the ordinal `o` in register
`12`: the chosen node of the top record `rc`, in the row below. -/
private theorem preUndo_case {g rr : List ℕ} {x : σ} {rc : Record} {rs : List Record} {o : ℕ}
    (hW : 16 * (2 * D.szPre root B (.walk (rc :: rs) 0 o) + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .walk (rc :: rs) 0 o))
    (hz : D.Legal root Lb (x, .walk (rc :: rs) 0 o)) (hk₀ : k₀ = .walk (rc :: rs) 0 o)
    (hr : Small 16 (D.szPre root B (.walk (rc :: rs) 0 o)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.walk (rc :: rs) 0 o)) rr)
    (h12 : rr.getD 12 0 = o) (h4 : rr.getD 4 0 = Nums.cons 0 (Nums.cons o (recEnc (rc :: rs))))
    (hneed : 16 * (2 * D.sPre (.walk (rc :: rs) 0 o) + 1) + 1 + nRow rs rc.code ≤ nS) :
    P.Triple w W G nS (· = (g, rr)) (preUndo a B)
      (D.PrePost root Rb' a.node B g (x, .walk (rc :: rs) 0 o) 0) := by
  have hg := hfit hR hz
  have hsP : D.sPre (.walk (rc :: rs) 0 o) =
      2 * (Nat.size o + rc.bits) + Nat.size D.tokens + 8 := by simp [sPre, Node.preBits]
  have hbits : rc.bits = Nat.size rc.code + Nat.size rc.term + Nat.size rc.token := rfl
  have hmem (v : ℕ) (hv : v ∈ (Node.walk (rc :: rs) 0 o).nums) :=
    le_pk_of_mem (D := D) (root := root) hB (by simp) hv
  have h4' : rr.getD 4 0 = Nums.cons 0 (Nums.cons o (Nums.cons rc.code (Nums.cons rc.term
      (Nums.cons rc.token (recEnc rs))))) := by simp [h4, recEnc, recNums, Nums.enc]
  unfold preUndo
  refine tNth hW hnth hg hr (i := 5) (by omega) fun hr₅ =>
    tNth hW hnth hg hr₅ (i := 6) (by omega) fun hr₆ =>
    tNth hW hnth hg hr₆ (i := 7) (by omega) fun hr₇ => ?_
  simp only [getD_write, h4', Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
    Nums.nth_succ_cons] at hr₇ ⊢
  refine preBack_case hv hpr hdrop hcons hRbw hfit hW (chv := o + 2) (dc := 5) (d := 1) hR hz hk₀
    (by simp [nc]) hr₇ ?_ (by simp [getD_write]) (by simp [getD_write]) (by simp)
    (by simp [getD_write, h4']) (Or.inr ⟨o, rfl, rfl, rfl⟩) (by simp [cleared, getD_write, h12])
    (pre_walk_cons hz.2) hneed (hmem _ (by simp [Node.nums, recNums]))
    (hmem _ (by simp [Node.nums, recNums])) ?_
  · exact ((hN.write (by omega) (by omega) (by omega) (lt_of_size_le (by omega))).write
      (by omega) (by omega) (by omega) (lt_of_size_le (by omega))).write (by omega) (by omega)
      (by omega) (lt_of_size_le (by omega))
  · simpa [Node.nums, recEnc, recNums, Nums.enc] using
      drop_enc_le_pk hB (D := D) (root := root) (k := .walk (rc :: rs) 0 o) (by simp) 6

include hv hpr hB hnth hdrop hcons hRbw hfit in
/-- **The predecessor at a walk node**: the start at the first group of the root row, the undone
move of the top record at the first group of a child row, or the inverse route of the group
before. -/
private theorem pre_walk_case {g rr : List ℕ} {x : σ} {rs : List Record} {ℓ o : ℕ}
    (hW : 16 * (2 * D.szPre root B (.walk rs ℓ o) + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .walk rs ℓ o))
    (hz : D.Legal root Lb (x, .walk rs ℓ o)) (hk₀ : k₀ = .walk rs ℓ o)
    (hr : Small 16 (D.szPre root B (.walk rs ℓ o)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.walk rs ℓ o)) rr)
    (h4 : rr.getD 4 0 = Nums.cons ℓ (Nums.cons o (recEnc rs)))
    (hn : 16 * (2 * D.sPre (.walk rs ℓ o) + 1) + 1 + preNeed nRow nRoute (.walk rs ℓ o) 0 ≤ nS) :
    P.Triple w W G nS (· = (g, rr)) (preWalk a B D.ports)
      (D.PrePost root Rb' a.node B g (x, .walk rs ℓ o) 0) := by
  have hg := hfit hR hz
  have hown := Node.walk_own_le_preBits rs ℓ o
  have hsP : D.sPre (.walk rs ℓ o) = 2 * (Node.walk rs ℓ o).preBits + Nat.size D.tokens + 8 := rfl
  have hsc := (szPre_bound (D := D) (root := root) (B := B) (.walk rs ℓ o)).1
  simp only [Node.own] at hown
  unfold preWalk
  refine tNth hW hnth hg hr (i := 5) (by omega) fun hr₅ =>
    tNth hW hnth hg hr₅ (i := 12) (by omega) fun hr₁₂ => ?_
  simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
    Nums.nth_succ_cons] at hr₁₂ ⊢
  have hN₁₂ := (hN.write (j := 5) (v := ℓ) (by omega) (by omega) (by omega)
    (lt_of_size_le (by omega))).write (j := 12) (v := o) (by omega) (by omega) (by omega)
      (lt_of_size_le (by omega))
  cases ℓ with
  | zero =>
    refine Triple.ite_of_lt (by simp [getD_write]) ?_
    refine tDrop hW hdrop hg hr₁₂ (i := 14) (by omega) fun hr₁₄ => ?_
    simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.drop_succ_cons,
      Nums.drop_zero] at hr₁₄ ⊢
    cases rs with
    | nil =>
      exact Triple.ite_of_lt (by simp [recEnc, recNums, Nums.enc])
        (preStart_case hv hpr hdrop hRbw hfit hW hR hz hk₀ hr₁₄
          (hN₁₂.write (by omega) (by omega) (by omega) (by simp [recEnc, recNums, Nums.enc]))
          (by simp [getD_write]) hn)
    | cons rc rs =>
      refine Triple.ite_of_ge (by
          simp only [Expr.eval_const, Expr.eval_reg, getD_write_self]
          exact Nums.cons_pos_lt _ _)
        (Triple.assign_seq_of_small (c := 16) hW hg hr₁₄ (i := 14) (by omega) (by simp)
          fun hr₀ => ?_)
      simp only [Expr.eval, write_write] at hr₀ ⊢
      exact preUndo_case hv hpr hB hnth hdrop hcons hRbw hfit hW hR hz hk₀ hr₀
        (hN₁₂.write (by omega) (by omega) (by omega) (by simp)) (by simp [getD_write])
        (by simp [getD_write, h4]) hn
  | succ ℓ =>
    have hℓb := le_pk_of_mem (D := D) (root := root) hB (k := .walk rs (ℓ + 1) o) (by simp)
      (v := ℓ + 1) (by simp [Node.nums])
    refine Triple.ite_of_ge (by simp [getD_write]) (Triple.assign_seq_of_small (c := 16) hW hg
      hr₁₂ (i := 5) (by omega) (lt_of_le_len (U := D.pk root B (.walk rs (ℓ + 1) o))
        (by simp [getD_write]; omega)
        (by simp only [szPre]; omega)) fun hr₅' => ?_)
    have hN₅ := hN₁₂.write (j := 5) (v := ℓ) (by omega) (by omega) (by omega)
      (lt_of_size_le (by have := Nat.size_le_size (Nat.le_add_right ℓ 1); omega))
    refine preRoute_case hv hpr hdrop hcons hRbw hfit hW (r := .inl o) hR hz hk₀ (by simp [nc]) hr₅'
      (by simpa [write_write, getD_write] using hN₅) (by simp [getD_write])
      (by simp [cleared, getD_write, routeCode]) (by simp [getD_write, h4])
      (Or.inl ⟨o, rfl, rfl⟩) (pre_walk_succ hz.2) (by cases rs <;> exact hn) ?_ (by omega)
      (recEnc_le_pk (D := D) (root := root) (k := .walk rs (ℓ + 1) o) hB)
    intro o' ho'
    obtain ⟨c, hc, hlt⟩ := routeBackAt_le ho'
    obtain ⟨-, c', hc', -, -⟩ := hz.2
    rw [hc] at hc'
    cases hc'
    simp only [bnd, bndAt, hc, Option.elim, rowBnd, add_tsub_cancel_right]
    omega

include hv hpr hB hnth hdrop hcons hRbw hfit in
/-- **The predecessor at a chosen node**: the inverse route of its group to its term. -/
private theorem pre_chosen_case {g rr : List ℕ} {x : σ} {rs : List Record} {ℓ e : ℕ}
    (hW : 16 * (2 * D.szPre root B (.chosen rs ℓ e) + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .chosen rs ℓ e))
    (hz : D.Legal root Lb (x, .chosen rs ℓ e)) (hk₀ : k₀ = .chosen rs ℓ e)
    (hr : Small 16 (D.szPre root B (.chosen rs ℓ e)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.chosen rs ℓ e)) rr)
    (h4 : rr.getD 4 0 = Nums.cons ℓ (Nums.cons e (recEnc rs)))
    (hn : 16 * (2 * D.sPre (.chosen rs ℓ e) + 1) + 1 + nRoute rs ℓ ≤ nS) :
    P.Triple w W G nS (· = (g, rr)) (preChosen a B)
      (D.PrePost root Rb' a.node B g (x, .chosen rs ℓ e) 0) := by
  have hsP : D.sPre (.chosen rs ℓ e) = 2 * (Nat.size ℓ + Nat.size e) + Nat.size D.tokens + 8 :=
    rfl
  unfold preChosen
  refine tRead2 hW hnth (hfit hR hz) hr hN h4 (lt_of_size_le (by omega))
    (lt_of_size_le (by omega)) fun hr₂ hN₂ => ?_
  refine preRoute_case hv hpr hdrop hcons hRbw hfit hW (r := .inr e) hR hz hk₀
    (by simp [nc]) hr₂ hN₂
    (by simp [getD_write]) (by simp [cleared, getD_write, routeCode]) (by simp [getD_write, h4])
    (Or.inr ⟨e, rfl, rfl⟩) (pre_chosen hz.2) hn ?_
    (le_pk_of_mem (D := D) (root := root) hB (by simp) (by simp [Node.nums]))
    (recEnc_le_pk (D := D) (root := root) (k := .chosen rs ℓ e) hB)
  intro o' ho'
  obtain ⟨c, hc, hlt⟩ := routeBackAt_le ho'
  simp only [bnd, bndAt, hc, Option.elim, rowBnd]
  omega

include hv hpr hB hnth hdrop hcons hRbw hfit in
/-- **The predecessor at an arrived node**: the undone move of its record. -/
private theorem pre_arrived_case {g rr : List ℕ} {x : σ} {rs : List Record} {rc : Record}
    (hW : 16 * (2 * D.szPre root B (.arrived rs rc) + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .arrived rs rc))
    (hz : D.Legal root Lb (x, .arrived rs rc)) (hk₀ : k₀ = .arrived rs rc)
    (hr : Small 16 (D.szPre root B (.arrived rs rc)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.arrived rs rc)) rr)
    (h4 : rr.getD 4 0 = Nums.cons rc.code (Nums.cons rc.term (Nums.cons rc.token (recEnc rs))))
    (hn : 16 * (2 * D.sPre (.arrived rs rc) + 1) + 1 + nRow rs rc.code ≤ nS) :
    P.Triple w W G nS (· = (g, rr)) (readRecord a.toDescentIdx (preBack a B 3 0 (.const 1)))
      (D.PrePost root Rb' a.node B g (x, .arrived rs rc) 0) := by
  have hg := hfit hR hz
  have hsP : D.sPre (.arrived rs rc) =
      2 * (Nat.size rc.code + Nat.size rc.term + Nat.size rc.token) + Nat.size D.tokens + 8 := rfl
  have hmem (v : ℕ) (hv : v ∈ (Node.arrived rs rc).nums) :=
    le_pk_of_mem (D := D) (root := root) hB (by simp) hv
  unfold readRecord
  refine tRead2 hW hnth hg hr hN h4 (lt_of_size_le (by omega)) (lt_of_size_le (by omega))
    fun hr₂ hN₂ => tNth hW hnth hg hr₂ (i := 7) (by omega) fun hr₃ => ?_
  simp only [getD_write, h4, Nat.reduceEqDiff, ↓reduceIte, Nums.nth_zero_cons,
    Nums.nth_succ_cons] at hr₃ ⊢
  exact preBack_case hv hpr hdrop hcons hRbw hfit hW (chv := 1) (dc := 3) (d := 0) hR hz hk₀
    (by simp [nc]) hr₃ (hN₂.write (by omega) (by omega) (by omega) (lt_of_size_le (by omega)))
    (by simp [getD_write]) (by simp [getD_write]) (by simp) (by simp [getD_write, h4])
    (Or.inl ⟨rfl, rfl, rfl⟩) (by simp) (pre_arrived hz.2) hn (hmem _ (by simp [Node.nums]))
    (hmem _ (by simp [Node.nums]))
    (recEnc_le_pk (D := D) (root := root) (k := .arrived rs rc) hB)

include hv hpr hB hdrop hcons hRbw hfit in
/-- **The predecessor at a done node**: the pop node of the first group with the digit string
`1`. -/
private theorem pre_done_case {g rr : List ℕ} {x : σ} {rs : List Record}
    (hW : 16 * (2 * D.szPre root B (.done rs) + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .done rs)) (hz : D.Legal root Lb (x, .done rs))
    (hk₀ : k₀ = .done rs)
    (hr : Small 16 (D.szPre root B (.done rs)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.done rs)) rr) (h4 : rr.getD 4 0 = recEnc rs)
    (hn : 16 * (2 * D.sPre (.done rs) + 1) + 1 + preNeed nRow nRoute (.done rs) 0 ≤ nS) :
    P.Triple w W G nS (· = (g, rr))
      (.seq (.assign 5 (.const 0)) (.seq (.assign 6 (.const 1)) (prePop a B 0)))
      (D.PrePost root Rb' a.node B g (x, .done rs) 0) := by
  have hg := hfit hR hz
  have h1 : 1 < 2 ^ D.sPre (.done rs) := Nat.one_lt_two_pow (by simp [sPre])
  refine Triple.assign_seq_of_small (c := 16) hW hg hr (i := 5) (by omega) (by simp)
    fun hr₅ => Triple.assign_seq_of_small (c := 16) hW hg hr₅ (i := 6) (by omega)
      (by simpa using Nat.one_lt_two_pow (n := D.szPre root B (.done rs)) (by simp [szPre]))
      fun hr₆ => ?_
  simp only [Expr.eval_const] at hr₆ ⊢
  exact prePop_case hv hpr hdrop hcons hRbw hfit hW (dc := 0) hR hz hk₀ (by simp [nc]) hr₆
    ((hN.write (j := 5) (v := 0) (by omega) (by omega) (by omega) (by simp)).write (j := 6)
      (v := 1) (by omega) (by omega) (by omega) h1)
    (by simp [getD_write]) (by simp) (by simp [getD_write, h4]) (Or.inl ⟨rfl, rfl, rfl⟩)
    (pre_done hz.2) hn (by omega) (by omega)
    (recEnc_le_pk (D := D) (root := root) (k := .done rs) hB)

include hv hpr hB hnth hdrop hcons hunpair hRbw hfit in
/-- **The predecessor at a pop node** for the candidate `i`: a longer digit string (`0`, `1`), the
first digits of the next group code (`2`), or the undone final map (`3`, `4`). -/
private theorem pre_pop_case {g rr : List ℕ} {x : σ} {rs : List Record} {ℓ n i : ℕ}
    (hW : 16 * (2 * D.szPre root B (.pop rs ℓ n) + 1) ≤ W)
    (hR : EdgeR Rb' a.node (D.pk root B) g (x, .pop rs ℓ n))
    (hz : D.Legal root Lb (x, .pop rs ℓ n)) (hk₀ : k₀ = .pop rs ℓ n) (hi : i < 5)
    (hr : Small 16 (D.szPre root B (.pop rs ℓ n)) rr)
    (hN : NodeRegs B (g.getD a.node 0) (D.sPre (.pop rs ℓ n)) rr) (h0 : rr.getD 0 0 = i)
    (h4 : rr.getD 4 0 = Nums.cons ℓ (Nums.cons n (recEnc rs)))
    (hn : 16 * (2 * D.sPre (.pop rs ℓ n) + 1) + 1 + preNeed nRow nRoute (.pop rs ℓ n) i ≤ nS) :
    P.Triple w W G nS (· = (g, rr)) (prePopNode a B)
      (D.PrePost root Rb' a.node B g (x, .pop rs ℓ n) i) := by
  have hg := hfit hR hz
  have hsP : D.sPre (.pop rs ℓ n) = 2 * (Nat.size ℓ + Nat.size n) + Nat.size D.tokens + 8 := rfl
  have hsU := (szPre_bound (D := D) (root := root) (B := B) (.pop rs ℓ n)).2
  obtain ⟨hℓb, hnb⟩ : ℓ ≤ D.pk root B (.pop rs ℓ n) ∧ n ≤ D.pk root B (.pop rs ℓ n) := by
    constructor <;> exact le_pk_of_mem hB (by simp) (by simp [Node.nums])
  have hrsb : recEnc rs ≤ D.pk root B (.pop rs ℓ n) :=
    recEnc_le_pk (k := .pop rs ℓ n) hB
  have hlt {v : ℕ} (h : v ≤ 2 * D.pk root B (.pop rs ℓ n) + 7) :
      v < 2 ^ D.szPre root B (.pop rs ℓ n) :=
    lt_len_three (U := D.pk root B (.pop rs ℓ n) + D.bnd root (.pop rs ℓ n)) (by omega) (by omega)
  have hlt2 {v : ℕ} (h : Nat.size v ≤ Nat.size ℓ + Nat.size n) {u : ℕ} (hu : u ≤ 2 * v + 1) :
      u < 2 ^ D.sPre (.pop rs ℓ n) :=
    lt_len_three (U := v) (by omega) (by omega)
  unfold prePopNode
  refine tRead2 hW hnth hg hr hN h4 (lt_of_size_le (by omega)) (lt_of_size_le (by omega))
    fun hr₂ hN₂ => ?_
  by_cases hlo : i < 2
  · refine Triple.ite_of_lt (by simpa [getD_write, h0] using hlo)
      (Triple.assign_seq_of_small (c := 16) hW hg hr₂ (i := 6) (by omega)
        (hlt (by simp [getD_write, h0]; omega)) fun hr₆ => ?_)
    exact prePop_case hv hpr hdrop hcons hRbw hfit hW (dc := 2) hR hz hk₀ (by simpa [nc] using hi)
      hr₆ (by simpa [getD_write, h0, write_write] using (hN₂.write (j := 6) (v := 2 * n + i)
        (by omega) (by omega) (by omega) (hlt2 (v := n) (by omega) (by omega))))
      (by simp [getD_write]) (by simp [getD_write, h0]) (by simp [getD_write, h4])
      (Or.inr (Or.inl ⟨n, i, hlo, rfl, rfl⟩)) (pre_pop_digit hz.2 hlo)
      (by simpa [preNeed, show i ≠ 2 by omega] using hn)
      (by omega) (by omega) hrsb
  refine Triple.ite_of_ge (by simp [getD_write, h0]; omega) ?_
  by_cases hi2 : i = 2
  · subst hi2
    have hpre := pre_pop_up (y := x) hz.2
    refine Triple.ite_of_lt (by simp [getD_write, h0]) ?_
    by_cases hn2 : n < 2
    swap
    · exact Triple.ite_of_ge (by simp; omega)
        (tPreNone hfit hW hR hz hr₂ (by rw [hpre]; simp [hn2]))
    refine Triple.ite_of_lt (by simpa using hn2)
      (Triple.assign_seq_of_small (c := 16) hW hg hr₂ (i := 5) (by omega)
        (hlt (by simp [getD_write]; omega))
        fun hr₅ => Triple.assign_seq_of_small (c := 16) hW hg hr₅ (i := 6) (by omega)
          (hlt (by simp)) fun hr₆ => ?_)
    exact prePop_case hv hpr hdrop hcons hRbw hfit hW (dc := 2) (ℓ := ℓ + 1) (m := 1) hR hz hk₀
      (by simp [nc]) hr₆ (by simpa [getD_write] using ((hN₂.write (j := 5) (v := ℓ + 1)
        (by omega) (by omega) (by omega) (hlt2 (v := ℓ) (by omega) (by omega))).write (j := 6)
          (v := 1) (by omega) (by omega) (by omega) (Nat.one_lt_two_pow (by omega))))
      (by simp [getD_write]) (by simp [getD_write]) (by simp [getD_write, h4])
      (Or.inr (Or.inr ⟨ℓ, n, hn2, rfl, rfl, rfl⟩)) (by rw [hpre]; simp [hn2])
      (by simpa [preNeed] using hn)
      (by omega) (by omega) hrsb
  refine Triple.ite_of_ge (by simp [getD_write, h0]; omega) ?_
  have hleaf : i = if decide (i = 3) then 3 else 4 := by
    split_ifs with h3 <;> simp only [decide_eq_true_eq] at h3 <;> omega
  have hpre := pre_pop_unclose (y := x) hz.2 (decide (i = 3))
  rw [← hleaf] at hpre
  exact preUnclose_case hv hpr hdrop hcons hunpair hRbw hfit hW (decide (i = 3)) hleaf hR hz hk₀
    (by simpa [nc] using hi) hr₂ hN₂ (by simp [getD_write, h0]) (by simp [getD_write])
    (by simp) (by simp [getD_write, h4]) rfl hpre
    (by simpa [preNeed, hi2] using hn) hℓb hnb hrsb

include hv hB hnth hdrop hcons hunpair hRbw hfit in
/-- **The predecessor procedure** makes the predecessor step of the descent tour: from a legal
state stored in the global registers and the number of a candidate, with local registers and a
need that fit at its node, it ends as `PositionDescent.PrePost` says. -/
theorem pre_triple {g : List ℕ} {z : σ × Node} {i : ℕ}
    (hpr : D.PreRowHyp root S P w W G Lb Rb' a B nRow nRoute z.2)
    (hR : EdgeR Rb' a.node (D.pk root B) g z) (hz : D.Legal root Lb z) (hi : i < nc z.2)
    (hW : 16 * (2 * D.szPre root B z.2 + 1) ≤ W)
    (hn : 16 * (2 * D.sPre z.2 + 1) + 1 + preNeed nRow nRoute z.2 i ≤ nS) :
    P.Triple w W G nS (· = (g, [i])) (preBody a B D.ports)
      (D.PrePost root Rb' a.node B g z i) := by
  obtain ⟨x, k⟩ := z
  simp only at hW hn hi
  have hg := hfit hR hz
  have hpk : D.pk root B k < 2 ^ D.szPre root B k := lt_of_size_le (by simp only [szPre]; omega)
  have hnc : nc k ≤ 5 := by cases k <;> simp [nc]
  unfold preBody
  refine Triple.load_seq_of_small (c := 16) hW hg (s := D.szPre root B k)
    ⟨by simp, by simpa using (lt_of_size_le (v := i) (s := D.szPre root B k)
      (le_trans (Nat.size_le.mpr (by omega : i < 2 ^ 3)) (by simp only [szPre]; omega)))⟩
    (i := 1) (by omega) (by rw [hR.2]; exact hpk) fun hr => ?_
  rw [hR.2] at hr ⊢
  by_cases hs : ∃ j, k = .start j
  · obtain ⟨j, rfl⟩ := hs
    simp [nc] at hi
  push Not at hs
  obtain ⟨hmod, hdiv⟩ := pk_mod_div (D := D) (root := root) hB hs
  refine Triple.ite_of_ge (by simp only [Expr.eval, getD_write_self, hmod]; omega) ?_
  refine Triple.assign_seq_of_small (c := 16) hW hg hr (i := 2) (by omega) (by
    simp only [Expr.eval, getD_write_self, hdiv]
    exact lt_of_le_of_lt (enc_le_pk hB hs) hpk) fun hr₂ => ?_
  simp only [Expr.eval, getD_write_self, hdiv] at hr₂ ⊢
  refine tNth hW hnth hg hr₂ (i := 3) (by omega) fun hr₃ =>
    tDrop hW hdrop hg hr₃ (i := 4) (by omega) fun hr₄ => ?_
  simp only [getD_write, Nat.reduceEqDiff, ↓reduceIte] at hr₄ ⊢
  have hN := nodeRegs_init (D := D) (root := root) hB hs hR.2 (s := D.sPre k) (l := [i])
    (by simp [sPre]) fun j => by
      cases j
      · simp only [List.getD_cons_zero]
        omega
      · simp
  cases k with
  | start j => exact absurd rfl (hs j)
  | walk rs ℓ o =>
    obtain rfl : i = 0 := by simpa [nc] using hi
    refine Triple.ite_of_lt ?_ (Triple.ite_of_ge ?_
      (pre_walk_case hv hpr hB hnth hdrop hcons hRbw hfit hW hR hz rfl hr₄ hN ?_ hn)) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]
  | chosen rs ℓ e =>
    obtain rfl : i = 0 := by simpa [nc] using hi
    refine Triple.ite_of_ge ?_ (Triple.ite_of_lt ?_
      (pre_chosen_case hv hpr hB hnth hdrop hcons hRbw hfit hW hR hz rfl hr₄ hN ?_ hn)) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]
  | arrived rs rc =>
    obtain rfl : i = 0 := by simpa [nc] using hi
    refine Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_lt ?_
      (pre_arrived_case hv hpr hB hnth hdrop hcons hRbw hfit hW hR hz rfl hr₄ hN ?_ hn))) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]
  | done rs =>
    obtain rfl : i = 0 := by simpa [nc] using hi
    refine Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_lt ?_
      (pre_done_case hv hpr hB hdrop hcons hRbw hfit hW hR hz rfl hr₄ hN ?_ hn)))) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]
  | pop rs ℓ n =>
    refine Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_ (Triple.ite_of_ge ?_
      (Triple.ite_of_lt ?_ (pre_pop_case hv hpr hB hnth hdrop hcons hunpair hRbw hfit hW hR hz rfl
        (by simpa [nc] using hi) hr₄ hN (by simp [getD_write]) ?_ hn))))) <;>
      simp [getD_write, Node.nums, Nums.enc, recEnc]

end Pre

/-! ### The need of the predecessor step -/

section Need

variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- The row and the group code of the row procedure that the predecessor procedure calls at a legal
node, with the digits of the numbers that it passes, by the slack of that group. The group code is
at most the number of groups of the row: the bounds of a pop node are also checked one group past
the last, and at the end of a row at group `0`. -/
private theorem pre_data (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    {nRow : List Record → ℕ → ℕ} {k : Node} {i : ℕ} (hk : D.NodeLegal root k) (hi : i < nc k) :
    ∃ rs c ℓ, D.row root rs = some c ∧ ℓ ≤ D.groups c ∧ preNeed nRow nRow k i = nRow rs ℓ ∧
      k.preBits ≤ 2 * (α * slack c ℓ) + α ∧ budget c ≤ budget root := by
  cases k with
  | start j => simp [nc] at hi
  | walk rs ℓ o =>
    obtain ⟨hs, c, hc, hℓ, ho⟩ := hk
    have h3 := hBud.walk_le hℓ ho
    cases ℓ with
    | zero =>
      cases rs with
      | nil =>
        refine ⟨[], c, 0, hc, hℓ.le, rfl, ?_, row_budget_le hBud hc⟩
        simp only [Node.preBits, Node.own] at h3 ⊢
        omega
      | cons r rs =>
        obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc
        obtain ⟨c₀, hc₀, -⟩ := lineAt_eq_some.mp hl
        have h2 := hBud.record_le (hs.2 c₀ hc₀)
        have h5 : α * slack c 0 ≤ α := by simpa using Nat.mul_le_mul_left α (hs0 c)
        refine ⟨rs, c₀, r.code, hc₀, (hs.2 c₀ hc₀).1.le, rfl, ?_, row_budget_le hBud hc₀⟩
        simp only [Node.preBits, Nat.size_zero, zero_add] at h3 ⊢
        omega
    | succ ℓ =>
      have h4 : α * slack c (ℓ + 1) ≤ 2 * (α * slack c ℓ) := by
        have := Nat.mul_le_mul_left α (hs2 c ℓ)
        linarith
      refine ⟨rs, c, ℓ, hc, by omega, by cases rs <;> rfl, ?_, row_budget_le hBud hc⟩
      have : (Node.walk rs (ℓ + 1) o).preBits = Nat.size (ℓ + 1) + Nat.size o := by
        cases rs <;> rfl
      omega
  | chosen rs ℓ e =>
    obtain ⟨-, c, hc, hℓ, he⟩ := hk
    have := hBud.term_le hℓ he
    refine ⟨rs, c, ℓ, hc, hℓ.le, rfl, ?_, row_budget_le hBud hc⟩
    simp only [Node.preBits, Node.own]
    omega
  | arrived rs r =>
    obtain ⟨-, c, hc, hr⟩ := hk
    have := hBud.record_le hr
    refine ⟨rs, c, r.code, hc, hr.1.le, rfl, ?_, row_budget_le hBud hc⟩
    simp only [Node.preBits, Node.own]
    omega
  | done rs =>
    obtain ⟨-, hrow⟩ := hk
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hrow
    exact ⟨rs, c, 0, hc, Nat.zero_le _, rfl, by simp [Node.preBits], row_budget_le hBud hc⟩
  | pop rs ℓ n =>
    obtain ⟨-, c, hc, hℓ, -, hn⟩ := hk
    have h3 := hBud.pop_le hℓ hn
    have hp : (Node.pop rs ℓ n).preBits = Nat.size ℓ + Nat.size n := rfl
    by_cases h2 : i = 2
    · have h4 : α * slack c ℓ ≤ α * slack c (ℓ + 1) := Nat.mul_le_mul_left α (hs1 c ℓ)
      exact ⟨rs, c, ℓ + 1, hc, hℓ, by simp [preNeed, h2], by omega, row_budget_le hBud hc⟩
    · exact ⟨rs, c, ℓ, hc, hℓ.le, by simp [preNeed, h2], by omega, row_budget_le hBud hc⟩

/-- **The need of the predecessor procedure**: as for the step (`PositionDescent.step_need_le`), if
the row procedure at a row `c` and group code `ℓ ≤ D.groups c` needs at most `A` times the budget
of `c` plus `cR`, less `β ≥ 128 α` times the slack of `ℓ`, then the predecessor procedure at every
legal node
needs at most `A` times the budget of the root plus a constant. The slacks must start at `1`,
grow, and at most double from one group code to the next, so that the numbers of a neighbouring
group or of the record of a parent row are paid as well. -/
theorem pre_need_le (hBud : D.Budgeted budget slack α) (hs0 : ∀ c, slack c 0 ≤ 1)
    (hs1 : ∀ c ℓ, slack c ℓ ≤ slack c (ℓ + 1)) (hs2 : ∀ c ℓ, slack c (ℓ + 1) ≤ 2 * slack c ℓ)
    {nRow : List Record → ℕ → ℕ} {β A cR : ℕ} (hnRow : ∀ {rs c ℓ}, D.row root rs = some c →
      ℓ ≤ D.groups c → nRow rs ℓ + β * slack c ℓ ≤ A * budget c + cR)
    (hβ : 128 * α ≤ β) {k : Node} {i : ℕ} (hk : D.NodeLegal root k) (hi : i < nc k) :
    16 * (2 * D.sPre k + 1) + 1 + preNeed nRow nRow k i ≤
      A * budget root + cR + 64 * α + 32 * Nat.size D.tokens + 273 := by
  obtain ⟨rs, c, ℓ, hc, hℓ, hst, hbits, hMc⟩ := pre_data hBud hs0 hs1 hs2 (nRow := nRow) hk hi
  have hrow := hnRow hc hℓ
  have hS : 128 * α * slack c ℓ ≤ β * slack c ℓ := Nat.mul_le_mul_right _ hβ
  have hA : A * budget c ≤ A * budget root := Nat.mul_le_mul_left A hMc
  have e : 128 * α * slack c ℓ = 128 * (α * slack c ℓ) := by ring
  simp only [sPre]
  rw [hst]
  omega

end Need

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
