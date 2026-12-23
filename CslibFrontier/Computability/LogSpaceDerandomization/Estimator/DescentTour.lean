/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.PredecessorTour
public import Mathlib.Data.Nat.Pairing

/-!
# The descent of a position as a predecessor tour

A position of a compressed row is computed by a descent. A number of the last list of the row
names, one group at a time, an entry of the list before that group or a term of the group
(as in `Cslib.RowCompression.CandidateRow.pos_succ`). A term is a line: a move of the cursor along a
port, which either lands at the endpoint (a *leaf*, such as an exact base port or a capped
position of a lower row) or enters a child row at one of its ports, whose descent runs from the
moved cursor; the endpoint of the child then passes through a final map back to the line. Every
line ends with a terminal test at its endpoint.

This file has that descent as a deterministic program on a cursor and a *node*, in the generic
form needed by a search of its predecessors (`Turing.CounterProgram.WithCalls.Tour`): the rows,
groups, lines and moves are parameters (`PositionDescent`). The node holds the *records* of the
entered lines, one per entered child row, each with the group code, the term and the token of
its move. Each step has a predecessor candidate that is computed from the node without any
guess except one bit: the walk through a group is undone by the inverse route, a move by its
token, and a finished record is forgotten one binary digit at a time (`Node.pop`), so the
candidates of every node are at most five. The group of a record is stored as its code, which
the instance takes to be the logarithm of the slack of the group, so that a record costs no
more than its slack.

## Main definitions

* `DescentLine`: the line of a term.
* `PositionDescent`: rows with grouped routes and lines.
* `PositionDescent.Node`: the nodes of the descent.
* `PositionDescent.tour`: the descent as a tour, with
  the predecessors given by candidates that the forward step must reproduce.
* `PositionDescent.Legal`: legal states, a pure check
  of bounds on the node.

## Main results

* `PositionDescent.step_cases`: the shapes of the forward steps, for proofs by cases on a step.
* `PositionDescent.sound`: the descent is a sound tour
  on legal states, when the inverse routes, tokens and final maps undo the forward ones.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls

/-- The line of a term at rows `ρ` and cursors `σ`. -/
structure DescentLine (ρ σ : Type*) where
  /-- The move of the cursor along `port`, with its source tests: to the endpoint of a leaf, or
  to the cursor of the entered child row. Its token undoes it. -/
  move : Move σ
  /-- The port of the move. -/
  port : ℕ
  /-- The entered child row and its port, or `none` for a leaf. -/
  child : Option (ρ × ℕ)
  /-- The map from the endpoint of the child, or of the leaf move, to the endpoint of the line. -/
  post : σ → Option σ
  /-- The inverse of `post`. -/
  postBack : σ → Option σ
  /-- The terminal test at the endpoint of the line. -/
  fits : σ → Bool

/-- Rows `ρ` whose positions at cursors `σ` are computed by a descent through groups and lines.
The groups of a row are numbered by codes below `groups`, starting at the last group. -/
structure PositionDescent (ρ σ : Type*) where
  /-- The number of group codes of a row. -/
  groups : ρ → ℕ
  /-- The step at a group code from a number of the list after the group: a number of the list
  before it (`.inl`) or a term of the group (`.inr`). -/
  route : ρ → σ → ℕ → ℕ → Option (ℕ ⊕ ℕ)
  /-- The inverse of `route`. -/
  routeBack : ρ → σ → ℕ → ℕ ⊕ ℕ → Option ℕ
  /-- The line of a term of a group code. -/
  line : ρ → ℕ → ℕ → Option (DescentLine ρ σ)
  /-- The test of a port of the root row at a cursor, before its descent. -/
  admits : σ → ℕ → Bool
  /-- A bound on the numbers of the list after a group code. -/
  ordinals : ρ → ℕ → ℕ
  /-- A bound on the terms of a group code. -/
  terms : ρ → ℕ → ℕ
  /-- A bound on the tokens of the moves. -/
  tokens : ℕ
  /-- A bound on the ports of the root row. -/
  ports : ℕ

namespace PositionDescent

/-- The record of an entered line: the group code, the term and the token of its move. -/
structure Record where
  /-- The group code. -/
  code : ℕ
  /-- The term. -/
  term : ℕ
  /-- The token of the move. -/
  token : ℕ
deriving DecidableEq

/-- The nodes of the descent. `records` lists the entered lines, innermost first; they determine
the current row from the root row. -/
inductive Node
  /-- A port of the root row, before its test. -/
  | start (port : ℕ)
  /-- The number `ord` of the list after the group with code `code` of the current row. -/
  | walk (records : List Record) (code ord : ℕ)
  /-- The term `term` of the group with code `code`, before its move. -/
  | chosen (records : List Record) (code term : ℕ)
  /-- A leaf move has arrived, with its record. -/
  | arrived (records : List Record) (leaf : Record)
  /-- The current row has its endpoint. -/
  | done (records : List Record)
  /-- A finished record of group code `code` is forgotten: `rest` holds its remaining binary
  digits after a leading one. -/
  | pop (records : List Record) (code rest : ℕ)
deriving DecidableEq

/-- The digits of the term and token of a record, after a leading one. -/
def Record.pack (r : Record) : ℕ := Nat.pair r.term r.token + 1

/-- The record of a group code with the digits `n` of `Record.pack`. -/
def Record.unpack (code n : ℕ) : Record :=
  ⟨code, (Nat.unpair (n - 1)).1, (Nat.unpair (n - 1)).2⟩

private theorem Record.unpack_pack (r : Record) : Record.unpack r.code r.pack = r := by
  simp [unpack, pack]

variable {ρ σ : Type*} (D : PositionDescent ρ σ) (root : ρ)

/-- The row of a list of records, replayed from the root row. -/
def row : List Record → Option ρ
  | [] => some root
  | r :: rs => (row rs).bind fun c => (D.line c r.code r.term).bind fun l => l.child.map Prod.fst

/-- The line of a term of a group code in the row of the records. -/
def lineAt (rs : List Record) (code term : ℕ) : Option (DescentLine ρ σ) :=
  (D.row root rs).bind fun c => D.line c code term

/-- Close the line of a finished record at the endpoint `y` of its child or leaf move: the final
map and the terminal test, then the record is forgotten digit by digit. -/
def close (rs : List Record) (r : Record) (y : σ) : Option (σ × Node) :=
  (D.lineAt root rs r.code r.term).bind fun l =>
    ((l.post y).filter l.fits).map fun y' => (y', .pop rs r.code r.pack)

/-- The forward step of the descent. -/
def step : σ × Node → Option (σ × Node)
  | (x, .start i) => if D.admits x i then some (x, .walk [] 0 i) else none
  | (x, .walk rs ℓ o) => (D.row root rs).bind fun c => (D.route c x ℓ o).map fun
      | .inl o' => (x, .walk rs (ℓ + 1) o')
      | .inr e => (x, .chosen rs ℓ e)
  | (x, .chosen rs ℓ e) => (D.lineAt root rs ℓ e).bind fun l =>
      (l.move.up l.port x).map fun tx => match l.child with
        | none => (tx.2, .arrived rs ⟨ℓ, e, tx.1⟩)
        | some (_, q) => (tx.2, .walk (⟨ℓ, e, tx.1⟩ :: rs) 0 q)
  | (y, .arrived rs r) => D.close root rs r y
  | (_, .done []) => none
  | (y, .done (r :: rs)) => D.close root rs r y
  | (y, .pop rs ℓ n) => if 2 ≤ n then some (y, .pop rs ℓ (n / 2)) else match ℓ with
      | 0 => some (y, .done rs)
      | ℓ + 1 => some (y, .pop rs ℓ 1)

/-- The term of a record before its move, undone by the token at the moved cursor `y`. -/
def back (rs : List Record) (r : Record) (y : σ) : Option (σ × Node) :=
  (D.lineAt root rs r.code r.term).bind fun l =>
    (l.move.down r.token y).map fun px => (px.2, .chosen rs r.code r.term)

/-- The state before `close` of the record of group code `ℓ` with digits `n` at the endpoint
`y`: a leaf that arrived, or the finished child row. -/
def unclose (rs : List Record) (ℓ n : ℕ) (leaf : Bool) (y : σ) : Option (σ × Node) :=
  let r := Record.unpack ℓ n
  (D.lineAt root rs ℓ r.term).bind fun l => (l.postBack y).map fun x =>
    (x, if leaf then .arrived rs r else .done (r :: rs))

/-- The predecessor candidates of a state, numbered. -/
def cand : σ × Node → ℕ → Option (σ × Node)
  | (x, .walk [] 0 o), 0 => some (x, .start o)
  | (x, .walk (r :: rs) 0 _), 0 => D.back root rs r x
  | (x, .walk rs (ℓ + 1) o), 0 => (D.row root rs).bind fun c =>
      (D.routeBack c x ℓ (.inl o)).map fun o' => (x, .walk rs ℓ o')
  | (x, .chosen rs ℓ e), 0 => (D.row root rs).bind fun c =>
      (D.routeBack c x ℓ (.inr e)).map fun o => (x, .walk rs ℓ o)
  | (y, .arrived rs r), 0 => D.back root rs r y
  | (y, .done rs), 0 => some (y, .pop rs 0 1)
  | (y, .pop rs ℓ n), 0 => some (y, .pop rs ℓ (2 * n))
  | (y, .pop rs ℓ n), 1 => some (y, .pop rs ℓ (2 * n + 1))
  | (y, .pop rs ℓ _), 2 => some (y, .pop rs (ℓ + 1) 1)
  | (y, .pop rs ℓ n), 3 => D.unclose root rs ℓ n true y
  | (y, .pop rs ℓ n), 4 => D.unclose root rs ℓ n false y
  | _, _ => none

/-- The number of predecessor candidates of a node. -/
def nc : Node → ℕ
  | .start _ => 0
  | .pop .. => 5
  | _ => 1

/-- The candidate of a node among the predecessors of its successor. -/
def idx : Node → ℕ
  | .arrived .. => 3
  | .done _ => 4
  | .pop _ ℓ n => if 2 ≤ n then n % 2 else if ℓ = 0 then 0 else 2
  | _ => 0

/-- A record in a row: its group code, term and token are below their bounds. -/
def RecordOk (c : ρ) (r : Record) : Prop :=
  r.code < D.groups c ∧ r.term < D.terms c r.code ∧ r.token < D.tokens

/-- Every record of a list is within the bounds of the row of the records below it. -/
def Stack : List Record → Prop
  | [] => True
  | r :: rs => Stack rs ∧ ∀ c, D.row root rs = some c → D.RecordOk c r

/-- Legal nodes: their records replay to a row and every number is below its bound. -/
def NodeLegal : Node → Prop
  | .start i => i < D.ports
  | .walk rs ℓ o => D.Stack root rs ∧ ∃ c, D.row root rs = some c ∧ ℓ < D.groups c ∧
      o < D.ordinals c ℓ
  | .chosen rs ℓ e => D.Stack root rs ∧ ∃ c, D.row root rs = some c ∧ ℓ < D.groups c ∧
      e < D.terms c ℓ
  | .arrived rs r => D.Stack root rs ∧ ∃ c, D.row root rs = some c ∧ D.RecordOk c r
  | .done rs => D.Stack root rs ∧ (D.row root rs).isSome
  | .pop rs ℓ n => D.Stack root rs ∧ ∃ c, D.row root rs = some c ∧ ℓ < D.groups c ∧
      0 < n ∧ n ≤ Nat.pair (D.terms c ℓ) D.tokens + 1

/-- Legal states: a legal cursor and a legal node. -/
def Legal (Lb : σ → Prop) (z : σ × Node) : Prop := Lb z.1 ∧ D.NodeLegal root z.2

open Classical in
/-- **The descent as a tour.** A predecessor is a candidate that is a legal node from which the
forward step reproduces the state. The starts are the ports of the root row, and the final node
is the endpoint of the root row. -/
noncomputable def tour : Tour σ Node where
  step := D.step root
  pre y i := (D.cand root y i).filter fun x =>
    decide (D.step root x = some y ∧ idx x.2 = i ∧ D.NodeLegal root x.2)
  nc := nc
  idx := idx
  mark
    | .start _ => true
    | _ => false
  final
    | .done [] => true
    | _ => false

/-- The inverse routes, tokens and final maps undo the forward ones, the forward steps stay
below the bounds, and the moves and final maps keep the legal cursors `Lb` in both directions.
The conditions on a line are asked only for the terms of its group. -/
structure Valid (Lb : σ → Prop) : Prop where
  route_back {c : ρ} {x : σ} {ℓ o : ℕ} {r : ℕ ⊕ ℕ} :
    D.route c x ℓ o = some r → D.routeBack c x ℓ r = some o
  route_inl {c : ρ} {x : σ} {ℓ o o' : ℕ} :
    D.route c x ℓ o = some (.inl o') → ℓ + 1 < D.groups c ∧ o' < D.ordinals c (ℓ + 1)
  route_inr {c : ρ} {x : σ} {ℓ o e : ℕ} :
    D.route c x ℓ o = some (.inr e) → e < D.terms c ℓ
  down_up {c : ρ} {ℓ e t : ℕ} {l : DescentLine ρ σ} {x y : σ} :
    D.line c ℓ e = some l → e < D.terms c ℓ → l.move.up l.port x = some (t, y) →
      l.move.down t y = some (l.port, x) ∧ t < D.tokens
  child_up {c c' : ρ} {ℓ e t q : ℕ} {l : DescentLine ρ σ} {x y : σ} :
    D.line c ℓ e = some l → e < D.terms c ℓ → l.move.up l.port x = some (t, y) →
      l.child = some (c', q) →
      0 < D.groups c' ∧ q < D.ordinals c' 0
  postBack_post {c : ρ} {ℓ e : ℕ} {l : DescentLine ρ σ} {x y : σ} :
    D.line c ℓ e = some l → e < D.terms c ℓ → l.post x = some y → l.postBack y = some x
  admits {x : σ} {i : ℕ} : D.admits x i = true → 0 < D.groups root ∧ i < D.ordinals root 0
  cursor_up {c : ρ} {ℓ e t : ℕ} {l : DescentLine ρ σ} {x y : σ} :
    D.line c ℓ e = some l → e < D.terms c ℓ → l.move.up l.port x = some (t, y) → (Lb x ↔ Lb y)
  cursor_post {c : ρ} {ℓ e : ℕ} {l : DescentLine ρ σ} {x y : σ} :
    D.line c ℓ e = some l → e < D.terms c ℓ → l.post x = some y → (Lb x ↔ Lb y)

variable {D root} {Lb : σ → Prop}

theorem lineAt_eq_some {rs : List Record} {ℓ e : ℕ} {l : DescentLine ρ σ} :
    D.lineAt root rs ℓ e = some l ↔ ∃ c, D.row root rs = some c ∧ D.line c ℓ e = some l :=
  Option.bind_eq_some_iff

theorem row_cons_eq_some {r : Record} {rs : List Record} {c' : ρ} :
    D.row root (r :: rs) = some c' ↔
      ∃ l, D.lineAt root rs r.code r.term = some l ∧ ∃ q, l.child = some (c', q) := by
  simp only [row, lineAt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨c, hc, l, hl, q, hq⟩
    exact ⟨l, ⟨c, hc, hl⟩, q, hq⟩
  · rintro ⟨l, ⟨c, hc, hl⟩, q, hq⟩
    exact ⟨c, hc, l, hl, q, hq⟩

theorem close_eq_some {rs : List Record} {r : Record} {y : σ} {z : σ × Node}
    (h : D.close root rs r y = some z) : ∃ l y', D.lineAt root rs r.code r.term = some l ∧
      l.post y = some y' ∧ l.fits y' = true ∧ z = (y', .pop rs r.code r.pack) := by
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y', hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hp, hf⟩ := Option.filter_eq_some_iff.mp hy
  exact ⟨l, y', hl, hp, hf, rfl⟩

/-- The line of a term below the number of terms of its group. -/
private theorem line_of_lineAt {rs : List Record} {ℓ e : ℕ} {l : DescentLine ρ σ}
    (hl : D.lineAt root rs ℓ e = some l) (he : ∀ c, D.row root rs = some c → e < D.terms c ℓ) :
    ∃ c, D.line c ℓ e = some l ∧ e < D.terms c ℓ :=
  let ⟨c, hc, hl'⟩ := lineAt_eq_some.mp hl
  ⟨c, hl', he c hc⟩

/-- The term of a legal chosen node is below the number of terms of its group. -/
private theorem chosen_terms {rs : List Record} {ℓ e : ℕ}
    (hx : D.NodeLegal root (.chosen rs ℓ e)) (c : ρ) (hc : D.row root rs = some c) :
    e < D.terms c ℓ := by
  obtain ⟨-, c', hc', -, he⟩ := hx
  cases hc.symm.trans hc'
  exact he

/-- The top record of a legal arrived or finished node is within the bounds of its row. -/
private theorem close_recordOk {rs : List Record} {r : Record} {k : Node}
    (hk : k = .arrived rs r ∨ k = .done (r :: rs)) (hx : D.NodeLegal root k) :
    D.Stack root rs ∧ ∃ c, D.row root rs = some c ∧ D.RecordOk c r := by
  rcases hk with rfl | rfl
  · exact hx
  · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hx.2
    obtain ⟨l, hl, -⟩ := row_cons_eq_some.mp hc'
    obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
    exact ⟨hx.1.1, c, hc, hx.1.2 c hc⟩

/-- The line of the top record of a legal arrived or finished node. -/
theorem close_line {rs : List Record} {r : Record} {k : Node} {l : DescentLine ρ σ}
    (hk : k = .arrived rs r ∨ k = .done (r :: rs)) (hx : D.NodeLegal root k)
    (hl : D.lineAt root rs r.code r.term = some l) :
    ∃ c, D.line c r.code r.term = some l ∧ r.term < D.terms c r.code :=
  line_of_lineAt hl fun c hc => by
    obtain ⟨-, c', hc', hr⟩ := close_recordOk hk hx
    cases hc.symm.trans hc'
    exact hr.2.1

/-- **The shapes of the forward steps**, for proofs by cases on a step: a start passes its test,
a walk takes the next group or chooses a term, a chosen term moves to a leaf or enters its child
row, a finished line closes, and a finished record is forgotten one digit at a time. -/
theorem step_cases {Q : σ × Node → σ × Node → Prop} {x y : σ × Node}
    (h : D.step root x = some y)
    (start : ∀ x i, D.admits x i = true → Q (x, .start i) (x, .walk [] 0 i))
    (next : ∀ x rs ℓ o o' c, D.row root rs = some c → D.route c x ℓ o = some (.inl o') →
      Q (x, .walk rs ℓ o) (x, .walk rs (ℓ + 1) o'))
    (choose : ∀ x rs ℓ o e c, D.row root rs = some c → D.route c x ℓ o = some (.inr e) →
      Q (x, .walk rs ℓ o) (x, .chosen rs ℓ e))
    (leaf : ∀ x x' rs ℓ e t l, D.lineAt root rs ℓ e = some l →
      l.move.up l.port x = some (t, x') → l.child = none →
        Q (x, .chosen rs ℓ e) (x', .arrived rs ⟨ℓ, e, t⟩))
    (enter : ∀ x x' rs ℓ e t l c' q, D.lineAt root rs ℓ e = some l →
      l.move.up l.port x = some (t, x') → l.child = some (c', q) →
        Q (x, .chosen rs ℓ e) (x', .walk (⟨ℓ, e, t⟩ :: rs) 0 q))
    (close : ∀ y y' rs r k l, (k = .arrived rs r ∨ k = .done (r :: rs)) →
      D.lineAt root rs r.code r.term = some l → l.post y = some y' → l.fits y' = true →
        Q (y, k) (y', .pop rs r.code r.pack))
    (half : ∀ y rs ℓ n, 2 ≤ n → Q (y, .pop rs ℓ n) (y, .pop rs ℓ (n / 2)))
    (last : ∀ y rs n, n < 2 → Q (y, .pop rs 0 n) (y, .done rs))
    (lower : ∀ y rs ℓ n, n < 2 → Q (y, .pop rs (ℓ + 1) n) (y, .pop rs ℓ 1)) :
    Q x y := by
  obtain ⟨x, k⟩ := x
  have hclose {rs : List Record} {r : Record} (hk : k = .arrived rs r ∨ k = .done (r :: rs))
      (h : D.close root rs r x = some y) : Q (x, k) y := by
    obtain ⟨l, y', hl, hp, hf, rfl⟩ := close_eq_some h
    exact close x y' rs r k l hk hl hp hf
  cases k with
  | start i =>
    simp only [step] at h
    split_ifs at h with ha
    cases h
    exact start x i ha
  | walk rs ℓ o =>
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    cases r with
    | inl o' => exact next x rs ℓ o o' c hc hr
    | inr e => exact choose x rs ℓ o e c hc hr
  | chosen rs ℓ e =>
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t, x'⟩, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hch : l.child with
    | none => exact leaf x x' rs ℓ e t l hl hu hch
    | some cq => exact enter x x' rs ℓ e t l cq.1 cq.2 hl hu hch
  | arrived rs r => exact hclose (.inl rfl) h
  | done rs =>
    cases rs with
    | nil => cases h
    | cons r rs => exact hclose (.inr rfl) h
  | pop rs ℓ n =>
    simp only [step] at h
    split_ifs at h with h2
    · cases h
      exact half x rs ℓ n h2
    · cases ℓ <;> cases h
      · exact last x rs n (by omega)
      · exact lower x rs _ n (by omega)

/-- The candidate of a legal state among the predecessors of its successor is that state. -/
private theorem cand_idx (hv : D.Valid root Lb) {x y : σ × Node} (hx : D.NodeLegal root x.2)
    (h : D.step root x = some y) : idx x.2 < nc y.2 ∧ D.cand root y (idx x.2) = some x := by
  have hb {rs : List Record} {ℓ e t : ℕ} {l : DescentLine ρ σ} {x x' : σ}
      (hl : D.lineAt root rs ℓ e = some l) (hu : l.move.up l.port x = some (t, x'))
      (hx : D.NodeLegal root (.chosen rs ℓ e)) :
      D.back root rs ⟨ℓ, e, t⟩ x' = some (x, .chosen rs ℓ e) := by
    obtain ⟨c, hl', he⟩ := line_of_lineAt hl (chosen_terms hx)
    simp [back, hl, (hv.down_up hl' he hu).1]
  refine step_cases (Q := fun x y => D.NodeLegal root x.2 →
      idx x.2 < nc y.2 ∧ D.cand root y (idx x.2) = some x) h
    (fun _ _ _ _ => ⟨by simp [nc, idx], rfl⟩)
    (fun _ _ _ _ _ _ hc hr _ => ⟨by simp [nc, idx], by simp [cand, hc, hv.route_back hr, idx]⟩)
    (fun _ _ _ _ _ _ hc hr _ => ⟨by simp [nc, idx], by simp [cand, hc, hv.route_back hr, idx]⟩)
    (fun _ _ _ _ _ _ _ hl hu hch hx =>
      ⟨by simp [nc, idx], by simpa [cand, idx] using hb hl hu hx⟩)
    (fun _ _ _ _ _ _ _ _ _ hl hu hch hx =>
      ⟨by simp [nc, idx], by simpa [cand, idx] using hb hl hu hx⟩)
    (fun y _ rs r k l hk hl hp _ hx => ?_) (fun y rs ℓ n h2 _ => ?_) ?_ ?_ hx
  · obtain ⟨c, hl', he⟩ := close_line hk hx hl
    have hu := hv.postBack_post hl' he hp
    rcases hk with rfl | rfl <;>
      exact ⟨by simp [nc, idx], by simp [cand, idx, unclose, Record.unpack_pack, hl, hu]⟩
  · refine ⟨by simp only [nc, idx, h2, ↓reduceIte]; omega, ?_⟩
    simp only [idx, h2, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> rw [h0] <;> simp only [cand] <;>
      congr <;> omega
  · rintro y rs n h2 ⟨-, c, -, -, hn, -⟩
    obtain rfl : n = 1 := by omega
    exact ⟨by simp [nc, idx], by simp [cand, idx]⟩
  · rintro y rs ℓ n h2 ⟨-, c, -, -, hn, -⟩
    obtain rfl : n = 1 := by omega
    exact ⟨by simp [nc, idx], by simp [cand, idx]⟩

/-- A forward step from a legal node keeps the legal cursors in both directions. -/
private theorem cursor_step (hv : D.Valid root Lb) {x y : σ × Node} (hx : D.NodeLegal root x.2)
    (h : D.step root x = some y) : Lb x.1 ↔ Lb y.1 :=
  step_cases (Q := fun x y => D.NodeLegal root x.2 → (Lb x.1 ↔ Lb y.1)) h (fun _ _ _ _ => .rfl)
    (fun _ _ _ _ _ _ _ _ _ => .rfl) (fun _ _ _ _ _ _ _ _ _ => .rfl)
    (fun _ _ _ _ _ _ _ hl hu _ hx => by
      obtain ⟨c, hl', he⟩ := line_of_lineAt hl (chosen_terms hx)
      exact hv.cursor_up hl' he hu)
    (fun _ _ _ _ _ _ _ _ _ hl hu _ hx => by
      obtain ⟨c, hl', he⟩ := line_of_lineAt hl (chosen_terms hx)
      exact hv.cursor_up hl' he hu)
    (fun _ _ _ _ _ _ hk hl hp _ hx => by
      obtain ⟨c, hl', he⟩ := close_line hk hx hl
      exact hv.cursor_post hl' he hp)
    (fun _ _ _ _ _ _ => .rfl) (fun _ _ _ _ _ => .rfl) (fun _ _ _ _ _ _ => .rfl) hx

private theorem pack_le {c : ρ} {r : Record} (h : D.RecordOk c r) :
    r.pack ≤ Nat.pair (D.terms c r.code) D.tokens + 1 := by
  have h₁ := Nat.pair_lt_pair_left r.token h.2.1
  have h₂ := Nat.pair_lt_pair_right (D.terms c r.code) h.2.2
  unfold Record.pack
  omega

/-- A forward step from a legal node reaches a legal node. -/
private theorem nodeLegal_step (hv : D.Valid root Lb) {x y : σ × Node}
    (hx : D.NodeLegal root x.2) (h : D.step root x = some y) : D.NodeLegal root y.2 := by
  refine step_cases (Q := fun x y => D.NodeLegal root x.2 → D.NodeLegal root y.2) h
    (fun _ _ ha _ => ⟨trivial, root, rfl, hv.admits ha⟩)
    (fun _ _ _ _ _ c hc hr ⟨hs, c', hc', _⟩ => ⟨hs, c, hc, hv.route_inl hr⟩)
    (fun _ _ _ _ _ c hc hr ⟨hs, c', hc', hℓ, _⟩ =>
      ⟨hs, c, hc, (Option.some.inj (hc'.symm.trans hc)) ▸ hℓ, hv.route_inr hr⟩)
    (fun _ _ rs ℓ e t l hl hu _ hx => ?_) (fun _ _ rs ℓ e t l c'' q hl hu hch hx => ?_)
    (fun _ _ rs r k l hk hl _ _ hx => ?_) (fun _ _ _ _ h2 ⟨hs, c, hc, hℓ, _, _⟩ => ?_)
    (fun _ _ _ _ ⟨hs, c, hc, _⟩ => ⟨hs, by simp [hc]⟩)
    (fun _ _ _ _ _ ⟨hs, c, hc, _⟩ => ⟨hs, c, hc, by omega, by omega, by omega⟩) hx
  · obtain ⟨hs, c, hc, hℓ, he⟩ := hx
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    cases hc.symm.trans hc'
    exact ⟨hs, c, hc, hℓ, he, (hv.down_up hl' he hu).2⟩
  · obtain ⟨hs, c, hc, hℓ, he⟩ := hx
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    cases hc.symm.trans hc'
    refine ⟨⟨hs, fun c₀ hc₀ => ?_⟩, c'', row_cons_eq_some.mpr ⟨l, hl, q, hch⟩,
      hv.child_up hl' he hu hch⟩
    cases hc₀.symm.trans hc
    exact ⟨hℓ, he, (hv.down_up hl' he hu).2⟩
  · obtain ⟨hs, c, hc, hr⟩ := close_recordOk hk hx
    exact ⟨hs, c, hc, hr.1, by simp [Record.pack], pack_le hr⟩
  · exact ⟨hs, c, hc, hℓ, by omega, by omega⟩

/-- **The descent is a sound tour** on the legal states, when the inverse routes, tokens and
final maps undo the forward ones. -/
theorem sound (hv : D.Valid root Lb) : (D.tour root).Sound (D.Legal root Lb) where
  step_eq {y x i} _ _ h := by
    obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  pre_eq {x y} hx h := by
    obtain ⟨hi, hc⟩ := cand_idx hv hx.2 h
    refine ⟨hi, Option.filter_eq_some_iff.mpr ⟨hc, ?_⟩⟩
    simpa using ⟨h, rfl, hx.2⟩
  pre_legal {y x i} hy _ h := by
    obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
    simp only [decide_eq_true_eq] at h
    exact ⟨(cursor_step hv h.2.2 h.1).mpr hy.1, h.2.2⟩
  step_legal {x y} hx h := ⟨(cursor_step hv hx.2 h).mp hx.1, nodeLegal_step hv hx.2 h⟩
  mark_nc {k} h := by
    cases k <;> first | rfl | cases h

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
