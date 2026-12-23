/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTour

/-!
# Forward runs of the descent tour compute positions

A function `val` on rows, cursors, group codes and numbers *solves* a descent
(`PositionDescent.Solves`) if it satisfies the equations of the descent at every row replayed
from the root: the value at a number is that of the routed number one group further, or the
endpoint of the routed term. The endpoint of a term (`PositionDescent.termVal`) moves the cursor
along its line, takes the value of the entered child row at its port, or the moved cursor at a
leaf, and passes the final map and the terminal test.

If entered child rows have a smaller rank, the forward run of the descent from a port of the root
row ends at the sink exactly when the port passes the test of the root and `val` has a value
there, and then it ends at that value. So a position function given by its own recursion, such as
the positions computed from reads that answer every lookup by themselves, is the result of the
descent tour.

## Main definitions

* `DescentLine.endpoint`, `PositionDescent.termVal`: the endpoint of a line or of a term from the
  values of the child rows.
* `PositionDescent.Solves`: the equations of the descent at the replayed rows.

## Main results

* `PositionDescent.reaches_done_iff`: the run from a start reaches the sink at `y` exactly when
  the start passes its test and the value of the root row at its port is `y`.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls

/-- The endpoint of a line at the cursor `x`: its move, then the value of the entered child row at
its port (or the moved cursor at a leaf), then the final map and the terminal test. -/
def DescentLine.endpoint {ρ σ : Type*} (l : DescentLine ρ σ) (val : ρ → σ → ℕ → ℕ → Option σ)
    (x : σ) : Option σ :=
  (l.move.up l.port x).bind fun tx =>
    ((match l.child with
      | none => some tx.2
      | some (c', q) => val c' tx.2 0 q).bind l.post).filter l.fits

namespace PositionDescent

variable {ρ σ : Type*} (D : PositionDescent ρ σ) (root : ρ)

/-- The endpoint of the term `e` of group code `ℓ` of the row `c` at the cursor `x`: the endpoint
of its line. -/
def termVal (val : ρ → σ → ℕ → ℕ → Option σ) (c : ρ) (ℓ e : ℕ) (x : σ) : Option σ :=
  (D.line c ℓ e).bind fun l => l.endpoint val x

/-- The values `val c x ℓ o` of the number `o` after the group code `ℓ` satisfy the equations of
the descent at every row replayed from the root. -/
structure Solves (val : ρ → σ → ℕ → ℕ → Option σ) : Prop where
  eq {rs : List Record} {c : ρ} (x : σ) (ℓ o : ℕ) : D.row root rs = some c →
    val c x ℓ o = (D.route c x ℓ o).bind fun r =>
      r.elim (val c x (ℓ + 1)) fun e => D.termVal val c ℓ e x

variable {D root}

/-- The forward run reaches a state. -/
private def Reaches (D : PositionDescent ρ σ) (root : ρ) (z z' : σ × Node) : Prop :=
  ∃ n, (D.tour root).stepN n z = some z'

/-- The forward run ends at a state without a successor that is not the sink. -/
private def Stuck (D : PositionDescent ρ σ) (root : ρ) (z : σ × Node) : Prop :=
  ∃ n S, (D.tour root).stepN n z = some S ∧ (D.tour root).step S = none ∧ S.2 ≠ .done []

private theorem Reaches.refl (z : σ × Node) : Reaches D root z z := ⟨0, rfl⟩

private theorem Reaches.head {z z' z'' : σ × Node} (h : D.step root z = some z')
    (h' : Reaches D root z' z'') : Reaches D root z z'' := by
  obtain ⟨n, hn⟩ := h'
  refine ⟨n + 1, ?_⟩
  rw [Tour.stepN_succ']
  change (D.step root z).bind _ = _
  rw [h]
  exact hn

private theorem Reaches.trans {z z' z'' : σ × Node} (h : Reaches D root z z')
    (h' : Reaches D root z' z'') : Reaches D root z z'' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by rw [Tour.stepN_add, ha, Option.bind_some, hb]⟩

private theorem Reaches.stuck {z z' : σ × Node} (h : Reaches D root z z')
    (h' : Stuck D root z') : Stuck D root z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, S, hb, hS, hS'⟩ := h'
  exact ⟨a + b, S, by rw [Tour.stepN_add, ha, Option.bind_some, hb], hS, hS'⟩

private theorem stuck_self {z : σ × Node} (h : D.step root z = none) (h' : z.2 ≠ .done []) :
    Stuck D root z :=
  ⟨0, z, rfl, h, h'⟩

private theorem reaches_pop_one (rs : List Record) (y : σ) (ℓ : ℕ) :
    Reaches D root (y, .pop rs ℓ 1) (y, .done rs) := by
  induction ℓ with
  | zero => exact Reaches.head (by simp [step]) (Reaches.refl _)
  | succ ℓ ih => exact Reaches.head (by simp [step]) ih

/-- A record is forgotten digit by digit, and then the row is done. -/
private theorem reaches_pop (rs : List Record) (y : σ) (ℓ n : ℕ) (hn : 0 < n) :
    Reaches D root (y, .pop rs ℓ n) (y, .done rs) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h2 : 2 ≤ n
    · exact Reaches.head (by simp [step, h2]) (ih (n / 2) (by omega) (by omega))
    · obtain rfl : n = 1 := by omega
      exact reaches_pop_one rs y ℓ

private theorem Stuck.head {z z' : σ × Node} (h : D.step root z = some z')
    (h' : Stuck D root z') : Stuck D root z :=
  (Reaches.head h (Reaches.refl _)).stuck h'

/-- Closing a record: if the run from `z₀` yields the endpoint `v` of the move or the child row at
a node `k₁` that the record closes, then the run from `z` ends the row at the endpoint of the line,
or stops short of the sink if there is none. -/
private theorem close_cases {rs : List Record} {c : ρ} {r : Record} {l : DescentLine ρ σ}
    (hc : D.row root rs = some c) (hl : D.line c r.code r.term = some l) {z z₀ : σ × Node}
    {v : Option σ} {k₁ : Node} (hst : D.step root z = some z₀) (hk₁ : k₁ ≠ .done [])
    (hk : ∀ y, D.step root (y, k₁) = D.close root rs r y)
    (hr : ∀ y, v = some y → Reaches D root z₀ (y, k₁)) (hn : v = none → Stuck D root z₀) :
    (∀ y, ((v.bind l.post).filter l.fits) = some y → Reaches D root z (y, .done rs)) ∧
    ((v.bind l.post).filter l.fits = none → Stuck D root z) := by
  have hla : D.lineAt root rs r.code r.term = some l := lineAt_eq_some.mpr ⟨c, hc, hl⟩
  rcases v with _ | y'
  · exact ⟨fun y h => by simp at h, fun _ => Stuck.head hst (hn rfl)⟩
  simp only [Option.bind_some]
  refine ⟨fun y h => Reaches.head hst ((hr y' rfl).trans (Reaches.head ?_
    (reaches_pop rs y r.code r.pack (by simp [Record.pack])))), fun h => Stuck.head hst
    ((hr y' rfl).stuck (stuck_self ?_ hk₁))⟩ <;> simp [hk, close, hla, h]

variable {val : ρ → σ → ℕ → ℕ → Option σ} (hs : D.Solves root val)
  {rank : ρ → ℕ}
  (hrank : ∀ {c c' : ρ} {ℓ e q : ℕ} {l : DescentLine ρ σ}, D.line c ℓ e = some l →
    l.child = some (c', q) → rank c' < rank c)
  (hroute : ∀ {c : ρ} {x : σ} {ℓ o o' : ℕ}, D.route c x ℓ o = some (.inl o') →
    ℓ + 1 < D.groups c)
include hs hrank hroute

/-- **The forward run of a row computes its values**: from the number `o` after the group code
`ℓ`, the run reaches the end of the row at the value, or ends without a successor short of the
sink if there is no value. -/
private theorem runs_walk (c : ρ) :
    ∀ {rs : List Record}, D.row root rs = some c → ∀ (x : σ) (ℓ o : ℕ),
      (∀ y, val c x ℓ o = some y → Reaches D root (x, .walk rs ℓ o) (y, .done rs)) ∧
      (val c x ℓ o = none → Stuck D root (x, .walk rs ℓ o)) := by
  induction hc : rank c using Nat.strong_induction_on generalizing c with
  | _ k ihk =>
  subst hc
  intro rs hrow
  -- The run from a chosen term reaches the end of the row at the endpoint of the term.
  have hchosen (x : σ) (ℓ e : ℕ) :
      (∀ y, D.termVal val c ℓ e x = some y → Reaches D root (x, .chosen rs ℓ e) (y, .done rs)) ∧
      (D.termVal val c ℓ e x = none → Stuck D root (x, .chosen rs ℓ e)) := by
    have hla : D.lineAt root rs ℓ e = D.line c ℓ e := by simp [lineAt, hrow]
    rcases hl : D.line c ℓ e with _ | l
    · refine ⟨fun y h => by simp [termVal, DescentLine.endpoint, hl] at h,
        fun _ => stuck_self ?_ (by simp)⟩
      simp [step, hla, hl]
    rcases hu : l.move.up l.port x with _ | ⟨t, x'⟩
    · refine ⟨fun y h => by simp [termVal, DescentLine.endpoint, hl, hu] at h,
        fun _ => stuck_self ?_ (by simp)⟩
      simp [step, hla, hl, hu]
    rcases hch : l.child with _ | ⟨c', q⟩
    · have hst : D.step root (x, .chosen rs ℓ e) = some (x', .arrived rs ⟨ℓ, e, t⟩) := by
        simp [step, hla, hl, hu, hch]
      have hval : D.termVal val c ℓ e x = ((some x').bind l.post).filter l.fits := by
        simp [termVal, DescentLine.endpoint, hl, hu, hch]
      exact hval ▸ close_cases (k₁ := .arrived rs _) hrow hl hst (by simp) (fun _ => rfl)
        (fun y h => by cases h; exact Reaches.refl _) (by simp)
    · have hst : D.step root (x, .chosen rs ℓ e) = some (x', .walk (⟨ℓ, e, t⟩ :: rs) 0 q) := by
        simp [step, hla, hl, hu, hch]
      have hrow' : D.row root (⟨ℓ, e, t⟩ :: rs) = some c' :=
        row_cons_eq_some.mpr ⟨l, by simpa [hla] using hl, q, hch⟩
      have ih := ihk (rank c') (hrank hl hch) c' rfl hrow' x' 0 q
      have hval : D.termVal val c ℓ e x = ((val c' x' 0 q).bind l.post).filter l.fits := by
        simp [termVal, DescentLine.endpoint, hl, hu, hch]
      exact hval ▸ close_cases (k₁ := .done (_ :: rs)) hrow hl hst (by simp) (fun _ => rfl)
        ih.1 ih.2
  intro x ℓ
  induction hm : D.groups c - ℓ using Nat.strong_induction_on generalizing ℓ with
  | _ m ihm =>
  subst hm
  intro o
  rw [hs.eq x ℓ o hrow]
  rcases hr : D.route c x ℓ o with _ | (o' | e)
  · refine ⟨fun y h => by simp at h, fun _ => stuck_self ?_ (by simp)⟩
    simp [step, hrow, hr]
  · have hst : D.step root (x, .walk rs ℓ o) = some (x, .walk rs (ℓ + 1) o') := by
      simp [step, hrow, hr]
    have hlt := hroute hr
    have ih := ihm _ (by omega) (ℓ + 1) rfl o'
    simp only [Option.bind_some, Sum.elim_inl]
    exact ⟨fun y h => Reaches.head hst (ih.1 y h), fun h => Stuck.head hst (ih.2 h)⟩
  · have hst : D.step root (x, .walk rs ℓ o) = some (x, .chosen rs ℓ e) := by
      simp [step, hrow, hr]
    simp only [Option.bind_some, Sum.elim_inr]
    exact ⟨fun y h => Reaches.head hst ((hchosen x ℓ e).1 y h),
      fun h => Stuck.head hst ((hchosen x ℓ e).2 h)⟩

/-- **The run from a port of the root row reaches the sink at `y`** exactly when the port passes
the test of the root at the cursor and the value of the root row at the port is `y`. -/
theorem reaches_done_iff {x y : σ} {i : ℕ} :
    (∃ n, (D.tour root).stepN n (x, .start i) = some (y, .done [])) ↔
      D.admits x i = true ∧ val root x 0 i = some y := by
  have hend : (D.tour root).step (y, .done []) = none := rfl
  have hw := runs_walk hs hrank hroute root (rs := []) rfl x 0 i
  constructor
  · rintro ⟨n, hn⟩
    by_cases ha : D.admits x i = true
    · have hst : D.step root (x, .start i) = some (x, .walk [] 0 i) := by simp [step, ha]
      refine ⟨ha, ?_⟩
      rcases hval : val root x 0 i with _ | y'
      · obtain ⟨a, S, ha', hS, hS'⟩ := Stuck.head hst (hw.2 hval)
        exact (hS' (by rw [Tour.stepN_end_unique ha' hS hn hend])).elim
      · obtain ⟨a, ha'⟩ := Reaches.head hst (hw.1 y' hval)
        have := Tour.stepN_end_unique ha' rfl hn hend
        simp only [Prod.mk.injEq] at this
        rw [this.1]
    · have hst : (D.tour root).step (x, .start i) = none := by simp [tour, step, ha]
      have := Tour.stepN_end_unique (t := D.tour root) (a := 0) rfl hst hn hend
      simp at this
  · rintro ⟨ha, hval⟩
    have hst : D.step root (x, .start i) = some (x, .walk [] 0 i) := by simp [step, ha]
    exact Reaches.head hst (hw.1 y hval)

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
