/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Names

/-!
# Rank-inductive construction of safe, fixed, promised decorations

Defines when a vertex earns a ticket across every finite model in a radius block
(`Decoration.Earn`), when a decoration's ticket slots fulfill all earnable legs
(`Decoration.Promised`), and agreement of two decorations strictly below a given board rank
(`Decoration.Below`). Constructs by well-founded recursion on board rank a decoration `A` that is
simultaneously `Safe`, `Fixed`, and `Promised` everywhere (`Decoration.exists_decoration`).

## Main definitions

* `Decoration.Earn`: vertex `g` wants ticket `a` in every finite `NodeName u` model agreeing with
  `A.active s` over all radii `s` in a given phase block `bin`.
* `Decoration.Promised`: whenever some `!(u.side a)`-leg from `i` earns ticket `a`, the chosen
  slot `(A i).slot a r` is live and also earns `a`.
* `Decoration.Below`: equality of two decorations at every vertex of rank strictly below `k`.

## Main results

* `Decoration.exists_decoration`: every leg-augmented board `L : Legs u X` with valid dials `v`
  admits a `Safe`, `Fixed`, and everywhere `Promised` decoration.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Decoration` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

open Classical in
/-- Well-founded choice principle on a `ℕ`-ranked type: if a local choice at `i` determines
`prop b i` purely from values at strictly lower ranks, there exists a global assignment satisfying
`prop` everywhere. -/
private theorem choose_by_rank {X : Type*} {Y : X → Type*} (rank : X → ℕ) (init : ∀ i, Y i)
    (prop : (∀ i, Y i) → X → Prop)
    (step : ∀ i (a : ∀ i, Y i), ∃ y : Y i, ∀ b, (∀ j, rank j < rank i → a j = b j) → b i = y →
      prop b i) :
    ∃ b, ∀ i, prop b i := by
  choose take ht using step
  let F i (a : ∀ j, rank j < rank i → Y j) :=
    take i fun j => if h : rank j < rank i then a j h else init j
  exact ⟨(measure rank).wf.fix F, fun i =>
    ht i _ _ (fun _ h => by simp [h]) ((measure rank).wf.fix_eq F i)⟩

namespace Legs.Decoration

open Naming

variable {u : Dials} {X : Type*} {L : Legs u X} (A : L.Decoration) (v : u.Valid)

open Classical in
/-- Vertex `g` earns ticket `a` in block `bin` if, for every radius `s` in block `bin` and every
finite network `Q` agreeing with `A.active s` up to phase `u.phase a` and radius `window u` at `g`,
`Q.want v a (A.name s g)` holds. -/
def Earn (a : u.Ticket) (bin : ℕ) (g : X) :=
  ∀ s : Radii u, block u (u.phase a) s = bin → ∀ Q : Network u (NodeName u),
    (A.active s).Agree Q (A.name s) (u.phase a) (Network.window u) g → Q.want v a (A.name s g)

open Classical in
/-- Decoration `A` is promised at `i` if, whenever any `!(u.side a)`-leg `j` from `i` has
`L.w.step j (u.side a)` earning `a` in `r`'s block, the chosen slot `(A i).slot a r` is live and
its `u.side a`-step also earns `a`. -/
def Promised (i : X) := ∀ a (r : Radii u) j, L.along i (!(u.side a)) j →
  A.Earn v a (block u (u.phase a) r) (L.w.step j (u.side a)) →
  L.w.live ((A i).slot a r) ∧
    A.Earn v a (block u (u.phase a) r) (L.w.step ((A i).slot a r) (u.side a))

open Classical in
/-- Decorations `A` and `B` agree on every vertex of board rank strictly below `k`. -/
def Below (A B : L.Decoration) (k : ℕ) := ∀ i, L.w.rank i < k → A i = B i

variable {A} {B : L.Decoration} {k : ℕ} {i : X}

open Classical in
/-- If `A.fan` and `B.fan` agree on a `A.fan`-closed predicate `P`, then their radius-`n` balls
coincide at every vertex satisfying `P`. -/
private theorem ball_eq {P : X → Prop} (hc : ∀ i, P i → ∀ a, P (A.fan i a))
    (he : ∀ i, P i → ∀ a, A.fan i a = B.fan i a) (n : ℕ) (hi : P i) :
    A.fan.ball n i = B.fan.ball n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [Edges.ball, ← he _ hi, fun a => ih (hc _ hi a)]

open Classical in
/-- Equal slot functions at `i` yield equal `fan` transitions out of `i`. -/
private theorem fan_eq (h : (A i).slot = (B i).slot) (a : Label u) : A.fan i a = B.fan i a := by
  cases a <;> simp [fan, h]

namespace Below

variable (h : A.Below B k) (hi : L.w.rank i < k)
include h hi

open Classical in
/-- Decorations agreeing below rank `k` produce identical `NodeData` at every vertex of rank
`< k`. -/
private theorem data : A.data i = B.data i :=
  let _ : DecidableEq (Symbol u) := fun _ _ => propDecidable _
  Prod.ext rfl <| Prod.ext rfl <| funext fun n =>
    (Finset.image_congr fun _ hj => congrArg Node.symbol
      (h _ ((A.fan.decreasing _ A.decrease _ _ _ hj).trans_lt hi))).trans <|
    congrArg (·.image B.symbol) <| ball_eq (P := fun j => L.w.rank j < k)
      (fun _ hj a => (A.decrease _ a).trans_lt hj)
      (fun _ hj => fan_eq (congrArg Node.slot (h _ hj))) n hi

open Classical in
/-- Decorations agreeing below rank `k` produce identical depth-`n` views at every vertex of rank
`< k`. -/
private theorem view (n : ℕ) : A.fan.view A.data n i = B.fan.view B.data n i := by
  induction n generalizing i with
  | zero => exact h.data hi
  | succ n ih =>
    simp only [Edges.view]
    exact Prod.ext (ih hi) <| funext fun a =>
      (ih ((A.decrease _ a).trans_lt hi)).trans (congrArg _ (fan_eq (congrArg (·.slot) (h _ hi)) a))

open Classical in
/-- Decorations agreeing below rank `k` assign identical radius-`r` names to every vertex of
rank `< k`. -/
private theorem name (r : Radii u) : A.name r i = B.name r i :=
  congrArg (Sigma.mk r) (h.view hi r.val)

open Classical in
/-- Decorations agreeing below rank `k` have equivalent radius-`n` local agreement with any
model `Q` at every vertex of rank `< k`. -/
private theorem agree (r : Radii u) (Q : Network u (NodeName u)) (p n : ℕ) :
    (A.active r).Agree Q (A.name r) p n i ↔ (B.active r).Agree Q (B.name r) p n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hw (C : L.Decoration) : (C.active r).w = L.w := rfl
    simp only [Network.Agree, hw, h.name hi r]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr
      (forall₂_congr fun d hl => by
        rw [h.name ((L.w.decrease i hl d).trans hi), ih ((L.w.decrease i hl d).trans hi)])
      (forall₂_congr fun t _ => by
        have s : L.w.rank ((A.active r).slot t i) < k := (A.decrease i (.inr (t, r))).trans_lt hi
        rw [show (B.active r).slot t i = (A.active r).slot t i from
          congrArg (·.slot t r) (h _ hi).symm, h.name s, ih s])

open Classical in
/-- Decorations agreeing below rank `k` have the same `Earn` predicate at every vertex of rank
`< k`. -/
private theorem earn (a : u.Ticket) (bin : ℕ) : A.Earn v a bin i ↔ B.Earn v a bin i := by
  simp only [Earn, h.agree hi, h.name hi]

end Below

variable (A)

open Classical in
/-- Vertex `j` is a candidate slot for `i`, ticket `a`, and block `bin` if `L.along i (!(u.side a))
j` and `L.w.step j (u.side a)` earns `a` in block `bin`. -/
private def candidate (i : X) (a : u.Ticket) (bin : ℕ) (j : X) :=
  L.along i (!(u.side a)) j ∧ A.Earn v a bin (L.w.step j (u.side a))

open Classical in
/-- Canonical choice of a candidate slot for `(i, a, bin)`, defaulting to `i` if none exists. -/
private def pick (i : X) (a : u.Ticket) (bin : ℕ) := if h : ∃ j,
    A.candidate v i a bin j then h.choose else i

open Classical in
/-- Planned `L.Node i` built from lower-rank decoration `A` by picking slots per phase block
and assigning symbol `sym`. -/
private def plan (i : X) (sym : Symbol u) : L.Node i where
  slot a r := A.pick v i a (block u (u.phase a) r)
  valid a r := by
    unfold pick
    split
    · rename_i h
      exact .inr h.choose_spec.1
    · exact .inl rfl
  symbol := sym

open Classical in
/-- Any decoration `B` matching `A` below `L.w.rank i` and equal to `A.plan v i sym` at `i`
satisfies `Promised` at `i`. -/
private theorem promised (h : A.Below B (L.w.rank i)) (sym : Symbol u) (hi : B i = A.plan v i sym) :
    B.Promised v i := fun a r j hj he => by
  have low {j} (hj : L.along i (!(u.side a)) j) : L.w.rank (L.w.step j (u.side a)) < L.w.rank i :=
    let ⟨_, _, hl, _, _, he⟩ := L.info _ _ _ hj
    (L.w.decrease _ hl _).trans_le (he.elim (fun h => h ▸ le_rfl) le_of_lt)
  have ex : ∃ j, A.candidate v i a (block u (u.phase a) r) j :=
    ⟨j, hj, (h.earn v (low hj) a _).mpr he⟩
  obtain ⟨hj, he⟩ := ex.choose_spec
  rw [(congrArg (·.slot a r) hi).trans (dite_eq_left ex)]
  exact ⟨(L.info _ _ _ hj).2.2.1, (h.earn v (low hj) a _).mp he⟩

open Classical in
/-- Every leg-augmented board `L` with valid dials `v` admits a decoration `A` that is `Safe`,
`Fixed`, and `Promised` at every vertex. -/
theorem exists_decoration (L : Legs u X) (v : u.Valid) :
    ∃ A : L.Decoration, A.Safe ∧ A.Fixed ∧ ∀ i, A.Promised v i := by
  obtain ⟨B, hB⟩ := choose_by_rank L.w.rank L.empty (fun (B : L.Decoration) i =>
    (∀ j ∈ B.fan.ball (M u + 1) i, L.w.rank j < L.w.rank i → B.symbol i ≠ B.symbol j) ∧
    (∀ a (r s : Radii u), block u (u.phase a) r = block u (u.phase a) s →
      (B i).slot a r = (B i).slot a s) ∧ B.Promised v i) fun i A => by
    let trial : L.Decoration := Function.update A i (plan A v i 0)
    obtain ⟨sym, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := (trial.fan.ball (M u + 1) i).image trial.symbol) (t := Finset.univ) (by
        simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans (trial.fan.card (M u + 1) i)))
    refine ⟨plan A v i sym, fun B h hi => ⟨fun j hj hr he => ?_,
      fun _ _ _ he => by simp [hi, plan, he], promised A v h sym hi⟩⟩
    have lower {j} (hh : L.w.rank j < L.w.rank i) : B j = trial j := by
      simp [trial, show j ≠ i from fun e => hh.ne (e ▸ rfl), h _ hh]
    exact hs <| Finset.mem_image.mpr ⟨j, ball_eq (P := fun j => j = i ∨ L.w.rank j < L.w.rank i)
      (fun | _, .inl rfl, _ => (Classical.em _).imp_right (fall B _ _)
           | _, .inr hj, _ => .inr ((decrease B _ _).trans_lt hj))
      (fun | _, .inl rfl => fan_eq (by simp [hi, trial, plan])
           | _, .inr hj => fan_eq (congrArg Node.slot (lower hj))) _ (.inl rfl) ▸ hj,
      by simpa [symbol, hi, plan, lower hr] using he.symm⟩
  exact ⟨B, fun i => (hB i).1, fun i => (hB i).2.1, fun i => (hB i).2.2⟩

end Legs.Decoration
end Cslib.Polyhedra.Hirsch.Layer.Board
