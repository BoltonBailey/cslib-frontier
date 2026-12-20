/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Hamiltonian cycles of exactly-one formulas

The graph of [OpenAI, proof of Lemma 3.4][OpenAI2026HamiltonianPermanent] for a weighted
exactly-one formula, laid out on paths (`Cslib.Circuits.SparseCompleteness.Spec`). Each variable
has a bidirectional path, traversed forward when the variable is true, and the paths are joined in
cyclic order by connectors that reach either end of the next path. Each edge of a path between
two inner vertices carries an item:

* an occurrence of a literal of clause `c` (a *gap*): of the two arcs across the edge only the one
  against the direction in which the literal holds is kept, and the other is replaced by a detour
  through the vertex of clause `c`, which all occurrences of `c` share;
* a weight: an ordinary edge whose forward arc carries the weight.

Every arc has weight `1` except the forward arcs of weights, and missing arcs have weight `0`
(`Cslib.Circuits.SparseCompleteness.Spec.matrix`).

A satisfying assignment, with exactly one true literal per clause, determines a Hamiltonian cycle
that visits each clause from its true occurrence, with the product of the weights of the true
variables as weight. Conversely, as in the paper, an inner vertex has two neighbours and no
Hamiltonian cycle through at least three vertices returns along an arc, so it passes every inner
vertex in one direction; across an item the direction is kept; and a clause vertex is visited once,
from the one occurrence whose literal holds. So the Hamiltonian cycle sum of the graph is the value
of the formula (`Cslib.Circuits.SparseCompleteness.Spec.hamiltonianCycleSum_matrix`).

The paper also bounds the degrees by three, splitting long clauses with running sums. The
Hamiltonian cycle sum does not need it, and it is not done here; it remains open under #8623.
Each path has three vertices per item and three more, so the graph has `∑ (3 items + 3) + k + n`
vertices (`Cslib.Circuits.SparseCompleteness.Spec.card_vtx`).

## Main definitions

* `Cslib.Circuits.SparseCompleteness.Spec`: a weighted exactly-one formula laid out on paths; its
  satisfying assignments and value.
* `Cslib.Circuits.SparseCompleteness.Spec.Adj`, `Cslib.Circuits.SparseCompleteness.Spec.matrix`,
  `Cslib.Circuits.SparseCompleteness.Spec.arcLabel`: the graph and its weights.

## Main results

* `Cslib.Circuits.SparseCompleteness.Spec.hamiltonianCycleSum_matrix`: the Hamiltonian cycle sum is
  the value.
* `Cslib.Circuits.SparseCompleteness.Spec.arcLabel_eq_inl`: a weight labels only the forward arc of
  its item.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 3.4 and its
  proof][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.SparseCompleteness

open Equiv Finset

/-- What one edge of a variable's path carries: an occurrence, in clause `c`, of the literal that
holds when the variable equals `p`, or the weight `j`. -/
inductive Item (k W : ℕ) where
  | gap (c : Fin k) (p : Bool)
  | weight (j : Fin W)
  deriving DecidableEq

/-- A *weighted exactly-one formula laid out on paths*: `n` variables, `k` clauses, `W` weights,
and for each variable `x` a sequence of `items x` items along its path. -/
structure Spec where
  /-- The number of variables. -/
  n : ℕ
  /-- The number of clauses. -/
  k : ℕ
  /-- The number of weights. -/
  W : ℕ
  /-- The number of items on the path of each variable. -/
  items : Fin n → ℕ
  /-- The items along the path of each variable. -/
  item : (x : Fin n) → Fin (items x) → Item k W

/-- The vertices of one path with `m` items: a start, an inner vertex before each item and after
the last, the two ends of each item, and a stop. -/
inductive PV (m : ℕ) where
  | start
  | inner (t : Fin (m + 1))
  | left (t : Fin m)
  | right (t : Fin m)
  | stop
  deriving DecidableEq

namespace PV

/-- The vertices of a path, as a sum type. -/
@[expose] def equiv (m : ℕ) : PV m ≃ Unit ⊕ Fin (m + 1) ⊕ Fin m ⊕ Fin m ⊕ Unit where
  toFun
    | .start => .inl ()
    | .inner t => .inr (.inl t)
    | .left t => .inr (.inr (.inl t))
    | .right t => .inr (.inr (.inr (.inl t)))
    | .stop => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl _ => .start
    | .inr (.inl t) => .inner t
    | .inr (.inr (.inl t)) => .left t
    | .inr (.inr (.inr (.inl t))) => .right t
    | .inr (.inr (.inr (.inr _))) => .stop
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | t | t | t | _ <;> rfl

instance (m : ℕ) : Fintype (PV m) := Fintype.ofEquiv _ (equiv m).symm

/-- A path with `m` items has `3 m + 3` vertices. -/
private theorem card (m : ℕ) : Fintype.card (PV m) = 3 * m + 3 := by
  rw [Fintype.card_congr (equiv m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

end PV

namespace Spec

variable (S : Spec)

/-- The vertices of the graph: the paths of the variables, a vertex for each clause, and a
connector after each path. -/
inductive Vtx where
  | path (x : Fin S.n) (v : PV (S.items x))
  | clause (c : Fin S.k)
  | conn (x : Fin S.n)
  deriving DecidableEq

/-- The vertices, as a sum type. -/
@[expose] def vtxEquiv : S.Vtx ≃ (Σ x, PV (S.items x)) ⊕ Fin S.k ⊕ Fin S.n where
  toFun
    | .path x v => .inl ⟨x, v⟩
    | .clause c => .inr (.inl c)
    | .conn x => .inr (.inr x)
  invFun
    | .inl ⟨x, v⟩ => .path x v
    | .inr (.inl c) => .clause c
    | .inr (.inr x) => .conn x
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨x, v⟩ | c | x <;> rfl

instance : Fintype S.Vtx := Fintype.ofEquiv _ S.vtxEquiv.symm

/-- The graph has `∑ (3 items + 3) + k + n` vertices. -/
theorem card_vtx : Fintype.card S.Vtx = ∑ x, (3 * S.items x + 3) + S.k + S.n := by
  rw [Fintype.card_congr S.vtxEquiv]
  simp only [Fintype.card_sum, Fintype.card_sigma, PV.card, Fintype.card_fin]
  omega

/-- The occurrences: the items of all paths. -/
abbrev Occ := Σ x, Fin (S.items x)

/-- The occurrence `o` is in clause `c` and its literal holds under `z`. -/
@[expose] def TrueIn (z : Fin S.n → Bool) (c : Fin S.k) (o : S.Occ) : Prop :=
  S.item o.1 o.2 = .gap c (z o.1)

instance (z : Fin S.n → Bool) (c : Fin S.k) : DecidablePred (S.TrueIn z c) :=
  fun o => inferInstanceAs (Decidable (S.item o.1 o.2 = .gap c (z o.1)))

/-- `z` *satisfies* the formula: each clause has exactly one occurrence whose literal holds. -/
@[expose] def Sat (z : Fin S.n → Bool) : Prop :=
  ∀ c, (univ.filter (S.TrueIn z c)).card = 1

/-- The factor of an item: its weight if it is a weight and the variable is true. -/
@[expose] def factor {R : Type*} [One R] (w : Fin S.W → R) (z : Fin S.n → Bool) (x : Fin S.n)
    (t : Fin (S.items x)) : R :=
  match S.item x t with
  | .weight j => if z x then w j else 1
  | .gap _ _ => 1

open Classical in
/-- The *value* of the formula: the sum over the satisfying assignments of the product of the
factors. -/
@[expose] noncomputable def value {R : Type*} [CommSemiring R] (w : Fin S.W → R) : R :=
  ∑ z with S.Sat z, ∏ x, ∏ t, S.factor w z x t

/-! ### The arcs -/

variable {S}

/-- The arcs of the graph. A path is traversed forward when its variable is true. An item `gap c p`
on the edge from `left t` to `right t` has its literal hold in the direction from `u` to `v`, where
`u = left t, v = right t` if `p` and the reverse otherwise: the arc `v → u` is kept, and `u → v` is
replaced by `u → c → v`. A weight item is an ordinary edge. Connector `x` joins either end of path
`x` to either end of the next path. -/
@[expose] def Adj : S.Vtx → S.Vtx → Prop
  | .path x .start, b => b = .path x (.inner 0) ∨ b = .conn x
  | .path x .stop, b => b = .path x (.inner (Fin.last _)) ∨ b = .conn x
  | .path x (.inner t), b =>
      (∃ s, t = Fin.succ s ∧ b = .path x (.right s)) ∨ (t = 0 ∧ b = .path x .start) ∨
      (∃ s, t = Fin.castSucc s ∧ b = .path x (.left s)) ∨
      (t = Fin.last _ ∧ b = .path x .stop)
  | .path x (.left t), b =>
      b = .path x (.inner t.castSucc) ∨
      match S.item x t with
      | .gap c p => b = if p then .clause c else .path x (.right t)
      | .weight _ => b = .path x (.right t)
  | .path x (.right t), b =>
      b = .path x (.inner t.succ) ∨
      match S.item x t with
      | .gap c p => b = if p then .path x (.left t) else .clause c
      | .weight _ => b = .path x (.left t)
  | .clause c, b =>
      ∃ o : S.Occ, ∃ p, S.item o.1 o.2 = .gap c p ∧
        b = .path o.1 (if p then .right o.2 else .left o.2)
  | .conn x, b => b = .path (finRotate _ x) .start ∨ b = .path (finRotate _ x) .stop

/-! ### The cycle of a satisfying assignment -/

/-- The successor of each vertex on the cycle of `z`. -/
private noncomputable def next (z : Fin S.n → Bool) : S.Vtx → S.Vtx
  | .path x .start => if z x then .path x (.inner 0) else .conn x
  | .path x .stop => if z x then .conn x else .path x (.inner (Fin.last _))
  | .path x (.inner t) =>
      if z x then Fin.lastCases (.path x .stop) (fun s => .path x (.left s)) t
      else Fin.cases (.path x .start) (fun s => .path x (.right s)) t
  | .path x (.left t) =>
      if z x then
        match S.item x t with
        | .gap c p => if p then .clause c else .path x (.right t)
        | .weight _ => .path x (.right t)
      else .path x (.inner t.castSucc)
  | .path x (.right t) =>
      if z x then .path x (.inner t.succ)
      else
        match S.item x t with
        | .gap c p => if p then .path x (.left t) else .clause c
        | .weight _ => .path x (.left t)
  | .clause c =>
      open Classical in
      if h : ∃ o, S.TrueIn z c o then
        .path h.choose.1 (if z h.choose.1 then .right h.choose.2 else .left h.choose.2)
      else .clause c
  | .conn x =>
      .path (finRotate _ x) (if z (finRotate _ x) then .start else .stop)

/-- The predecessor of each vertex on the cycle of `z`. -/
private noncomputable def prev (z : Fin S.n → Bool) : S.Vtx → S.Vtx
  | .path x .start => if z x then .conn ((finRotate _).symm x) else .path x (.inner 0)
  | .path x .stop => if z x then .path x (.inner (Fin.last _)) else .conn ((finRotate _).symm x)
  | .path x (.inner t) =>
      if z x then Fin.cases (.path x .start) (fun s => .path x (.right s)) t
      else Fin.lastCases (.path x .stop) (fun s => .path x (.left s)) t
  | .path x (.left t) =>
      if z x then .path x (.inner t.castSucc)
      else
        match S.item x t with
        | .gap c p => if p then .path x (.right t) else .clause c
        | .weight _ => .path x (.right t)
  | .path x (.right t) =>
      if z x then
        match S.item x t with
        | .gap c p => if p then .clause c else .path x (.left t)
        | .weight _ => .path x (.left t)
      else .path x (.inner t.succ)
  | .clause c =>
      open Classical in
      if h : ∃ o, S.TrueIn z c o then
        .path h.choose.1 (if z h.choose.1 then .left h.choose.2 else .right h.choose.2)
      else .clause c
  | .conn x => .path x (if z x then .stop else .start)

/-! ### The cycle is a permutation -/

variable {z : Fin S.n → Bool}

/-- Under a satisfying assignment, each clause has only one occurrence whose literal holds. -/
private theorem trueIn_unique (hz : S.Sat z) {c : Fin S.k} {o o' : S.Occ} (h : S.TrueIn z c o)
    (h' : S.TrueIn z c o') : o = o' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hz c)
  have h1 : o ∈ univ.filter (S.TrueIn z c) := by simpa using h
  have h2 : o' ∈ univ.filter (S.TrueIn z c) := by simpa using h'
  rw [ha, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

private theorem choose_eq (hz : S.Sat z) {c : Fin S.k} {o : S.Occ} (h : S.TrueIn z c o) :
    (⟨o, h⟩ : ∃ o, S.TrueIn z c o).choose = o :=
  trueIn_unique hz (⟨o, h⟩ : ∃ o, S.TrueIn z c o).choose_spec h

/-- The successor of a clause is the `v` end of its true occurrence. -/
private theorem next_clause (hz : S.Sat z) {c : Fin S.k} {x : Fin S.n} {t : Fin (S.items x)}
    (h : S.TrueIn z c ⟨x, t⟩) :
    next z (.clause c) = .path x (if z x then .right t else .left t) := by
  classical
  have he : ∃ o, S.TrueIn z c o := ⟨_, h⟩
  have hc : he.choose = ⟨x, t⟩ := choose_eq hz h
  simp only [next]
  rw [dite_eq_left_of_eq_true (eq_true he), hc]

/-- The predecessor of a clause is the `u` end of its true occurrence. -/
private theorem prev_clause (hz : S.Sat z) {c : Fin S.k} {x : Fin S.n} {t : Fin (S.items x)}
    (h : S.TrueIn z c ⟨x, t⟩) :
    prev z (.clause c) = .path x (if z x then .left t else .right t) := by
  classical
  have he : ∃ o, S.TrueIn z c o := ⟨_, h⟩
  have hc : he.choose = ⟨x, t⟩ := choose_eq hz h
  simp only [prev]
  rw [dite_eq_left_of_eq_true (eq_true he), hc]

private theorem prev_next (hz : S.Sat z) (w : S.Vtx) : prev z (next z w) = w := by
  rcases w with ⟨x, v⟩ | c | x
  · rcases v with _ | t | t | t | _
    · cases hx : z x <;> simp [next, prev, hx]
    · cases hx : z x
      · induction t using Fin.cases <;> simp [next, prev, hx]
      · induction t using Fin.lastCases <;> simp [next, prev, hx]
    · cases hx : z x
      · simp [next, prev, hx]
      · rcases hi : S.item x t with ⟨c, _ | _⟩ | j
        · simp [next, prev, hx, hi]
        · simp only [next, hx, hi, ite_true]
          rw [prev_clause hz (x := x) (t := t) (by simp [TrueIn, hi, hx])]
          simp [hx]
        · simp [next, prev, hx, hi]
    · cases hx : z x
      · rcases hi : S.item x t with ⟨c, _ | _⟩ | j
        · simp only [next, hx, hi, Bool.false_eq_true, ite_false]
          rw [prev_clause hz (x := x) (t := t) (by simp [TrueIn, hi, hx])]
          simp [hx]
        · simp [next, prev, hx, hi]
        · simp [next, prev, hx, hi]
      · simp [next, prev, hx]
    · cases hx : z x <;> simp [next, prev, hx]
  · classical
    by_cases he : ∃ o, S.TrueIn z c o
    · obtain ⟨⟨x, t⟩, h⟩ := he
      rw [next_clause hz h]
      have hi : S.item x t = .gap c (z x) := h
      cases hx : z x
      · simp [prev, hx, show S.item x t = .gap c false by rw [hi, hx]]
      · simp [prev, hx, show S.item x t = .gap c true by rw [hi, hx]]
    · simp [next, prev, he]
  · cases hx : z (finRotate _ x) <;>
      simp only [next, prev, hx, Bool.false_eq_true, ite_true, ite_false, Equiv.symm_apply_apply]

private theorem next_prev (hz : S.Sat z) (w : S.Vtx) : next z (prev z w) = w := by
  rcases w with ⟨x, v⟩ | c | x
  · rcases v with _ | t | t | t | _
    · cases hx : z x
      · simp [next, prev, hx]
      · simp only [prev, hx, ite_true, next]
        rw [Equiv.apply_symm_apply, hx]
        rfl
    · cases hx : z x
      · induction t using Fin.lastCases <;> simp [next, prev, hx]
      · induction t using Fin.cases <;> simp [next, prev, hx]
    · cases hx : z x
      · rcases hi : S.item x t with ⟨c, _ | _⟩ | j
        · simp only [prev, hx, hi, Bool.false_eq_true, ite_false]
          rw [next_clause hz (x := x) (t := t) (by simp [TrueIn, hi, hx])]
          simp [hx]
        · simp [next, prev, hx, hi]
        · simp [next, prev, hx, hi]
      · simp [next, prev, hx]
    · cases hx : z x
      · simp [next, prev, hx]
      · rcases hi : S.item x t with ⟨c, _ | _⟩ | j
        · simp [next, prev, hx, hi]
        · simp only [prev, hx, hi, ite_true]
          rw [next_clause hz (x := x) (t := t) (by simp [TrueIn, hi, hx])]
          simp [hx]
        · simp [next, prev, hx, hi]
    · cases hx : z x
      · simp only [prev, hx, Bool.false_eq_true, ite_false, next]
        rw [Equiv.apply_symm_apply, hx]
        rfl
      · simp [next, prev, hx]
  · classical
    by_cases he : ∃ o, S.TrueIn z c o
    · obtain ⟨⟨x, t⟩, h⟩ := he
      rw [prev_clause hz h]
      have hi : S.item x t = .gap c (z x) := h
      cases hx : z x
      · simp [next, hx, show S.item x t = .gap c false by rw [hi, hx]]
      · simp [next, hx, show S.item x t = .gap c true by rw [hi, hx]]
    · simp [next, prev, he]
  · cases hx : z x <;> simp only [next, prev, hx, Bool.false_eq_true, ite_true, ite_false]

/-- The cycle of a satisfying assignment, as a permutation of the vertices. -/
private noncomputable def cyc (hz : S.Sat z) : Perm S.Vtx where
  toFun := next z
  invFun := prev z
  left_inv := prev_next hz
  right_inv := next_prev hz

@[simp] private theorem cyc_apply (hz : S.Sat z) (w : S.Vtx) : cyc hz w = next z w :=
  rfl

/-- Under a satisfying assignment every clause has an occurrence whose literal holds. -/
private theorem exists_trueIn (hz : S.Sat z) (c : Fin S.k) : ∃ o, S.TrueIn z c o := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hz c)
  exact ⟨a, by simpa using (Finset.ext_iff.1 ha a).2 (Finset.mem_singleton_self a)⟩

/-- The `u` end of a true occurrence leads to its clause. -/
private theorem next_u {c : Fin S.k} {x : Fin S.n} {t : Fin (S.items x)} (h : S.TrueIn z c ⟨x, t⟩) :
    next z (.path x (if z x then .left t else .right t)) = .clause c := by
  have hi : S.item x t = .gap c (z x) := h
  cases hx : z x <;> simp [next, hx, show S.item x t = .gap c (z x) from hi]

/-- The cycle of a satisfying assignment uses only arcs of the graph. -/
private theorem adj_next (hz : S.Sat z) (w : S.Vtx) : Adj w (next z w) := by
  rcases w with ⟨x, v⟩ | c | x
  · rcases v with _ | t | t | t | _
    · cases hx : z x <;> simp [Adj, next, hx]
    · cases hx : z x
      · induction t using Fin.cases <;> simp [Adj, next, hx]
      · induction t using Fin.lastCases <;> simp [Adj, next, hx]
    · cases hx : z x
      · simp [Adj, next, hx]
      · rcases hi : S.item x t with ⟨c, _ | _⟩ | j <;> simp [Adj, next, hx, hi]
    · cases hx : z x
      · rcases hi : S.item x t with ⟨c, _ | _⟩ | j <;> simp [Adj, next, hx, hi]
      · simp [Adj, next, hx]
    · cases hx : z x <;> simp [Adj, next, hx]
  · obtain ⟨⟨x, t⟩, h⟩ := exists_trueIn hz c
    rw [next_clause hz h]
    exact ⟨⟨x, t⟩, z x, h, by cases z x <;> rfl⟩
  · simp only [Adj, next]
    cases z (finRotate _ x) <;> simp

/-! ### The cycle is Hamiltonian -/

section Reach

variable (hz : S.Sat z)

private theorem sc_next {a b : S.Vtx} (h : (cyc hz).SameCycle a b) :
    (cyc hz).SameCycle a (next z b) :=
  (Perm.sameCycle_apply_right).2 h

/-- Going forward along a true variable's path reaches all of it. -/
private theorem reach_forward {a : S.Vtx} {y : Fin S.n} (hy : z y = true)
    (h0 : (cyc hz).SameCycle a (.path y .start)) (v : PV (S.items y)) :
    (cyc hz).SameCycle a (.path y v) := by
  have hright (t : Fin (S.items y)) (h : (cyc hz).SameCycle a (.path y (.left t))) :
      (cyc hz).SameCycle a (.path y (.right t)) := by
    have h1 := sc_next hz h
    rcases hi : S.item y t with ⟨c, _ | _⟩ | j
    · simpa [next, hy, hi] using h1
    · simp only [next, hy, hi, ite_true] at h1
      have := sc_next hz h1
      rwa [next_clause hz (x := y) (t := t) (by simp [TrueIn, hi, hy]), hy] at this
    · simpa [next, hy, hi] using h1
  have hinner : ∀ t : Fin (S.items y + 1), (cyc hz).SameCycle a (.path y (.inner t)) := by
    intro t
    induction t using Fin.induction with
    | zero => simpa [next, hy] using sc_next hz h0
    | succ t ih =>
      have hl : (cyc hz).SameCycle a (.path y (.left t)) := by simpa [next, hy] using sc_next hz ih
      simpa [next, hy] using sc_next hz (hright t hl)
  have hleft (t : Fin (S.items y)) : (cyc hz).SameCycle a (.path y (.left t)) := by
    simpa [next, hy] using sc_next hz (hinner t.castSucc)
  rcases v with _ | t | t | t | _
  · exact h0
  · exact hinner t
  · exact hleft t
  · exact hright t (hleft t)
  · simpa [next, hy] using sc_next hz (hinner (Fin.last _))

/-- Going backward along a false variable's path reaches all of it. -/
private theorem reach_backward {a : S.Vtx} {y : Fin S.n} (hy : z y = false)
    (h0 : (cyc hz).SameCycle a (.path y .stop)) (v : PV (S.items y)) :
    (cyc hz).SameCycle a (.path y v) := by
  have hleft (t : Fin (S.items y)) (h : (cyc hz).SameCycle a (.path y (.right t))) :
      (cyc hz).SameCycle a (.path y (.left t)) := by
    have h1 := sc_next hz h
    rcases hi : S.item y t with ⟨c, _ | _⟩ | j
    · simp only [next, hy, hi, Bool.false_eq_true, ite_false] at h1
      have := sc_next hz h1
      rwa [next_clause hz (x := y) (t := t) (by simp [TrueIn, hi, hy]), hy] at this
    · simpa [next, hy, hi] using h1
    · simpa [next, hy, hi] using h1
  have hinner : ∀ t : Fin (S.items y + 1), (cyc hz).SameCycle a (.path y (.inner t)) := by
    intro t
    induction t using Fin.reverseInduction with
    | last => simpa [next, hy] using sc_next hz h0
    | cast t ih =>
      have hr : (cyc hz).SameCycle a (.path y (.right t)) := by simpa [next, hy] using sc_next hz ih
      simpa [next, hy] using sc_next hz (hleft t hr)
  have hright (t : Fin (S.items y)) : (cyc hz).SameCycle a (.path y (.right t)) := by
    simpa [next, hy] using sc_next hz (hinner t.succ)
  rcases v with _ | t | t | t | _
  · simpa [next, hy] using sc_next hz (hinner 0)
  · exact hinner t
  · exact hleft t (hright t)
  · exact hright t
  · exact h0

/-- From a connector the cycle reaches the next path and the next connector. -/
private theorem reach_conn {x y : Fin S.n} (hxy : finRotate _ x = y) :
    (∀ v, (cyc hz).SameCycle (.conn x) (.path y v)) ∧
      (cyc hz).SameCycle (.conn x) (.conn y) := by
  subst hxy
  set y := finRotate _ x
  have h0 := sc_next hz (Perm.SameCycle.refl (cyc hz) (.conn x))
  simp only [next] at h0
  cases hy : z y
  · rw [hy] at h0
    have h := reach_backward hz hy h0
    refine ⟨h, ?_⟩
    simpa [next, hy] using sc_next hz (h .start)
  · rw [hy] at h0
    have h := reach_forward hz hy h0
    refine ⟨h, ?_⟩
    simpa [next, hy] using sc_next hz (h .stop)

open Fin.NatCast in
private theorem reach_conn_all (x y : Fin S.n) : (cyc hz).SameCycle (.conn x) (.conn y) := by
  have := x.neZero
  have key : ∀ k : ℕ, (cyc hz).SameCycle (.conn x) (.conn (x + (k : Fin S.n))) := by
    intro k
    induction k with
    | zero => simpa using Perm.SameCycle.refl _ _
    | succ k ih =>
      have := (reach_conn hz (finRotate_apply (x + (k : Fin S.n)))).2
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans this
  simpa using key (y - x).val

/-- **The cycle of a satisfying assignment is Hamiltonian.** -/
private theorem cyc_isCycleOn : (cyc hz).IsCycleOn Set.univ := by
  refine ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun a _ b _ => ?_⟩
  -- Every vertex is on the cycle through the connectors.
  have hall (x : Fin S.n) (w : S.Vtx) : (cyc hz).SameCycle (.conn x) w := by
    rcases w with ⟨y, v⟩ | c | y
    · have h := (reach_conn hz (Equiv.apply_symm_apply _ y)).1 v
      exact (reach_conn_all hz x _).trans h
    · obtain ⟨⟨y, t⟩, h⟩ := exists_trueIn hz c
      have hu := (reach_conn hz (Equiv.apply_symm_apply _ y)).1
        (if z y then .left t else .right t)
      have := sc_next hz hu
      rw [next_u h] at this
      exact (reach_conn_all hz x _).trans this
    · exact reach_conn_all hz x y
  rcases a with ⟨x, v⟩ | c | x
  · exact (hall x _).symm.trans (hall x b)
  · obtain ⟨⟨y, t⟩, -⟩ := exists_trueIn hz c
    exact (hall y _).symm.trans (hall y b)
  · exact (hall x _).symm.trans (hall x b)

end Reach

/-! ### Every Hamiltonian cycle of the graph is the cycle of a satisfying assignment -/

/-- The left neighbour of an inner vertex. -/
private abbrev PV.lnb {m : ℕ} (t : Fin (m + 1)) : PV m := Fin.cases .start (fun s => .right s) t

/-- The right neighbour of an inner vertex. -/
private abbrev PV.rnb {m : ℕ} (t : Fin (m + 1)) : PV m := Fin.lastCases .stop (fun s => .left s) t

private theorem PV.lnb_cases {m : ℕ} (t : Fin (m + 1)) :
    PV.lnb t = .start ∨ ∃ s, PV.lnb t = .right s := by
  induction t using Fin.cases <;> simp

private theorem PV.rnb_cases {m : ℕ} (t : Fin (m + 1)) :
    PV.rnb t = .stop ∨ ∃ s, PV.rnb t = .left s := by
  induction t using Fin.lastCases <;> simp

private theorem PV.lnb_ne_rnb {m : ℕ} (t : Fin (m + 1)) : PV.lnb t ≠ PV.rnb t := by
  intro h
  rcases PV.lnb_cases t with h1 | ⟨s, h1⟩ <;> rcases PV.rnb_cases t with h2 | ⟨s', h2⟩ <;>
    rw [h1, h2] at h <;> cases h

@[local simp] private theorem PV.lnb_zero {m : ℕ} : PV.lnb (0 : Fin (m + 1)) = .start := rfl
@[local simp] private theorem PV.lnb_succ {m : ℕ} (t : Fin m) : PV.lnb t.succ = .right t := by
  simp [PV.lnb]
private theorem PV.rnb_last {m : ℕ} : PV.rnb (Fin.last m) = .stop := by simp [PV.rnb]
private theorem PV.rnb_castSucc {m : ℕ} (t : Fin m) : PV.rnb t.castSucc = .left t := by
  simp [PV.rnb]

private theorem path_inj {x : Fin S.n} {a b : PV (S.items x)} (h : Vtx.path x a = Vtx.path x b) :
    a = b := by
  cases h
  rfl

private theorem next_inner (z : Fin S.n → Bool) (x : Fin S.n) (t : Fin (S.items x + 1)) :
    next z (.path x (.inner t)) = .path x (if z x then PV.rnb t else PV.lnb t) := by
  cases hx : z x
  · simp only [next, hx, Bool.false_eq_true, ite_false]
    induction t using Fin.cases <;> simp
  · simp only [next, hx, ite_true]
    induction t using Fin.lastCases <;> simp

private theorem adj_inner_iff {x : Fin S.n} {t : Fin (S.items x + 1)} {b : S.Vtx} :
    Adj (.path x (.inner t)) b ↔ b = .path x (PV.lnb t) ∨ b = .path x (PV.rnb t) := by
  simp only [Adj]
  constructor
  · rintro (⟨s, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro (rfl | rfl)
    · induction t using Fin.cases <;> simp
    · induction t using Fin.lastCases <;> simp

/-- Destination-indexed predecessor specification for `Adj`. -/
private def AdjIn (a : S.Vtx) : S.Vtx → Prop
  | .path x (.inner t) => a = .path x (PV.lnb t) ∨ a = .path x (PV.rnb t)
  | .path x (.left t) =>
      a = .path x (.inner t.castSucc) ∨ a = .path x (.right t) ∨
        ∃ c, S.item x t = .gap c false ∧ a = .clause c
  | .path x (.right t) =>
      a = .path x (.inner t.succ) ∨ a = .path x (.left t) ∨
        ∃ c, S.item x t = .gap c true ∧ a = .clause c
  | .clause c =>
      ∃ x t p, S.item x t = .gap c p ∧ a = .path x (if p then .left t else .right t)
  | _ => True

/-- Every arc satisfies the destination-indexed predecessor specification `AdjIn`. -/
private theorem adj_adjIn {a b : S.Vtx} (h : Adj a b) : AdjIn a b := by
  rcases a with ⟨x, _ | t | t | t | _⟩ | c | x
  · rcases h with rfl | rfl
    · exact .inl rfl
    · trivial
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · trivial
    · exact .inl rfl
    · trivial
  · rcases h with rfl | h
    · exact .inr (congrArg _ (PV.rnb_castSucc t).symm)
    · rcases hi : S.item x t with ⟨c, _ | _⟩ | j <;>
        simp only [hi, Bool.false_eq_true, ite_false, ite_true] at h <;> subst h
      · exact .inr (.inl rfl)
      · exact ⟨x, t, true, hi, rfl⟩
      · exact .inr (.inl rfl)
  · rcases h with rfl | h
    · exact .inl (congrArg _ (PV.lnb_succ t).symm)
    · rcases hi : S.item x t with ⟨c, _ | _⟩ | j <;>
        simp only [hi, Bool.false_eq_true, ite_false, ite_true] at h <;> subst h
      · exact ⟨x, t, false, hi, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)
  · rcases h with rfl | rfl
    · exact .inr (congrArg _ PV.rnb_last.symm)
    · trivial
  · obtain ⟨⟨x, t⟩, _ | _, hi, rfl⟩ := h
    · exact .inr (.inr ⟨c, hi, rfl⟩)
    · exact .inr (.inr ⟨c, hi, rfl⟩)
  · rcases h with rfl | rfl <;> trivial

/-- The arcs into an inner vertex come from its neighbours. -/
private theorem adj_to_inner {x : Fin S.n} {t : Fin (S.items x + 1)} {a : S.Vtx}
    (h : Adj a (.path x (.inner t))) : a = .path x (PV.lnb t) ∨ a = .path x (PV.rnb t) :=
  adj_adjIn h

/-- The arcs into the left end of an item. -/
private theorem adj_to_left {x : Fin S.n} {t : Fin (S.items x)} {a : S.Vtx}
    (h : Adj a (.path x (.left t))) :
    a = .path x (.inner t.castSucc) ∨ a = .path x (.right t) ∨
      ∃ c, S.item x t = .gap c false ∧ a = .clause c :=
  adj_adjIn h

/-- The arcs into the right end of an item. -/
private theorem adj_to_right {x : Fin S.n} {t : Fin (S.items x)} {a : S.Vtx}
    (h : Adj a (.path x (.right t))) :
    a = .path x (.inner t.succ) ∨ a = .path x (.left t) ∨
      ∃ c, S.item x t = .gap c true ∧ a = .clause c :=
  adj_adjIn h

/-- The arcs into a clause come from the `u` ends of its occurrences. -/
private theorem adj_to_clause {c : Fin S.k} {a : S.Vtx} (h : Adj a (.clause c)) :
    ∃ x t p, S.item x t = .gap c p ∧ a = .path x (if p then .left t else .right t) :=
  adj_adjIn h

section Converse

variable {σ : Perm S.Vtx} (hσ : σ.IsCycleOn Set.univ) (hadj : ∀ w, Adj w (σ w))
include hσ

/-- A Hamiltonian cycle through at least three vertices has no `2`-cycle: the graph has a path,
so at least three vertices, and only a multiple of their number returns a vertex to itself. -/
private theorem no_two (x : Fin S.n) (a : S.Vtx) : σ (σ a) ≠ a := by
  intro h2
  have hσ' : σ.IsCycleOn ((univ : Finset S.Vtx) : Set S.Vtx) := by rwa [Finset.coe_univ]
  have hdvd := (hσ'.pow_apply_eq (mem_univ a) (n := 2)).1 (by rwa [sq, Perm.mul_apply])
  have hx : 3 * S.items x + 3 ≤ ∑ y, (3 * S.items y + 3) :=
    Finset.single_le_sum (f := fun y => 3 * S.items y + 3) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have := Nat.le_of_dvd two_pos hdvd
  rw [card_univ, card_vtx] at this
  omega

include hadj

omit hσ in
/-- The vertex entering `w`. -/
private theorem adj_symm_apply (w : S.Vtx) : Adj (σ.symm w) w := by
  simpa using hadj (σ.symm w)

/-- **An inner vertex is passed in one direction**: entered from one neighbour and left to the
other. -/
private theorem inner_state (x : Fin S.n) (t : Fin (S.items x + 1)) :
    (σ (.path x (.inner t)) = .path x (PV.rnb t) ∧ σ (.path x (PV.lnb t)) = .path x (.inner t)) ∨
      (σ (.path x (.inner t)) = .path x (PV.lnb t) ∧
        σ (.path x (PV.rnb t)) = .path x (.inner t)) := by
  have hout := (adj_inner_iff (S := S)).1 (hadj (.path x (.inner t)))
  have hin := adj_to_inner (adj_symm_apply hadj (.path x (.inner t)))
  rcases hout with ho | ho <;> rcases hin with hi | hi
  · exact absurd (by rw [ho, (σ.symm_apply_eq.1 hi).symm]) (no_two hσ x (.path x (.inner t)))
  · exact .inr ⟨ho, (σ.symm_apply_eq.1 hi).symm⟩
  · exact .inl ⟨ho, (σ.symm_apply_eq.1 hi).symm⟩
  · exact absurd (by rw [ho, (σ.symm_apply_eq.1 hi).symm]) (no_two hσ x (.path x (.inner t)))

/-- The direction of an inner vertex: forward when it is left to its right neighbour. -/
private abbrev Fwd (σ : Perm S.Vtx) (x : Fin S.n) (t : Fin (S.items x + 1)) : Prop :=
  σ (.path x (.inner t)) = .path x (PV.rnb t)

private theorem fwd_lnb {x : Fin S.n} {t : Fin (S.items x + 1)} (h : Fwd σ x t) :
    σ (.path x (PV.lnb t)) = .path x (.inner t) := by
  rcases inner_state hσ hadj x t with h' | h'
  · exact h'.2
  · exact absurd (path_inj (h.symm.trans h'.1)) (PV.lnb_ne_rnb t).symm

private theorem bwd_state {x : Fin S.n} {t : Fin (S.items x + 1)} (h : ¬Fwd σ x t) :
    σ (.path x (.inner t)) = .path x (PV.lnb t) ∧ σ (.path x (PV.rnb t)) = .path x (.inner t) := by
  rcases inner_state hσ hadj x t with h' | h'
  · exact absurd h'.1 h
  · exact h'

/-- **Directions agree across an item.** -/
private theorem fwd_castSucc_iff (x : Fin S.n) (t : Fin (S.items x)) :
    Fwd σ x t.castSucc ↔ Fwd σ x t.succ := by
  have hA := inner_state hσ hadj x t.castSucc
  have hB := inner_state hσ hadj x t.succ
  have hneA := PV.lnb_ne_rnb t.castSucc
  have hneB := PV.lnb_ne_rnb t.succ
  simp only [PV.rnb_castSucc, PV.lnb_succ] at hA hB hneA hneB
  simp only [Fwd, PV.rnb_castSucc]
  constructor
  · intro hFA
    rcases hB with hB | ⟨hB, -⟩
    · exact hB.1
    exfalso
    rcases hadj (.path x (.left t)) with hL | hL
    · exact no_two hσ x (.path x (.inner t.castSucc)) (by rw [hFA, hL])
    rcases hadj (.path x (.right t)) with hR | hR
    · exact no_two hσ x (.path x (.inner t.succ)) (by rw [hB, hR])
    rcases hi : S.item x t with ⟨c, _ | _⟩ | j <;>
      simp only [hi, Bool.false_eq_true, ite_false, ite_true] at hL hR
    · cases σ.injective (hL.trans hB.symm)
    · cases σ.injective (hR.trans hFA.symm)
    · cases σ.injective (hL.trans hB.symm)
  · intro hFB
    rcases hA with hA | ⟨hA, hLA⟩
    · exact hA.1
    exfalso
    have hRB : σ (.path x (.right t)) = .path x (.inner t.succ) :=
      PV.lnb_succ t ▸ fwd_lnb hσ hadj hFB
    rcases adj_to_left (adj_symm_apply hadj (.path x (.left t))) with h | h | ⟨c, hc, -⟩
    · exact hneA (path_inj ((σ.symm_apply_eq.1 h).trans hA)).symm
    · cases (σ.symm_apply_eq.1 h).trans hRB
    · rcases adj_to_right (adj_symm_apply hadj (.path x (.right t))) with h' | h' | ⟨c', hc', -⟩
      · exact hneB (path_inj ((σ.symm_apply_eq.1 h').trans hFB))
      · cases (σ.symm_apply_eq.1 h').trans hLA
      · rw [hc] at hc'; cases hc'

/-- All inner vertices of a path have the direction of the first. -/
private theorem fwd_iff_zero (x : Fin S.n) (t : Fin (S.items x + 1)) :
    Fwd σ x t ↔ Fwd σ x 0 := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih => exact (fwd_castSucc_iff hσ hadj x t).symm.trans ih

open Classical in
/-- The assignment read off a cycle: a variable is true when its path is traversed forward. -/
private noncomputable def dirOf (σ : Perm S.Vtx) (x : Fin S.n) : Bool :=
  decide (σ (.path x (.inner 0)) = .path x (PV.rnb 0))

private theorem dirOf_iff (x : Fin S.n) (t : Fin (S.items x + 1)) :
    dirOf σ x = true ↔ Fwd σ x t := by
  rw [fwd_iff_zero hσ hadj x t]
  simp [dirOf, Fwd]

/-- **The cycle agrees with the cycle of its directions on every path.** -/
private theorem apply_path (x : Fin S.n) (v : PV (S.items x)) :
    σ (.path x v) = next (dirOf σ) (.path x v) := by
  cases hx : dirOf σ x
  · have hb (t : Fin (S.items x + 1)) : ¬Fwd σ x t := by
      rw [← dirOf_iff hσ hadj x t, hx]; simp
    rcases v with _ | t | t | t | _
    · have h0 : σ (.path x (.inner 0)) = .path x .start := (bwd_state hσ hadj (hb 0)).1
      rcases hadj (.path x .start) with h | h
      · exact absurd (by rw [h, h0]) (no_two hσ x (.path x .start))
      · simp only [next, hx, Bool.false_eq_true, ite_false, h]
    · simp only [next_inner, hx, Bool.false_eq_true, ite_false, (bwd_state hσ hadj (hb t)).1]
    · simpa only [next, hx, Bool.false_eq_true, ite_false, PV.rnb_castSucc] using
        (bwd_state hσ hadj (hb t.castSucc)).2
    · have hB : σ (.path x (.inner t.succ)) = .path x (.right t) :=
        PV.lnb_succ t ▸ (bwd_state hσ hadj (hb t.succ)).1
      rcases hadj (.path x (.right t)) with hR | hR
      · exact absurd (by rw [hB, hR]) (no_two hσ x (.path x (.inner t.succ)))
      · simp only [next, hx, Bool.false_eq_true, ite_false]
        rcases hi : S.item x t with ⟨c, p⟩ | j <;> simp only [hi] at hR ⊢ <;> exact hR
    · simpa only [next, hx, Bool.false_eq_true, ite_false, PV.rnb_last] using
        (bwd_state hσ hadj (hb (Fin.last _))).2
  · have hf (t : Fin (S.items x + 1)) : Fwd σ x t := (dirOf_iff hσ hadj x t).1 hx
    rcases v with _ | t | t | t | _
    · simpa only [next, hx, ite_true, PV.lnb_zero] using fwd_lnb hσ hadj (hf 0)
    · simp only [next_inner, hx, ite_true, hf t]
    · have hA : σ (.path x (.inner t.castSucc)) = .path x (.left t) :=
        PV.rnb_castSucc t ▸ hf t.castSucc
      rcases hadj (.path x (.left t)) with hL | hL
      · exact absurd (by rw [hA, hL]) (no_two hσ x (.path x (.inner t.castSucc)))
      · simp only [next, hx, ite_true]
        rcases hi : S.item x t with ⟨c, p⟩ | j <;> simp only [hi] at hL ⊢ <;> exact hL
    · simpa only [next, hx, ite_true, PV.lnb_succ] using fwd_lnb hσ hadj (hf t.succ)
    · have hl : σ (.path x (.inner (Fin.last _))) = .path x .stop :=
        PV.rnb_last ▸ hf (Fin.last _)
      rcases hadj (.path x .stop) with h | h
      · exact absurd (by rw [hl, h]) (no_two hσ x (.path x (.inner (Fin.last _))))
      · simp only [next, hx, ite_true, h]

private theorem apply_conn (x : Fin S.n) : σ (.conn x) = next (dirOf σ) (.conn x) := by
  set y := finRotate _ x
  have h := hadj (.conn x)
  simp only [Adj] at h
  simp only [next]
  cases hy : dirOf σ y
  · -- The stop of `y` is entered from its last inner vertex only when `y` is true.
    have h0 := apply_path hσ hadj y (.inner 0)
    simp only [next, hy] at h0
    rcases h with h | h
    · exact absurd (σ.injective (h.trans h0.symm)) (by simp)
    · simpa using h
  · have hl := apply_path hσ hadj y (.inner (Fin.last _))
    simp only [next, hy] at hl
    rcases h with h | h
    · simpa using h
    · exact absurd (σ.injective (h.trans (by simpa using hl.symm))) (by simp)

/-- The `u` end of an occurrence leads to its clause exactly when its literal holds. -/
private theorem u_to_clause {x : Fin S.n} {t : Fin (S.items x)} {c : Fin S.k} {p : Bool}
    (hi : S.item x t = .gap c p) :
    σ (.path x (if p then .left t else .right t)) = .clause c ↔ dirOf σ x = p := by
  rw [apply_path hσ hadj]
  cases p <;> cases hx : dirOf σ x <;> simp [next, hx, hi]

/-- The `v` end of an occurrence is reached from its clause only when its literal holds. -/
private theorem clause_to_v {x : Fin S.n} {t : Fin (S.items x)} {c : Fin S.k} {p : Bool}
    (hi : S.item x t = .gap c p)
    (h : σ (.clause c) = .path x (if p then .right t else .left t)) : dirOf σ x = p := by
  by_contra hne
  cases p
  · have hx : dirOf σ x = true := by simpa using hne
    have := apply_path hσ hadj x (.inner t.castSucc)
    simp only [next, hx, ite_true, Fin.lastCases_castSucc] at this
    exact absurd (σ.injective (h.trans this.symm)) (by simp)
  · have hx : dirOf σ x = false := by simpa using hne
    have := apply_path hσ hadj x (.inner t.succ)
    simp only [next, hx, Bool.false_eq_true, ite_false, Fin.cases_succ] at this
    exact absurd (σ.injective (h.trans this.symm)) (by simp)

/-- **The directions of a Hamiltonian cycle satisfy the formula.** -/
private theorem sat_dirOf : S.Sat (dirOf σ) := by
  intro c
  -- The clause is entered from the `u` end of a true occurrence.
  obtain ⟨x, t, p, hi, ha⟩ := adj_to_clause (adj_symm_apply hadj (.clause c))
  have hp : dirOf σ x = p := (u_to_clause hσ hadj hi).1 (σ.symm_apply_eq.1 ha).symm
  have htrue : S.TrueIn (dirOf σ) c ⟨x, t⟩ := by simp [TrueIn, hi, hp]
  refine Finset.card_eq_one.2 ⟨⟨x, t⟩, Finset.ext fun o => ?_⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun ho => ?_, fun ho => ho ▸ htrue⟩
  obtain ⟨y, s⟩ := o
  have hu := (u_to_clause hσ hadj (p := dirOf σ y) ho).2 rfl
  have hu' := (u_to_clause hσ hadj (p := dirOf σ x) htrue).2 rfl
  have heq := σ.injective (hu.trans hu'.symm)
  cases hy : dirOf σ y <;> cases hx : dirOf σ x <;> simp only [hy, hx] at heq <;> cases heq <;> rfl

/-- **Every Hamiltonian cycle of the graph is the cycle of its directions.** -/
private theorem eq_cyc : σ = cyc (sat_dirOf hσ hadj) := by
  ext w
  rw [cyc_apply]
  rcases w with ⟨x, v⟩ | c | x
  · exact apply_path hσ hadj x v
  · obtain ⟨o, p, hi, h⟩ := hadj (.clause c)
    have hp := clause_to_v hσ hadj hi h
    have ht : S.TrueIn (dirOf σ) c o := by simp [TrueIn, hi, hp]
    rw [h, next_clause (sat_dirOf hσ hadj) ht, hp]
  · exact apply_conn hσ hadj x

end Converse

/-! ### The Hamiltonian cycle sum -/

section Sum

variable {R : Type*} [CommSemiring R] (w : Fin S.W → R)

/-- The weight of an arc: `w j` on the forward arc of the weight item `j`, `1` on every other
arc. -/
private def arcWeight : S.Vtx → S.Vtx → R
  | .path x (.left t), b =>
      match S.item x t with
      | .weight j => if b = .path x (.right t) then w j else 1
      | .gap _ _ => 1
  | _, _ => 1

open Classical in
/-- **The arc-weighted adjacency matrix** of the graph of the formula. -/
noncomputable def matrix : Matrix S.Vtx S.Vtx R :=
  fun a b => if Adj a b then arcWeight w a b else 0

/-- The left ends of the items. -/
private def leftEmb : S.Occ ↪ S.Vtx where
  toFun o := .path o.1 (.left o.2)
  inj' := by
    rintro ⟨x, t⟩ ⟨y, s⟩ h
    cases h
    rfl

/-- The weight of the cycle of `z` at each vertex. -/
private theorem arcWeight_next (z : Fin S.n → Bool) (a : S.Vtx) :
    arcWeight w a (next z a) =
      Function.extend leftEmb (fun o => S.factor w z o.1 o.2) (fun _ => 1) a := by
  rcases a with ⟨x, _ | t | t | t | _⟩ | c | x
  case path.left =>
    change arcWeight w (.path x (.left t)) (next z (.path x (.left t))) =
      Function.extend leftEmb (fun o => S.factor w z o.1 o.2) (fun _ => 1) (leftEmb ⟨x, t⟩)
    rw [leftEmb.injective.extend_apply]
    simp only [arcWeight, factor]
    rcases hi : S.item x t with ⟨c, p⟩ | j
    · rfl
    · cases hx : z x <;> simp [next, hx, hi]
  all_goals rw [Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by cases h]; rfl

/-- **The weight of the cycle of a satisfying assignment** is the product of its factors. -/
private theorem prod_matrix_cyc {z : Fin S.n → Bool} (hz : S.Sat z) :
    ∏ a, S.matrix w a (cyc hz a) = ∏ x, ∏ t, S.factor w z x t := by
  have h1 (a : S.Vtx) : S.matrix w a (cyc hz a) =
      Function.extend leftEmb (fun o => S.factor w z o.1 o.2) (fun _ => 1) a := by
    rw [cyc_apply, matrix, ite_eq_left_of_eq_true _ _ (eq_true (adj_next hz a)), arcWeight_next]
  simp_rw [h1]
  rw [← Finset.prod_subset (Finset.subset_univ (univ.map leftEmb)) fun a _ ha =>
    Function.extend_apply' (f := leftEmb) _ (fun _ => 1) a fun ⟨o, h⟩ =>
      ha (h ▸ Finset.mem_map_of_mem _ (mem_univ o)),
    Finset.prod_map]
  simp_rw [leftEmb.injective.extend_apply]
  exact Fintype.prod_sigma (fun o : S.Occ => S.factor w z o.1 o.2)

omit [CommSemiring R] in
/-- The directions of the cycle of `z` are `z`. -/
private theorem dirOf_cyc {z : Fin S.n → Bool} (hz : S.Sat z) : dirOf (cyc hz) = z := by
  funext x
  have hne := PV.lnb_ne_rnb (0 : Fin (S.items x + 1))
  simp only [dirOf, cyc_apply, next_inner]
  cases hx : z x
  · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
    exact fun h => hne (path_inj h)
  · simp

/-- **The Hamiltonian cycle sum of the graph is the value of the formula**: the Hamiltonian
cycles that use only arcs of the graph are the cycles of the satisfying assignments, and each has
the product of its factors as weight. -/
theorem hamiltonianCycleSum_matrix : (S.matrix w).hamiltonianCycleSum = S.value w := by
  classical
  -- A cycle with nonzero weight uses only arcs.
  have hadj (σ : Perm S.Vtx) (hne : ∏ a, S.matrix w a (σ a) ≠ 0) (a : S.Vtx) : Adj a (σ a) := by
    by_contra h
    exact hne (Finset.prod_eq_zero (mem_univ a) (by simp [matrix, h]))
  unfold Matrix.hamiltonianCycleSum value
  refine Finset.sum_bij_ne_zero (fun σ _ _ => dirOf σ) ?_ ?_ ?_ ?_
  · intro σ hσ hne
    simpa using sat_dirOf (by simpa using hσ) (hadj σ hne)
  · intro σ hσ hne σ' hσ' hne' h
    rw [eq_cyc (by simpa using hσ) (hadj σ hne), eq_cyc (by simpa using hσ') (hadj σ' hne')]
    ext a
    simp only [cyc_apply, h]
  · intro z hz hne
    have hz' : S.Sat z := by simpa using hz
    refine ⟨cyc hz', by simpa using cyc_isCycleOn hz', ?_, dirOf_cyc hz'⟩
    rwa [prod_matrix_cyc]
  · intro σ hσ hne
    conv_lhs => rw [eq_cyc (by simpa using hσ) (hadj σ hne)]
    exact prod_matrix_cyc w _

end Sum

/-! ### Arc labels -/

open Classical in
/-- The label of an arc: `.inl j` on the forward arc of the weight item `j`, `.inr true` on every
other arc, and `.inr false` off the arcs. -/
@[expose] noncomputable def arcLabel (a b : S.Vtx) : Fin S.W ⊕ Bool :=
  if Adj a b then
    match a with
    | .path x (.left t) =>
        match S.item x t with
        | .weight j => if b = .path x (.right t) then .inl j else .inr true
        | .gap _ _ => .inr true
    | _ => .inr true
  else .inr false

/-- The matrix entries are read off the labels. -/
theorem matrix_eq_arcLabel {R : Type*} [CommSemiring R] (w : Fin S.W → R) (a b : S.Vtx) :
    S.matrix w a b = Sum.elim w (fun e => if e then 1 else 0) (arcLabel a b) := by
  classical
  unfold matrix arcLabel
  by_cases h : Adj a b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rcases a with ⟨x, v⟩ | c | x
    · rcases v with _ | t | t | t | _
      · rfl
      · rfl
      · simp only [arcWeight]
        rcases S.item x t with ⟨c, p⟩ | j
        · rfl
        · split_ifs <;> rfl
      · rfl
      · rfl
    · rfl
    · rfl
  · simp [h]

/-- An arc labelled by a weight is the forward arc of an item carrying that weight. -/
theorem arcLabel_eq_inl {a b : S.Vtx} {j : Fin S.W} (h : arcLabel a b = .inl j) :
    ∃ x t, S.item x t = .weight j ∧ a = .path x (.left t) ∧ b = .path x (.right t) := by
  classical
  unfold arcLabel at h
  split_ifs at h with hab
  rcases a with ⟨x, v⟩ | c | x
  · rcases v with _ | t | t | t | _
    · cases h
    · cases h
    · simp only at h
      rcases hi : S.item x t with ⟨c, p⟩ | j'
      · rw [hi] at h; cases h
      · rw [hi] at h
        split_ifs at h with hb
        cases h
        exact ⟨x, t, hi, rfl, hb⟩
    · cases h
    · cases h
  · cases h
  · cases h

/-- The forward arc of a weight item is labelled by its weight. -/
theorem arcLabel_left_right {x : Fin S.n} {t : Fin (S.items x)} {j : Fin S.W}
    (hi : S.item x t = .weight j) :
    arcLabel (.path x (.left t)) (.path x (.right t)) = .inl j := by
  classical
  have hadj : Adj (S := S) (.path x (.left t)) (.path x (.right t)) := by
    simp only [Adj, hi, or_true]
  unfold arcLabel
  rw [ite_eq_left_of_eq_true _ _ (eq_true hadj)]
  simp only [hi, ↓reduceIte]

end Spec

end Cslib.Circuits.SparseCompleteness
