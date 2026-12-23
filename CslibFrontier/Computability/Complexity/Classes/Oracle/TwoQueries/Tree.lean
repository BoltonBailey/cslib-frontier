/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The self-reduction tree and the proof system of two queries

Fortnow's argument [Fortnow2026, Section 3] starts from a satisfiability problem with a
self-reduction tree. An instance `u` with `depth u` variables has a node `u|y` for each bit
string `y` of length at most `depth u` (the instance with the first `|y|` variables fixed to
`y`). The root `u|ε` is `u`, an internal node is satisfiable exactly when one of its two children
is, and a leaf is satisfiable exactly when `leaf u y` holds. `TreeSystem` records these facts for
a satisfiability predicate `s`; instances that are not circuits are trees with a single false
leaf, so `s` is defined on every bit string.

Let `M u z y b` be `s (u|y) ⊕ b` if `u` is satisfiable and `s z` otherwise. It takes two adaptive
queries to `s`. If `M` is in `P^{NP[1]}`, then `M u z y b = p u z y b ⊕ s (q u z y b)` for
polynomial-time `p` and `q` (`Decomp`). A node `y` of the tree of `u` is an *agreement* (for the
string `z`) if `p` has the same value at `b = 0` and `b = 1`, and a *disagreement* otherwise; a
disagreement predicts `1 - p u z y 0` for the value of `s (u|y)`. The four kinds of witnesses of
Definition 5 (`Decomp.Cert`) refute the satisfiability of `u`: each of them is impossible if `u`
is satisfiable (`Decomp.s_eq_false_of_cert`, the proof system is sound). If `u` is unsatisfiable
and no witness exists, a *gap*, a walk down the tree following the nodes that predict `1` ends at
an agreement and outputs `s z` (`Decomp.D_eq_of_gap`, the core of Lemma 6). Fixing the variables of
`z` one at a time with the walk gives a search `Decomp.V` that never accepts an unsatisfiable `z`
(`Decomp.s_eq_true_of_V`) and decides `z` when `u` is unsatisfiable and no node of the tree of
`z` has a certificate for `u` (`Decomp.V_eq_of_gap`).

This file is the part of the argument that is pure logic: the functions `p` and `q` are arbitrary.
Polynomial time enters in the modules that follow.

## Main definitions

* `Cslib.Complexity.TwoQueries.TreeSystem`: a satisfiability predicate with a self-reduction
  tree.
* `Cslib.Complexity.TwoQueries.TreeSystem.M`: the function computed with two queries.
* `Cslib.Complexity.TwoQueries.Decomp`: `M = p ⊕ s ∘ q`.
* `Cslib.Complexity.TwoQueries.Decomp.Cert`: the certificates of Definition 5.
* `Cslib.Complexity.TwoQueries.Decomp.walk`: the walk of Lemma 6.
* `Cslib.Complexity.TwoQueries.Decomp.V`, `Cslib.Complexity.TwoQueries.Decomp.Vs`: the search of
  Lemma 6 and Remark 7.

## Main results

* `Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_agr`,
  `Cslib.Complexity.TwoQueries.Decomp.s_sub_eq_prd`: Claim 4.
* `Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_cert`: a certificate refutes satisfiability.
* `Cslib.Complexity.TwoQueries.Decomp.D_eq_of_gap`: on a gap, the walk computes `s z`.
* `Cslib.Complexity.TwoQueries.Decomp.s_eq_true_of_V`,
  `Cslib.Complexity.TwoQueries.Decomp.V_eq_of_gap`: the search is sound, and complete on gaps.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

/-- Instances are bit strings. -/
abbrev Str := List Bool

/-- A satisfiability predicate `s` on bit strings with a self-reduction tree. The node `sub u y`
of the instance `u`, for `|y| ≤ depth u`, has `y` fixed as its first variables. -/
structure TreeSystem where
  /-- Satisfiability. -/
  s : Str → Bool
  /-- The number of variables of an instance. -/
  depth : Str → ℕ
  /-- The instance `u|y`. -/
  sub : Str → Str → Str
  /-- The value of the instance at a full assignment. -/
  leaf : Str → Str → Bool
  /-- The root is the instance. -/
  s_sub_nil : ∀ u, s (sub u []) = s u
  /-- An internal node is satisfiable when one of its children is. -/
  s_sub_or : ∀ u y, y.length < depth u →
    s (sub u y) = (s (sub u (y ++ [false])) || s (sub u (y ++ [true])))
  /-- A leaf is satisfiable when the instance is true at it. -/
  s_sub_leaf : ∀ u y, y.length = depth u → s (sub u y) = leaf u y

namespace TreeSystem

variable (T : TreeSystem)

/-- **The function computed with two queries**: `s (u|y) ⊕ b` if `u` is satisfiable, and `s z`
otherwise. -/
def M (u z y : Str) (b : Bool) : Bool :=
  bif T.s u then xor (T.s (T.sub u y)) b else T.s z

variable {T}

/-- No node of an unsatisfiable instance is satisfiable. -/
private theorem s_sub_eq_false {u : Str} (hu : T.s u = false) :
    ∀ y : Str, y.length ≤ T.depth u → T.s (T.sub u y) = false := by
  intro y
  induction y using List.reverseRecOn with
  | nil => intro _; simpa [T.s_sub_nil] using hu
  | append_singleton y c ih =>
    intro hy
    have hlt : y.length < T.depth u := by
      rw [List.length_append, List.length_singleton] at hy
      omega
    have h := T.s_sub_or u y hlt
    have hy' := ih (Nat.le_of_lt hlt)
    rw [hy'] at h
    have h2 := Bool.or_eq_false_iff.1 h.symm
    cases c
    · exact h2.1
    · exact h2.2

/-- A satisfiable node has a satisfiable parent: a leaf true at some assignment makes `u`
satisfiable. -/
private theorem s_eq_true_of_leaf {u : Str} {a : Str} (ha : a.length = T.depth u)
    (hl : T.leaf u a = true) : T.s u = true := by
  by_contra h
  have hu : T.s u = false := by simpa using h
  have := T.s_sub_leaf u a ha
  rw [s_sub_eq_false hu a (Nat.le_of_eq ha), hl] at this
  simp at this

end TreeSystem

/-- `M = p ⊕ s ∘ q` at the nodes of the tree of `u`. -/
structure Decomp (T : TreeSystem) where
  /-- The Boolean part. -/
  p : Str → Str → Str → Bool → Bool
  /-- The query. -/
  q : Str → Str → Str → Bool → Str
  /-- The decomposition. -/
  spec : ∀ u z y b, y.length ≤ T.depth u → T.M u z y b = xor (p u z y b) (T.s (q u z y b))

namespace Decomp

variable {T : TreeSystem} (d : Decomp T)

/-- The node `y` is an agreement: both values of `b` give the same `p`. -/
def agr (u z y : Str) : Bool := d.p u z y false == d.p u z y true

/-- The prediction `1 - p₀` of a node. -/
def prd (u z y : Str) : Bool := !d.p u z y false

/-- One of the two queries of the node is satisfiable. -/
def hasSat (u z y : Str) : Bool := T.s (d.q u z y false) || T.s (d.q u z y true)

/-- **The witnesses of Definition 5**, for the string `z`, in the four cases. The satisfying
assignments of the queries are recorded as `T.s (q ..) = true`. -/
inductive Cert (u z : Str) : Prop
  /-- An agreement whose two queries are satisfiable. -/
  | agree (y : Str) (hy : y.length ≤ T.depth u) (ha : d.agr u z y = true)
      (h0 : T.s (d.q u z y false) = true) (h1 : T.s (d.q u z y true) = true) : Cert u z
  /-- A root that is a disagreement predicting `0`. -/
  | root (ha : d.agr u z [] = false) (hp : d.prd u z [] = false)
      (hs : d.hasSat u z [] = true) : Cert u z
  /-- A disagreeing leaf whose prediction differs from its value. -/
  | leaf (y : Str) (hy : y.length = T.depth u) (ha : d.agr u z y = false)
      (hp : d.prd u z y ≠ T.leaf u y) (hs : d.hasSat u z y = true) : Cert u z
  /-- An internal node and its children, all disagreements, with a violated OR rule. -/
  | node (y : Str) (hy : y.length < T.depth u) (ha : d.agr u z y = false)
      (ha0 : d.agr u z (y ++ [false]) = false) (ha1 : d.agr u z (y ++ [true]) = false)
      (hp : d.prd u z y ≠ (d.prd u z (y ++ [false]) || d.prd u z (y ++ [true])))
      (hs : d.hasSat u z y = true) (hs0 : d.hasSat u z (y ++ [false]) = true)
      (hs1 : d.hasSat u z (y ++ [true]) = true) : Cert u z

/-- **Claim 4 (a)**: at an agreement with both queries satisfiable, `u` is unsatisfiable. -/
theorem s_eq_false_of_agr {u z y : Str} (hy : y.length ≤ T.depth u) (ha : d.agr u z y = true)
    (h0 : T.s (d.q u z y false) = true) (h1 : T.s (d.q u z y true) = true) : T.s u = false := by
  by_contra h
  have hu : T.s u = true := by simpa using h
  have e0 := d.spec u z y false hy
  have e1 := d.spec u z y true hy
  simp only [TreeSystem.M, hu, Bool.cond_true, h0, h1] at e0 e1
  simp only [agr, beq_iff_eq] at ha
  rw [ha] at e0
  cases hv : T.s (T.sub u y) <;> cases hp : d.p u z y true <;> simp_all

/-- **Claim 4 (b)**: at a disagreement with a satisfiable query, if `u` is satisfiable, the
prediction is the value of the node. -/
theorem s_sub_eq_prd {u z y : Str} (hy : y.length ≤ T.depth u) (ha : d.agr u z y = false)
    (hs : d.hasSat u z y = true) (hu : T.s u = true) : T.s (T.sub u y) = d.prd u z y := by
  have e0 := d.spec u z y false hy
  have e1 := d.spec u z y true hy
  simp only [TreeSystem.M, hu, Bool.cond_true] at e0 e1
  simp only [agr, beq_eq_false_iff_ne, ne_eq] at ha
  simp only [hasSat, Bool.or_eq_true] at hs
  simp only [prd]
  rcases hs with hs | hs
  · rw [hs] at e0
    cases hv : T.s (T.sub u y) <;> cases hp0 : d.p u z y false <;> simp_all
  · rw [hs] at e1
    cases hv : T.s (T.sub u y) <;> cases hp0 : d.p u z y false <;>
      cases hp1 : d.p u z y true <;> simp_all

/-- **Soundness of the proof system**: a certificate refutes the satisfiability of `u`. -/
theorem s_eq_false_of_cert {u z : Str} (h : d.Cert u z) : T.s u = false := by
  by_contra hne
  have hu : T.s u = true := by simpa using hne
  cases h with
  | agree y hy ha h0 h1 => simp [d.s_eq_false_of_agr hy ha h0 h1] at hu
  | root ha hp hs =>
    have := d.s_sub_eq_prd (Nat.zero_le _) ha hs hu
    simp [T.s_sub_nil, hu, hp] at this
  | leaf y hy ha hp hs =>
    have h1 := d.s_sub_eq_prd (Nat.le_of_eq hy) ha hs hu
    rw [T.s_sub_leaf u y hy] at h1
    exact hp h1.symm
  | node y hy ha ha0 ha1 hp hs hs0 hs1 =>
    have h := d.s_sub_eq_prd (Nat.le_of_lt hy) ha hs hu
    have h0 := d.s_sub_eq_prd (by simp; omega) ha0 hs0 hu
    have h1 := d.s_sub_eq_prd (by simp; omega) ha1 hs1 hu
    rw [T.s_sub_or u y hy, h0, h1] at h
    exact hp h.symm

/-! ### The walk down the tree -/

/-- **The walk of Lemma 6**, started at the node `y` with `n` levels below it. At an agreement it
outputs the common value of `p`. At a disagreement predicting `0` it outputs `0`. At a
disagreement predicting `1` it outputs the common value of an agreeing child (the left one first),
and otherwise moves to a child predicting `1` (the left one first), outputting `0` if there is
none or at a leaf. -/
def walk (u z : Str) : ℕ → Str → Bool
  | 0, y => if d.agr u z y then d.p u z y false else false
  | n + 1, y =>
    if d.agr u z y then d.p u z y false
    else if !d.prd u z y then false
    else if d.agr u z (y ++ [false]) then d.p u z (y ++ [false]) false
    else if d.agr u z (y ++ [true]) then d.p u z (y ++ [true]) false
    else if d.prd u z (y ++ [false]) then walk u z n (y ++ [false])
    else if d.prd u z (y ++ [true]) then walk u z n (y ++ [true])
    else false

/-- The walk from the root. -/
def D (u z : Str) : Bool := d.walk u z (T.depth u) []

section Gap

variable {u z : Str} (hu : T.s u = false) (hno : ¬ d.Cert u z)
include hu hno

omit hno in
/-- If `u` is unsatisfiable, the two queries of a node compute `s z`. -/
private theorem gap_xor {y : Str} (hy : y.length ≤ T.depth u) (b : Bool) :
    xor (d.p u z y b) (T.s (d.q u z y b)) = T.s z := by
  have := d.spec u z y b hy
  simpa [TreeSystem.M, hu] using this.symm

/-- At an agreement of a gap, the common value is `s z`. -/
private theorem gap_agr {y : Str} (hy : y.length ≤ T.depth u) (ha : d.agr u z y = true) :
    d.p u z y false = T.s z := by
  by_contra hne
  apply hno
  have e0 := d.gap_xor (z := z) hu hy false
  have e1 := d.gap_xor (z := z) hu hy true
  simp only [agr, beq_iff_eq] at ha
  refine .agree y hy (by simpa [agr] using ha) ?_ ?_
  · cases h0 : d.p u z y false <;> cases hq : T.s (d.q u z y false) <;> cases hz : T.s z <;>
      simp_all
  · rw [← ha] at e1
    cases h0 : d.p u z y false <;> cases hq : T.s (d.q u z y true) <;> cases hz : T.s z <;>
      simp_all

omit hno in
/-- At a disagreement of a gap, one of the two queries is satisfiable. -/
private theorem gap_hasSat {y : Str} (hy : y.length ≤ T.depth u) (ha : d.agr u z y = false) :
    d.hasSat u z y = true := by
  have e0 := d.gap_xor (z := z) hu hy false
  have e1 := d.gap_xor (z := z) hu hy true
  simp only [agr, beq_eq_false_iff_ne, ne_eq] at ha
  simp only [hasSat]
  cases h0 : d.p u z y false <;> cases h1 : d.p u z y true <;>
    cases hq0 : T.s (d.q u z y false) <;> cases hq1 : T.s (d.q u z y true) <;> simp_all

/-- The root of a gap, if it is a disagreement, predicts `1`. -/
private theorem gap_root (ha : d.agr u z [] = false) : d.prd u z [] = true := by
  by_contra hp
  apply hno
  exact .root ha (by simpa using hp) (d.gap_hasSat hu (Nat.zero_le _) ha)

/-- A disagreeing leaf of a gap predicts `0`. -/
private theorem gap_leaf {y : Str} (hy : y.length = T.depth u) (ha : d.agr u z y = false) :
    d.prd u z y = false := by
  by_contra hp
  apply hno
  have hl : T.leaf u y = false := by
    have := T.s_sub_leaf u y hy
    rw [TreeSystem.s_sub_eq_false hu y (Nat.le_of_eq hy)] at this
    exact this.symm
  refine .leaf y hy ha ?_ (d.gap_hasSat hu (Nat.le_of_eq hy) ha)
  rw [hl]
  simpa using hp

/-- An internal triple of disagreements of a gap obeys the OR rule. -/
private theorem gap_node {y : Str} (hy : y.length < T.depth u) (ha : d.agr u z y = false)
    (ha0 : d.agr u z (y ++ [false]) = false) (ha1 : d.agr u z (y ++ [true]) = false) :
    d.prd u z y = (d.prd u z (y ++ [false]) || d.prd u z (y ++ [true])) := by
  by_contra hp
  apply hno
  have hl : ∀ c : Bool, (y ++ [c]).length ≤ T.depth u := fun c => by simp; omega
  exact .node y hy ha ha0 ha1 hp (d.gap_hasSat hu (Nat.le_of_lt hy) ha)
    (d.gap_hasSat hu (hl false) ha0) (d.gap_hasSat hu (hl true) ha1)

/-- The walk, started at a node that is an agreement or predicts `1`, outputs `s z`. -/
private theorem walk_eq_of_gap : ∀ (n : ℕ) (y : Str), y.length + n = T.depth u →
    (d.agr u z y = true ∨ d.prd u z y = true) → d.walk u z n y = T.s z := by
  intro n
  induction n with
  | zero =>
    intro y hy hp
    by_cases ha : d.agr u z y = true
    · simp [walk, ha, d.gap_agr hu hno (by omega) ha]
    · have ha' : d.agr u z y = false := by simpa using ha
      have hp' : d.prd u z y = true := hp.resolve_left ha
      have := d.gap_leaf hu hno (by omega) ha'
      simp_all
  | succ n ih =>
    intro y hy hp
    have hl : ∀ c : Bool, (y ++ [c]).length + n = T.depth u := fun c => by simp; omega
    have hl' : ∀ c : Bool, (y ++ [c]).length ≤ T.depth u := fun c => by simp; omega
    by_cases ha : d.agr u z y = true
    · simp [walk, ha, d.gap_agr hu hno (by omega) ha]
    · have ha' : d.agr u z y = false := by simpa using ha
      have hp' : d.prd u z y = true := hp.resolve_left ha
      by_cases ha0 : d.agr u z (y ++ [false]) = true
      · simp [walk, ha', hp', ha0, d.gap_agr hu hno (hl' false) ha0]
      by_cases ha1 : d.agr u z (y ++ [true]) = true
      · have ha0' : d.agr u z (y ++ [false]) = false := by simpa using ha0
        simp [walk, ha', hp', ha0', ha1, d.gap_agr hu hno (hl' true) ha1]
      · have ha0' : d.agr u z (y ++ [false]) = false := by simpa using ha0
        have ha1' : d.agr u z (y ++ [true]) = false := by simpa using ha1
        have hor := d.gap_node hu hno (by omega) ha' ha0' ha1'
        rw [hp'] at hor
        by_cases hp0 : d.prd u z (y ++ [false]) = true
        · simp [walk, ha', hp', ha0', ha1', hp0, ih _ (hl false) (Or.inr hp0)]
        · have hp0' : d.prd u z (y ++ [false]) = false := by simpa using hp0
          have hp1 : d.prd u z (y ++ [true]) = true := by simpa [hp0'] using hor.symm
          simp [walk, ha', hp', ha0', ha1', hp0', hp1, ih _ (hl true) (Or.inr hp1)]

/-- **The core of Lemma 6.** On a gap, the walk from the root outputs `s z`. -/
theorem D_eq_of_gap : d.D u z = T.s z := by
  refine d.walk_eq_of_gap hu hno _ [] (by simp) ?_
  by_cases ha : d.agr u z [] = true
  · exact Or.inl ha
  · exact Or.inr (d.gap_root hu hno (by simpa using ha))

end Gap

/-! ### The search of Lemma 6 -/

/-- The first `n` bits of the assignment found by `V`: fix the variables of `z` in turn, setting
the next one to `1` if `D u` finds the instance with that variable fixed to `1` satisfiable. -/
def assign (u z : Str) : ℕ → Str
  | 0 => []
  | n + 1 => assign u z n ++ [d.D u (T.sub z (assign u z n ++ [true]))]

/-- **`V s (u, z)`** of Remark 7: the assignment found for `z`, if it satisfies `z`. -/
def Vs (u z : Str) : Option Str :=
  if T.leaf z (d.assign u z (T.depth z)) then some (d.assign u z (T.depth z)) else none

/-- **`V (u, z)`** of Lemma 6: whether the search finds a satisfying assignment of `z`. -/
def V (u z : Str) : Bool := (d.Vs u z).isSome

private theorem length_assign (u z : Str) (n : ℕ) : (d.assign u z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [assign, ih]

private theorem Vs_eq_some_iff {u z a : Str} :
    d.Vs u z = some a ↔ a = d.assign u z (T.depth z) ∧ T.leaf z a = true := by
  unfold Vs
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun h' => h' ▸ ⟨rfl, h⟩, fun h' => h'.1.symm⟩
  · simp only [false_iff, not_and]
    intro h' h''
    exact h (h' ▸ h'')

/-- `V` accepts only satisfiable strings, whatever `u` is. -/
theorem s_eq_true_of_V {u z : Str} (h : d.V u z = true) : T.s z = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨rfl, hl⟩ := d.Vs_eq_some_iff.1 ha
  exact TreeSystem.s_eq_true_of_leaf (by simp [d.length_assign]) hl

/-- **The core of Lemma 6, for `V`.** If `u` is an unsatisfiable instance that no certificate
refutes, for any node of the tree of `z`, then `V u z` decides the satisfiability of `z`. -/
theorem V_eq_of_gap {u z : Str} (hu : T.s u = false)
    (hok : ∀ y : Str, y.length ≤ T.depth z → ¬ d.Cert (u := u) (T.sub z y)) :
    d.V u z = T.s z := by
  by_cases hz : T.s z = true
  · have key : ∀ n, n ≤ T.depth z → T.s (T.sub z (d.assign u z n)) = true := by
      intro n
      induction n with
      | zero => intro _; simpa [assign, T.s_sub_nil] using hz
      | succ n ih =>
        intro hn
        have hlt : n < T.depth z := hn
        have ih' := ih (Nat.le_of_lt hlt)
        have hlen := d.length_assign u z n
        have hor := T.s_sub_or z (d.assign u z n) (by omega)
        have hD : d.D u (T.sub z (d.assign u z n ++ [true])) =
            T.s (T.sub z (d.assign u z n ++ [true])) :=
          d.D_eq_of_gap hu (hok _ (by simp [hlen]; omega))
        simp only [assign, hD]
        rw [ih'] at hor
        cases hc : T.s (T.sub z (d.assign u z n ++ [true]))
        · rw [hc] at hor
          simpa using hor.symm
        · simpa using hc
    have := T.s_sub_leaf z (d.assign u z (T.depth z)) (d.length_assign u z _)
    rw [key _ (Nat.le_refl _)] at this
    have hl : T.leaf z (d.assign u z (T.depth z)) = true := this.symm
    simp [V, Vs, hl, hz]
  · have hz' : T.s z = false := by simpa using hz
    by_contra hne
    have : d.V u z = true := by
      cases h : d.V u z <;> simp_all
    exact hz (d.s_eq_true_of_V this)

end Decomp

end Cslib.Complexity.TwoQueries
