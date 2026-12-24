/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
public import Mathlib.Basic.Complex.BigOperators

/-!
# Local tests and exchange of forbidden assignments

An instance is a family of triples indexed by columns. A solution selects exactly
one incident column at each used label. A pattern pins at most `d` columns.
The tests act under those pins and any previously learned exclusions.

## Main definitions

* `Reject` permits polynomial calculus over any field at degree `2 * d`, or
  infeasibility of positive or signed integer moment systems. The integer
  coordinates of a positive matrix have one common positive denominator.
* `Survives` excludes rejection of the empty pattern after any finite history.
* `Joint` requires one positive matrix supporting separate signed solutions
  for every assignment in its support, with every nonzero pair entry `(i, j)`
  of each signed solution supported in both `G (i, j)` and `G (a, i)`.

* `onScope` and `Marginals` express marginal projection of pattern-indexed
  quantities onto larger scopes up to width `d`.

## Main results

* `row_input`, `pair_input`, `boolean_input`, `pinned_input` and `excluded_input`
  admit the exact-one encoding, Boolean equations, pins and learned products.
* `Solves.marginals` proves marginal consistency for every column of a solution.
* `Solves.refine_bit` refines an assignment by a fresh bit in every matrix entry.
* `Joint.nontrivial` bounds the width on unsatisfiable instances.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Number of selected elements of a finite set. -/
@[expose] public noncomputable def tally {α : Type} (s : Finset α) (a : α → Bool)
    := #(s.filter (fun i => a i))

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I]

open scoped Classical in
/-- Columns containing a specified label. -/
@[expose] public noncomputable def incidentAt (H : I → Finset J) (l : J) : Finset I :=
  univ.filter fun i => l ∈ H i

public theorem at_iff {H : I → Finset J} {l : J} {i : I} :
    i ∈ incidentAt H l ↔ l ∈ H i := by simp [incidentAt]

/-- Distinct unordered triples with exactly three incidences at each used label. -/
@[expose] public def Cubic (H : I → Finset J) :=
  Function.Injective H ∧ (∀ i, #(H i) = 3) ∧
    ∀ l, (incidentAt H l).Nonempty → #(incidentAt H l) = 3

/-- Every used label belongs to exactly one selected column. -/
@[expose] public def Cover (H : I → Finset J) (a : I → Bool) :=
  ∀ l, (incidentAt H l).Nonempty → tally (incidentAt H l) a = 1

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

open scoped Classical in
/-- Values on at most d columns. Values outside the specified set are ignored. -/
public structure Pattern (I : Type) (d : ℕ) where
  /-- Columns on which values are prescribed. -/
  vars : Finset I
  small : #vars ≤ d
  /-- Prescribed values, extended arbitrarily to the other columns. -/
  bits : I → Bool

variable {I J : Type} {L k q d r : ℕ}

open scoped Classical in
public noncomputable instance [Fintype I] : Fintype (Pattern I d) :=
  Fintype.ofInjective (fun a : Pattern I d => (a.vars, a.bits))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp)

/-- The assignment has all the values fixed by the pattern. -/
@[expose] public def matchesOn (a : Pattern I d) (x : I → Bool) := ∀ i ∈ a.vars, x i = a.bits i

/-- The pattern imposing no conditions. -/
@[expose] public def empty (I : Type) (d : ℕ) : Pattern I d := ⟨∅, by simp, fun _ => false⟩

variable [Fintype I]

/-- A local assignment satisfies all internal rows and every learned exclusion
whose entire scope is visible. The current pins are kept even outside U. -/
@[expose] public def Allowed (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (U : Finset I) (x : I → Bool) :=
  matchesOn a x ∧
  (∀ l, (incidentAt H l).Nonempty → incidentAt H l ⊆ U → tally (incidentAt H l) x = 1) ∧
  ∀ c ∈ F, c.vars ⊆ U → ¬ matchesOn c x

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I W : Type*} [AddCommGroup W]

variable [Fintype I]

/-- Nonnegative real quadratic form of an integer matrix. -/
@[expose] public def Positive (M : I → I → ℤ) :=
  ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * (M i j : ℝ)

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} [Fintype I] {d L r : ℕ} {K : Type} [Field K]
variable {H : I → Finset J} {F : Set (Pattern I d)} {a : Pattern I d}

/-- Interpret a Boolean assignment in the coefficient field. -/
@[expose] public def fieldBit (K : Type) [Field K] (x : Bool) : K := if x then 1 else 0

/-- An input may be any polynomial whose Boolean evaluation is local and zero
on every allowed completion of that scope, including pins and earlier exclusions. -/
@[expose] public def Input (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (p : MvPolynomial I K) :=
  ∃ U : Finset I, #U ≤ 2 * d ∧
    (∀ x y : I → Bool, (∀ i ∈ U, x i = y i) →
      eval (fieldBit K ∘ x) p = eval (fieldBit K ∘ y) p) ∧
    ∀ x, Allowed H F a U x → eval (fieldBit K ∘ x) p = 0

/-- Two patterns indexing an entry of a joint moment matrix. -/
public abbrev Pair (I : Type) (d : ℕ) := Pattern I d × Pattern I d

open scoped Classical in
/-- All columns inspected by the pair. -/
@[expose] public noncomputable def scope (u : Pair I d) := u.1.vars ∪ u.2.vars

/-- The assignment realizes both patterns. -/
@[expose] public def both (u : Pair I d) (x : I → Bool) := matchesOn u.1 x ∧ matchesOn u.2 x

open scoped Classical in
/-- The integer matrix of products of literal indicators at a Boolean assignment. -/
@[expose] public noncomputable def table (x : I → Bool) (u : Pair I d) : ℤ
    := if both u x then 1 else 0

/-- All affine identities on pairs of literal products that hold on an allowed
scope of at most 2d bits. In particular these include normalization, projection,
orthogonality and every lifted exact-one equality that fits the scope. -/
public structure Law (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) where
  /-- Linear combination of the entries. -/
  lhs : (Pair I d → ℤ) →+ ℤ
  /-- Value on every legal Boolean assignment on the indicated scope. -/
  rhs : ℤ
  valid : ∃ U : Finset I, #U ≤ 2 * d ∧
    (∀ m n, (∀ i, scope i ⊆ U → m i = n i) → lhs m = lhs n) ∧
    ∀ x, Allowed H F a U x → lhs (table x) = rhs

/-- All local affine identities hold with right sides scaled by n. -/
@[expose] public def Solves (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (n : ℕ) (g : Pair I d → ℤ) := ∀ l : Law H F a, l.lhs g = n • l.rhs

/-- Nonnegative joint counts with a positive common denominator and a positive quadratic form. -/
@[expose] public def Gram (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d)
    (n : ℕ) (g : Pair I d → ℤ) :=
  0 < n ∧ Positive (fun i j => g (i, j)) ∧ (∀ t, 0 ≤ g t) ∧ Solves H F a n g

open scoped Classical in
omit [Fintype I] in
public theorem scope_le (u : Pair I d) : #(scope u) ≤ 2 * d := by
  have := (card_union_le _ _).trans (Nat.add_le_add u.1.small u.2.small)
  unfold scope
  omega

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} [Fintype I] {d L r q k : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d}

/-- A test can use any list of locally valid input equations and any field.
The two feasibility tests allow all local affine consequences at once. -/
public inductive Reject (H : I → Finset J) (F : Set (Pattern I d)) (a : Pattern I d) : Prop
  | pc (K : Type) [Field K] (ps : List (MvPolynomial I K))
      (laws : ∀ p ∈ ps, Input H F a p) (refute : PC.RefutableInDegree ps (2 * d))
  | positive (failure : ¬ ∃ n G, Gram H F a n G)
  | integer (failure : ¬ ∃ z, Solves H F a 1 z)

/-- All weights are written with one common positive denominator, and every nonzero pair entry
`(i, j)` of each conditioned signed solution lies in the positive support of `G` (`0 < G (i, j)`)
and has positive anchor entry `0 < G (a, i)` (hence also `0 < G (a, j)` by `Solves.symm`). -/
@[expose] public def Joint (H : I → Finset J) (d : ℕ) :=
  ∃ (bad : Set (Pattern I d)), ∃ n G, Gram H bad (empty I d) n G ∧
    (∀ i, 0 < G (i, i) ↔ i ∉ bad) ∧
    ∀ a, a ∉ bad → ∃ z, Solves H bad a 1 z ∧
      ∀ i j, z (i, j) ≠ 0 → 0 < G (i, j) ∧ 0 < G (a, i)

/-- No finite history of discharging local probes yields rejection of the empty pattern. -/
@[expose] public def Survives (H : I → Finset J) (d : ℕ) :=
  ∀ log : ℕ → Set (Pattern I d), log 0 = ∅ →
    (∀ t a, a ∈ log (t + 1) → a ∈ log t ∨ Reject H (log t) a) →
    ∀ t, ¬ Reject H (log t) (empty I d)

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d n : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d} {g : Pair I d → ℤ}

private def entry (u : Pair I d) : (Pair I d → ℤ) →+ ℤ where
  toFun x := x u
  map_zero' := rfl
  map_add' _ _ := rfl

public theorem Solves.spec (h : Solves H F a n g) (u : Pair I d) (t : ℤ)
    (ht : ∀ x, Allowed H F a (scope u) x → table x u = t) : g u = n • t :=
  h ⟨entry u, t, scope u, scope_le u, fun _ _ he => he u Subset.rfl, ht⟩

open scoped Classical in
public theorem Solves.normalize (h : Solves H F a n g) : g (a, a) = (n : ℤ) := by
  simpa using h.spec (a, a) 1 (fun _ hx => ite_eq_left (show both (a, a) _ from ⟨hx.1, hx.1⟩))

open scoped Classical in
public theorem Solves.zero (h : Solves H F a n g) {i : Pattern I d}
    (hi : i ∈ F) : g (i, i) = 0 := by
  have he (x) (hx : Allowed H F a (scope (i, i)) x) : table x (i, i) = 0 :=
    ite_eq_right (fun hs => hx.2.2 i hi subset_union_left hs.1)
  simpa using h.spec (i, i) 0 he

open scoped Classical in
public theorem Solves.equal (h : Solves H F a n g) (i j : Pair I d)
    (le : #(scope i ∪ scope j) ≤ 2 * d)
    (he : ∀ x, Allowed H F a (scope i ∪ scope j) x → (both i x ↔ both j x)) :
    g i = g j := by
  have e := h ⟨entry i - entry j, 0, _, le,
    fun m t hm => by
      change m i - m j = t i - t j
      rw [hm i subset_union_left, hm j subset_union_right],
    fun x hx => by
      change table x i - table x j = 0
      simp only [table, he x hx, sub_self]⟩
  exact sub_eq_zero.mp (e.trans (smul_zero _))

open scoped Classical in
public theorem Solves.symm (h : Solves H F a n g) (i j : Pattern I d) :
    g (i, j) = g (j, i) := by
  apply h.equal
  · simpa only [scope, union_comm j.vars i.vars, union_self] using scope_le (i, j)
  · exact fun _ _ => and_comm

open scoped Classical in
public theorem Solves.anchor (h : Solves H F a n g) (j : Pattern I d) : g (j, j) = g (a, j) := by
  apply h.equal
  · have he : scope (j, j) ∪ scope (a, j) = scope (a, j) :=
      union_eq_right.mpr (by simp [scope])
    rw [he]
    exact scope_le _
  · exact fun _ hx => ⟨fun e => ⟨hx.1, e.1⟩, fun e => ⟨e.2, e.2⟩⟩

open scoped Classical in
public theorem Solves.forget (h : Solves H F a n g) {F' : Set (Pattern I d)} (hs : F' ⊆ F) :
    Solves H F' (empty I d) n g := by
  intro l
  obtain ⟨U, hu, dep, ok⟩ := l.valid
  exact h ⟨l.lhs, l.rhs, U, hu, dep, fun x hx =>
    ok x ⟨by simp [empty, matchesOn], hx.2.1, fun c hc => hx.2.2 c (hs hc)⟩⟩

open scoped Classical in
omit [Fintype I] in
/-- A pattern representing the assignment on `S`. Coordinates outside `S` are ignored. -/
@[expose] public noncomputable def onScope (S : Finset I) (hs : #S ≤ d) (b : S → Bool) :
    Pattern I d :=
  ⟨S, hs, fun i => if h : i ∈ S then b ⟨i, h⟩ else false⟩

open scoped Classical in
omit [Fintype I] in
/-- Projection from every larger scope up to the width bound. This also equates
pattern representatives differing only off their scope. -/
@[expose] public def Marginals {A : Type} [AddCommMonoid A] (f : Pattern I d → A) :=
  ∀ (i : Pattern I d) (S : Finset I) (hs : #S ≤ d), i.vars ⊆ S →
    f i = ∑ b : S → Bool, if matchesOn i (onScope S hs b).bits then f (onScope S hs b) else 0

open scoped Classical in
omit [Fintype I] in
private theorem table_marginal (x : I → Bool) (j : Pattern I d) :
    Marginals (fun i => table x (i, j)) := fun i S hs h => by
  rw [sum_eq_single (fun u : S => x u)]
  · have hb : matchesOn (onScope S hs fun u => x u) x :=
      fun u hu => by simp [onScope, show u ∈ S from hu]
    have eq : matchesOn i (onScope S hs fun u => x u).bits ↔ matchesOn i x :=
      forall₂_congr fun u hu => by simp [onScope, h hu]
    by_cases hm : matchesOn i x <;> simp [eq, table, both, hb, hm]
  · exact fun c _ hne => by
      simp [table, both, show ¬ matchesOn (onScope S hs c) x from fun hc =>
        hne (funext fun u => by simpa [onScope, u.property] using (hc u u.property).symm)]
  · simp

open scoped Classical in
/-- Every column of a solution satisfies marginal projection onto any larger scope up to width `d`.
-/
public theorem Solves.marginals (h : Solves H F a n g) (j : Pattern I d) :
    Marginals (fun i => g (i, j)) := fun i S hs hi => by
  let Fb := univ.filter fun b : S → Bool => matchesOn i (onScope S hs b).bits
  let D : (Pair I d → ℤ) →+ ℤ :=
    { toFun m := m (i, j) - ∑ b ∈ Fb, m (onScope S hs b, j)
      map_zero' := by simp
      map_add' _ _ := by simp [sum_add_distrib, add_sub_add_comm] }
  simpa [D, Fb, sum_filter, sub_eq_zero] using h ⟨D, 0, S ∪ j.vars,
    ((card_union_le _ _).trans (Nat.add_le_add hs j.small)).trans (by omega),
    fun _ _ eq => congrArg₂ (· - ·) (eq (i, j) (union_subset_union hi Subset.rfl))
      (sum_congr rfl fun b _ => eq (onScope S hs b, j) Subset.rfl),
    fun x _ => by simpa [D, Fb, sum_filter, sub_eq_zero] using table_marginal x j i S hs hi⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} [Fintype I] {d n : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d} {g : Pair I d → ℤ}
    {K : Type} [Field K]

public theorem boolean_input (hd : 0 < d) (i : I) :
    Input H F a ((X i : MvPolynomial I K) ^ 2 - X i) := by
  refine ⟨{i}, by simp; omega, ?_, ?_⟩
  · intro x y he
    simp [he i (by simp)]
  · intro x _
    cases e : x i <;> simp [e, fieldBit]

public theorem pinned_input (i : I) (hi : i ∈ a.vars) :
    Input H F a ((X i : MvPolynomial I K) - C (fieldBit K (a.bits i))) := by
  refine ⟨a.vars, by have := a.small; omega, ?_, ?_⟩
  · intro x y he
    simp [he i hi]
  · intro x hx
    simp [hx.1 i hi]

public theorem row_input (hd : 3 ≤ d) (hc : Cubic H) (l : J) (hl : (incidentAt H l).Nonempty) :
    Input H F a ((∑ i ∈ incidentAt H l, X i : MvPolynomial I K) - 1) := by
  refine ⟨incidentAt H l, by rw [hc.2.2 l hl]; omega, ?_, ?_⟩
  · intro x y he
    simp only [map_sub, map_sum, eval_X, Function.comp_apply, map_one]
    congr 1
    exact sum_congr rfl fun i hi => by rw [he i hi]
  · intro x hx
    have e := hx.2.1 l hl Subset.rfl
    simp only [map_sub, map_sum, eval_X, Function.comp_apply, map_one, fieldBit]
    rw [sum_boole]
    unfold tally at e
    rw [e, Nat.cast_one, sub_self]

open scoped Classical in
public theorem pair_input (hd : 3 ≤ d) (hc : Cubic H) (l : J) (i j : I)
    (hi : i ∈ incidentAt H l) (hj : j ∈ incidentAt H l) (hne : i ≠ j) :
    Input H F a ((X i : MvPolynomial I K) * X j) := by
  have hl : (incidentAt H l).Nonempty := ⟨i, hi⟩
  refine ⟨incidentAt H l, by rw [hc.2.2 l hl]; omega, ?_, ?_⟩
  · intro x y he
    simp [he i hi, he j hj]
  · intro x hx
    have e := hx.2.1 l hl Subset.rfl
    have bad : ¬ (x i = true ∧ x j = true) := by
      intro h
      have sub : ({i, j} : Finset I) ⊆ (incidentAt H l).filter (fun k => x k) :=
        insert_subset (mem_filter.mpr ⟨hi, h.1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj, h.2⟩))
      have ht := card_le_card sub
      unfold tally at e
      simp [hne, e] at ht
    cases ei : x i <;> cases ej : x j <;> simp [ei, ej, fieldBit] at bad ⊢

/-- The square-free product of the literals prescribed by a pattern. -/
@[expose] public noncomputable def literals (K : Type) [Field K] (b : Pattern I d)
    : MvPolynomial I K :=
  ∏ i ∈ b.vars, if b.bits i then X i else 1 - X i

public theorem excluded_input (b : Pattern I d) (hb : b ∈ F) : Input H F a (literals K b) := by
  refine ⟨b.vars, by have := b.small; omega, ?_, ?_⟩
  · intro x y he
    rw [literals, map_prod, map_prod]
    refine prod_congr rfl fun i hi => ?_
    split <;> simp [he i hi]
  · intro x hx
    have bad := hx.2.2 b hb Subset.rfl
    unfold matchesOn at bad
    push Not at bad
    obtain ⟨i, hi, hne⟩ := bad
    rw [literals, map_prod]
    apply prod_eq_zero hi
    cases ei : x i <;> cases eb : b.bits i <;> simp [ei, eb, fieldBit] at hne ⊢

open scoped Classical in
public theorem Solves.incompatible (h : Solves H F a n g) {i j : Pattern I d}
    {v : I} (hi : v ∈ i.vars) (hj : v ∈ j.vars) (hne : i.bits v ≠ j.bits v) :
    g (i, j) = 0 := by
  have he (x) (_ : Allowed H F a (scope (i, j)) x) : table x (i, j) = 0 :=
    ite_eq_right (fun hs => hne ((hs.1 v hi).symm.trans (hs.2 v hj)))
  simpa using h.spec (i, j) 0 he

open scoped Classical in
omit [Fintype I] in
/-- Update one bit and include it in the observed scope. -/
@[expose] public noncomputable def extend (i : Pattern I d) (v : I) (b : Bool) (h : #i.vars < d) :
    Pattern I d :=
  ⟨insert v i.vars, (card_insert_le _ _).trans h, Function.update i.bits v b⟩

open scoped Classical in
omit [Fintype I] in
public theorem extend_iff (i : Pattern I d) (v : I) (b : Bool) (h : #i.vars < d)
    (hv : v ∉ i.vars) (x : I → Bool) :
    matchesOn (extend i v b h) x ↔ matchesOn i x ∧ x v = b := by
  have he (j) (hj : j ∈ i.vars) : Function.update i.bits v b j = i.bits j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  simp only [matchesOn, extend, forall_mem_insert, Function.update_self]
  rw [and_comm]
  exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [he j hj])

open scoped Classical in
/-- Splitting one assignment by a fresh bit preserves every Gram coordinate. -/
public theorem Solves.refine_bit (h : Solves H F a n g) (i j : Pattern I d)
    (v : I) (hs : #i.vars < d) (hv : v ∉ i.vars) :
    g (i, j) = g (extend i v false hs, j) + g (extend i v true hs, j) := by
  let U := (insert v i.vars) ∪ j.vars
  let p := (i, j)
  let f := (extend i v false hs, j)
  let t := (extend i v true hs, j)
  let A : (Pair I d → ℤ) →+ ℤ :=
    { toFun := fun z => z p - (z f + z t)
      map_zero' := by simp
      map_add' := by intro x y; simp; omega }
  have le : scope p ⊆ U := union_subset_union (subset_insert _ _) Subset.rfl
  have he := h ⟨A, 0, U, scope_le t, fun x y eq => by
    change x p - (x f + x t) = y p - (y f + y t)
    rw [eq p le, eq f Subset.rfl, eq t Subset.rfl], fun x _ => by
      change table x p - (table x f + table x t) = 0
      cases hb : x v <;> by_cases hi : matchesOn i x <;>
        simp [table, both, p, f, t, extend_iff i v _ hs hv, hb, hi]⟩
  exact sub_eq_zero.mp (he.trans (smul_zero _))

public theorem Joint.nontrivial (h : Joint H d) (hn : ¬ ∃ x, Cover H x) :
    2 * d < Fintype.card I := by
  obtain ⟨bad, n, G, ⟨hp, _, _, cert⟩, _⟩ := h
  by_contra! hsmall
  let law : Law H bad (empty I d) :=
    ⟨0, 1, univ, by simpa using hsmall, fun _ _ _ => rfl, fun x hx =>
      (hn ⟨x, fun l hl => hx.2.1 l hl (subset_univ _)⟩).elim⟩
  have he := cert law
  change (0 : ℤ) = n • (1 : ℤ) at he
  simp at he
  omega

end Cslib.Logic.PL.CoupledFlow
