/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery

/-!
# The minimum, and the minimum and maximum together, by comparisons

Two specifications and two algorithms in cslib's comparison-query model `FreeM (LEQuery α)`, where
every comparison `a ≤ b` is an oracle query and everything else is free.

`Cslib.Query.IsMinAlg alg` says that against every oracle implementing a linear order, `alg xs`
returns a least element of every nonempty list `xs`; `Cslib.Query.IsMinMaxAlg alg` says the same
for a least and a greatest element returned together. Only linear orders are required, so a
lower bound proved from these specifications applies to every algorithm that is correct on
distinct keys.

`Cslib.Query.findMin` is the linear scan, which makes exactly `n - 1` comparisons on a list of
`n` elements. `Cslib.Query.findMinMax` processes the elements in pairs: it compares the two
elements of a pair with each other, then the smaller with the current minimum and the larger with
the current maximum. It makes exactly `⌈3n/2⌉ - 2` comparisons for `n ≥ 1` ([CLRS2009], Section
9.1; [Knuth1998], Section 5.3.3). Both are correct for total preorders with ties. The matching
lower bounds are in `CslibFrontier.Algorithms.Lean.Query.Select.MinMax.LowerBound`.

## Main definitions

* `Cslib.Query.IsMinAlg`, `Cslib.Query.IsMinMaxAlg`: correctness of a comparison algorithm for
  the minimum, and for the minimum and maximum together.
* `Cslib.Query.findMin`: the minimum by a linear scan.
* `Cslib.Query.findMinMax`: the minimum and maximum by pairwise comparison.

## Main results

* `Cslib.Query.findMin_correct`, `Cslib.Query.findMin_isMinAlg`: `findMin` returns a least
  element against every total preorder.
* `Cslib.Query.countQueries_findMin`, `Cslib.Query.findMin_upperBound`: `findMin` makes exactly
  `n - 1` comparisons under every oracle.
* `Cslib.Query.findMinMax_correct`, `Cslib.Query.findMinMax_isMinMaxAlg`: `findMinMax` returns a
  least and a greatest element against every total preorder.
* `Cslib.Query.countQueries_findMinMax`, `Cslib.Query.findMinMax_upperBound`: `findMinMax` makes
  exactly `(3n + 1) / 2 - 2 = ⌈3n/2⌉ - 2` comparisons under every oracle.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Section 9.1.
* [D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*][Knuth1998],
  Section 5.3.3.
* [I. Pohl, *A sorting problem and its complexity*][Pohl1972].
-/

public section

namespace Cslib.Query

variable {α : Type}

/-! ## Specifications -/

/-- `IsMinAlg alg` asserts that against every oracle implementing a linear order `r`, `alg xs`
returns an element of every nonempty list `xs` that is `r`-below all elements of `xs`. Nothing is
required on the empty list or against other oracles. -/
structure IsMinAlg (alg : List α → FreeM (LEQuery α) (Option α)) : Prop where
  /-- Against a linear order, the result on a nonempty list is a least element of the list. -/
  correct : ∀ (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι), (∀ a b, oracle (.le a b) = decide (r a b)) →
    ∀ xs : List α, xs ≠ [] → ∃ m, (alg xs).eval oracle = some m ∧ m ∈ xs ∧ ∀ x ∈ xs, r m x

/-- `IsMinMaxAlg alg` asserts that against every oracle implementing a linear order `r`, `alg xs`
returns a pair `(m, M)` of elements of every nonempty list `xs` with `m` below and `M` above all
elements of `xs`. Nothing is required on the empty list or against other oracles. -/
structure IsMinMaxAlg (alg : List α → FreeM (LEQuery α) (Option (α × α))) : Prop where
  /-- Against a linear order, the result on a nonempty list is a least and a greatest element of
  the list. -/
  correct : ∀ (r : α → α → Prop) [DecidableRel r] [IsLinearOrder α r]
    (oracle : {ι : Type} → LEQuery α ι → ι), (∀ a b, oracle (.le a b) = decide (r a b)) →
    ∀ xs : List α, xs ≠ [] → ∃ m M, (alg xs).eval oracle = some (m, M) ∧ m ∈ xs ∧ M ∈ xs ∧
      ∀ x ∈ xs, r m x ∧ r x M

/-! ## The linear scan -/

/-- Scan `xs`, keeping the smaller of the current minimum `m` and each new element. -/
def findMinFrom (m : α) : List α → FreeM (LEQuery α) α
  | [] => return m
  | x :: xs => do
    if ← LEQuery.ask m x then findMinFrom m xs else findMinFrom x xs

/-- The minimum of a list by a linear scan, or `none` for the empty list. -/
def findMin : List α → FreeM (LEQuery α) (Option α)
  | [] => return none
  | x :: xs => some <$> findMinFrom x xs

/-- The minimum of the empty list is `none`, found without comparisons. -/
@[simp] theorem findMin_nil : findMin ([] : List α) = pure none := by
  rw [findMin]

/-- The scan makes one comparison per remaining element. -/
@[simp] theorem countQueries_findMinFrom (oracle : {ι : Type} → LEQuery α ι → ι) (m : α)
    (xs : List α) : (findMinFrom m xs).countQueries oracle = xs.length := by
  induction xs generalizing m <;> simp [findMinFrom, LEQuery.ask, *, Nat.add_comm]

/-- `findMin` makes exactly `n - 1` comparisons on a list of `n` elements, under every oracle. -/
@[simp] theorem countQueries_findMin (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    (findMin xs).countQueries oracle = xs.length - 1 := by
  cases xs <;> simp [findMin]

/-- **Upper bound for the minimum**: `findMin` makes at most `n - 1` comparisons on lists of
length at most `n`, under every oracle. -/
theorem findMin_upperBound : UpperBound (findMin (α := α)) List.length (· - 1) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.sub_le_sub_right h 1)
    fun oracle xs => (countQueries_findMin oracle xs).le

private def IsLeastIn (r : α → α → Prop) (m : α) (xs : List α) : Prop :=
  m ∈ xs ∧ ∀ x ∈ xs, r m x

private theorem IsLeastIn.step {r : α → α → Prop} [IsTrans α r] {a b : α} {xs ys zs : List α}
    (h : IsLeastIn r a (b :: xs)) (hb : IsLeastIn r b ys)
    (hsub : ∀ z, z ∈ ys ∨ z ∈ xs ↔ z ∈ zs) : IsLeastIn r a zs :=
  ⟨(hsub a).mp ((List.mem_cons.mp h.1).elim (fun e => .inl (e ▸ hb.1)) .inr),
   fun z hz => ((hsub z).mpr hz).elim
     (fun h' => _root_.trans (h.2 _ (.head _)) (hb.2 z h')) (fun h' => h.2 z (.tail _ h'))⟩

private theorem pair_bounds {r : α → α → Prop} [DecidableRel r] [Std.Total r] (a b : α) :
    IsLeastIn r (if r a b then a else b) [a, b] ∧
      IsLeastIn (flip r) (if r a b then b else a) [a, b] := by
  by_cases h : r a b
  · simp [IsLeastIn, flip, h, (Std.Total.total a a).elim id id, (Std.Total.total b b).elim id id]
  · simp [IsLeastIn, flip, h, (Std.Total.total a a).elim id id, (Std.Total.total b b).elim id id,
      (Std.Total.total a b).resolve_left h]

private theorem findMinFrom_correct (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans α r] (oracle : {ι : Type} → LEQuery α ι → ι)
    (horacle : ∀ a b, oracle (.le a b) = decide (r a b)) (m : α) (xs : List α) :
    IsLeastIn r ((findMinFrom m xs).eval oracle) (m :: xs) := by
  induction xs generalizing m with
  | nil => exact ⟨.head _, by simp [findMinFrom, (Std.Total.total m m).elim id id]⟩
  | cons x xs ih =>
    simp only [findMinFrom, FreeM.eval_bind, LEQuery.ask, FreeM.eval_lift, horacle,
      decide_eq_true_eq]
    rw [apply_ite (FreeM.eval oracle), ← apply_ite (fun a => (findMinFrom a xs).eval oracle)]
    exact (ih _).step (pair_bounds (r := r) m x).1 (by simp [or_assoc])

/-- **Correctness of the linear scan.** Against an oracle implementing a total preorder `r`,
`findMin xs` returns an element of `xs` that is `r`-below all elements of `xs`, for every nonempty
list `xs`. No antisymmetry is assumed. -/
theorem findMin_correct (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {xs : List α} (hxs : xs ≠ []) :
    ∃ m, (findMin xs).eval oracle = some m ∧ m ∈ xs ∧ ∀ x ∈ xs, r m x := by
  obtain _ | ⟨y, ys⟩ := xs
  · contradiction
  exact ⟨_, by simp [findMin], findMinFrom_correct r oracle horacle y ys⟩

/-- `findMin` is a correct algorithm for the minimum. -/
theorem findMin_isMinAlg : IsMinAlg (findMin (α := α)) where
  correct r _ _ oracle horacle _ hxs := findMin_correct r oracle horacle hxs

/-! ## Pairwise comparison -/

/-- Process `xs` in pairs, starting from the current minimum `m` and maximum `M`: compare the two
elements of a pair with each other, then the smaller with `m` and the larger with `M`; a last
unpaired element is compared with both `m` and `M`. -/
def findMinMaxFrom (m M : α) : List α → FreeM (LEQuery α) (α × α)
  | [] => return (m, M)
  | [x] => do
    let m' := if ← LEQuery.ask m x then m else x
    let M' := if ← LEQuery.ask x M then M else x
    return (m', M')
  | x :: y :: xs => do
    let b ← LEQuery.ask x y
    let s := if b then x else y
    let l := if b then y else x
    let m' := if ← LEQuery.ask m s then m else s
    let M' := if ← LEQuery.ask l M then M else l
    findMinMaxFrom m' M' xs

/-- The minimum and maximum of a list by pairwise comparison, or `none` for the empty list. A list
of even length starts from the comparison of its first two elements, a list of odd length from its
first element. -/
def findMinMax : List α → FreeM (LEQuery α) (Option (α × α))
  | [] => return none
  | [x] => return some (x, x)
  | x :: y :: xs =>
    if xs.length % 2 = 0 then do
      let b ← LEQuery.ask x y
      some <$> findMinMaxFrom (if b then x else y) (if b then y else x) xs
    else
      some <$> findMinMaxFrom x x (y :: xs)

/-- From a given minimum and maximum, three comparisons per pair and two for a last unpaired
element. -/
@[simp] theorem countQueries_findMinMaxFrom (oracle : {ι : Type} → LEQuery α ι → ι) (m M : α) :
    ∀ xs : List α,
      (findMinMaxFrom m M xs).countQueries oracle = 3 * (xs.length / 2) + 2 * (xs.length % 2)
  | [] | [_] => by simp [findMinMaxFrom]
  | x :: y :: xs => by
    simp only [findMinMaxFrom, FreeM.countQueries_bind, LEQuery.ask, FreeM.countQueries_lift,
      FreeM.eval_lift, countQueries_findMinMaxFrom, List.length_cons]
    omega

/-- `findMinMax` makes exactly `(3n + 1) / 2 - 2 = ⌈3n/2⌉ - 2` comparisons on a list of `n`
elements, under every oracle (and none when `n ≤ 1`). -/
@[simp] theorem countQueries_findMinMax (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    (findMinMax xs).countQueries oracle = (3 * xs.length + 1) / 2 - 2 := by
  match xs with
  | [] | [_] => simp [findMinMax]
  | _ :: _ :: xs =>
    grind [findMinMax, FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_map,
      countQueries_findMinMaxFrom]

/-- **Upper bound for the minimum and maximum**: `findMinMax` makes at most `⌈3n/2⌉ - 2`
comparisons on lists of length at most `n`, under every oracle. -/
theorem findMinMax_upperBound :
    UpperBound (findMinMax (α := α)) List.length (fun n => (3 * n + 1) / 2 - 2) :=
  UpperBound.of_pointwise (fun _ _ h => by omega)
    fun oracle xs => (countQueries_findMinMax oracle xs).le

section Correctness

variable {r : α → α → Prop} [DecidableRel r]

private theorem findMinMaxFrom_correct [Std.Total r] [IsTrans α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    (m M : α) : ∀ xs : List α,
      IsLeastIn r ((findMinMaxFrom m M xs).eval oracle).1 (m :: xs) ∧
        IsLeastIn (flip r) ((findMinMaxFrom m M xs).eval oracle).2 (M :: xs)
  | [] =>
    ⟨⟨.head _, by simp [findMinMaxFrom, (Std.Total.total m m).elim id id]⟩,
     ⟨.head _, by simp [findMinMaxFrom, flip, (Std.Total.total M M).elim id id]⟩⟩
  | [x] => by
    simp only [findMinMaxFrom, FreeM.eval_bind, LEQuery.ask, FreeM.eval_lift, horacle,
      decide_eq_true_eq, FreeM.eval_pure]
    exact ⟨(pair_bounds (r := r) m x).1,
      by simpa only [IsLeastIn, List.mem_pair, forall_eq_or_imp, forall_eq, or_comm, and_comm]
        using (pair_bounds (r := r) x M).2⟩
  | x :: y :: xs => by
    have : IsTrans α (flip r) := ⟨fun _ _ _ h1 h2 => _root_.trans (r := r) h2 h1⟩
    simp only [findMinMaxFrom, FreeM.eval_bind, LEQuery.ask, FreeM.eval_lift, horacle,
      decide_eq_true_eq]
    exact ⟨((findMinMaxFrom_correct oracle horacle _ _ xs).1.step (zs := _ :: m :: xs)
        (pair_bounds (r := r) m _).1 (by simp [or_comm, or_left_comm, or_assoc])).step
        (pair_bounds (r := r) x y).1 (by simp [or_left_comm, or_assoc]),
      ((findMinMaxFrom_correct oracle horacle _ _ xs).2.step (zs := _ :: M :: xs)
        (pair_bounds (r := r) _ M).2 (by simp [or_assoc])).step
        (pair_bounds (r := r) x y).2 (by simp [or_left_comm, or_assoc])⟩

/-- **Correctness of pairwise comparison.** Against an oracle implementing a total preorder `r`,
`findMinMax xs` returns a pair `(m, M)` of elements of `xs` with `m` below and `M` above all
elements of `xs`, for every nonempty list `xs`. No antisymmetry is assumed. -/
theorem findMinMax_correct (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (oracle : {ι : Type} → LEQuery α ι → ι) (horacle : ∀ a b, oracle (.le a b) = decide (r a b))
    {xs : List α} (hxs : xs ≠ []) :
    ∃ m M, (findMinMax xs).eval oracle = some (m, M) ∧ m ∈ xs ∧ M ∈ xs ∧
      ∀ x ∈ xs, r m x ∧ r x M := by
  match xs, hxs with
  | [x], _ => exact ⟨x, x, rfl, by simp, by simp, by simp [(Std.Total.total x x).elim id id]⟩
  | x :: y :: xs, _ =>
    by_cases h : xs.length % 2 = 0
    · have : IsTrans α (flip r) := ⟨fun _ _ _ h1 h2 => _root_.trans (r := r) h2 h1⟩
      simp only [findMinMax, h, ↓reduceIte, FreeM.eval_bind, LEQuery.ask, FreeM.eval_lift,
        FreeM.eval_map, horacle, decide_eq_true_eq]
      have ⟨h1, h2⟩ := findMinMaxFrom_correct oracle horacle
        (if r x y then x else y) (if r x y then y else x) xs
      have h1' := h1.step (zs := x :: y :: xs) (pair_bounds (r := r) x y).1 (by simp [or_assoc])
      have h2' := h2.step (zs := x :: y :: xs) (pair_bounds (r := r) x y).2 (by simp [or_assoc])
      exact ⟨_, _, rfl, h1'.1, h2'.1, fun z hz => ⟨h1'.2 z hz, h2'.2 z hz⟩⟩
    · simp only [findMinMax, h, ↓reduceIte, FreeM.eval_map]
      have ⟨h1, h2⟩ := findMinMaxFrom_correct oracle horacle x x (y :: xs)
      exact ⟨_, _, rfl, h1.1, h2.1, fun z hz => ⟨h1.2 z hz, h2.2 z hz⟩⟩

end Correctness

/-- `findMinMax` is a correct algorithm for the minimum and maximum. -/
theorem findMinMax_isMinMaxAlg : IsMinMaxAlg (findMinMax (α := α)) where
  correct r _ _ oracle horacle _ hxs := findMinMax_correct r oracle horacle hxs

end Cslib.Query
