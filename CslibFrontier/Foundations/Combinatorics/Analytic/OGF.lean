/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
import CslibFrontier.Foundations.Combinatorics.Partition.RestrictedCount
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Unlabelled Combinatorial Classes and Ordinary Generating Functions

This module formalizes the symbolic method for unlabelled combinatorial classes and their
ordinary generating functions (OGFs) from Flajolet and Sedgewick, *Analytic Combinatorics*
[FlajoletSedgewick2009, Chapter I, §§I.1–I.3, I.5–I.6, pp. 16–48, 65–67, 86–87].

An unlabelled combinatorial class (`CombClass`) is a size-graded family of finite types
`carrier : ℕ → Type`, with counting sequence `count n = Fintype.card (carrier n)` and formal
ordinary generating function `ogf R = ∑_{n ≥ 0} (count n : R) X^n : R⟦X⟧`.

We formalize the admissible constructions of Chapter I — empty (`empty`), neutral (`epsilon`),
atomic (`atom`), disjoint union (`sum`), Cartesian product (`prod`), finite powers (`pow`),
sequences (`seq`, `seqPos`), pointing (`point`), multisets (`mset`), powersets (`pset`), and
substitution (`subst`) — together with their OGF transfer theorems, and apply them to classical
combinatorial families: binary words, integer compositions, binary (Catalan) trees, integer
partitions, and partitions into distinct parts.

In Flajolet–Sedgewick, the constructions `SEQ(B)`, `MSET(B)`, `PSET(B)`, and `CYC(B)` assume
`B_0 = ∅` (§I.2.1, p. 25; Theorem I.1, p. 27), and substitution `A ∘ B` assumes `B_0 = ∅`
(Appendix A.5, p. 731), ensuring finite size fibers and formal power series convergence. In this
module, that guard appears explicitly as `h0 : A.count 0 = 0` on `seq`, `seqPos`, and `mset`, and
`h0 : B.count 0 = 0` on `subst`. For `pset`, finite subsets of a finite size-`0` fiber `A_0` remain
finite (multiplying every count by `2 ^ A.count 0`), so `pset` and `hasProd_ogf_pset` omit the
guard and `hasProd_ogf_pset_of_count_zero` recovers the book's `k ≥ 1` Euler product under
`A.count 0 = 0`. The cycle construction (`CYC`) and Pólya `exp`–`log` forms are not formalized here.

## Main definitions

* `Cslib.Combinatorics.Analytic.CombClass`: an unlabelled size-graded finite combinatorial class.
* `Cslib.Combinatorics.Analytic.CombClass.count`: the counting sequence `a_n = |A_n|`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf`: the ordinary generating function `A(X) ∈ R⟦X⟧`.
* `Cslib.Combinatorics.Analytic.CombClass.Equiv`: size-preserving bijection between classes.
* `Cslib.Combinatorics.Analytic.CombClass.sum`: disjoint union `A + B`.
* `Cslib.Combinatorics.Analytic.CombClass.prod`: Cartesian product `A × B`.
* `Cslib.Combinatorics.Analytic.CombClass.seq`: sequence construction `SEQ(A)` for `A.count 0 = 0`.
* `Cslib.Combinatorics.Analytic.CombClass.point`: pointing `Θ A`.
* `Cslib.Combinatorics.Analytic.CombClass.mset`: multiset construction `MSET(A)` for
  `A.count 0 = 0`.
* `Cslib.Combinatorics.Analytic.CombClass.pset`: powerset construction `PSET(A)`.
* `Cslib.Combinatorics.Analytic.CombClass.subst`: substitution `A ∘ B` for `B.count 0 = 0`.
* `Cslib.Combinatorics.Analytic.CombClass.binaryWords`: binary strings `SEQ(Z + Z)`.
* `Cslib.Combinatorics.Analytic.CombClass.compositions`: integer compositions `SEQ(SEQ₊(Z))`.
* `Cslib.Combinatorics.Analytic.CombClass.binaryTrees`: plane binary trees graded by internal nodes.
* `Cslib.Combinatorics.Analytic.CombClass.intPartitions`: integer partitions `MSET(SEQ₊(Z))`.
* `Cslib.Combinatorics.Analytic.CombClass.distinctPartitions`: distinct partitions `PSET(SEQ₊(Z))`.

## Main results

* `Cslib.Combinatorics.Analytic.CombClass.ogf_sum`: OGF transfer for disjoint union.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_prod`: OGF transfer for Cartesian product.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_seq_mul`: `(1 - A(X)) * SEQ(A)(X) = 1`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_seq_inv`: `SEQ(A)(X) = (1 - A(X))⁻¹` over a field.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_point`: `Θ A(X) = X * A'(X)`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_subst`: `(A ∘ B)(X) = A(B(X))`.
* `Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_mset`: Euler product for `MSET(A)`.
* `Cslib.Combinatorics.Analytic.CombClass.hasProd_ogf_pset`: Euler product for `PSET(A)`.
* `Cslib.Combinatorics.Analytic.CombClass.count_binaryWords`: `binaryWords.count n = 2 ^ n`.
* `Cslib.Combinatorics.Analytic.CombClass.count_compositions_succ`:
  `compositions.count (n + 1) = 2 ^ n`.
* `Cslib.Combinatorics.Analytic.CombClass.binaryTreesEquiv`: symbolic isomorphism
  `T ≃ ε + Z × T × T`.
* `Cslib.Combinatorics.Analytic.CombClass.ogf_binaryTrees_eq`:
  `T(X) = 1 + X * T(X) ^ 2`.
* `Cslib.Combinatorics.Analytic.CombClass.count_binaryTrees`: `binaryTrees.count n = catalan n`.
* `Cslib.Combinatorics.Analytic.CombClass.count_intPartitions`:
  `intPartitions.count n = Fintype.card (Nat.Partition n)`.
* `Cslib.Combinatorics.Analytic.CombClass.count_distinctPartitions`:
  `distinctPartitions.count n = (Nat.Partition.distincts n).card`.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics*][FlajoletSedgewick2009], Chapter I,
  §§I.1–I.3, I.5–I.6 (pp. 16–48, 65–67, 86–87) and Appendix A.5 (p. 731).
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Cslib.Combinatorics.Analytic

/-- An unlabelled combinatorial class [FlajoletSedgewick2009, §I.1, Definition I.1, p. 16]:
a family of finite types indexed by nonnegative integer size `n : ℕ`. -/
structure CombClass where
  /-- Objects of size `n`. -/
  carrier : ℕ → Type
  /-- Finiteness of objects of each size `n`. -/
  instFintype : ∀ n, Fintype (carrier n)

namespace CombClass

attribute [instance] CombClass.instFintype

/-- The counting sequence `a_n = |A_n|` of an unlabelled combinatorial class
[FlajoletSedgewick2009, §I.1, Definition I.2, p. 16]. -/
@[expose] def count (C : CombClass) (n : ℕ) : ℕ :=
  Fintype.card (C.carrier n)

/-- The ordinary generating function (OGF) `∑_{n ≥ 0} a_n X^n` of a combinatorial class over a
semiring `R` [FlajoletSedgewick2009, §I.1, Definition I.4, Eq. (7), p. 19]. -/
@[expose] noncomputable def ogf (C : CombClass) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n => (C.count n : R)

/-- The `n`-th coefficient of `C.ogf R` is `(C.count n : R)`. -/
@[simp, scoped grind =]
theorem coeff_ogf (C : CombClass) (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (C.ogf R) = (C.count n : R) :=
  coeff_mk n _

/-- The constant coefficient of `C.ogf R` is `(C.count 0 : R)`. -/
@[simp, scoped grind =]
theorem constantCoeff_ogf (C : CombClass) (R : Type*) [Semiring R] :
    constantCoeff (C.ogf R) = (C.count 0 : R) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ogf]

/-- Mapping coefficients along a ring homomorphism preserves the OGF. -/
theorem ogf_map (C : CombClass) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    map f (C.ogf R) = C.ogf S := by
  ext n
  simp only [coeff_map, coeff_ogf, map_natCast]

/-- Over a characteristic-zero semiring, two classes have the same OGF iff they have the same
counting sequence. -/
theorem ogf_eq_iff_count_eq {A B : CombClass} (R : Type*) [Semiring R] [CharZero R] :
    A.ogf R = B.ogf R ↔ ∀ n, A.count n = B.count n := by
  simp only [PowerSeries.ext_iff, coeff_ogf, Nat.cast_inj]

/-- Size-preserving bijection (combinatorial isomorphism) between two combinatorial classes
[FlajoletSedgewick2009, §I.1, Definition I.3, p. 19]. -/
structure Equiv (A B : CombClass) where
  /-- Size-wise bijection between objects of size `n`. -/
  equiv : ∀ n, A.carrier n ≃ B.carrier n

/-- Reflexivity of combinatorial isomorphism. -/
@[expose] def Equiv.refl (A : CombClass) : A.Equiv A :=
  ⟨fun n => _root_.Equiv.refl (A.carrier n)⟩

/-- Symmetry of combinatorial isomorphism. -/
@[expose] def Equiv.symm {A B : CombClass} (e : A.Equiv B) : B.Equiv A :=
  ⟨fun n => (e.equiv n).symm⟩

/-- Transitivity of combinatorial isomorphism. -/
@[expose] def Equiv.trans {A B C : CombClass} (e₁ : A.Equiv B) (e₂ : B.Equiv C) : A.Equiv C :=
  ⟨fun n => (e₁.equiv n).trans (e₂.equiv n)⟩

/-- The size-`n` bijection of `Equiv.refl` is the identity equivalence. -/
@[simp]
theorem Equiv.refl_equiv (A : CombClass) (n : ℕ) :
    (Equiv.refl A).equiv n = _root_.Equiv.refl (A.carrier n) := rfl

/-- The size-`n` bijection of `e.symm` is `(e.equiv n).symm`. -/
@[simp]
theorem Equiv.symm_equiv {A B : CombClass} (e : A.Equiv B) (n : ℕ) :
    e.symm.equiv n = (e.equiv n).symm := rfl

/-- The size-`n` bijection of `e₁.trans e₂` is `(e₁.equiv n).trans (e₂.equiv n)`. -/
@[simp]
theorem Equiv.trans_equiv {A B C : CombClass} (e₁ : A.Equiv B) (e₂ : B.Equiv C) (n : ℕ) :
    (e₁.trans e₂).equiv n = (e₁.equiv n).trans (e₂.equiv n) := rfl

/-- Combinatorially isomorphic classes have the same counting sequence. -/
theorem Equiv.count_eq {A B : CombClass} (e : A.Equiv B) (n : ℕ) : A.count n = B.count n :=
  Fintype.card_congr (e.equiv n)

/-- Combinatorially isomorphic classes have the same ordinary generating function. -/
theorem Equiv.ogf_eq {A B : CombClass} (e : A.Equiv B) (R : Type*) [Semiring R] :
    A.ogf R = B.ogf R := by
  ext n
  simp only [coeff_ogf, e.count_eq]

/-! ### Empty, neutral, and atomic classes -/

/-- The empty combinatorial class `∅` with no objects of any size. -/
@[expose] def empty : CombClass := ⟨fun _ => Empty, fun _ => inferInstance⟩

/-- The empty class has count `0` at every size. -/
@[simp, scoped grind =]
theorem count_empty (n : ℕ) : empty.count n = 0 := Fintype.card_empty

/-- The OGF of the empty class is `0`. -/
@[simp, scoped grind =]
theorem ogf_empty (R : Type*) [Semiring R] : empty.ogf R = 0 := by
  ext n
  simp only [coeff_ogf, count_empty, Nat.cast_zero, map_zero]

/-- The neutral combinatorial class `ℰ` with a single object of size `0`
[FlajoletSedgewick2009, §I.2.1, p. 24; §I.2.2, Theorem I.1, p. 28]. -/
@[expose] def epsilon : CombClass where
  carrier | 0 => Unit | _ + 1 => Empty
  instFintype | 0 => inferInstance | _ + 1 => inferInstance

/-- The neutral class has count `1` at size `0` and `0` elsewhere. -/
@[simp, scoped grind =]
theorem count_epsilon (n : ℕ) : epsilon.count n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => dsimp only [count, epsilon]; exact Fintype.card_unique
  | succ _ => dsimp only [count, epsilon]; exact Fintype.card_empty

/-- The OGF of the neutral class is `1`. -/
@[simp, scoped grind =]
theorem ogf_epsilon (R : Type*) [Semiring R] : epsilon.ogf R = 1 := by
  ext n
  simp only [coeff_ogf, count_epsilon, coeff_one]
  split_ifs <;> simp

/-- The atomic combinatorial class `𝒵` with a single object of size `1`
[FlajoletSedgewick2009, §I.2.1, p. 24; §I.2.2, Theorem I.1, p. 28]. -/
@[expose] def atom : CombClass where
  carrier | 0 => Empty | 1 => Unit | _ + 2 => Empty
  instFintype | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance

/-- The atomic class has count `1` at size `1` and `0` elsewhere. -/
@[simp, scoped grind =]
theorem count_atom (n : ℕ) : atom.count n = if n = 1 then 1 else 0 := by
  rcases n with _ | _ | _
  · dsimp only [count, atom]; exact Fintype.card_empty
  · dsimp only [count, atom]; exact Fintype.card_unique
  · dsimp only [count, atom]; exact Fintype.card_empty

/-- The OGF of the atomic class is `X`. -/
@[simp, scoped grind =]
theorem ogf_atom (R : Type*) [Semiring R] : atom.ogf R = X := by
  ext n
  simp only [coeff_ogf, count_atom, coeff_X]
  split_ifs <;> simp

/-! ### Disjoint union, Cartesian product, and finite powers -/

/-- Disjoint union `A + B` of two combinatorial classes
[FlajoletSedgewick2009, §I.2.1, p. 25]. -/
@[expose] def sum (A B : CombClass) : CombClass :=
  ⟨fun n => A.carrier n ⊕ B.carrier n, fun _ => inferInstance⟩

/-- Counting sequence of a disjoint union. -/
@[simp, scoped grind =]
theorem count_sum (A B : CombClass) (n : ℕ) : (A.sum B).count n = A.count n + B.count n :=
  Fintype.card_sum

/-- OGF transfer theorem for disjoint union: `(A + B)(X) = A(X) + B(X)`
[FlajoletSedgewick2009, §I.2.2, Theorem I.1 (Sum), p. 27]. -/
@[simp, scoped grind =]
theorem ogf_sum (A B : CombClass) (R : Type*) [Semiring R] :
    (A.sum B).ogf R = A.ogf R + B.ogf R := by
  ext n
  simp only [coeff_ogf, count_sum, Nat.cast_add, map_add]

/-- Cartesian product `A × B` of two combinatorial classes, with additive size
[FlajoletSedgewick2009, §I.1, Definition I.6, Eqs. (11)–(12), p. 23; §I.2.1, p. 25]. -/
@[expose] def prod (A B : CombClass) : CombClass :=
  ⟨fun n => Σ k : Fin (n + 1), A.carrier k.val × B.carrier (n - k.val), fun _ => inferInstance⟩

/-- Counting sequence of a Cartesian product (Cauchy convolution). -/
theorem count_prod (A B : CombClass) (n : ℕ) :
    (A.prod B).count n = ∑ p ∈ antidiagonal n, A.count p.1 * B.count p.2 := by
  rw [count, prod, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  change ∑ k : Fin (n + 1), A.count k.val * B.count (n - k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => A.count k * B.count (n - k)),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- OGF transfer theorem for Cartesian product: `(A × B)(X) = A(X) * B(X)`
[FlajoletSedgewick2009, §I.1, Eq. (14), p. 23; §I.2.2, Theorem I.1 (Cartesian product), p. 27]. -/
@[simp, scoped grind =]
theorem ogf_prod (A B : CombClass) (R : Type*) [Semiring R] :
    (A.prod B).ogf R = A.ogf R * B.ogf R := by
  ext n
  simp only [coeff_ogf, count_prod, coeff_mul, Nat.cast_sum, Nat.cast_mul]

/-- The `k`-fold Cartesian power `A^k` of a combinatorial class
[FlajoletSedgewick2009, §I.2.2, Eq. (26), p. 30]. -/
@[expose] def pow (A : CombClass) : ℕ → CombClass
  | 0 => epsilon
  | k + 1 => A.prod (A.pow k)

/-- The `0`-th Cartesian power is the neutral class. -/
@[simp, scoped grind =]
theorem pow_zero (A : CombClass) : A.pow 0 = epsilon := rfl

/-- OGF transfer theorem for Cartesian powers: `(A^k)(X) = A(X)^k`
[FlajoletSedgewick2009, §I.2.2, Eq. (27), p. 31]. -/
@[simp, scoped grind =]
theorem ogf_pow (A : CombClass) (k : ℕ) (R : Type*) [Semiring R] :
    (A.pow k).ogf R = A.ogf R ^ k := by
  induction k with
  | zero => simp only [pow_zero, ogf_epsilon, _root_.pow_zero]
  | succ k ih => simp only [pow, ogf_prod, ih, pow_succ']

/-- If `A` has no size-`0` objects, then `A^k` has no objects of size `< k`. -/
theorem count_pow_eq_zero_of_lt {A : CombClass} (h0 : A.count 0 = 0) {k n : ℕ} (h : n < k) :
    (A.pow k).count n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow, count_prod]
    refine sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, h0, zero_mul]
    · rw [ih (by omega), mul_zero]

/-! ### Sequence construction -/

private theorem size_pos_of_count_zero {A : CombClass} (h0 : A.count 0 = 0)
    {m : ℕ} (a : A.carrier m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ((Fintype.card_eq_zero_iff.mp h0).false a).elim
  · exact hm

private theorem length_le_sum_sizes {A : CombClass} (h0 : A.count 0 = 0)
    (l : List (Σ m, A.carrier m)) : l.length ≤ (l.map Sigma.fst).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x.1 := size_pos_of_count_zero h0 x.2
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def powToList (A : CombClass) :
    ∀ {k n : ℕ}, (A.pow k).carrier n →
      { l : List (Σ m, A.carrier m) // l.length = k ∧ (l.map Sigma.fst).sum = n }
  | 0, 0, _ => ⟨[], rfl, rfl⟩
  | 0, _ + 1, x => Empty.elim x
  | k + 1, n, ⟨i, a, rest⟩ =>
    let r := powToList A rest
    ⟨⟨i.val, a⟩ :: r.val, by simp [r.property.1], by
      simp only [List.map_cons, List.sum_cons, r.property.2]
      exact Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)⟩

private def listToPow (A : CombClass) :
    ∀ (l : List (Σ m, A.carrier m)) {n : ℕ}, (l.map Sigma.fst).sum = n →
      (A.pow l.length).carrier n
  | [], 0, _ => ()
  | [], _ + 1, h => absurd h (by simp)
  | ⟨m, a⟩ :: xs, n, h =>
    have hm : m ≤ n := by simp only [List.map_cons, List.sum_cons] at h; omega
    have hxs : (xs.map Sigma.fst).sum = n - m := by
      simp only [List.map_cons, List.sum_cons] at h
      omega
    ⟨⟨m, Nat.lt_succ_of_le hm⟩, a, listToPow A xs hxs⟩

private theorem powToList_listToPow (A : CombClass) :
    ∀ (l : List (Σ m, A.carrier m)) {n : ℕ} (h : (l.map Sigma.fst).sum = n),
      (powToList A (listToPow A l h)).val = l
  | [], 0, _ => rfl
  | [], _ + 1, h => absurd h (by simp)
  | ⟨m, a⟩ :: xs, _, h => by
    dsimp only [listToPow, powToList]
    exact congrArg (⟨m, a⟩ :: ·) (powToList_listToPow A xs _)

private theorem listToPow_powToList (A : CombClass) :
    ∀ {k n : ℕ} (x : (A.pow k).carrier n),
      (⟨k, x⟩ : Σ k, (A.pow k).carrier n) =
        ⟨(powToList A x).val.length, listToPow A (powToList A x).val (powToList A x).property.2⟩
  | 0, 0, () => rfl
  | 0, _ + 1, x => Empty.elim x
  | k + 1, n, ⟨i, a, rest⟩ => by
    have ih := listToPow_powToList A rest
    rcases hr : powToList A rest with ⟨xs, hlen, hsum⟩
    rw [hr] at ih
    subst hlen
    have hrest : rest = listToPow A xs hsum := eq_of_heq (Sigma.mk.inj ih).2
    subst hrest
    have hpt := powToList_listToPow A xs hsum
    have hcongr : ∀ (l₁ l₂ : List (Σ m, A.carrier m))
        (h₁ : (l₁.map Sigma.fst).sum = n - i.val) (h₂ : (l₂.map Sigma.fst).sum = n - i.val),
        l₁ = l₂ →
        (⟨l₁.length + 1, ⟨i, a, listToPow A l₁ h₁⟩⟩ : Σ k, (A.pow k).carrier n) =
          ⟨l₂.length + 1, ⟨i, a, listToPow A l₂ h₂⟩⟩ := by
      rintro _ _ _ _ rfl
      rfl
    exact hcongr xs _ hsum (powToList A (listToPow A xs hsum)).property.2 hpt.symm

private def seqEquivPow (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (Σ k : Fin (n + 1), (A.pow k.val).carrier n) ≃
      { l : List (Σ m, A.carrier m) // (l.map Sigma.fst).sum = n } where
  toFun := fun ⟨_, x⟩ => ⟨(powToList A x).val, (powToList A x).property.2⟩
  invFun := fun ⟨l, hl⟩ =>
    ⟨⟨l.length, Nat.lt_succ_of_le (hl ▸ length_le_sum_sizes h0 l)⟩, listToPow A l hl⟩
  left_inv := fun ⟨⟨_, _⟩, x⟩ =>
    Sigma.ext (Fin.ext (powToList A x).property.1) (Sigma.mk.inj (listToPow_powToList A x)).2.symm
  right_inv := fun ⟨l, hl⟩ => Subtype.ext (powToList_listToPow A l hl)

/-- The sequence combinatorial class `SEQ(A)` of finite lists of objects in `A` with additive size
[FlajoletSedgewick2009, §I.2.1, pp. 25–26; §I.2.2, Theorem I.1, p. 27]. The guard
`h0 : A.count 0 = 0` corresponds directly to the book's well-definedness and admissibility
assumption `B_0 = ∅` (pp. 25, 27), which is necessary and sufficient for every size fiber of
`SEQ(A)` to be finite and for the quasi-inverse `(1 - A(X))⁻¹` to converge formally
(p. 28; Appendix A.5, p. 731). -/
def seq (A : CombClass) (h0 : A.count 0 = 0) : CombClass where
  carrier n := { l : List (Σ m, A.carrier m) // (l.map Sigma.fst).sum = n }
  instFintype n := Fintype.ofEquiv _ (seqEquivPow A h0 n)

-- `noncomputable` is required by Lean's `module` compiler while `seq` remains unexposed.
/-- Public carrier equivalence identifying `(A.seq h0).carrier n` with lists of elements of `A`
whose sizes sum to `n`. -/
noncomputable def seqCarrierEquiv (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (A.seq h0).carrier n ≃ { l : List (Σ m, A.carrier m) // (l.map Sigma.fst).sum = n } :=
  _root_.Equiv.refl _

/-- Counting sequence of `SEQ(A)` as a finite sum over sequence lengths `k ≤ n`. -/
theorem count_seq (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (A.seq h0).count n = ∑ k ∈ range (n + 1), (A.pow k).count n := by
  have hc := (@Fintype.card_congr _ _ _ ((A.seq h0).instFintype n) (seqEquivPow A h0 n)).symm
  rw [count, hc, Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun k => (A.pow k).count n) (n + 1)

/-- There is a unique empty sequence of size `0`. -/
@[simp, scoped grind =]
theorem count_seq_zero (A : CombClass) (h0 : A.count 0 = 0) : (A.seq h0).count 0 = 1 := by
  simp [count_seq]

/-- Recurrence for the counting sequence of `SEQ(A)` at positive sizes:
`s_{n+1} = ∑_{i+j = n+1} a_i s_j`. -/
theorem count_seq_succ (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (A.seq h0).count (n + 1) =
      ∑ p ∈ antidiagonal (n + 1), A.count p.1 * (A.seq h0).count p.2 := by
  rw [count_seq, sum_range_succ', pow_zero, count_epsilon, ite_eq_right (Nat.succ_ne_zero n),
    add_zero]
  simp_rw [pow, count_prod]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum]
  have hsum : p.1 + p.2 = n + 1 := mem_antidiagonal.mp hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · simp [h1, h0]
  · congr 1
    rw [count_seq]
    refine (sum_subset (range_mono (by omega)) fun k _ hk => ?_).symm
    exact count_pow_eq_zero_of_lt h0 (by simpa [mem_range] using hk)

/-- Semiring OGF equation for sequences: `SEQ(A)(X) = 1 + A(X) * SEQ(A)(X)`. -/
theorem ogf_seq_eq (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [Semiring R] :
    (A.seq h0).ogf R = 1 + A.ogf R * (A.seq h0).ogf R := by
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    simp only [coeff_ogf, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      zero_add, coeff_mul, count_seq_succ, Nat.cast_sum, Nat.cast_mul]

/-- OGF transfer theorem for sequences over a ring: `(1 - A(X)) * SEQ(A)(X) = 1`, where
`h0 : A.count 0 = 0` is the source's admissibility condition `B_0 = ∅`
[FlajoletSedgewick2009, §I.2.2, Theorem I.1 (Sequence), pp. 27–28; Appendix A.5, p. 731]. -/
@[simp, scoped grind =]
theorem ogf_seq_mul (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [Ring R] :
    (1 - A.ogf R) * (A.seq h0).ogf R = 1 := by
  rw [sub_mul, one_mul]
  exact sub_eq_of_eq_add (ogf_seq_eq A h0 R)

/-- OGF transfer theorem for sequences over a field: `SEQ(A)(X) = (1 - A(X))⁻¹`, where
`h0 : A.count 0 = 0` is the source's admissibility condition `B_0 = ∅`
[FlajoletSedgewick2009, §I.2.2, Theorem I.1 (Sequence), pp. 27–28]. -/
@[scoped grind =]
theorem ogf_seq_inv (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K] :
    (A.seq h0).ogf K = (1 - A.ogf K)⁻¹ := by
  have hc : constantCoeff (1 - A.ogf K) ≠ 0 := by simp [h0]
  refine (eq_inv_iff_mul_eq_one hc).mpr ?_
  rw [mul_comm]
  exact ogf_seq_mul A h0 K

/-- Non-empty sequences `SEQ₊(A) = A × SEQ(A)` for a class satisfying the admissibility guard
`A.count 0 = 0` (`B_0 = ∅`) [FlajoletSedgewick2009, §I.2.2, Eq. (26), p. 30]. -/
@[expose] def seqPos (A : CombClass) (h0 : A.count 0 = 0) : CombClass :=
  A.prod (A.seq h0)

/-- Non-empty sequences have no objects of size `0`. -/
@[simp, scoped grind =]
theorem count_seqPos_zero (A : CombClass) (h0 : A.count 0 = 0) : (A.seqPos h0).count 0 = 0 := by
  simp [seqPos, count_prod, h0]

/-- OGF of non-empty sequences: `SEQ₊(A)(X) = A(X) * SEQ(A)(X)`. -/
@[simp, scoped grind =]
theorem ogf_seqPos (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [Semiring R] :
    (A.seqPos h0).ogf R = A.ogf R * (A.seq h0).ogf R :=
  ogf_prod A (A.seq h0) R

/-- Ring OGF relation for non-empty sequences: `(1 - A(X)) * SEQ₊(A)(X) = A(X)`. -/
theorem ogf_seqPos_mul (A : CombClass) (h0 : A.count 0 = 0) (R : Type*) [Ring R] :
    (1 - A.ogf R) * (A.seqPos h0).ogf R = A.ogf R := by
  have hcomm : (1 - A.ogf R) * A.ogf R = A.ogf R * (1 - A.ogf R) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
  rw [ogf_seqPos, ← mul_assoc, hcomm, mul_assoc, ogf_seq_mul, mul_one]

/-! ### Pointing -/

/-- The pointing construction `Θ A`, distinguishing one of the `n` atoms of a size-`n` object
[FlajoletSedgewick2009, §I.6.2, Definition I.14, p. 86]. -/
@[expose] def point (A : CombClass) : CombClass :=
  ⟨fun n => Fin n × A.carrier n, fun _ => inferInstance⟩

/-- Pointing multiplies the `n`-th count by `n`. -/
@[simp, scoped grind =]
theorem count_point (A : CombClass) (n : ℕ) : A.point.count n = n * A.count n := by
  rw [count, point]
  exact (Fintype.card_prod _ _).trans (by simp [count])

/-- OGF transfer theorem for pointing: `(Θ A)(X) = X * A'(X)`
[FlajoletSedgewick2009, §I.6.2, Theorem I.4 (Pointing), p. 87]. -/
@[simp, scoped grind =]
theorem ogf_point (A : CombClass) (R : Type*) [CommSemiring R] :
    A.point.ogf R = X * derivative (A.ogf R) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_ogf, count_point, coeff_succ_X_mul, coeff_derivative,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]

/-! ### Substitution -/

private def substEquivFin (A B : CombClass) (h0 : B.count 0 = 0) (n : ℕ) :
    (Σ k : Fin (n + 1), A.carrier k.val × (B.pow k.val).carrier n) ≃
      (Σ k : ℕ, A.carrier k × (B.pow k).carrier n) where
  toFun := fun ⟨k, a, bs⟩ => ⟨k.val, a, bs⟩
  invFun := fun ⟨k, a, bs⟩ =>
    have hk : k ≤ n := by
      by_contra hlt
      exact (Fintype.card_eq_zero_iff.mp (count_pow_eq_zero_of_lt h0 (Nat.lt_of_not_ge hlt))).false
        bs
    ⟨⟨k, Nat.lt_succ_of_le hk⟩, a, bs⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Combinatorial substitution `A ∘ B`, replacing each of the `k` atoms of an `A`-object by a
`B`-object [FlajoletSedgewick2009, §I.6.2, Definition I.14, p. 87; Appendix A.5, p. 731]. The guard
`h0 : B.count 0 = 0` enforces the source's size-zero exclusion `C_0 = ∅` (`[z^0] C(z) = 0`),
guaranteeing finite size fibers (`k ≤ n`) for arbitrary infinite `A` and well-defined formal power
series composition `A(B(X))`. -/
def subst (A B : CombClass) (h0 : B.count 0 = 0) : CombClass where
  carrier n := Σ k : ℕ, A.carrier k × (B.pow k).carrier n
  instFintype n := Fintype.ofEquiv _ (substEquivFin A B h0 n)

-- `noncomputable` is required by Lean's `module` compiler while `subst` remains unexposed.
/-- Public carrier equivalence identifying `(A.subst B h0).carrier n` with dependent triples
`Σ k, A.carrier k × (B.pow k).carrier n`. -/
noncomputable def substCarrierEquiv (A B : CombClass) (h0 : B.count 0 = 0) (n : ℕ) :
    (A.subst B h0).carrier n ≃ Σ k : ℕ, A.carrier k × (B.pow k).carrier n :=
  _root_.Equiv.refl _

/-- Counting sequence of combinatorial substitution. -/
theorem count_subst (A B : CombClass) (h0 : B.count 0 = 0) (n : ℕ) :
    (A.subst B h0).count n = ∑ k ∈ range (n + 1), A.count k * (B.pow k).count n := by
  have hc :=
    (@Fintype.card_congr _ _ _ ((A.subst B h0).instFintype n) (substEquivFin A B h0 n)).symm
  rw [count, hc, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  exact Fin.sum_univ_eq_sum_range (fun k => A.count k * (B.pow k).count n) (n + 1)

/-- OGF transfer theorem for substitution: `(A ∘ B)(X) = A(B(X))`, where `h0 : B.count 0 = 0` is
the formal-composition guard `[z^0] B(z) = 0` (`C_0 = ∅`)
[FlajoletSedgewick2009, §I.6.2, Theorem I.4 (Substitution), p. 87; Appendix A.5, p. 731]. -/
@[simp, scoped grind =]
theorem ogf_subst (A B : CombClass) (h0 : B.count 0 = 0) (R : Type*) [CommRing R] :
    (A.subst B h0).ogf R = (A.ogf R).subst (B.ogf R) := by
  have hb : HasSubst (B.ogf R) := HasSubst.of_constantCoeff_zero' (by simp [h0])
  ext n
  rw [coeff_ogf, count_subst, coeff_subst' hb, Nat.cast_sum,
    finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [← ogf_pow, coeff_ogf, coeff_ogf, smul_eq_mul, Nat.cast_mul]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [coe_range, Set.mem_Iio]
    by_contra hge
    apply hk
    rw [← ogf_pow, coeff_ogf, coeff_ogf, count_pow_eq_zero_of_lt h0 (by omega),
      Nat.cast_zero, smul_zero]

/-! ### Multiset and powerset constructions (Euler products) -/

private abbrev ShiftIdx (A : CombClass) (s : Finset ℕ) := Σ i : s, A.carrier (i.val + 1)

private def shiftEmb (A : CombClass) (s : Finset ℕ) :
    ShiftIdx A s ↪ (Σ k : ℕ, A.carrier k) where
  toFun := fun ⟨i, a⟩ => ⟨i.val + 1, a⟩
  inj' := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
    have hij : i = j := by have := congrArg Sigma.fst h; dsimp at this; omega
    subst hij
    cases h
    rfl

private theorem support_subset_shiftEmb {A : CombClass} (h0 : A.count 0 = 0) {n : ℕ}
    {s : Finset ℕ} (hs : range n ⊆ s) {f : (Σ k, A.carrier k) →₀ ℕ}
    (hf : f.sum (fun x c => c * x.1) = n) :
    f.support ⊆ univ.map (shiftEmb A s) := by
  intro y hy
  have hpos : 0 < f y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
  have hy1 : 0 < y.1 := size_pos_of_count_zero h0 y.2
  have hle : y.1 ≤ n := by
    have h1 := single_le_sum (f := fun x => f x * x.1) (fun _ _ => Nat.zero_le _) hy
    rw [Finsupp.sum] at hf
    nlinarith
  obtain ⟨k, a⟩ := y
  rcases k with _ | k
  · dsimp only at hy1
    omega
  · exact mem_map.mpr ⟨⟨⟨k, hs (mem_range.mpr (by dsimp at hle; omega))⟩, a⟩, mem_univ _, rfl⟩

private abbrev msetFilter (A : CombClass) (s : Finset ℕ) (n : ℕ) [DecidableEq (ShiftIdx A s)] :=
  (univ.finsuppAntidiag n).filter fun l : ShiftIdx A s →₀ ℕ => ∀ x, (x.1.val + 1) ∣ l x

private theorem msetToAntidiag_mem {A : CombClass} (h0 : A.count 0 = 0) {n : ℕ} {s : Finset ℕ}
    (hs : range n ⊆ s) [DecidableEq (ShiftIdx A s)]
    {f : (Σ k, A.carrier k) →₀ ℕ} (hf : f.sum (fun x c => c * x.1) = n) :
    (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
      f (shiftEmb A s x) * (x.1.val + 1)) ∈ msetFilter A s n := by
  rw [mem_filter, mem_finsuppAntidiag]
  refine ⟨⟨?_, subset_univ _⟩, fun x => by simp [dvd_mul_left]⟩
  have hsub := support_subset_shiftEmb h0 hs hf
  rw [← hf, Finsupp.sum]
  calc ∑ x : ShiftIdx A s, f (shiftEmb A s x) * (x.1.val + 1)
      = ∑ y ∈ univ.map (shiftEmb A s), f y * y.1 := by rw [sum_map]; rfl
    _ = ∑ y ∈ f.support, f y * y.1 :=
        (sum_subset hsub fun y _ hy => by simp [Finsupp.notMem_support_iff.mp hy]).symm

private theorem antidiagToMset_sum {A : CombClass} {n : ℕ} {s : Finset ℕ}
    [DecidableEq (ShiftIdx A s)] {l : ShiftIdx A s →₀ ℕ} (hl : l ∈ msetFilter A s n) :
    ((Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
        l x / (x.1.val + 1)).mapDomain (shiftEmb A s)).sum (fun x c => c * x.1) = n := by
  rw [mem_filter, mem_finsuppAntidiag] at hl
  rw [Finsupp.sum_mapDomain_index_inj (shiftEmb A s).injective,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  have hterm : ∀ x : ShiftIdx A s,
      (Finsupp.equivFunOnFinite.symm fun x => l x / (x.1.val + 1)) x * (shiftEmb A s x).1 =
        l x := fun x => by
    change l x / (x.1.val + 1) * (x.1.val + 1) = l x
    exact Nat.div_mul_cancel (hl.2 x)
  simpa only [hterm] using hl.1.1

private theorem msetEquivAntidiag_left_inv {A : CombClass} (h0 : A.count 0 = 0) {n : ℕ}
    {s : Finset ℕ} (hs : range n ⊆ s) {f : (Σ k, A.carrier k) →₀ ℕ}
    (hf : f.sum (fun x c => c * x.1) = n) :
    (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
      (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
        f (shiftEmb A s x) * (x.1.val + 1)) x / (x.1.val + 1)).mapDomain (shiftEmb A s) = f := by
  ext y
  by_cases hy : ∃ x, shiftEmb A s x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective (shiftEmb A s).injective]
    simp [Nat.mul_div_cancel _ (Nat.succ_pos _)]
  · have hnot : y ∉ f.support := fun h => by
      obtain ⟨x, _, rfl⟩ := mem_map.mp (support_subset_shiftEmb h0 hs hf h)
      exact hy ⟨x, rfl⟩
    rw [Finsupp.mapDomain_of_notMem_range _ _ hy, Finsupp.notMem_support_iff.mp hnot]

private theorem msetEquivAntidiag_right_inv {A : CombClass} {n : ℕ} {s : Finset ℕ}
    [DecidableEq (ShiftIdx A s)] {l : ShiftIdx A s →₀ ℕ} (hl : l ∈ msetFilter A s n) :
    (Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
      ((Finsupp.equivFunOnFinite.symm fun x : ShiftIdx A s =>
        l x / (x.1.val + 1)).mapDomain (shiftEmb A s)) (shiftEmb A s x) * (x.1.val + 1)) = l := by
  rw [mem_filter] at hl
  ext x
  simp [Finsupp.mapDomain_apply_of_injective (shiftEmb A s).injective,
    Nat.div_mul_cancel (hl.2 x)]

private noncomputable def msetEquivAntidiag (A : CombClass) (h0 : A.count 0 = 0) {n : ℕ}
    {s : Finset ℕ} (hs : range n ⊆ s) [DecidableEq (ShiftIdx A s)] :
    { f : (Σ k, A.carrier k) →₀ ℕ // f.sum (fun x c => c * x.1) = n } ≃ msetFilter A s n where
  toFun := fun ⟨f, hf⟩ =>
    ⟨Finsupp.equivFunOnFinite.symm fun x => f (shiftEmb A s x) * (x.1.val + 1),
      msetToAntidiag_mem h0 hs hf⟩
  invFun := fun ⟨l, hl⟩ =>
    ⟨(Finsupp.equivFunOnFinite.symm fun x => l x / (x.1.val + 1)).mapDomain (shiftEmb A s),
      antidiagToMset_sum hl⟩
  left_inv := fun ⟨_, hf⟩ => Subtype.ext (msetEquivAntidiag_left_inv h0 hs hf)
  right_inv := fun ⟨_, hl⟩ => Subtype.ext (msetEquivAntidiag_right_inv hl)

/-- The multiset combinatorial class `MSET(A)` of finite multisets of objects in `A` with additive
size [FlajoletSedgewick2009, §I.2.1, p. 26; §I.2.2, Theorem I.1 (Multiset), pp. 27, 29]. The guard
`h0 : A.count 0 = 0` corresponds directly to the book's admissibility assumption `B_0 = ∅`
(pp. 27, 29), without which arbitrary repetitions of a size-`0` object make nonempty size fibers
infinite and the Euler factor `(1 - X^0)⁻¹` is undefined. -/
noncomputable def mset (A : CombClass) (h0 : A.count 0 = 0) : CombClass where
  carrier n := { f : (Σ k, A.carrier k) →₀ ℕ // f.sum (fun x c => c * x.1) = n }
  instFintype n :=
    open scoped Classical in
    Fintype.ofEquiv _ (msetEquivAntidiag A h0 (s := range n) Subset.rfl).symm

/-- Public carrier equivalence identifying `(A.mset h0).carrier n` with finitely supported
multiplicity functions summing to `n`. -/
noncomputable def msetCarrierEquiv (A : CombClass) (h0 : A.count 0 = 0) (n : ℕ) :
    (A.mset h0).carrier n ≃ { f : (Σ k, A.carrier k) →₀ ℕ // f.sum (fun x c => c * x.1) = n } :=
  _root_.Equiv.refl _

private theorem coeff_prod_mset_of_subset (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K]
    {n : ℕ} {s : Finset ℕ} (hs : range n ⊆ s) :
    coeff n (∏ i ∈ s, ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ A.count (i + 1)) =
      ((A.mset h0).count n : K) := by
  classical
  have hprod :
      ∏ i ∈ s, ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ A.count (i + 1) =
        ∏ x : ShiftIdx A s, (1 - (X : K⟦X⟧) ^ (x.1.val + 1))⁻¹ := by
    rw [Fintype.prod_sigma]
    simp only [prod_const, card_univ, count]
    exact (prod_coe_sort s fun i =>
      ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ Fintype.card (A.carrier (i + 1))).symm
  rw [hprod, coeff_prod]
  simp_rw [Cslib.ForMathlib.PowerSeries.coeff_inv_one_sub_X_pow (Nat.succ_pos _), prod_boole]
  let p : (ShiftIdx A s →₀ ℕ) → Prop := fun l => ∀ x, (x.1.val + 1) ∣ l x
  refine (Eq.trans ?_ (sum_boole (R := K) p (univ.finsuppAntidiag n))).trans ?_
  · exact sum_congr rfl fun l _ => by simp [p]
  · have he := (@Fintype.card_congr _ _ ((A.mset h0).instFintype n) _
      (msetEquivAntidiag A h0 hs)).symm
    rw [← Fintype.card_coe, he]
    rfl

/-- Finite Euler product truncation for `MSET(A)` over a field `K`: for every `n ≤ N`,
`[X^n] ∏_{k = 1}^N (1 - X^k)⁻¹ ^ a_k = (A.mset h0).count n`
[FlajoletSedgewick2009, §I.2.2, Eq. (25), pp. 29–30]. -/
theorem coeff_prod_mset_inv_eq (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K]
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ k ∈ Icc 1 N, ((1 - (X : K⟦X⟧) ^ k)⁻¹) ^ A.count k) = ((A.mset h0).count n : K) := by
  rw [← Ico_succ_right_eq_Icc, prod_Ico_eq_prod_range, Order.succ_eq_add_one, Nat.add_sub_cancel]
  simpa only [add_comm 1] using coeff_prod_mset_of_subset A h0 K (range_mono hn)

/-- Infinite Euler product OGF transfer theorem for `MSET(A)` in the formal power series topology
(Euler-product form): `∏_{k ≥ 1} (1 - X^k)⁻¹ ^ a_k = MSET(A)(X)`, where `h0 : A.count 0 = 0` is
the source's admissibility assumption `B_0 = ∅`
[FlajoletSedgewick2009, §I.2.2, Theorem I.1 (Multiset), p. 27; Eq. (25), pp. 29–30]. -/
theorem hasProd_ogf_mset (A : CombClass) (h0 : A.count 0 = 0) (K : Type*) [Field K]
    [TopologicalSpace K] :
    HasProd (fun i : ℕ => ((1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) ^ A.count (i + 1))
      ((A.mset h0).ogf K) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := range n) fun s hs => ?_
  rw [coeff_ogf]
  exact coeff_prod_mset_of_subset A h0 K hs

private abbrev GradeIdx (A : CombClass) (s : Finset ℕ) := Σ i : s, A.carrier i.val

private def gradeEmb (A : CombClass) (s : Finset ℕ) :
    GradeIdx A s ↪ (Σ k : ℕ, A.carrier k) where
  toFun := fun ⟨i, a⟩ => ⟨i.val, a⟩
  inj' := by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
    have hij : i = j := congrArg Sigma.fst h
    subst hij
    cases h
    rfl

private theorem subset_gradeEmb {A : CombClass} {n : ℕ} {s : Finset ℕ}
    (hs : range (n + 1) ⊆ s) {t : Finset (Σ k, A.carrier k)} (ht : t.sum Sigma.fst = n) :
    t ⊆ univ.map (gradeEmb A s) := by
  intro y hy
  have hle : y.1 ≤ n := ht ▸ single_le_sum (fun _ _ => Nat.zero_le _) hy
  obtain ⟨k, a⟩ := y
  exact mem_map.mpr ⟨⟨⟨k, hs (mem_range.mpr (Nat.lt_succ_of_le hle))⟩, a⟩, mem_univ _, rfl⟩

private theorem filter_map_gradeEmb {A : CombClass} {n : ℕ} {s : Finset ℕ}
    (hs : range (n + 1) ⊆ s) [DecidableEq (Σ k, A.carrier k)]
    {t : Finset (Σ k, A.carrier k)} (ht : t.sum Sigma.fst = n) :
    (univ.filter fun x => gradeEmb A s x ∈ t).map (gradeEmb A s) = t := by
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨_, hx, hxy⟩ => hxy ▸ hx, fun hy => ?_⟩
  obtain ⟨x, _, hxy⟩ := mem_map.mp (subset_gradeEmb hs ht hy)
  exact ⟨x, hxy.symm ▸ hy, hxy⟩

private noncomputable def psetEquivFinset (A : CombClass) {n : ℕ} {s : Finset ℕ}
    (hs : range (n + 1) ⊆ s) [DecidableEq (Σ k, A.carrier k)] :
    { t : Finset (Σ k, A.carrier k) // t.sum Sigma.fst = n } ≃
      { u : Finset (GradeIdx A s) // u.sum (fun x => x.1.val) = n } where
  toFun := fun ⟨t, ht⟩ =>
    ⟨univ.filter fun x => gradeEmb A s x ∈ t, by
      have hsum := congrArg (fun r => r.sum Sigma.fst) (filter_map_gradeEmb hs ht) |>.trans ht
      rw [sum_map] at hsum
      exact hsum⟩
  invFun := fun ⟨u, hu⟩ => ⟨u.map (gradeEmb A s), by rw [sum_map]; exact hu⟩
  left_inv := fun ⟨_, ht⟩ => Subtype.ext (filter_map_gradeEmb hs ht)
  right_inv := fun ⟨_, _⟩ => Subtype.ext (by ext x; simp)

/-- The powerset combinatorial class `PSET(A)` of finite subsets of objects in `A` with additive
size [FlajoletSedgewick2009, §I.2.1, p. 26; §I.2.2, Theorem I.1 (Powerset), pp. 27–29]. Theorem I.1
(p. 27) assumes `B_0 = ∅` uniformly for `SEQ`, `PSET`, `MSET`, and `CYC` (needed for the
`k ≥ 1`-indexed product and the Pólya `exp`–`log` expansion), whereas the finite-subset carrier
remains finite without `A.count 0 = 0` because finite subsets of `A_0` multiply every count by
`2 ^ A.count 0` (`(1 + X^0) ^ A.count 0`). Restricting via `A.count 0 = 0` recovers the book's
`k ≥ 1` Euler product in `hasProd_ogf_pset_of_count_zero`. -/
noncomputable def pset (A : CombClass) : CombClass where
  carrier n := { t : Finset (Σ k, A.carrier k) // t.sum Sigma.fst = n }
  instFintype n :=
    open scoped Classical in
    Fintype.ofEquiv _ (psetEquivFinset A (s := range (n + 1)) Subset.rfl).symm

/-- Public carrier equivalence identifying `A.pset.carrier n` with finite subsets of `A`-objects
whose sizes sum to `n`. -/
noncomputable def psetCarrierEquiv (A : CombClass) (n : ℕ) :
    A.pset.carrier n ≃ { t : Finset (Σ k, A.carrier k) // t.sum Sigma.fst = n } :=
  _root_.Equiv.refl _

private theorem coeff_prod_pset_of_subset (A : CombClass) (R : Type*) [CommSemiring R] {n : ℕ}
    {s : Finset ℕ} (hs : range (n + 1) ⊆ s) :
    coeff n (∏ k ∈ s, (1 + (X : R⟦X⟧) ^ k) ^ A.count k) = (A.pset.count n : R) := by
  classical
  have hprod :
      ∏ k ∈ s, (1 + (X : R⟦X⟧) ^ k) ^ A.count k =
        ∏ x : GradeIdx A s, (1 + (X : R⟦X⟧) ^ x.1.val) := by
    rw [Fintype.prod_sigma]
    simp only [prod_const, card_univ, count]
    exact (prod_coe_sort s fun k =>
      (1 + (X : R⟦X⟧) ^ k) ^ Fintype.card (A.carrier k)).symm
  rw [hprod, prod_one_add, map_sum]
  simp_rw [prod_pow_eq_pow_sum, coeff_X_pow, powerset_univ, sum_boole]
  have hcard :
      (filter (fun u : Finset (GradeIdx A s) => n = u.sum fun x => x.1.val) univ).card =
        A.pset.count n := by
    have he := (@Fintype.card_congr _ _ (A.pset.instFintype n) _ (psetEquivFinset A hs)).symm
    rw [count, ← he, Fintype.card_subtype]
    congr 1
    ext u
    simp [eq_comm]
  exact congrArg Nat.cast hcard

/-- Finite Euler product truncation for `PSET(A)` over any commutative semiring `R`: for every
`n ≤ N`, `[X^n] ∏_{k = 0}^N (1 + X^k) ^ a_k = A.pset.count n`
[FlajoletSedgewick2009, §I.2.2, Eq. (22), pp. 28–29]. -/
theorem coeff_prod_pset_eq (A : CombClass) (R : Type*) [CommSemiring R] {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ k ∈ range (N + 1), (1 + (X : R⟦X⟧) ^ k) ^ A.count k) = (A.pset.count n : R) :=
  coeff_prod_pset_of_subset A R (range_mono (Nat.succ_le_succ hn))

/-- Infinite Euler product OGF transfer theorem for `PSET(A)` in the formal power series topology:
`∏_{k ≥ 0} (1 + X^k) ^ a_k = PSET(A)(X)` (generalizing Theorem I.1's `B_0 = ∅` product by retaining
the `k = 0` factor `2 ^ A.count 0`)
[FlajoletSedgewick2009, §I.2.2, Theorem I.1 (Powerset), p. 27; Eq. (22), pp. 28–29]. -/
theorem hasProd_ogf_pset (A : CombClass) (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun k : ℕ => (1 + (X : R⟦X⟧) ^ k) ^ A.count k) (A.pset.ogf R) := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := range (n + 1)) fun s hs => ?_
  rw [coeff_ogf]
  exact coeff_prod_pset_of_subset A R hs

/-- Infinite Euler product for `PSET(A)` indexed over positive sizes (Euler-product form) under
the book's admissibility condition `h0 : A.count 0 = 0` (`B_0 = ∅`):
`∏_{k ≥ 1} (1 + X^k) ^ a_k = PSET(A)(X)`
[FlajoletSedgewick2009, §I.2.2, Theorem I.1 (Powerset), p. 27; Eq. (22), pp. 28–29]. -/
theorem hasProd_ogf_pset_of_count_zero (A : CombClass) (h0 : A.count 0 = 0) (R : Type*)
    [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ => (1 + (X : R⟦X⟧) ^ (i + 1)) ^ A.count (i + 1)) (A.pset.ogf R) :=
  (Nat.succ_injective.hasProd_iff fun k hk => by
    cases k with
    | zero => simp [h0]
    | succ k => exact absurd ⟨k, rfl⟩ hk).mpr (hasProd_ogf_pset A R)

/-! ### Classical combinatorial instances -/

private theorem sum_antidiagonal_ite_one (n c : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ antidiagonal (n + 1), (if p.1 = 1 then c else 0) * f p.2 = c * f n := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, Nat.lt_succ_iff, Nat.succ_le_succ_iff,
    Nat.zero_le, ite_true, Nat.add_sub_cancel]

/-- Binary strings `𝒲 = SEQ(𝒵 + 𝒵)`
[FlajoletSedgewick2009, §I.1, Example I.1, p. 16; §I.2.3, pp. 31, 34]. -/
def binaryWords : CombClass := (atom.sum atom).seq (by simp)

/-- OGF equation for binary words: `(1 - 2 • X) * W(X) = 1`. -/
theorem ogf_binaryWords_mul (R : Type*) [Ring R] :
    (1 - (2 : ℕ) • X) * binaryWords.ogf R = 1 := by
  have h : (atom.sum atom).ogf R = (2 : ℕ) • X := by rw [ogf_sum, ogf_atom, two_nsmul]
  simpa only [binaryWords, h] using ogf_seq_mul (atom.sum atom) (by simp) R

/-- There are `2 ^ n` binary words of length `n`. -/
@[simp, scoped grind =]
theorem count_binaryWords (n : ℕ) : binaryWords.count n = 2 ^ n := by
  induction n with
  | zero => exact count_seq_zero (atom.sum atom) (by simp)
  | succ n ih =>
    have h := congrArg (coeff (n + 1)) (ogf_binaryWords_mul ℤ)
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_nsmul, coeff_succ_X_mul, coeff_ogf,
      coeff_ogf, coeff_one] at h
    simp only [Nat.succ_ne_zero, ite_false, nsmul_eq_mul, Nat.cast_ofNat] at h
    have hnat : binaryWords.count (n + 1) = 2 * binaryWords.count n := by omega
    rw [hnat, ih, pow_succ']

/-- Positive integers `ℐ = SEQ₊(𝒵)`
[FlajoletSedgewick2009, §I.2.1, Note I.5, p. 27; §I.3.1, Eq. (35), p. 40]. -/
def posInt : CombClass := atom.seqPos (by simp)

private theorem count_seq_atom (n : ℕ) : (atom.seq (by simp)).count n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_seq_succ]
    simp_rw [count_atom]
    rw [sum_antidiagonal_ite_one, one_mul, ih]

/-- There is a unique object of size `n` in `posInt` for `n ≥ 1`, and none for `n = 0`. -/
@[simp, scoped grind =]
theorem count_posInt (n : ℕ) : posInt.count n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp [posInt]
  | succ n =>
    rw [posInt, seqPos, count_prod]
    simp_rw [count_atom]
    rw [sum_antidiagonal_ite_one, one_mul, count_seq_atom, ite_eq_right (Nat.succ_ne_zero n)]

/-- Integer compositions `𝒞 = SEQ(ℐ) = SEQ(SEQ₊(𝒵))`
[FlajoletSedgewick2009, §I.3.1, Definition I.9, p. 39; Eq. (36), p. 40; Figure I.9, p. 47]. -/
def compositions : CombClass := posInt.seq (by simp)

/-- OGF equation for integer compositions: `(1 - 2 • X) * C(X) = 1 - X`
[FlajoletSedgewick2009, §I.3.1, Eq. (36), p. 40]. -/
theorem ogf_compositions_mul (R : Type*) [Ring R] :
    (1 - (2 : ℕ) • X) * compositions.ogf R = 1 - X := by
  have hI : (1 - X) * posInt.ogf R = X := by
    simpa only [posInt, ogf_atom] using ogf_seqPos_mul atom (by simp) R
  have hC : (1 - posInt.ogf R) * compositions.ogf R = 1 := ogf_seq_mul posInt (by simp) R
  have hsub : (1 - (2 : ℕ) • (X : R⟦X⟧)) = (1 - X) * (1 - posInt.ogf R) := by
    rw [mul_sub, mul_one, hI, sub_sub, ← two_nsmul]
  rw [hsub, mul_assoc, hC, mul_one]

/-- There is a unique empty composition of `0`. -/
@[simp, scoped grind =]
theorem count_compositions_zero : compositions.count 0 = 1 := count_seq_zero posInt (by simp)

/-- There are `2 ^ n` integer compositions of `n + 1`
[FlajoletSedgewick2009, §I.3.1, Eq. (37), p. 41]. -/
@[simp, scoped grind =]
theorem count_compositions_succ (n : ℕ) : compositions.count (n + 1) = 2 ^ n := by
  have hrec : ∀ k : ℕ, (compositions.count (k + 1) : ℤ) - 2 * (compositions.count k : ℤ) =
      if k = 0 then -1 else 0 := fun k => by
    have hk := congrArg (coeff (k + 1)) (ogf_compositions_mul ℤ)
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_nsmul, coeff_succ_X_mul, coeff_ogf,
      coeff_ogf, map_sub, coeff_one, coeff_X] at hk
    cases k with
    | zero =>
      simpa only [Nat.succ_ne_zero, ite_false, ite_true, nsmul_eq_mul, Nat.cast_ofNat,
        zero_sub] using hk
    | succ k =>
      simpa only [Nat.succ_ne_zero, ite_false, show k + 1 + 1 ≠ 1 by omega, sub_self,
        nsmul_eq_mul, Nat.cast_ofNat] using hk
  induction n with
  | zero =>
    have h0 := hrec 0
    simp only [count_compositions_zero, ite_true, Nat.cast_one, mul_one] at h0
    omega
  | succ n ih =>
    have h1 := hrec (n + 1)
    simp only [Nat.succ_ne_zero, ite_false] at h1
    have hnat : compositions.count (n + 1 + 1) = 2 * compositions.count (n + 1) := by omega
    rw [hnat, ih, pow_succ']

/-- The counting sequence of `compositions` agrees with Mathlib's `Composition n`. -/
theorem count_compositions_eq_card (n : ℕ) :
    compositions.count n = Fintype.card (Composition n) := by
  rw [composition_card]
  cases n <;> simp

/-- Plane binary trees graded by number of internal nodes, backed by Mathlib's `BinaryTree Unit`
[FlajoletSedgewick2009, §I.5, Figure I.13, p. 65; §I.5.1, Example I.13, p. 67]. -/
@[expose] def binaryTrees : CombClass where
  carrier n := { t : BinaryTree Unit // t.numNodes = n }
  instFintype n := Fintype.subtype (BinaryTree.treesOfNumNodesEq n) fun _ =>
    BinaryTree.mem_treesOfNumNodesEq

/-- Symbolic isomorphism `𝒯 ≃ ℰ + 𝒵 × (𝒯 × 𝒯)` for plane binary trees
[FlajoletSedgewick2009, §I.5, Figure I.13, p. 65; §I.5.1, Example I.13, p. 67]. -/
def binaryTreesEquiv :
    binaryTrees.Equiv (epsilon.sum (atom.prod (binaryTrees.prod binaryTrees))) where
  equiv n :=
    { toFun := fun ⟨t, ht⟩ =>
        match t, n, ht with
        | .nil, 0, _ => Sum.inl ()
        | .node () l r, n + 1, ht =>
          have hsum : l.numNodes + r.numNodes = n := by
            simp only [BinaryTree.numNodes] at ht; omega
          Sum.inr ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩, (),
            ⟨⟨l.numNodes, Nat.lt_succ_of_le (by change l.numNodes ≤ n + 1 - 1; omega)⟩,
              ⟨l, rfl⟩, ⟨r, by change r.numNodes = n + 1 - 1 - l.numNodes; omega⟩⟩⟩
      invFun := fun x =>
        match n, x with
        | 0, Sum.inl () => ⟨.nil, rfl⟩
        | _ + 1, Sum.inl e => Empty.elim e
        | n, Sum.inr ⟨⟨1, h1⟩, (), ⟨⟨i, hi⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩⟩ =>
          ⟨.node () l r, by
            rw [BinaryTree.numNodes, hl, hr]
            change i + (n - 1 - i) + 1 = n
            change i < n - 1 + 1 at hi
            omega⟩
        | _, Sum.inr ⟨⟨0, _⟩, e, _⟩ => Empty.elim e
        | _, Sum.inr ⟨⟨_ + 2, _⟩, e, _⟩ => Empty.elim e
      left_inv := fun ⟨t, ht⟩ => by
        cases t with
        | nil => cases ht; rfl
        | node u l r => cases u; cases ht; rfl
      right_inv := fun x => by
        rcases x with e | ⟨⟨k, hk⟩, a, ⟨⟨i, hi⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩⟩
        · cases n with | zero => cases e; rfl | succ _ => exact Empty.elim e
        · rcases k with _ | _ | _
          · exact Empty.elim a
          · cases n with | zero => omega | succ _ => cases a; cases hl; rfl
          · exact Empty.elim a }

/-- Semiring OGF functional equation for binary trees: `T(X) = 1 + X * T(X)^2`
[FlajoletSedgewick2009, §I.5, Figure I.13, p. 65; §I.5.1, Example I.13, p. 67]. -/
theorem ogf_binaryTrees_eq (R : Type*) [Semiring R] :
    binaryTrees.ogf R = 1 + X * binaryTrees.ogf R ^ 2 := by
  simpa only [ogf_sum, ogf_epsilon, ogf_prod, ogf_atom, sq] using binaryTreesEquiv.ogf_eq R

/-- The number of binary trees of size `n` is the `n`-th Catalan number
[FlajoletSedgewick2009, §I.5, Figure I.13, p. 65; §I.5.1, Example I.13, p. 67]. -/
@[simp, scoped grind =]
theorem count_binaryTrees (n : ℕ) : binaryTrees.count n = catalan n := by
  rw [count, ← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  let _ : Fintype { t : BinaryTree Unit // t.numNodes = n } := binaryTrees.instFintype n
  exact Fintype.card_of_subtype (BinaryTree.treesOfNumNodesEq n)
    fun _ => BinaryTree.mem_treesOfNumNodesEq

/-- The OGF of `binaryTrees` over `ℕ` is Mathlib's `PowerSeries.catalanSeries`. -/
theorem ogf_binaryTrees_eq_catalanSeries : binaryTrees.ogf ℕ = catalanSeries := by
  ext n
  simp

/-- Integer partitions `𝒫 = MSET(ℐ) = MSET(SEQ₊(𝒵))`
[FlajoletSedgewick2009, §I.3.1, Definition I.9, p. 39; Eq. (38), p. 41; Figure I.9, p. 47]. -/
noncomputable def intPartitions : CombClass := posInt.mset (by simp)

/-- Infinite Euler product for integer partitions:
`∏_{k ≥ 1} (1 - X^k)⁻¹ = P(X)`
[FlajoletSedgewick2009, §I.3.1, Eq. (39), p. 41]. -/
theorem hasProd_ogf_intPartitions (K : Type*) [Field K] [TopologicalSpace K] :
    HasProd (fun i : ℕ => (1 - (X : K⟦X⟧) ^ (i + 1))⁻¹) (intPartitions.ogf K) := by
  simpa [intPartitions] using hasProd_ogf_mset posInt (by simp) K

/-- The counting sequence of `intPartitions` agrees with Mathlib's `Nat.Partition n`
[FlajoletSedgewick2009, §I.3.1, Definition I.9, p. 39; Eq. (39), p. 41]. -/
@[simp, scoped grind =]
theorem count_intPartitions (n : ℕ) : intPartitions.count n = Fintype.card (Nat.Partition n) := by
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  have h1 := hasProd_ogf_intPartitions ℚ
  have hfun : (fun i : ℕ => if True then ∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((i + 1) * j) else 1) =
      fun i : ℕ => (1 - (X : ℚ⟦X⟧) ^ (i + 1))⁻¹ := by
    funext i
    rw [ite_eq_left trivial, Cslib.ForMathlib.PowerSeries.inv_one_sub_X_pow_eq_tsum]
  have hser : (PowerSeries.mk fun m => ((Nat.Partition.restricted m fun _ => True).card : ℚ)) =
      PowerSeries.mk fun m => (Fintype.card (Nat.Partition m) : ℚ) := by
    ext m
    simp [Nat.Partition.restricted]
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ (fun _ => True)
  rw [hfun, hser] at h2
  have heq := congrArg (coeff n) (h1.unique h2)
  rw [coeff_ogf, coeff_mk, Nat.cast_inj] at heq
  exact heq

/-- Partitions into distinct parts `𝒫_d = PSET(ℐ) = PSET(SEQ₊(𝒵))`
[FlajoletSedgewick2009, Figure I.9, p. 47; §I.3.2, p. 48]. -/
noncomputable def distinctPartitions : CombClass := posInt.pset

/-- Infinite Euler product for partitions into distinct parts:
`∏_{k ≥ 1} (1 + X^k) = P_d(X)` [FlajoletSedgewick2009, §I.3.2, Eq. (49), p. 48]. -/
theorem hasProd_ogf_distinctPartitions (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ => 1 + (X : R⟦X⟧) ^ (i + 1)) (distinctPartitions.ogf R) := by
  simpa [distinctPartitions] using hasProd_ogf_pset_of_count_zero posInt (by simp) R

/-- The counting sequence of `distinctPartitions` agrees with Mathlib's `Nat.Partition.distincts n`
[FlajoletSedgewick2009, §I.3.2, Eq. (49), p. 48]. -/
@[simp, scoped grind =]
theorem count_distinctPartitions (n : ℕ) :
    distinctPartitions.count n = (Nat.Partition.distincts n).card := by
  let _ : TopologicalSpace ℚ := ⊥
  have _ : DiscreteTopology ℚ := ⟨rfl⟩
  have h1 := hasProd_ogf_distinctPartitions ℚ
  have hfun : (fun i : ℕ => ∑ j ∈ range 2, (X : ℚ⟦X⟧) ^ ((i + 1) * j)) =
      fun i : ℕ => 1 + (X : ℚ⟦X⟧) ^ (i + 1) := by
    funext i
    simp [sum_range_succ]
  have hser : (PowerSeries.mk fun m => ((Nat.Partition.countRestricted m 2).card : ℚ)) =
      PowerSeries.mk fun m => ((Nat.Partition.distincts m).card : ℚ) := by
    ext m
    simp [Nat.Partition.countRestricted_two]
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℚ (m := 2) (by decide)
  rw [hfun, hser] at h2
  have heq := congrArg (coeff n) (h1.unique h2)
  rw [coeff_ogf, coeff_mk, Nat.cast_inj] at heq
  exact heq

/-! ### Concrete boundary witnesses -/

private example : epsilon.pset.count 0 = 2 := by
  have h := coeff_prod_pset_eq epsilon ℕ (n := 0) (N := 0) le_rfl
  simp at h
  omega

private example : ((atom.sum atom).subst posInt (by simp)).count 3 = 2 := by
  have hpow : (posInt.pow 1).count 3 = 1 := by
    rw [pow, count_prod]
    simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  rw [count_subst]
  simp [sum_range_succ, hpow]

end CombClass

end Cslib.Combinatorics.Analytic
