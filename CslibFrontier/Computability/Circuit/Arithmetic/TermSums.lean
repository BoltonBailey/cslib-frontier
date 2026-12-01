/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
import Mathlib.Data.Fin.VecNotation

/-!
# Sums of labelled terms in arithmetic programs

Arithmetic circuits for branching programs compute, at each node, a sum over the edges leaving it of
the value of the edge label times the value of the head of the edge. This file appends such a sum to
an arithmetic program, one *term* after the other, for any type `L` of labels: a *term circuit*
`term l` with `N + 2` inputs computes from the variables, the sum so far (`TermSums.accIn`) and the
value of the head (`TermSums.headIn`) the new sum. `Cslib.Circuits.TermSums.append` appends the term
circuits of a list of terms, each a label and a wire of a base program.

The results track the four properties of the term circuits that the arithmetic circuits of
branching programs need: the number of gates (`TermSums.size_append_le`), the value of the sum
(`TermSums.trace_append_acc`), the inputs reaching it (`TermSums.wireSupport_append_acc_subset`) and
syntactic multilinearity (`TermSums.isDecomposableAt_append`), each from the corresponding property
of the term circuits.

## Main definitions

* `Cslib.Circuits.TermSums.append`: append the term circuits of a list of terms to a program.

## Main results

* `Cslib.Circuits.TermSums.trace_append_acc`: the final sum is the initial one plus, for each term,
  the value of its label times the value of its wire.
* `Cslib.Circuits.TermSums.isDecomposableAt_append`: appending terms keeps a program syntactically
  multilinear when the variables of each label do not reach the wire of its term.
-/

public section

namespace Cslib.Circuits

namespace TermSums

universe u

variable {N : ℕ}

/-- The input of a term circuit carrying the variable `X i`. -/
abbrev varIn (i : Fin N) : Fin (N + 2) := Fin.castAdd 2 i

/-- The input of a term circuit carrying the sum so far. -/
abbrev accIn : Fin (N + 2) := Fin.natAdd N 0

/-- The input of a term circuit carrying the value of the head of the wire. -/
abbrev headIn : Fin (N + 2) := Fin.natAdd N 1

/-- The wires feeding a term circuit: the inputs for the variables, then the sum so far and the
head. -/
private def feed {g : ℕ} (acc head : Wire N g) : Fin (N + 2) → Wire N g :=
  Fin.addCases (fun i => Wire.input i) ![acc, head]

@[simp] private theorem feed_varIn {g : ℕ} (acc head : Wire N g) (i : Fin N) :
    feed acc head (varIn i) = Wire.input i := by
  simp [feed, varIn]

@[simp] private theorem feed_accIn {g : ℕ} (acc head : Wire N g) :
    feed acc head accIn = acc := by
  simp [feed, accIn]

@[simp] private theorem feed_headIn {g : ℕ} (acc head : Wire N g) :
    feed acc head headIn = head := by
  simp [feed, headIn]

/-- A program continuing a program with `g` gates: its gates, the wire carrying a sum, and the
embedding of the wires of the original program. -/
structure Extension (R : Type u) (N g : ℕ) where
  /-- The number of gates. -/
  {size : ℕ}
  /-- The continued program. -/
  program : Program (arithSignature R) N size
  /-- The wire carrying the sum. -/
  sum : Wire N size
  /-- The wire of the continued program carrying each wire of the original one. -/
  embed : Wire N g → Wire N size

variable {R : Type u} {L : Type*} (term : L → Circuit (arithSignature R) (N + 2) 1)

/-- Append to `p` the term circuits of the terms `ts`. Each term is a label and a wire of a base
program, embedded into `p` by `emb`; its circuit computes the new sum from the sum so far, starting
from `acc`, and the value of the wire. Returns the new program, the wire carrying the final sum,
and the embedding of the wires of `p`. -/
def append {g₀ : ℕ} : List (L × Wire N g₀) → {g : ℕ} → Program (arithSignature R) N g →
    Wire N g → (Wire N g₀ → Wire N g) → Extension R N g
  | [], _, p, acc, _ => ⟨p, acc, id⟩
  | (l, h) :: ts, _, p, acc, emb =>
    let c := term l
    let f := feed acc (emb h)
    let r := append ts (p.append f c.program) (Program.appendedWire f (c.outputs 0))
      fun w => (emb w).castAdd c.size
    ⟨r.program, r.sum, r.embed ∘ fun w => w.castAdd c.size⟩

/-- Appending terms keeps the values of the wires of `p`. -/
theorem trace_append_embed {g₀ : ℕ} {U : Type*} (I : Interpretation (arithSignature R) U)
    (x : Fin N → U) :
    ∀ (ts : List (L × Wire N g₀)) {g : ℕ} (p : Program (arithSignature R) N g) (acc : Wire N g)
      (emb : Wire N g₀ → Wire N g) (w : Wire N g),
      (append term ts p acc emb).program.trace I x ((append term ts p acc emb).embed w) =
        p.trace I x w
  | [], _, _, _, _, _ => rfl
  | (_, _) :: ts, _, p, _, _, w =>
    (trace_append_embed I x ts _ _ _ _).trans (Program.trace_append_castAdd p _ I x _ w)

/-- Appending terms keeps the supports of the wires of `p`. -/
theorem wireSupport_append_embed {g₀ : ℕ} (ts : List (L × Wire N g₀)) {g : ℕ}
    (p : Program (arithSignature R) N g) (acc : Wire N g) (emb : Wire N g₀ → Wire N g)
    (w : Wire N g) :
    (append term ts p acc emb).program.wireSupport ((append term ts p acc emb).embed w) =
      p.wireSupport w :=
  trace_append_embed term _ _ ts p acc emb w

/-- Appending terms whose circuits have at most `k` gates adds at most `k` gates for each term. -/
theorem size_append_le {k : ℕ} (hk : ∀ l, (term l).size ≤ k) {g₀ : ℕ} :
    ∀ (ts : List (L × Wire N g₀)) {g : ℕ} (p : Program (arithSignature R) N g) (acc : Wire N g)
      (emb : Wire N g₀ → Wire N g), (append term ts p acc emb).size ≤ g + k * ts.length
  | [], _, _, _, _ => by simp [append]
  | (l, h) :: ts, g, p, acc, emb => by
    have := size_append_le hk ts (p.append (feed acc (emb h)) (term l).program)
      (Program.appendedWire (feed acc (emb h)) ((term l).outputs 0)) fun w => (emb w).castAdd _
    have hl := hk l
    simp only [append, List.length_cons] at this ⊢
    rw [Nat.mul_succ]
    omega

/-- **The value of the sum.** If, in an `R`-algebra `A`, each term circuit adds to the sum so far
the value `val l` of its label at the variables times the head, then the final sum is the initial
one plus, for each term, the value of its label times the value of its wire. -/
theorem trace_append_acc [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    (val : L → (Fin N → A) → A)
    (hval : ∀ l y, (term l).eval (arithInterpretationWith R (algebraMap R A)) y 0 =
      y accIn + val l (fun i => y (varIn i)) * y headIn) (x : Fin N → A) {g₀ : ℕ} :
    ∀ (ts : List (L × Wire N g₀)) {g : ℕ} (p : Program (arithSignature R) N g) (acc : Wire N g)
      (emb : Wire N g₀ → Wire N g),
      (append term ts p acc emb).program.trace (arithInterpretationWith R (algebraMap R A)) x
          (append term ts p acc emb).sum =
        p.trace (arithInterpretationWith R (algebraMap R A)) x acc + (ts.map fun t =>
          val t.1 x * p.trace (arithInterpretationWith R (algebraMap R A)) x (emb t.2)).sum
  | [], _, _, _, _ => by simp [append]
  | (l, h) :: ts, _, p, acc, emb => by
    rw [append, trace_append_acc val hval x ts, List.map_cons, List.sum_cons,
      Program.trace_append_appendedWire]
    change (term l).eval _ _ 0 + _ = _
    rw [hval]
    simp only [feed_accIn, feed_headIn, feed_varIn, Program.trace_input,
      Program.trace_append_castAdd]
    ring

/-- The final sum is reached only by inputs reaching the initial sum, the wires of the terms, or the
variables `vars l` of their labels, when each term circuit is reached only by the sum so far, the
head and the variables of its label. -/
theorem wireSupport_append_acc_subset (vars : L → Finset (Fin N))
    (hvars : ∀ l, (term l).program.wireSupport ((term l).outputs 0) ⊆
      {accIn, headIn} ∪ (vars l).image varIn) (T : Finset (Fin N)) {g₀ : ℕ} :
    ∀ (ts : List (L × Wire N g₀)) {g : ℕ} (p : Program (arithSignature R) N g) (acc : Wire N g)
      (emb : Wire N g₀ → Wire N g), p.wireSupport acc ⊆ T →
      (∀ t ∈ ts, vars t.1 ⊆ T ∧ p.wireSupport (emb t.2) ⊆ T) →
      (append term ts p acc emb).program.wireSupport (append term ts p acc emb).sum ⊆ T
  | [], _, _, _, _, hacc, _ => hacc
  | (l, h) :: ts, _, p, acc, emb, hacc, hts => by
    have hlh := hts (l, h) List.mem_cons_self
    dsimp only [append]
    refine wireSupport_append_acc_subset vars hvars T ts _ _ _ ?_ fun t ht => ?_
    · rw [Program.wireSupport_append_appendedWire]
      intro j hj
      obtain ⟨a, ha, hja⟩ := Finset.mem_biUnion.mp hj
      rcases Finset.mem_union.mp (hvars l ha) with ha | ha
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hacc (by simpa using hja)
        · rw [Finset.mem_singleton.mp ha] at hja
          exact hlh.2 (by simpa using hja)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        simp only [feed_varIn, Program.wireSupport_input, Finset.mem_singleton] at hja
        exact hlh.1 (hja ▸ hi)
    · refine ⟨(hts t (List.mem_cons_of_mem _ ht)).1, ?_⟩
      rw [Program.wireSupport_append_castAdd]
      exact (hts t (List.mem_cons_of_mem _ ht)).2

/-- **Syntactic multilinearity.** Appending terms keeps a program syntactically multilinear when the
variables of each label do not reach the wire of its term, if the multiplications of each term
circuit are decomposable whenever the variables of its label and the head are reached by disjoint
inputs. -/
theorem isDecomposableAt_append (vars : L → Finset (Fin N))
    (hdec : ∀ l {n' : ℕ} (S : Fin (N + 2) → Finset (Fin n')),
      (∀ i ∈ vars l, Disjoint (S (varIn i)) (S headIn)) →
        (term l).program.DecomposesOver (· = .mul) S) {g₀ : ℕ} :
    ∀ (ts : List (L × Wire N g₀)) {g : ℕ} (p : Program (arithSignature R) N g) (acc : Wire N g)
      (emb : Wire N g₀ → Wire N g), p.IsDecomposableAt (· = .mul) →
      (∀ t ∈ ts, ∀ i ∈ vars t.1, i ∉ p.wireSupport (emb t.2)) →
      (append term ts p acc emb).program.IsDecomposableAt (· = .mul)
  | [], _, _, _, _, hp, _ => hp
  | (l, h) :: ts, _, p, acc, emb, hp, hts => by
    dsimp only [append]
    refine isDecomposableAt_append vars hdec ts _ _ _ ?_ fun t ht i hi => ?_
    · rw [Program.isDecomposableAt_append_iff]
      refine ⟨hp, hdec l _ fun i hi => ?_⟩
      simp only [feed_varIn, Program.wireSupport_input, feed_headIn,
        Finset.disjoint_singleton_left]
      exact hts (l, h) List.mem_cons_self i hi
    · rw [Program.wireSupport_append_castAdd]
      exact hts t (List.mem_cons_of_mem _ ht) i hi

end TermSums

end Cslib.Circuits
