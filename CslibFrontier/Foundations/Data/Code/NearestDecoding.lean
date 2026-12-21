/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Prod.Lex.Basic
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Data.Fintype.Lattice

/-!
# Nearest-codeword decoding

A decoder chooses a message whose encoded word is closest to the received word in Hamming
distance. No injectivity is required; when the encoder is injective this is ordinary decoding
of its image code. `nearestMessages` keeps all minimizers, including ties.

The decoder predicate, existence theorem and left-inverse theorem originating in
`CslibFrontier.Probability.BitString.BinarySymmetricChannel` apply to any alphabet with
decidable equality.

## Main definitions

* `Cslib.BitString.IsLeastNearestResult`: a least nearest message and its reported distance.
* `Cslib.BitString.IsNearestDecoder`: a deterministic nearest-codeword decoder.
* `Cslib.BitString.leastNearest`: executable nearest decoding with ties broken by message order.
* `Cslib.BitString.nearestMessages`: the finite set of minimizing messages.

## Main results

* `Cslib.BitString.isLeastNearestResult_iff_of_hammingDist_le`: strict separation determines
  both the message and its distance to the received word.
* `Cslib.BitString.exists_isNearestDecoder`: finite nonempty message sets admit a decoder.
* `Cslib.BitString.IsNearestDecoder.leftInverse`: injective codewords decode correctly.
* `Cslib.BitString.IsNearestDecoder.mem_nearestMessages`: the chosen message is a minimizer.
* `Cslib.BitString.IsNearestDecoder.eq_of_hammingDist_le`: a nearest-codeword decoder corrects
  up to `t` errors when the sent codeword is more than `2 t` from every other codeword.
-/

public section

namespace Cslib.BitString

variable {ι M B : Type*} [Fintype ι] [DecidableEq B]

/-- `D` decodes `E` to a nearest codeword: the codeword of the decoded message is at least as close
to the received word as every other codeword. -/
@[expose] def IsNearestDecoder (E : M → ι → B) (D : (ι → B) → M) : Prop :=
  ∀ y m, hammingDist (E (D y)) y ≤ hammingDist (E m) y

/-- Every code with finitely many messages has a nearest-codeword decoder. -/
theorem exists_isNearestDecoder [Finite M] [Nonempty M] (E : M → ι → B) :
    ∃ D, IsNearestDecoder E D := by
  choose D hD using fun y : ι → B => Finite.exists_min fun m => hammingDist (E m) y
  exact ⟨D, hD⟩

/-- A nearest-codeword decoder of an injective code decodes every codeword correctly. -/
theorem IsNearestDecoder.leftInverse {E : M → ι → B} {D : (ι → B) → M}
    (hD : IsNearestDecoder E D) (hE : Function.Injective E) : Function.LeftInverse D E :=
  fun m => hE (hammingDist_eq_zero.mp (Nat.le_zero.mp ((hD (E m) m).trans_eq (hammingDist_self _))))

/-- **Unique decoding by a nearest-codeword decoder.** If the codeword of `m` is more than `2 t`
away from the codeword of every other message, a nearest-codeword decoder recovers `m` from every
word within distance `t` of that codeword, however it breaks ties. -/
theorem IsNearestDecoder.eq_of_hammingDist_le {E : M → ι → B} {D : (ι → B) → M}
    (hD : IsNearestDecoder E D) {m : M} {t : ℕ}
    (hsep : ∀ a, a ≠ m → 2 * t < hammingDist (E m) (E a)) {y : ι → B}
    (hy : hammingDist (E m) y ≤ t) : D y = m := by
  by_contra hne
  exact (ForMathlib.lt_hammingDist_of_add_lt (two_mul t ▸ hsep _ hne) hy).not_ge
    ((hD y m).trans hy)

/-- A nearest-message search reports both the least minimizer and its distance.
The comparisons use the reported count directly, so a finite search can check this
predicate without constructing a set of minimizers. -/
abbrev IsLeastNearestResult [Preorder M] (E : M → ι → B) (y : ι → B) (m : M) (e : ℕ) : Prop :=
  e = hammingDist y (E m) ∧
    ∀ a, e ≤ hammingDist y (E a) ∧ (hammingDist y (E a) ≤ e → m ≤ a)

/-- Strict separation determines the entire reported result, including the error count. -/
theorem isLeastNearestResult_iff_of_hammingDist_le [Preorder M]
    {E : M → ι → B} {y : ι → B} {m i : M} {t e : ℕ}
    (hsep : ∀ a, m ≠ a → 2 * t < hammingDist (E m) (E a))
    (hy : hammingDist y (E m) ≤ t) :
    IsLeastNearestResult E y i e ↔ i = m ∧ e = hammingDist y (E m) := by
  have closer (a : M) (ha : m ≠ a) : hammingDist y (E m) < hammingDist y (E a) := by
    apply hy.trans_lt
    rw [hammingDist_comm y]
    exact ForMathlib.lt_hammingDist_of_add_lt (two_mul t ▸ hsep a ha)
      ((hammingDist_comm _ _).trans_le hy)
  constructor
  · rintro ⟨rfl, best⟩
    have h : i = m := by
      by_contra hne
      exact (closer _ (Ne.symm hne)).not_ge (best m).1
    exact ⟨h, by rw [h]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, fun a => ?_⟩
    by_cases he : i = a
    · subst a
      exact ⟨le_rfl, fun _ => le_rfl⟩
    have lt := closer _ he
    exact ⟨lt.le, fun h => (lt.not_ge h).elim⟩

variable [Fintype M]

open Classical in
/-- Messages whose encoded words minimize the distance to the received word. -/
@[expose] noncomputable def nearestMessages (E : M → ι → B) (y : ι → B) : Finset M :=
  Finset.univ.filter fun m => ∀ m', hammingDist (E m) y ≤ hammingDist (E m') y

/-- Membership means that no encoded message is closer. -/
@[simp] theorem mem_nearestMessages {E : M → ι → B} {y : ι → B} {m : M} :
    m ∈ nearestMessages E y ↔ ∀ m', hammingDist (E m) y ≤ hammingDist (E m') y := by
  classical
  simp [nearestMessages]

/-- The deterministic decoder chooses a member of the complete tie set. -/
theorem IsNearestDecoder.mem_nearestMessages {E : M → ι → B} {D : (ι → B) → M}
    (hD : IsNearestDecoder E D) (y : ι → B) : D y ∈ nearestMessages E y :=
  BitString.mem_nearestMessages.mpr (hD y)

/-- All nearest messages are at the same distance. -/
theorem hammingDist_eq_of_mem_nearestMessages {E : M → ι → B} {y : ι → B} {m m' : M}
    (hm : m ∈ nearestMessages E y) (hm' : m' ∈ nearestMessages E y) :
    hammingDist (E m) y = hammingDist (E m') y :=
  le_antisymm (mem_nearestMessages.mp hm m') (mem_nearestMessages.mp hm' m)

/-- Choosing the least nearest message breaks ties by message order. This formulation
can be checked by comparing against each candidate in a single pass. -/
private theorem isLeast_nearestMessages_iff [Preorder M] {E : M → ι → B} {y : ι → B} {m : M} :
    IsLeast (nearestMessages E y : Set M) m ↔
      ∀ a, hammingDist y (E m) ≤ hammingDist y (E a) ∧
        (hammingDist y (E a) ≤ hammingDist y (E m) → m ≤ a) := by
  simp only [IsLeast, Finset.mem_coe, mem_nearestMessages, mem_lowerBounds,
    hammingDist_comm y]
  constructor
  · rintro ⟨best, least⟩ a
    exact ⟨best a, fun h => least a (fun b => h.trans (best b))⟩
  · exact fun h => ⟨fun a => (h a).1, fun a ha => (h a).2 (ha m)⟩

/-- The comparison rule implements least-message tie breaking even outside the decoding radius. -/
theorem isLeastNearestResult_iff [Preorder M] {E : M → ι → B} {y : ι → B} {m : M} {e : ℕ} :
    IsLeastNearestResult E y m e ↔
      IsLeast (nearestMessages E y : Set M) m ∧ e = hammingDist y (E m) := by
  rw [isLeast_nearestMessages_iff, and_comm]
  exact and_congr_right fun h => by rw [h]

variable [Nonempty M] [LinearOrder M]

/-- Choose the least nearest message by minimizing the pair of distance and message
in lexicographic order. -/
@[expose] def leastNearest (E : M → ι → B) (y : ι → B) : M :=
  (ofLex (Finset.univ.inf' Finset.univ_nonempty fun m => toLex (hammingDist y (E m), m))).2

/-- The lexicographic minimum chooses the least message among all minimizers. -/
theorem isLeastNearestResult_leastNearest (E : M → ι → B) (y : ι → B) :
    IsLeastNearestResult E y (leastNearest E y) (hammingDist y (E (leastNearest E y))) := by
  let score (m : M) := toLex (hammingDist y (E m), m)
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty score
  refine ⟨rfl, fun a => ?_⟩
  have h := Prod.Lex.le_iff'.mp (Finset.inf'_le score (Finset.mem_univ a))
  unfold leastNearest
  rw [hm] at h ⊢
  exact ⟨h.1, fun ha => h.2 (le_antisymm h.1 ha)⟩

theorem isNearestDecoder_leastNearest (E : M → ι → B) :
    IsNearestDecoder E (leastNearest E) := by
  intro y
  exact mem_nearestMessages.mp (isLeastNearestResult_iff.mp
    (isLeastNearestResult_leastNearest E y)).1.1

-- Two repetition words tie at distance one. The same decoder chooses the
-- smaller message on a tie and the larger message on its exact codeword.
private example :
    let E := fun b : Bool => fun _ : Fin 2 => b
    leastNearest E (fun i => decide (i = 0)) = false ∧ leastNearest E (E true) = true := by
  decide

end Cslib.BitString
