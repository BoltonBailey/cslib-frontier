/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
import CslibFrontier.Foundations.Data.Finset.NatGap
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree

/-!
# Nullstellensatz proofs

A *Nullstellensatz proof* of a polynomial `q` from a list `F` of input polynomials is an
identity `∑ i, F.get i * P i = q` (`Cslib.Logic.PL.NS.IsProof`), where the
certificate `P` is a family of polynomial multipliers. A *refutation* proves `1`, expressing a
contradiction from the input equations `f = 0`. Proofs are sound: every common zero of the inputs
is a zero of the proved polynomial, so over nontrivial coefficients a refutable system has no
common zero.

Coefficients lie in a commutative semiring. The certificate identity uses addition and
multiplication, and input equations supply the axioms for the chosen encoding and basis.
The standard field setting is described in [de Rezende et al., §8.1, p. 217][DeRezendeEtAl2021].

The *size* follows the source's definition `∑ i, ‖p i‖ * ‖f i‖`, where `‖g‖` counts the nonzero
monomials of `g`. It counts pairs of input and multiplier monomials before the products are
collected. The *degree* bounds input degree plus multiplier degree for each nonzero multiplier,
and is `0` when every multiplier is zero. A nonzero multiplier of a zero input still contributes
its degree. These measures concern formal polynomials before any Boolean reduction.

If every input has total degree at most `d₀`, a refutation can be replaced without increasing
its size by one of degree at most `d₀` times the original size
(`NS.IsProof.exists_degree_le_mul_size`). The auxiliary gap-truncation argument proved here
replaces the multipliers by their low-degree parts.

## Main definitions

* `Cslib.Logic.PL.NS.IsProof`: the identity giving a Nullstellensatz proof.
* `Cslib.Logic.PL.NS.size`, `Cslib.Logic.PL.NS.degree`: size and
  degree of a certificate.
* `Cslib.Logic.PL.NS.RefutableInSize`,
  `Cslib.Logic.PL.NS.RefutableInDegree`: refutability with a bound on size or
  degree.

## Main results

* `Cslib.Logic.PL.NS.degree_le_iff`: characterize a degree bound by the nonzero
  multipliers.
* `Cslib.Logic.PL.NS.IsProof.single`, `Cslib.Logic.PL.NS.IsProof.add`,
  `Cslib.Logic.PL.NS.IsProof.mul_left`: input proofs, addition and polynomial
  multiplication.
* `Cslib.Logic.PL.NS.IsProof.eval_eq_zero`,
  `Cslib.Logic.PL.NS.IsProof.exists_eval_ne_zero`: soundness.
* `Cslib.Logic.PL.NS.IsProof.exists_degree_le_mul_size`: replace a refutation by one of no
  larger size with degree controlled by the original size and the input degrees.

## References

* [S. F. de Rezende, M. Göös, J. Nordström, T. Pitassi, R. Robere, D. Sokolov,
  *Automating Algebraic Proof Systems Is NP-Hard*, STOC 2021, §8.1, p. 217][DeRezendeEtAl2021]
-/

public section

namespace Cslib.Logic.PL.NS

open Cslib.ForMathlib.Finset (exists_gap_le_mul_card)

variable {V R : Type*} [CommSemiring R]

/-! ### Complexity measures -/

/-- The monomial size of an NS certificate, the sum of products of input and multiplier
support sizes, as in [DeRezendeEtAl2021, §8.1]. -/
@[expose] def size (F : List (MvPolynomial V R)) (P : Fin F.length → MvPolynomial V R) : ℕ :=
  ∑ i, (F.get i).support.card * (P i).support.card

/-- The degree of an NS certificate, ignoring zero multipliers and returning `0` when every
multiplier is zero. A nonzero multiplier of a zero input polynomial still contributes its degree. -/
@[expose] def degree (F : List (MvPolynomial V R)) (P : Fin F.length → MvPolynomial V R) : ℕ :=
  Finset.univ.sup fun i => (P i).support.sup fun m => (F.get i).totalDegree + m.degree

/-- An NS certificate has degree at most `d` exactly when every term with a nonzero multiplier
has input degree plus multiplier degree at most `d`. -/
theorem degree_le_iff {F : List (MvPolynomial V R)} {P : Fin F.length → MvPolynomial V R}
    {d : ℕ} :
    degree F P ≤ d ↔ ∀ i, P i ≠ 0 → (F.get i).totalDegree + (P i).totalDegree ≤ d := by
  simp only [degree, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h i hi
    obtain ⟨m, hm, hdeg⟩ :=
      (P i).support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hi) Finsupp.degree
    have htot : (P i).totalDegree = m.degree := hdeg
    exact htot ▸ h i m hm
  · intro h i m hm
    exact (Nat.add_le_add_left (MvPolynomial.le_totalDegree hm) _).trans
      (h i (MvPolynomial.support_nonempty.mp ⟨m, hm⟩))

/-- The zero certificate has size `0`. -/
theorem size_zero (F : List (MvPolynomial V R)) : size F (fun _ => 0) = 0 := by
  simp [size]

/-- A single-input certificate has size equal to the product of support sizes. -/
theorem size_single (F : List (MvPolynomial V R)) (i : Fin F.length) (p : MvPolynomial V R) :
    size F (Pi.single i p) = (F.get i).support.card * p.support.card := by
  rw [size, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Adding certificates at most adds their sizes. -/
theorem size_add_le (F : List (MvPolynomial V R)) (P Q : Fin F.length → MvPolynomial V R) :
    size F (fun i => P i + Q i) ≤ size F P + size F Q := by
  rw [size, size, size, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (MvPolynomial.card_support_add_le _ _)

/-- Multiplying every multiplier by `p` scales certificate size by at most `p.support.card`. -/
theorem size_mul_left_le (F : List (MvPolynomial V R)) (p : MvPolynomial V R)
    (P : Fin F.length → MvPolynomial V R) :
    size F (fun i => p * P i) ≤ p.support.card * size F P := by
  rw [size, size, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    calc (F.get i).support.card * (p * P i).support.card
        ≤ (F.get i).support.card * (p.support.card * (P i).support.card) :=
          Nat.mul_le_mul_left _ (MvPolynomial.card_support_mul_le _ _)
      _ = p.support.card * ((F.get i).support.card * (P i).support.card) := by
          rw [Nat.mul_left_comm]

/-- Summing a finite family of certificates at most sums their sizes. -/
theorem size_sum_le {κ : Type*} (F : List (MvPolynomial V R)) (s : Finset κ)
    (P : κ → Fin F.length → MvPolynomial V R) :
    size F (fun i => ∑ t ∈ s, P t i) ≤ ∑ t ∈ s, size F (P t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (size_add_le F _ _).trans (Nat.add_le_add_left ih _)

/-- The zero certificate has degree `0`. -/
theorem degree_zero (F : List (MvPolynomial V R)) : degree F (fun _ => 0) = 0 := by
  simp [degree]

/-- A single-input certificate has degree at most the sum of input and multiplier degrees. -/
theorem degree_single_le (F : List (MvPolynomial V R)) (i : Fin F.length) (p : MvPolynomial V R) :
    degree F (Pi.single i p) ≤ (F.get i).totalDegree + p.totalDegree := by
  refine degree_le_iff.2 fun j hj => ?_
  rcases eq_or_ne j i with rfl | hne
  · rw [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hne] at hj

/-- Adding certificates has degree at most the maximum of their degrees. -/
theorem degree_add_le (F : List (MvPolynomial V R)) (P Q : Fin F.length → MvPolynomial V R) :
    degree F (fun i => P i + Q i) ≤ max (degree F P) (degree F Q) := by
  classical
  simp only [degree, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  intro i m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  · exact le_max_of_le_left <|
      Finset.le_sup_of_le (Finset.mem_univ i)
        (Finset.le_sup (f := fun m => (F.get i).totalDegree + m.degree) h)
  · exact le_max_of_le_right <|
      Finset.le_sup_of_le (Finset.mem_univ i)
        (Finset.le_sup (f := fun m => (F.get i).totalDegree + m.degree) h)

/-- Multiplying every multiplier by `p` increases certificate degree by at most `p.totalDegree`. -/
theorem degree_mul_left_le (F : List (MvPolynomial V R)) (p : MvPolynomial V R)
    (P : Fin F.length → MvPolynomial V R) :
    degree F (fun i => p * P i) ≤ degree F P + p.totalDegree := by
  refine degree_le_iff.2 fun i hi => ?_
  have hPi : P i ≠ 0 := fun h => hi (by simp [h])
  have h1 := degree_le_iff.1 le_rfl i hPi
  have h2 := MvPolynomial.totalDegree_mul p (P i)
  omega

/-- Summing a finite family of certificates of degree at most `d` has degree at most `d`. -/
theorem degree_sum_le {κ : Type*} (F : List (MvPolynomial V R)) (s : Finset κ)
    (P : κ → Fin F.length → MvPolynomial V R) {d : ℕ} (hd : ∀ t ∈ s, degree F (P t) ≤ d) :
    degree F (fun i => ∑ t ∈ s, P t i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degree_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (degree_add_le F _ _).trans (max_le (hd a (Finset.mem_insert_self a s))
      (ih fun t ht => hd t (Finset.mem_insert_of_mem ht)))

/-! ### Proofs -/

/-- The certificate `P` forms a **Nullstellensatz proof** of `q` from `F`:
`∑ i, F.get i * P i = q`. -/
@[expose] def IsProof (F : List (MvPolynomial V R)) (P : Fin F.length → MvPolynomial V R)
    (q : MvPolynomial V R) : Prop :=
  (∑ i, F.get i * P i) = q

namespace IsProof

/-- The zero certificate proves `0`. -/
theorem zero (F : List (MvPolynomial V R)) : IsProof F (fun _ => 0) 0 := by
  simp [IsProof]

/-- An input polynomial has a proof with multiplier `1` at its index and `0` elsewhere. -/
theorem single (F : List (MvPolynomial V R)) (i : Fin F.length) :
    IsProof F (Pi.single i 1) (F.get i) := by
  classical
  simp [IsProof, Pi.single_apply]

/-- A single-input proof with multiplier `p` at index `i` proves `F.get i * p`. -/
theorem single_mul (F : List (MvPolynomial V R)) (i : Fin F.length) (p : MvPolynomial V R) :
    IsProof F (Pi.single i p) (F.get i * p) := by
  classical
  simp [IsProof, Pi.single_apply]

/-- Adding NS proofs gives a proof of the sum of their target polynomials. -/
theorem add {F : List (MvPolynomial V R)} {P Q : Fin F.length → MvPolynomial V R}
    {p q : MvPolynomial V R} (hP : IsProof F P p) (hQ : IsProof F Q q) :
    IsProof F (fun i => P i + Q i) (p + q) := by
  simp only [IsProof, mul_add, Finset.sum_add_distrib] at *
  rw [hP, hQ]

/-- Multiplying every multiplier by `p` proves `p` times the original target. -/
theorem mul_left {F : List (MvPolynomial V R)} {P : Fin F.length → MvPolynomial V R}
    {q : MvPolynomial V R} (h : IsProof F P q) (p : MvPolynomial V R) :
    IsProof F (fun i => p * P i) (p * q) := by
  unfold IsProof at *
  simp only [mul_left_comm (F.get _), ← Finset.mul_sum, h]

/-- Summing a finite family of NS proofs proves the sum of their target polynomials. -/
theorem sum {κ : Type*} {F : List (MvPolynomial V R)} (s : Finset κ)
    {P : κ → Fin F.length → MvPolynomial V R} {q : κ → MvPolynomial V R}
    (hP : ∀ t ∈ s, IsProof F (P t) (q t)) :
    IsProof F (fun i => ∑ t ∈ s, P t i) (∑ t ∈ s, q t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsProof.zero F
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hP a (Finset.mem_insert_self a s)).add
      (ih fun t ht => hP t (Finset.mem_insert_of_mem ht))

/-- **Soundness.** Every common zero of the inputs is a zero of the proved polynomial. -/
theorem eval_eq_zero {F : List (MvPolynomial V R)} {P : Fin F.length → MvPolynomial V R}
    {q : MvPolynomial V R} (h : IsProof F P q) {x : V → R}
    (hx : ∀ f ∈ F, MvPolynomial.eval x f = 0) : MvPolynomial.eval x q = 0 := by
  rw [← h, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hx _ (List.get_mem F i), zero_mul]

/-- Over nontrivial coefficients, a refutation leaves no common zero of the inputs: at every
point some input does not vanish. -/
theorem exists_eval_ne_zero [Nontrivial R] {F : List (MvPolynomial V R)}
    {P : Fin F.length → MvPolynomial V R} (h : IsProof F P 1) (x : V → R) :
    ∃ f ∈ F, MvPolynomial.eval x f ≠ 0 := by
  by_contra! hx
  simpa using h.eval_eq_zero hx

/-- If every input has degree at most `d₀`, an NS refutation has a replacement certificate
of no larger size and degree at most `d₀ * size F P`. This auxiliary bound is proved by
truncating the multipliers at a gap in their monomial degrees. -/
theorem exists_degree_le_mul_size {F : List (MvPolynomial V R)}
    {P : Fin F.length → MvPolynomial V R} (hP : IsProof F P 1) {d₀ : ℕ}
    (hd₀ : ∀ f ∈ F, f.totalDegree ≤ d₀) :
    ∃ Q, IsProof F Q 1 ∧ size F Q ≤ size F P ∧ degree F Q ≤ d₀ * size F P := by
  classical
  let T : Finset ℕ := Finset.univ.biUnion fun i =>
    if F.get i = 0 then ∅ else (P i).support.image Finsupp.degree
  have hcard : T.card ≤ size F P :=
    Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun i _ => by
      by_cases hi : F.get i = 0
      · simp only [hi, ite_true, Finset.card_empty, MvPolynomial.support_zero, zero_mul, le_refl]
      · simp only [hi, ite_false]
        exact Finset.card_image_le.trans (by
          simpa using Nat.mul_le_mul_right (P i).support.card
            (Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hi)))
  obtain ⟨D, hD, hgap⟩ := exists_gap_le_mul_card T d₀
  have hD' : D ≤ d₀ * size F P := hD.trans (Nat.mul_le_mul_left d₀ hcard)
  have hgap' (i : Fin F.length) (hi : F.get i ≠ 0) (m) (hm : m ∈ (P i).support) :
      m.degree + (F.get i).totalDegree ≤ D ∨ D < m.degree :=
    (hgap _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
      simpa only [hi, ite_false] using Finset.mem_image_of_mem _ hm⟩)).imp_left
      ((Nat.add_le_add_left (hd₀ _ (List.get_mem ..)) _).trans ·)
  let Q : Fin F.length → MvPolynomial V R := fun i =>
    if F.get i = 0 then 0 else MvPolynomial.truncateTotalDegree D (P i)
  have hQmem (i : Fin F.length) (m : V →₀ ℕ) :
      m ∈ (Q i).support ↔ F.get i ≠ 0 ∧ m ∈ (P i).support ∧ m.degree ≤ D := by
    simp only [Q, List.get_eq_getElem]
    split_ifs with hi <;> simp [hi, MvPolynomial.support_truncateTotalDegree]
  refine ⟨Q, ?_, Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (Finset.card_le_card fun m hm => ((hQmem i m).mp hm).2.1), ?_⟩
  · change (∑ i, F.get i * Q i) = 1
    calc
      (∑ i, F.get i * Q i) =
          ∑ i, MvPolynomial.truncateTotalDegree D (F.get i * P i) :=
        Finset.sum_congr rfl fun i _ => by
          by_cases hi : F.get i = 0
          · simp only [Q, hi, ite_true, zero_mul, MvPolynomial.truncateTotalDegree_zero]
          · simpa only [Q, hi, ite_false] using
              (MvPolynomial.truncateTotalDegree_mul_of_gap D (F.get i) (P i) (hgap' i hi)).symm
      _ = MvPolynomial.truncateTotalDegree D (∑ i, F.get i * P i) :=
        (MvPolynomial.truncateTotalDegree_sum D Finset.univ _).symm
      _ = 1 := by rw [show (∑ i, F.get i * P i) = 1 from hP]; simp
  · simp only [degree, Finset.sup_le_iff, Finset.mem_univ, forall_const]
    intro i m hm
    obtain ⟨hi, hm, hdeg⟩ := (hQmem i m).mp hm
    exact (Nat.add_comm _ _ ▸ (hgap' i hi m hm).resolve_right (Nat.not_lt_of_ge hdeg)).trans hD'

end IsProof

/-- `F` has a Nullstellensatz refutation of bilinear monomial-pair size (`NS.size`, summing
`(F.get i).support.card * (P i).support.card`) at most `s`. -/
@[expose] def RefutableInSize (F : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ P, IsProof F P 1 ∧ size F P ≤ s

/-- `F` has a Nullstellensatz refutation of degree at most `d`. -/
@[expose] def RefutableInDegree (F : List (MvPolynomial V R)) (d : ℕ) : Prop :=
  ∃ P, IsProof F P 1 ∧ degree F P ≤ d

end Cslib.Logic.PL.NS
