/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.Basic
import CslibFrontier.Computability.Circuit.Boolean.PrefixLocal.Rank
import CslibFrontier.Foundations.BooleanAnalysis.ExposedJunta
import CslibFrontier.Foundations.BooleanAnalysis.SimultaneousCertificate
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization

/-!
# Determining the answers to all control strings simultaneously

Fix the data, leaving the address and guesses unspecified. At a gate, first pin a
certificate for all earlier gates. Each remaining input wire now reads a data bit,
a constant or one of a bounded number of functions of the controls. The full-cube
junta bound applies separately to each row and the energy-difference rank bound
controls how many different bits those rows can select.

This original argument bounds certificate size. It does not charge any computation
on the control strings or assert efficient construction of a certificate.

## Main results

* `Cslib.BitString.PrefixLocal.exists_prefix_certificate_bound`: bounds the data-certificate
  size needed at any data word to determine a prefix-local circuit across all controls.
-/

public section

namespace Cslib.BitString.PrefixLocal

open Finset

variable {ι X A : Type} [Finite ι] {k C : ℕ} {z : A → (ι → Bool) → X}
  {T : Set (X → Bool)} {f : X → Bool}

/-- After specifying the data wires, the other wires belong to the finite set `F`. -/
private def Covered (z : A → (ι → Bool) → X) (T : Set (X → Bool)) (F : Finset (X → Bool)) :
    Prop := ∀ w : T, (∃ i, ∀ a y, w.val (z a y) = y i) ∨ w.val ∈ F

/-- On the subcube agreeing with `x` on `P`, every wire in `F` is fixed for every `a`. -/
private def Fixed (z : A → (ι → Bool) → X) (x : ι → Bool) (P : Finset ι)
    (F : Finset (X → Bool)) : Prop :=
  ∀ y, (∀ i ∈ P, y i = x i) → ∀ w ∈ F, ∀ a, w (z a y) = w (z a x)

private theorem step_certificate {F : Finset (X → Bool)} {P : Finset ι} {x : ι → Bool}
    (hj : ∀ (f : (ι → Bool) → Bool) (p q : (ι → Bool) → ℝ),
      p ∈ lowDegree ℝ ι (k + 2) → q ∈ lowDegree ℝ ι (k + 2) →
      (∀ y, p y = 0 ↔ f y = false) → (∀ y, q y = 0 ↔ f y = true) →
      ∃ S : Finset ι, S.card ≤ C ∧ DependsOn f (S : Set ι))
    (h : Step (k + 2) T f) (hc : Covered z T F) (hp : Fixed z x P F) :
    ∃ Q : Finset ι, Q.card ≤ P.card + C * C * (1 + (F.card + 1) ^ k) ∧
      ∀ y, (∀ i ∈ Q, y i = x i) → (∀ i ∈ P, y i = x i) ∧ ∀ a, f (z a y) = f (z a x) := by
  classical
  obtain ⟨E, hE, he⟩ := h
  let pin := fun y : ι → Bool => P.piecewise x y
  let u := fun (a : A) (j : ↥F) => j.val (z a x)
  have hs (w : T) : ∃ i : ι ⊕ ↥F, ∀ a y,
      w.val (z a (pin y)) = Sum.elim (pin y) (u a) i := by
    rcases hc w with ⟨i, hi⟩ | hw
    · exact ⟨.inl i, fun a y => hi a (pin y)⟩
    exact ⟨.inr ⟨w.val, hw⟩, fun a y =>
      hp (pin y) (fun i hi => by simp [pin, hi]) _ hw a⟩
  choose ρ hρ using hs
  let φ := fun (y : ι → Bool) (c : ↥F → Bool) (w : T) => Sum.elim (pin y) c (ρ w)
  have hφ (w : T) : (∃ d : (ι → Bool) → Bool, ∀ y c, φ y c w = d y) ∨
      ∃ j, ∀ y c, φ y c w = c j := by
    cases e : ρ w with
    | inl i => exact .inl ⟨fun y => pin y i, by simp [φ, e]⟩
    | inr j => exact .inr ⟨j, by simp [φ, e]⟩
  let r := fun a b y (w : Option T) => w.elim b (φ y (u a))
  have hr (a b y) : r a b y = row T (z a (pin y)) b :=
    funext fun w => Option.casesOn w rfl fun w => (hρ w a y).symm
  have hd (a b) : (fun y => E (r a b y)) ∈ lowDegree ℝ ι (k + 2) := by
    refine comp_mem_lowDegree (φ := r a b) ?_ hE
    rintro (_ | w)
    · exact const_mem_lowDegree 1 (bitVal ℝ b)
    change (fun y => bitVal ℝ (φ y (u a) w)) ∈ lowDegree ℝ ι 1
    cases e : ρ w with
    | inr j =>
      simp only [φ, e, Sum.elim_inr]
      exact const_mem_lowDegree _ _
    | inl i =>
      by_cases hi : i ∈ P
      · simp only [φ, e, Sum.elim_inl, pin, piecewise_eq_of_mem _ _ _ hi]
        exact const_mem_lowDegree _ _
      simp only [φ, e, Sum.elim_inl, pin, piecewise_eq_of_notMem _ _ _ hi]
      exact bitVal_mem_lowDegree _
  let g := fun a y => f (z a (pin y))
  let B := fun a y => E (r a false y) - E (r a true y)
  have hz (a b y) : E (r a b y) = 0 ↔ g a y = b := hr a b y ▸ (he _ b).2.trans eq_comm
  have hpos (a y) : 0 < B a y ↔ g a y = true := by
    have hn (b) : 0 ≤ E (r a b y) := hr a b y ▸ (he _ _).1
    cases e : g a y <;> simp only [B, sub_pos, Bool.false_eq_true, iff_false, iff_true]
    · rw [(hz a false y).mpr e]
      exact not_lt_of_ge (hn true)
    · rw [(hz a true y).mpr e]
      exact lt_of_le_of_ne (hn false) (Ne.symm (mt (hz a false y).mp (by simp [e])))
  have hdg (a) := hj (g a) _ _ (hd a false) (hd a true) (hz a false) (hz a true)
  obtain ⟨Q, hQ, hq⟩ := exists_simultaneous_certificate g B C _ hdg hpos
    (card_le_of_independent_differences hφ hE u) x
  rw [Fintype.card_coe] at hQ
  refine ⟨P ∪ Q, (card_union_le P Q).trans (Nat.add_le_add_left hQ _), fun y hy => ?_⟩
  have hfix : ∀ i ∈ P, y i = x i := fun i hi => hy _ (mem_union_left _ hi)
  have hpin : pin y = y :=
    (P.piecewise_congr (fun i hi => (hfix i hi).symm) (fun _ _ => rfl)).trans (P.piecewise_same y)
  refine ⟨hfix, fun a => ?_⟩
  simpa only [g, hpin, show pin x = x from P.piecewise_same x] using
    hq y (fun i hi => hy i (mem_union_right _ hi)) a

/-- With `F₀` non-data input wires and `n` intermediate steps, a certificate at any
one data word determines the output for every setting of the controls. In particular
the constant is independent of the number of settings and of the table size. -/
theorem exists_prefix_certificate_bound (k : ℕ) :
    ∃ B : ℕ, ∀ {X A ι : Type} [Finite ι] {S : Set (X → Bool)} {n : ℕ} {f : X → Bool}
      (z : A → (ι → Bool) → X) (F₀ : Finset (X → Bool)),
      (∀ w : S, (∃ i, ∀ a y, w.val (z a y) = y i) ∨ w.val ∈ F₀) →
      (∀ w ∈ F₀, ∀ a y x, w (z a y) = w (z a x)) →
      Computes (k + 2) S n f → ∀ x, ∃ Q : Finset ι,
        Q.card ≤ B * (n + 1) * (1 + (F₀.card + (n + 1)) ^ k) ∧
        ∀ y, (∀ i ∈ Q, y i = x i) → ∀ a, f (z a y) = f (z a x) := by
  classical
  obtain ⟨C, hj⟩ := exists_junta_bound_of_lowDegree_partition (k + 2)
  refine ⟨C * C, ?_⟩
  intro X A ι hι S n f z F₀ hc₀ h₀ h x
  obtain ⟨T, ht, hf⟩ := h
  let R := 1 + (F₀.card + (n + 1)) ^ k
  have bound {F : Finset (X → Bool)} (hF : F.card ≤ F₀.card + n) :
      1 + (F.card + 1) ^ k ≤ R :=
    Nat.add_le_add_left (Nat.pow_le_pow_left (by lia) _) _
  have aux {m : ℕ} {U} (he : Extends (k + 2) S m U) (hm : m ≤ n) :
      ∃ (F : Finset (X → Bool)) (P : Finset ι), Covered z U F ∧ Fixed z x P F ∧
        F.card ≤ F₀.card + m ∧ P.card ≤ m * (C * C * R) := by
    induction he with
    | refl =>
      exact ⟨F₀, ∅, hc₀, fun y _ w hw a => h₀ w hw a y x, le_rfl, by simp⟩
    | @snoc V m g _ hg ih =>
      obtain ⟨F, P, hc, hp, hF, hP⟩ := ih (by lia)
      obtain ⟨Q, hQ, hq⟩ := step_certificate hj hg hc hp
      refine ⟨insert g F, Q, ?_, ?_, ?_, ?_⟩
      · rintro ⟨w, hw⟩
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact .inr (mem_insert_self _ _)
        exact (hc ⟨w, hw⟩).imp_right fun h => mem_insert_of_mem h
      · intro y hy w hw a
        rcases mem_insert.mp hw with rfl | hw
        · exact (hq y hy).2 a
        exact hp y (hq y hy).1 w hw a
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ hF)
      · rw [Nat.succ_mul]
        exact hQ.trans (Nat.add_le_add hP (Nat.mul_le_mul_left _ (bound (by lia))))
  obtain ⟨F, P, hc, hp, hF, hP⟩ := aux ht le_rfl
  obtain ⟨Q, hQ, hq⟩ := step_certificate hj hf hc hp
  refine ⟨Q, ?_, fun y hy => (hq y hy).2⟩
  rw [Nat.mul_comm (C * C), Nat.mul_assoc, Nat.succ_mul]
  exact hQ.trans (Nat.add_le_add hP (Nat.mul_le_mul_left _ (bound hF)))

end Cslib.BitString.PrefixLocal
