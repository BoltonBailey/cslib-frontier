/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Scores of pairs from partial transversals

A cyclic group of order twice a power of two has a unique involution.
Sets avoiding antipodal pairs have an upper bound on their score against
an arbitrary antipodal sign. The proof uses a signed version of the
Dyson transform. This is an original inequality.

## Main result

* `partial_transversal_score_bound` controls a signed sum on two sets of sizes
  `a` and `b` in a group of order `2 * D`. It forces at least
  `⌊(a + b - D)² / 4⌋` misses for a sign function when `a + b ≥ D`.
  Taking one set of size `D` controls the largest values of the convolution
  of two full transversals.
-/

open Finset

namespace Cslib

private def loss (r : ℤ) := (max r 0) ^ 2 / 4

-- Each pair of opposite and equal matches pays for one lost positive term.
private theorem charge (i j r : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hr : r ≤ i + j) :
    loss r ≤ i * j + loss (r - 2 * j) + loss (r - 2 * i) := by
  have hp (x : ℤ) : 0 ≤ loss x := Int.ediv_nonneg (sq_nonneg _) (by decide)
  have one (a b : ℤ) (ha : 0 ≤ a) (hab : r ≤ a + b) (h : 2 * a ≤ r) :
      loss r ≤ a * b + loss (r - 2 * a) := by
    simp only [loss, max_eq_left (by omega : 0 ≤ r), max_eq_left (by omega : 0 ≤ r - 2 * a)]
    have : r ^ 2 ≤ 4 * (a * b) + (r - 2 * a) ^ 2 := by nlinarith
    omega
  by_cases hi' : 2 * i ≤ r
  · linarith only [one i j hi hr hi', hp (r - 2 * j)]
  by_cases hj' : 2 * j ≤ r
  · linarith only [one j i hj (by omega) hj', hp (r - 2 * i)]
  have : 0 ≤ max r 0 ∧ max r 0 ≤ 2 * i ∧ max r 0 ≤ 2 * j := by omega
  have : max r 0 ^ 2 ≤ 4 * (i * j) := by nlinarith
  have : loss r ≤ i * j := by dsimp only [loss]; omega
  linarith only [this, hp (r - 2 * i), hp (r - 2 * j)]

variable {G : Type} [AddCommGroup G]

private def sep (v : G) (A : Finset G) := ∀ x ∈ A, x + v ∉ A
private def tr (v : G) (A : Finset G) := A.map (Equiv.addRight v).toEmbedding

private theorem mem_tr {x v : G} {A : Finset G} : x ∈ tr v A ↔ x - v ∈ A := by
  simp [tr, sub_eq_add_neg]

private theorem card_tr (v : G) (A : Finset G) : #(tr v A) = #A := card_map _

private theorem sep_tr {v : G} {A : Finset G} (h : sep v A) (e : G) : sep v (tr e A) :=
  fun x hx => by
    simp only [mem_tr, show x + v - e = x - e + v by abel] at hx ⊢
    exact h _ hx

private theorem no_period {v : G} (hv : ∀ d : G, d ≠ 0 → ∃ k : ℕ, k • d = v)
    {A : Finset G} (ha : sep v A) (hne : A.Nonempty) {d : G} (hd : d ≠ 0) :
    ∃ x ∈ A, x + d ∉ A := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, hk⟩ := hv d hd
  by_contra! h
  have hm (n : ℕ) : x + n • d ∈ A := Nat.rec (by simpa using hx)
    (fun n ih => by simpa [succ_nsmul, add_assoc] using h _ ih) n
  exact ha x hx (hk ▸ hm k)

private theorem shift [DecidableEq G] {v : G} (hv : ∀ d : G, d ≠ 0 → ∃ k : ℕ, k • d = v)
    {A B : Finset G} (ha : sep v A) (hne : A.Nonempty) (hb : 1 < #B) :
    ∃ e, 0 < #(A ∩ tr e B) ∧ #(A ∩ tr e B) < #B := by
  obtain ⟨y, hy, z, hz, hne'⟩ := one_lt_card.mp hb
  obtain ⟨x, hx, hn⟩ := no_period hv ha hne (sub_ne_zero.mpr hne'.symm)
  refine ⟨x - y, card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, by rwa [mem_tr, sub_sub_cancel]⟩⟩,
    card_tr (x - y) B ▸ card_lt_card ⟨inter_subset_right, fun h => hn ?_⟩⟩
  exact (mem_inter.mp (h (x := x + (z - y))
    (by rwa [mem_tr, show x + (z - y) - (x - y) = z by abel]))).1

private def score (f : G → ℤ) (A B : Finset G) := ∑ x ∈ A, ∑ y ∈ B, f (x + y)

private theorem score_comm (f : G → ℤ) (A B : Finset G) : score f A B = score f B A :=
  (sum_comm ..).trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_comm])

private theorem score_add [DecidableEq G] (f : G → ℤ) (A B C : Finset G) (h : Disjoint A B) :
    score f (A ∪ B) C = score f A C + score f B C := sum_union h

private theorem score_tr {v : G} {f : G → ℤ} (hf : ∀ x, f (x + v) = -f x) (A B : Finset G) :
    score f (tr v A) B = -score f A B := by
  simp only [score, tr, sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
    add_right_comm _ v, hf, sum_neg_distrib]

private theorem crude {f : G → ℤ} (hf : ∀ x, f x ≤ 1) (A B : Finset G) :
    score f A B ≤ (#A : ℤ) * #B := by
  simpa [score] using sum_le_sum (s := A) fun x _ => sum_le_sum (s := B) fun y _ => hf (x + y)

variable [DecidableEq G]

private theorem score_add_right (f : G → ℤ) (A B C : Finset G) (h : Disjoint B C) :
    score f A (B ∪ C) = score f A B + score f A C := by
  rw [score_comm, score_add _ _ _ _ h, score_comm f B, score_comm f C]

-- After translating the second set, I consists of matches and J of opposite
-- matches. The residual sets X and Y occupy disjoint classes modulo the
-- half-period. The two mixed terms between I and J cancel.
private theorem transform {v : G} {f : G → ℤ} (hf : ∀ x, f (x + v) = -f x)
    (I J X Y : Finset G)
    (h₁ : Disjoint I J) (h₂ : Disjoint (I ∪ J) X)
    (h₃ : Disjoint I (tr v J)) (h₄ : Disjoint (I ∪ tr v J) Y)
    (h₅ : Disjoint I X) (h₆ : Disjoint (I ∪ X) Y)
    (h₇ : Disjoint (tr v J) (tr v X)) (h₈ : Disjoint (tr v J ∪ tr v X) Y) :
    score f (I ∪ J ∪ X) (I ∪ tr v J ∪ Y) =
    score f (I ∪ X ∪ Y) I + score f (tr v J ∪ tr v X ∪ Y) J + score f X Y := by
  simp only [score_add _ _ _ _ h₁, score_add _ _ _ _ h₂, score_add_right _ _ _ _ h₃,
    score_add_right _ _ _ _ h₄, score_add _ _ _ _ h₅, score_add _ _ _ _ h₆,
    score_add _ _ _ _ h₇, score_add _ _ _ _ h₈]
  simp only [score_comm f _ (tr v J), score_tr hf, score_comm f _ Y, score_comm f J X]; ring

omit [DecidableEq G] in
private theorem mem_flip {v x : G} (hv : v + v = 0) (A : Finset G) :
    x ∈ tr v A ↔ x + v ∈ A := by
  rw [mem_tr, sub_eq_add_neg, neg_eq_of_add_eq_zero_left hv]

omit [DecidableEq G] in
private theorem size_sep [Fintype G] {v : G} {A : Finset G} (h : sep v A) :
    2 * #A ≤ Fintype.card G := by
  classical
  have hd : Disjoint A (tr v A) := disjoint_left.mpr fun x hx he => h _ (mem_tr.mp he) (by simpa)
  simpa only [card_union_of_disjoint hd, card_tr, two_mul] using card_le_univ (A ∪ tr v A)

private theorem split [Fintype G] {v : G} (hv : v + v = 0) {f : G → ℤ}
    (hf : ∀ x, f (x + v) = -f x) {A B : Finset G}
    (ha : sep v A) (hb : sep v B) (hp : 0 < #(A ∩ B)) (hl : #(A ∩ B) < #B) :
    ∃ U V I J X Y : Finset G, sep v U ∧ sep v V ∧ sep v I ∧ sep v J ∧
      #I < #B ∧ #J < #B ∧ 2 * (#I + #J + #X + #Y) ≤ Fintype.card G ∧
      #A = #I + #J + #X ∧ #B = #I + #J + #Y ∧
      #U = #I + #X + #Y ∧ #V = #J + #X + #Y ∧
      score f A B = score f U I + score f V J + score f X Y := by
  let I := A ∩ B
  let J := A ∩ tr v B
  let X := A \ (B ∪ tr v B)
  let Y := B \ (A ∪ tr v A)
  have ht (x : G) : x + v + v = x := by rw [add_assoc, hv, add_zero]
  have hfacts : Disjoint I J ∧ Disjoint (I ∪ J) X ∧ Disjoint I (tr v J) ∧
      Disjoint (I ∪ tr v J) Y ∧ Disjoint I X ∧ Disjoint (I ∪ X) Y ∧
      Disjoint (tr v J) (tr v X) ∧ Disjoint (tr v J ∪ tr v X) Y ∧ Disjoint A Y ∧
      A = I ∪ J ∪ X ∧ B = I ∪ tr v J ∪ Y ∧ sep v (A ∪ Y) ∧
      sep v (I ∪ X ∪ Y) ∧ sep v (tr v J ∪ tr v X ∪ Y) ∧ sep v I ∧ sep v J := by
    simp only [I, J, X, Y, sep, Finset.ext_iff, disjoint_left, mem_inter, mem_sdiff, mem_union,
      mem_flip hv, ht] at ha hb ⊢; grind
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, hd, ea, eb, hw, hU, hV, hI, hJ⟩ := hfacts
  have ca : #A = #I + #J + #X := by rw [ea, card_union_of_disjoint d₂, card_union_of_disjoint d₁]
  have cb : #B = #I + #J + #Y := by
    rw [eb, card_union_of_disjoint d₄, card_union_of_disjoint d₃, card_tr]
  have hs : 2 * (#I + #J + #X + #Y) ≤ Fintype.card G := by
    simpa only [card_union_of_disjoint hd, ca] using size_sep hw
  change 0 < #I at hp
  exact ⟨I ∪ X ∪ Y, tr v J ∪ tr v X ∪ Y, I, J, X, Y, hU, hV, hI, hJ, hl, by omega, hs, ca, cb,
    by rw [card_union_of_disjoint d₆, card_union_of_disjoint d₅],
    by rw [card_union_of_disjoint d₈, card_union_of_disjoint d₇, card_tr, card_tr],
    (congrArg₂ (score f) ea eb).trans (transform hf I J X Y d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈)⟩

private def budget (D : ℕ) (A B : Finset G) : ℤ :=
  #A * (#B : ℤ) - 2 * loss ((#A : ℤ) + #B - D)

omit [AddCommGroup G] [DecidableEq G] in
private theorem combine {D : ℕ} {A B U V I J X Y : Finset G}
    (hs : #I + #J + #X + #Y ≤ D)
    (ha : #A = #I + #J + #X) (hb : #B = #I + #J + #Y)
    (hu : #U = #I + #X + #Y) (hv : #V = #J + #X + #Y) :
    budget D U I + budget D V J + (#X : ℤ) * #Y ≤ budget D A B := by
  have h := charge #I #J ((#A : ℤ) + #B - D) (by omega) (by omega) (by omega)
  rw [show (#A : ℤ) + #B - D - 2 * #J = #U + #I - D by omega,
    show (#A : ℤ) + #B - D - 2 * #I = #V + #J - D by omega] at h
  have he : (#A : ℤ) * #B =
      #U * (#I : ℤ) + #V * (#J : ℤ) + #X * (#Y : ℤ) + 2 * (#I * (#J : ℤ)) := by
    simp only [ha, hb, hu, hv, Nat.cast_add]; ring
  dsimp only [budget]; linarith only [he, h]

omit [DecidableEq G] in
private theorem score_bound [Fintype G] {D : ℕ} (hc : Fintype.card G = 2 * D)
    {v : G} (hv : v + v = 0) (hgen : ∀ z : G, z ≠ 0 → ∃ k : ℕ, k • z = v)
    (A B : Finset G) (ha : sep v A) (hb : sep v B) (f : G → ℤ)
    (hf : ∀ x, f (x + v) = -f x) (hle : ∀ x, f x ≤ 1) : score f A B ≤ budget D A B := by
  classical
  -- Both recursive calls shrink the second argument, even when J is empty.
  generalize heB : #B = b
  induction b using Nat.strong_induction_on generalizing A B f with
  | _ b ih =>
    subst b
    by_cases h : #A + #B ≤ D + 1
    · have hz : loss ((#A : ℤ) + #B - D) = 0 := by
        rcases (by omega : max ((#A : ℤ) + #B - D) 0 = 0 ∨ max ((#A : ℤ) + #B - D) 0 = 1) with
          he | he <;> simp [loss, he]
      simpa only [budget, hz, mul_zero, sub_zero] using crude hle A B
    have := And.intro (size_sep ha) (size_sep hb)
    obtain ⟨e, hp, hl⟩ := shift (B := B) hgen ha (card_pos.mp (by omega)) (by omega)
    have hg (x) : f (x + v - e) = -f (x - e) := by rw [show x + v - e = x - e + v by abel, hf]
    have he : score f A B = score (fun x => f (x - e)) A (tr e B) := by
      simp only [score, tr, sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
        ← add_assoc, add_sub_cancel_right]
    obtain ⟨U, V, I, J, X, Y, hU, hV, hI, hJ, hI', hJ', hs, ea, eb, eu, ev, eq⟩ :=
      split hv (f := fun x => f (x - e)) hg ha (sep_tr hb e) hp (by rwa [card_tr])
    rw [he, eq, show budget D A B = budget D A (tr e B) by simp only [budget, card_tr]]
    exact (add_le_add (add_le_add (ih _ (card_tr e B ▸ hI') U I hU hI _ hg (fun _ => hle _) rfl)
      (ih _ (card_tr e B ▸ hJ') V J hV hJ _ hg (fun _ => hle _) rfl))
      (crude (fun _ => hle _) X Y)).trans (combine (by omega) ea eb eu ev)

private theorem half_multiple {n : ℕ} [NeZero n] (m : ℕ) (x : ZMod (2 * n))
    (hx : x ≠ 0) (hz : (2 ^ m : ℕ) • x = 0) : ∃ k : ℕ, k • x = ↑n := by
  induction m generalizing x with
  | zero => simp [hx] at hz
  | succ m ih =>
    by_cases h : x + x = 0
    · have : 0 < x.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx)
      have := x.val_lt
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (show (x.val + x.val) % (2 * n) = 0 by
        simpa [h] using (ZMod.val_add x x).symm)
      exact ⟨1, by rw [one_smul, ← ZMod.natCast_zmod_val x,
        show x.val = n by rcases k with _ | _ | k <;> nlinarith]⟩
    · rw [pow_succ, mul_smul, two_smul] at hz
      obtain ⟨k, hk⟩ := ih (x + x) h hz
      exact ⟨k * 2, by rw [mul_smul, two_smul, hk]⟩

/-- An upper bound on the signed sum of a pair of partial transversals.
A and B each contain at most one lift of each residue modulo the half-period.
The score function changes sign under translation by that half-period. -/
public theorem partial_transversal_score_bound (d : ℕ)
    (A B : Finset (ZMod (2 * 2 ^ d))) (f : ZMod (2 * 2 ^ d) → ℤ)
    (ha : ∀ x ∈ A, x + ↑(2 ^ d : ℕ) ∉ A) (hb : ∀ x ∈ B, x + ↑(2 ^ d : ℕ) ∉ B)
    (hf : ∀ x, f (x + ↑(2 ^ d : ℕ)) = -f x) (hle : ∀ x, f x ≤ 1) :
    (∑ x ∈ A, ∑ y ∈ B, f (x + y)) ≤
      #A * (#B : ℤ) - 2 * (max ((#A : ℤ) + #B - ↑(2 ^ d : ℕ)) 0 ^ 2 / 4) :=
  score_bound (D := 2 ^ d) (ZMod.card _) (v := ↑(2 ^ d : ℕ))
    (by rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]) (fun x hx =>
      half_multiple (d + 1) x hx (by rw [pow_succ', nsmul_eq_mul, ZMod.natCast_self, zero_mul]))
    A B ha hb f hf hle

end Cslib
