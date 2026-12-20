/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SignedSampling
import CslibFrontier.Computability.Circuit.Boolean.SignedMargin
import CslibFrontier.Computability.Circuit.Boolean.Substitution

/-!
# Counting negations by a sequence of restrictions

This is an original finite transfer from exact monotone hardness. Sample the random
coins once on the entire input cube. In a signed decomposition of the sample, a
threshold of all positive votes on any one block is a monotone circuit. Unless a
threshold computes the block function exactly, the accumulated negative votes must
rise as the block is filled with a rejecting input. This avoids any assumption about
distributions on the block function.

## Main results

* `not_bound_of_packed` bounds the number of disjoint OR copies in terms of the
  negation budget of a randomized circuit and an exact monotone size hypothesis.

## References

* [Sheshadri, §10, Theorem 17][Sheshadri2026Sunflowers] uses hard distributions
  for the two sides. Here the sample is taken over circuits instead of inputs.
-/

namespace Cslib.Circuits.Boolean.Signed
open Cslib.BitString Finset Convexity
variable {n l b s q r : ℕ}

private theorem restrict_test {f : BooleanFunction n} (hf : IsTest s f)
    (ρ : Fin n → Fin l ⊕ Bool) : IsTest (s + 2) (fun x => f (substitute ρ x)) := by
  obtain ⟨c,hc,zc,ec⟩ := hf
  refine ⟨c.comp (substituteCircuit ρ), ?_, ?_, ?_⟩
  · simpa only [Circuit.size_comp, size_substituteCircuit, add_comm] using Nat.add_le_add_right hc 2
  · simp only [Circuit.cost_program_comp, zc, cost_program_substituteCircuit, notCost_const,
      zero_add]
  · intro x
    rw [Circuit.eval_comp, eval_substituteCircuit, ec]

private theorem failed_vote (g : BooleanFunction l)
    (G : Fin r → Test n s) (ρ : Fin n → Fin l ⊕ Bool)
    (hard : ¬ IsTest (r*s + 40*(r+1)^3 + 4 + 2) g) :
    ∃ y z, g y = true ∧ g z = false ∧
      weight (fun j => (G j).val (substitute ρ y)) ≤
      weight (fun j => (G j).val (substitute ρ z)) := by
  classical
  by_contra! h
  let w (x : BitString l) := weight fun j => (G j).val (substitute ρ x)
  let f (k : ℕ) := decide (∃ x, g x = true ∧ w x ≤ k)
  have mono : Monotone f := by
    intro i j le
    rw [Bool.le_iff_imp]
    simp only [f, decide_eq_true_eq]
    exact fun ⟨x,hx,hw⟩ => ⟨x,hx,hw.trans le⟩
  apply hard
  have e : (fun x => f (w x)) = g := by
    funext x
    unfold f
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    refine ⟨fun ⟨y,hy,le⟩ => ?_, fun hx => ⟨x,hx,le_rfl⟩⟩
    exact Bool.eq_true_of_not_eq_false fun hx => (h y x hy hx).not_ge le
  exact e ▸ restrict_test (isTest_vote G f mono) ρ

/-- An OR of independent copies of `g` is a monotone projection of `F`. Each wire
of `F` may read a constant or one position of any one copy. Repetitions are allowed. -/
@[expose] public def Packs (F : BooleanFunction n) (b : ℕ) (g : BooleanFunction l) : Prop :=
  ∃ ρ : Fin n → (Fin b × Fin l) ⊕ Bool, ∀ x : Fin b → BitString l,
    F (fun i => (ρ i).elim (fun j => x j.1 j.2) id) = true ↔ ∃ j, g (x j) = true

private def place (ρ : Fin n → (Fin b × Fin l) ⊕ Bool) (x : Fin b → BitString l) :
    BitString n := fun i => (ρ i).elim (fun j => x j.1 j.2) id

private def atBlock (ρ : Fin n → (Fin b × Fin l) ⊕ Bool) (x : Fin b → BitString l)
    (i : Fin b) (j : Fin n) : Fin l ⊕ Bool :=
  (ρ j).elim (fun p => if p.1 = i then .inl p.2 else .inr (x p.1 p.2)) Sum.inr

private theorem place_update (ρ : Fin n → (Fin b × Fin l) ⊕ Bool) (x : Fin b → BitString l)
    (i : Fin b) (y : BitString l) :
    place ρ (Function.update x i y) = substitute (atBlock ρ x i) y := by
  funext j
  unfold place substitute atBlock
  cases ρ j with
  | inr => rfl
  | inl p =>
    by_cases h : p.1 = i
    · simp [h]
    · simp [h]

private theorem place_le (ρ : Fin n → (Fin b × Fin l) ⊕ Bool) (x : Fin b → BitString l)
    (i : Fin b) (h : x i = 0) (y : BitString l) :
    place ρ x ≤ place ρ (Function.update x i y) := by
  intro j
  unfold place
  cases ρ j with
  | inr => exact le_rfl
  | inl p =>
    by_cases e : p.1 = i
    · simp only [Sum.elim_inl, e, Function.update_self, h, Pi.zero_apply]
      exact Bool.false_le _
    · simp [e]


private theorem progress {F : BooleanFunction n} {g : BooleanFunction l}
    (packs : Packs F b g) (zero : g 0 = false)
    (hard : ¬ IsTest (r*s + 40*(r+1)^3 + 4 + 2) g)
    (G : Fin r → Test n s) (T : BitString n → ℕ) (mono : Monotone T)
    (gap : ℕ) (sep : ∀ x y, F x = true → F y = false →
      gap + 6 * (weight (fun j => (G j).val y) + T x) ≤
        6 * (weight (fun j => (G j).val x) + T y)) :
    ∃ x, b * gap ≤ 6 * T x := by
  obtain ⟨ρ, spec⟩ := packs
  have step (k : ℕ) (hk : k ≤ b) :
      ∃ x : Fin b → BitString l, (∀ j, g (x j) = false) ∧
        (∀ j : Fin b, k ≤ j.val → x j = 0) ∧ k * gap ≤ 6 * T (place ρ x) := by
    induction k with
    | zero => exact ⟨fun _ => 0, fun _ => zero, fun _ _ => rfl, by simp⟩
    | succ k ih =>
      let i : Fin b := ⟨k, hk⟩
      obtain ⟨x, reject, fresh, budget⟩ := ih (by omega)
      obtain ⟨y,z,hy,hz,le⟩ := failed_vote g G (atBlock ρ x i) hard
      let fill := Function.update x i
      have reject' (j) : g (fill z j) = false := by
        by_cases e : j = i
        · simpa [fill,e] using hz
        · simpa [fill,e] using reject j
      have yes : F (place ρ (fill y)) = true :=
        (spec _).mpr ⟨i, by simpa [fill] using hy⟩
      have no : F (place ρ (fill z)) = false :=
        Bool.eq_false_iff.mpr fun h => by
          obtain ⟨j,hj⟩ := (spec _).mp h
          rw [reject'] at hj
          contradiction
      refine ⟨fill z,reject',?_,?_⟩
      · intro j hj
        have ne : j ≠ i := fun e => by rw [e] at hj; simp [i] at hj
        simpa [fill,ne] using fresh j (by omega)
      · have grow : T (place ρ x) ≤ T (place ρ (fill y)) :=
          mono (place_le ρ x i (fresh i le_rfl) _)
        have gstep := sep _ _ yes no
        have py : place ρ (fill y) = _ := place_update ρ x i y
        have pz : place ρ (fill z) = _ := place_update ρ x i z
        rw [← py,← pz] at le
        rw [Nat.succ_mul]
        omega
  obtain ⟨x,_,_,ok⟩ := step b le_rfl
  exact ⟨_,ok⟩


private theorem combine_votes (c : Fin r → Circuit signature n 1)
    (hq : ∀ i, (c i).program.cost notCost ≤ q) (hs : ∀ i, (c i).size + q + 1 ≤ s) :
    ∃ (G : Fin (r * 2^q) → Test n s) (T : BitString n → ℕ), Monotone T ∧
      (∀ x, T x ≤ r * (2^q - 1)) ∧ ∀ x, weight (fun j => (G j).val x) =
        T x + weight (fun i => (c i).eval interpretation x 0) := by
  choose P Q h using fun i => exists_signed_decomposition (c i) (hq i) (hs i)
  let G (j : Fin (r * 2^q)) := P (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨G,fun x => ∑ i, weight (fun j => (Q i j).val x),?_,?_,?_⟩
  · intro x y le
    exact sum_le_sum fun i _ => monotone_weight (fun j => (Q i j).property.monotone le)
  · intro x
    exact (sum_le_sum fun i _ => weight_le_length (fun j => (Q i j).val x)).trans_eq (by simp)
  intro x
  rw [weight_eq_sum_toNat, ← (finProdFinEquiv (m := r) (n := 2^q)).sum_comp,
    Fintype.sum_prod_type, weight_eq_sum_toNat (fun i => (c i).eval interpretation x 0),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simpa only [G, Equiv.symm_apply_apply, ← weight_eq_sum_toNat] using h i x

/-- Gate budget for a single threshold over the sampled positive tests, followed
by fixing every block but one. -/
@[expose] public def voteCost (n s q : ℕ) :=
  let r := trials n 2 * 2^q
  r * (s + q + 1) + 40 * (r + 1)^3 + 4 + 2

/-- Original finite transfer. A circuit succeeding with probability at least
two thirds on every input can have at most `6 * (2^q - 1)` packed copies
of a seed harder than the positive vote circuit. The budgets apply to each
coin fixing, and the same coins are used for every input in the proof. -/
public theorem not_bound_of_packed {F : BooleanFunction n} {g : BooleanFunction l}
    (packs : Packs F b g) (zero : g 0 = false)
    (hard : ¬ IsTest (voteCost n s q) g)
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) (c : ι → Circuit signature n 1)
    (size : ∀ i, (c i).size ≤ s) (neg : ∀ i, (c i).program.cost notCost ≤ q)
    (good : ∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
      ((decide ((c j).eval interpretation x 0 = F x)).toNat : ℝ)) :
    b ≤ 6 * (2^q - 1) := by
  obtain ⟨t, ht⟩ := exists_vote_gap p (fun j x => (c j).eval interpretation x 0) F good
  obtain ⟨G,T,mono,upper,eq⟩ := combine_votes (s := s+q+1) (fun i => c (t i))
    (fun i => neg _) (fun i => Nat.add_le_add_right (Nat.add_le_add_right (size _) _) _)
  have increase := progress packs zero hard G T mono (trials n 2)
  obtain ⟨x, h⟩ := increase (fun x y hx hy => by
    rw [eq x,eq y]
    have := ht x y hx hy
    omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < trials n 2 by simp [trials])
  exact h.trans ((Nat.mul_le_mul_left 6 (upper x)).trans_eq (by ac_rfl))

end Cslib.Circuits.Boolean.Signed
