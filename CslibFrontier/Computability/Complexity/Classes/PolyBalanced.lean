/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# Polynomially balanced witness sets

A set `W` of instance–witness pairs is *polynomially balanced* (`Cslib.Complexity.PolyBalanced`)
when the witnesses of every instance are at most polynomially long in its encoding
[Papadimitriou, Proposition 9.1][Papadimitriou94]. `NP` is the class of projections
`Prod.fst '' W` of the polynomially balanced witness sets `W` in `P`
(`Cslib.Complexity.mem_NP_iff_polyBalanced`, in `CslibFrontier.Computability.Complexity.Classes.NP`;
`Cslib.Complexity.mem_NPWithOracle_iff_polyBalanced` relative to an oracle).

The witnesses of a polynomially balanced set can be made to have exactly polynomial length without
changing the projection or the number of witnesses of any instance
(`Cslib.Complexity.PolyBalanced.exists_exact_length`). A witness `w` of length at most `n` is
padded to `w ++ true :: List.replicate (n - w.length) false` (`Cslib.Complexity.padWitness`), of
length `n + 1`; the padding is self-delimiting, so the witness is the part before the last `true`
(`Cslib.Complexity.unpadWitness`), which is computable in polynomial time. The padded set
`Cslib.Complexity.padWitnesses enc p W` is in `P` when `W` is
(`Cslib.Complexity.padWitnesses_mem_P`), and in `P` relative to an oracle when `W` is
(`Cslib.Complexity.padWitnesses_mem_PWithOracle`, in
`CslibFrontier.Computability.Complexity.Classes.Oracle.Closure`).

## Main definitions

* `Cslib.Complexity.PolyBalanced`: witnesses polynomially short in the encoded instance.
* `Cslib.Complexity.padWitness`, `Cslib.Complexity.unpadWitness`: self-delimiting padding.
* `Cslib.Complexity.padWitnesses`: the witnesses of length at most `p (enc a).length`, padded to
  length `p (enc a).length + 1`.

## Main results

* `Cslib.Complexity.bijOn_padWitness`: padding is a bijection between the witnesses of an instance
  in `W` and in `padWitnesses enc p W`.
* `Cslib.Complexity.padWitnesses_mem_P`: padding preserves membership in `P`.
* `Cslib.Complexity.PolyBalanced.exists_exact_length`: the exact-length normal form.

## References

* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type*}

/-- Instance–witness pairs whose witnesses are polynomially short in the encoded instance. -/
def PolyBalanced (enc : α ↪ List Bool) (W : Set (α × List Bool)) : Prop :=
  ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧ ∀ x ∈ W, x.2.length ≤ q (enc x.1).length

/-- The witnesses of a polynomially balanced set are bounded by a polynomial with natural
coefficients. -/
theorem PolyBalanced.exists_polynomial {enc : α ↪ List Bool} {W : Set (α × List Bool)}
    (hW : PolyBalanced enc W) :
    ∃ p : Polynomial ℕ, ∀ x ∈ W, x.2.length ≤ p.eval (enc x.1).length :=
  let ⟨_, hq, hle⟩ := hW
  let ⟨p, hp⟩ := hq.exists_polynomial_le
  ⟨p, fun x hx => (hle x hx).trans (hp _).2⟩

/-! ### Self-delimiting padding -/

/-- Pad a word of length at most `n` to length `n + 1`: append `true`, then `false`s. -/
def padWitness (n : ℕ) (w : List Bool) : List Bool :=
  w ++ true :: List.replicate (n - w.length) false

/-- The part of a word before its last `true`: the inverse of `padWitness n`. -/
def unpadWitness (v : List Bool) : List Bool :=
  (v.reverse.drop (v.reverse.idxOf true + 1)).reverse

theorem length_padWitness {n : ℕ} {w : List Bool} (h : w.length ≤ n) :
    (padWitness n w).length = n + 1 := by
  simp only [padWitness, List.length_append, List.length_cons, List.length_replicate]
  omega

theorem true_mem_padWitness (n : ℕ) (w : List Bool) : true ∈ padWitness n w := by
  simp [padWitness]

/-- The part before the last `true` of `u ++ true :: List.replicate k false` is `u`. -/
@[simp]
theorem unpadWitness_append_true_replicate (u : List Bool) (k : ℕ) :
    unpadWitness (u ++ true :: List.replicate k false) = u := by
  simp [unpadWitness, List.drop_append]

@[simp]
theorem unpadWitness_padWitness (n : ℕ) (w : List Bool) : unpadWitness (padWitness n w) = w :=
  unpadWitness_append_true_replicate w _

/-- A word of length `n + 1` containing `true` is the padding of the part before its last
`true`. -/
theorem padWitness_unpadWitness {n : ℕ} {v : List Bool} (h : true ∈ v) (hv : v.length = n + 1) :
    padWitness n (unpadWitness v) = v := by
  obtain ⟨k, u, rfl⟩ : ∃ k u, v = u ++ true :: List.replicate k false := by
    have := congrArg List.reverse (List.eq_replicate_idxOf_true (List.mem_reverse.2 h))
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
      List.reverse_replicate, List.append_assoc, List.singleton_append] at this
    exact ⟨_, _, this⟩
  simp only [List.length_append, List.length_cons, List.length_replicate] at hv
  rw [unpadWitness_append_true_replicate, padWitness, show n - u.length = k by omega]

/-- Unpadding is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_unpadWitness :
    ComputableInPolyTime unpadWitness encBits encBits := by
  have : ComputableInPolyTime (fun v : List Bool => v.reverse.idxOf true) encBits encUnary :=
    ComputableInPolyTime.idxOfWithInput (list := fun v : List Bool => v.reverse)
      (value := fun _ => true)
      (ComputableInPolyTime.bitsToList.comp ComputableInPolyTime.bitsReverse) (by fun_prop)
  unfold unpadWitness
  fun_prop

/-! ### Padded witness sets -/

variable (enc : α ↪ List Bool) (p : Polynomial ℕ) (W : Set (α × List Bool))

/-- The witnesses in `W` of length at most `p (enc a).length`, padded to length
`p (enc a).length + 1` by `padWitness`. -/
def padWitnesses : Set (α × List Bool) :=
  {x | x.2.length = p.eval (enc x.1).length + 1 ∧ true ∈ x.2 ∧ (x.1, unpadWitness x.2) ∈ W}

variable {enc p W}

theorem mem_padWitnesses {a : α} {v : List Bool} :
    (a, v) ∈ padWitnesses enc p W ↔ ∃ w, (a, w) ∈ W ∧ w.length ≤ p.eval (enc a).length ∧
      padWitness (p.eval (enc a).length) w = v := by
  refine ⟨fun ⟨hv, h, hW⟩ => ⟨_, hW, ?_, padWitness_unpadWitness h hv⟩, ?_⟩
  · have hv : v.length = p.eval (enc a).length + 1 := hv
    change (unpadWitness v).length ≤ _
    have := congrArg List.length (padWitness_unpadWitness h hv)
    simp only [padWitness, List.length_append, List.length_cons, List.length_replicate] at this
    omega
  · rintro ⟨w, hw, hle, rfl⟩
    exact ⟨length_padWitness hle, true_mem_padWitness _ _, by rwa [unpadWitness_padWitness]⟩

/-- **Padding preserves witness counts.** If the witnesses in `W` have length at most
`p (enc a).length`, padding is a bijection between the witnesses of `a` in `W` and in
`padWitnesses enc p W`. -/
theorem bijOn_padWitness (hp : ∀ x ∈ W, x.2.length ≤ p.eval (enc x.1).length) (a : α) :
    Set.BijOn (padWitness (p.eval (enc a).length)) {w | (a, w) ∈ W}
      {v | (a, v) ∈ padWitnesses enc p W} :=
  ⟨fun w hw => mem_padWitnesses.2 ⟨w, hw, hp _ hw, rfl⟩,
    fun _ _ _ _ h => by simpa using congrArg unpadWitness h,
    fun _ hv => let ⟨w, hw, _, h⟩ := mem_padWitnesses.1 hv; ⟨w, hw, h⟩⟩

variable (enc p) in
/-- The shape test of `padWitnesses enc p W`, that a witness has length `p (enc a).length + 1` and
contains `true`, is polynomial-time. -/
theorem computableInPolyTime_isPadded :
    ComputableInPolyTime
      (fun x : α × List Bool => decide (x.2.length = p.eval (enc x.1).length + 1 ∧ true ∈ x.2))
      (encProd enc encBits) encBool := by
  have : ComputableInPolyTime (fun w : List Bool => decide (true ∈ w)) encBits encBool :=
    ComputableInPolyTime.decide_mem .bitsToList (by fun_prop)
  simp only [Bool.decide_and]
  fun_prop

/-- A decider of `padWitnesses enc p W`: the shape test, followed by a decider of `W` on the
unpadded witness. -/
theorem mem_padWitnesses_iff_decide {f : α × List Bool → Bool} (hf : ∀ x, x ∈ W ↔ f x = true)
    (x : α × List Bool) :
    x ∈ padWitnesses enc p W ↔
      (decide (x.2.length = p.eval (enc x.1).length + 1 ∧ true ∈ x.2) &&
        f (x.1, unpadWitness x.2)) = true := by
  simp [padWitnesses, hf, and_assoc]

/-- Padding preserves membership in `P`. -/
theorem padWitnesses_mem_P (hW : W ∈ P (encProd enc encBits)) (p : Polynomial ℕ) :
    padWitnesses enc p W ∈ P (encProd enc encBits) := by
  obtain ⟨f, hf, hfW⟩ := hW
  have := computableInPolyTime_isPadded enc p
  exact ⟨_, by fun_prop, mem_padWitnesses_iff_decide hfW⟩

/-- **Exact-length normal form.** A polynomially balanced witness set `W` has a counterpart whose
witnesses have length exactly `p (enc a).length` for a polynomial `p`, with the same projection and,
for every instance, a bijection between the witnesses. It is in every class `C` containing the
padded sets `padWitnesses enc p W`, such as `P` (`padWitnesses_mem_P`) and `P` relative to an
oracle (`padWitnesses_mem_PWithOracle`), when `W` is in the corresponding class. -/
theorem PolyBalanced.exists_exact_length {C : Set (Set (α × List Bool))} (hW : PolyBalanced enc W)
    (hC : ∀ p, padWitnesses enc p W ∈ C) :
    ∃ (p : Polynomial ℕ) (W' : Set (α × List Bool)), W' ∈ C ∧
      (∀ x ∈ W', x.2.length = p.eval (enc x.1).length) ∧ Prod.fst '' W' = Prod.fst '' W ∧
      ∀ a, ∃ f : List Bool → List Bool, Set.BijOn f {w | (a, w) ∈ W} {v | (a, v) ∈ W'} := by
  obtain ⟨p, hp⟩ := hW.exists_polynomial
  refine ⟨p + 1, _, hC p, fun x hx => by simpa using hx.1, Set.ext fun a => ?_,
    fun a => ⟨_, bijOn_padWitness hp a⟩⟩
  have h := bijOn_padWitness hp a
  simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨v, hv⟩ => (h.surjOn hv).imp fun _ h => h.1, fun ⟨w, hw⟩ => ⟨_, h.mapsTo hw⟩⟩

/-- Witnesses of length exactly `p (enc a).length` are polynomially balanced. -/
theorem polyBalanced_of_length_eq (hlen : ∀ x ∈ W, x.2.length = p.eval (enc x.1).length) :
    PolyBalanced enc W :=
  ⟨_, .polynomial_eval p, fun x hx => (hlen x hx).le⟩

/-- When the witnesses of `W` have length exactly `p (enc a).length`, an instance is in the
projection of `W` exactly when it has a witness of that length. -/
theorem mem_image_fst_iff_of_length_eq (hlen : ∀ x ∈ W, x.2.length = p.eval (enc x.1).length)
    (a : α) : a ∈ Prod.fst '' W ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ W :=
  ⟨by rintro ⟨⟨_, w⟩, hx, rfl⟩; exact ⟨w, hlen _ hx, hx⟩, fun ⟨w, _, hw⟩ => ⟨(a, w), hw, rfl⟩⟩

end Cslib.Complexity
