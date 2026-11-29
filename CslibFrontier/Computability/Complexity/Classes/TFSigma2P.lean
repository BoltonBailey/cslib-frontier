/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Total search problems in the second level of the polynomial hierarchy (`TFΣ₂^P`)

The class **`TFΣ₂^P`** (`Cslib.Complexity.TFSigma2P`) consists of total search relations
`R : α → List Bool → Prop` whose validity is witnessed by a universally quantified polynomial-time
verifier [Kleinberg, Korten, Mitropolsky and
Papadimitriou][KleinbergKortenMitropolskyPapadimitriou2021],
[Korten, Section 2, Definition 1][Korten2021].

Concretely, with respect to an instance encoding `enc : α ↪ List Bool`, a search relation `R`
belongs to `TFSigma2P enc` if there exist a polynomial `p : Polynomial ℕ` and a polynomial-time
verifier `V : (α × List Bool) × List Bool → Bool` (encoded via
`encPair (encPair enc encBits) encBits`) such that:

1. **Short-solution guarantee:** for every instance `a`, there exists a solution `w` with
   `w.length ≤ p.eval (enc a).length` and `R a w` (in particular, `IsTotalSearch R`).
2. **Fixed-width universal verification:** for every instance `a` and candidate `w`,
   `R a w ↔ ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true`.

## Modeling conventions

Following [Korten, Section 2, Definition 1][Korten2021] literally, condition (1) requires *some*
polynomially bounded solution for every instance, while condition (2) fixes the universally
quantified string `z` to length `p.eval (enc a).length`. Unlike `Cslib.Complexity.FNP` and
`Cslib.Complexity.TFNP` (which require *every* accepted solution to satisfy a polynomial length
bound), `TFSigma2P` does not normalize away long witnesses globally; individual relations that
bound all accepted solutions (such as `RangeAvoidance`) include that length constraint directly
in their own definition and verifier.

For relations whose natural universal quantifier ranges over strings of a unary polynomial-time
width `q a` (not necessarily equal to the solution-length polynomial `p_w`),
`Cslib.Complexity.mem_TFSigma2P_of_exists_univWidth` pads to the single polynomial `p_w + p_q`
by reading the prefix `z.take (q a)`.

## Main definitions

* `Cslib.Complexity.TFSigma2P`: the total search class `TFΣ₂^P`.

## Main results

* `Cslib.Complexity.mem_TFSigma2P`: membership characterization of `TFSigma2P`.
* `Cslib.Complexity.TFSigma2P.isTotalSearch`: every relation in `TFSigma2P` is total.
* `Cslib.Complexity.TFNP_subset_TFSigma2P`: `TFNP ⊆ TFΣ₂^P`.
* `Cslib.Complexity.mem_TFSigma2P_of_exists_univWidth`: single-polynomial normalization from a
  short-solution polynomial bound and a unary polynomial-time universal-quantifier width.

## References

* [R. Kleinberg, O. Korten, D. Mitropolsky, C. Papadimitriou, *Total Functions in the Polynomial
  Hierarchy*][KleinbergKortenMitropolskyPapadimitriou2021]
* [O. Korten, *The Hardest Explicit Construction*, Section 2, Definition 1][Korten2021]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type}

/-- The class `TFΣ₂^P` of total search problems with a fixed-width universally quantified
polynomial-time verifier, with respect to an instance encoding `enc : α ↪ List Bool`
[Korten, Section 2, Definition 1][Korten2021].

Condition 1 is the short-solution guarantee (`∃ w, w.length ≤ p(|enc a|) ∧ R a w`), and
condition 2 is the fixed-width universal verification condition
(`R a w ↔ ∀ z, z.length = p(|enc a|) → V ((a, w), z) = true`). Unlike `FNP`, this definition does
not force every accepted witness `w` to have length at most `p(|enc a|)`. -/
def TFSigma2P (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | ∃ p : Polynomial ℕ,
    (∀ a, ∃ w, w.length ≤ p.eval (enc a).length ∧ R a w) ∧
    ∃ V : (α × List Bool) × List Bool → Bool,
      ComputableInPolyTime V (encPair (encPair enc encBits) encBits) encBool ∧
      ∀ a w, R a w ↔ ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true}

variable {enc : α ↪ List Bool} {R : α → List Bool → Prop}

theorem mem_TFSigma2P : R ∈ TFSigma2P enc ↔
    ∃ p : Polynomial ℕ,
      (∀ a, ∃ w, w.length ≤ p.eval (enc a).length ∧ R a w) ∧
      ∃ V : (α × List Bool) × List Bool → Bool,
        ComputableInPolyTime V (encPair (encPair enc encBits) encBits) encBool ∧
        ∀ a w, R a w ↔
          ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true :=
  Iff.rfl

/-- Every search problem in `TFΣ₂^P` is total. -/
theorem TFSigma2P.isTotalSearch (hR : R ∈ TFSigma2P enc) : IsTotalSearch R := by
  obtain ⟨_, hshort, -⟩ := hR
  exact fun a => let ⟨w, _, hw⟩ := hshort a; ⟨w, hw⟩

/-- Every `TFNP` search problem lies in `TFΣ₂^P` (by ignoring the universally quantified string). -/
theorem TFNP_subset_TFSigma2P : TFNP enc ⊆ TFSigma2P enc := by
  rintro R ⟨⟨⟨p, hbal⟩, V, hV, hR⟩, htot⟩
  refine ⟨p, fun a => ?_, fun x => V x.1, by fun_prop, fun a w => ?_⟩
  · obtain ⟨w, hw⟩ := htot a
    exact ⟨w, hbal a w hw, hw⟩
  · exact ⟨fun h _ _ => (hR a w).1 h,
      fun h => (hR a w).2 (h (List.replicate (p.eval (enc a).length) false) List.length_replicate)⟩

/-- Construct `R ∈ TFSigma2P enc` from a polynomial short-solution bound `p_w` and a
polynomial-time universal verifier whose quantified bit string has unary polynomial-time width
`q a`. Padding `q a` up to `p_w + p_q` and slicing `z.take (q a)` yields the single-polynomial
form of [Korten, Section 2, Definition 1][Korten2021]. -/
theorem mem_TFSigma2P_of_exists_univWidth (p_w : Polynomial ℕ)
    (hshort : ∀ a, ∃ w, w.length ≤ p_w.eval (enc a).length ∧ R a w)
    {q : α → ℕ} (hq : ComputableInPolyTime q enc encUnary)
    (V : (α × List Bool) × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair (encPair enc encBits) encBits) encBool)
    (hR : ∀ a w, R a w ↔ ∀ u : List Bool, u.length = q a → V ((a, w), u) = true) :
    R ∈ TFSigma2P enc := by
  obtain ⟨p_q, hp_q⟩ := (polyBounded hq).exists_polynomial
  refine ⟨p_w + p_q, fun a => ?_, fun x => V (x.1, x.2.take (q x.1.1)), by fun_prop, fun a w => ?_⟩
  · obtain ⟨w, hlen, hw⟩ := hshort a
    exact ⟨w, hlen.trans (by simp [Polynomial.eval_add]), hw⟩
  · have hq_le : q a ≤ (p_w + p_q).eval (enc a).length :=
      (hp_q a).trans (by simp [Polynomial.eval_add])
    rw [hR a w]
    refine ⟨fun h z hz => h (z.take (q a)) ?_, fun h u hu => ?_⟩
    · simp only [List.length_take, hz, Nat.min_eq_left hq_le]
    · let pad := List.replicate ((p_w + p_q).eval (enc a).length - q a) false
      have hlen : (u ++ pad).length = (p_w + p_q).eval (enc a).length := by
        simp only [List.length_append, hu, pad, List.length_replicate]
        omega
      simpa only [List.take_left' hu] using h (u ++ pad) hlen

end Cslib.Complexity
