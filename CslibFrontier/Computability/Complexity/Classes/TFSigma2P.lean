/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Total search problems in the second level of the polynomial hierarchy (`TFΣ₂^P`)

The class **`TFΣ₂^P`** (`Cslib.Complexity.TFSigma2P`) consists of total, polynomially balanced
search relations `R : α → List Bool → Prop` whose graph `Cslib.Complexity.searchGraph R` lies in
`coNP` [Kleinberg, Korten, Mitropolsky and
Papadimitriou][KleinbergKortenMitropolskyPapadimitriou2021],
[Korten, Section 2, Definition 1][Korten2021].

This parallels `Cslib.Complexity.FNP` and `Cslib.Complexity.TFNP` (where `searchGraph R` is
polynomially balanced and in `P`):

* `Cslib.Complexity.TFNP_subset_TFSigma2P`: `TFNP ⊆ TFΣ₂^P` (since `P ⊆ coNP`).
* `Cslib.Complexity.TFSigma2P.mem_TFNP_of_searchGraph_mem_P`: a `TFΣ₂^P` relation whose graph lies
  in `P` (quantifier-free verification) collapses back to `TFNP`.

Equivalently (`Cslib.Complexity.mem_TFSigma2P`,
`Cslib.Complexity.mem_TFSigma2P_iff_exists_bounded`), `R` belongs to `TFSigma2P enc` if and only if
`R` is total (`IsTotalSearch R`) and there exist a single polynomial `p : Polynomial ℕ` and a
polynomial-time verifier `V : (α × List Bool) × List Bool → Bool` (encoded via
`Cslib.Complexity.encTFSigma2PInput enc`) such that every accepted witness satisfies
`w.length ≤ p.eval (enc a).length` (`PolyBalanced`) and
`R a w ↔ ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true`.

For relations whose natural universal quantifier ranges over strings of a unary polynomial-time
width `q a` (not necessarily equal to the witness-length polynomial `p_w`),
`Cslib.Complexity.mem_TFSigma2P_of_exists_univWidth` pads to the single polynomial `p_w + p_q`
by reading the prefix `z.take (q a)`.

## Main definitions

* `Cslib.Complexity.TFSigma2P`: the total search class `TFΣ₂^P`.
* `Cslib.Complexity.encTFSigma2PInput`: framed binary encoding of verifier inputs `((a, w), z)`.

## Main results

* `Cslib.Complexity.TFSigma2P.polyBalanced`, `Cslib.Complexity.TFSigma2P.searchGraph_mem_coNP`,
  `Cslib.Complexity.TFSigma2P.isTotalSearch`: every relation in `TFΣ₂^P` is polynomially balanced,
  has graph in `coNP`, and is total.
* `Cslib.Complexity.TFNP_subset_TFSigma2P`: `TFNP ⊆ TFΣ₂^P`.
* `Cslib.Complexity.TFSigma2P.mem_TFNP_of_searchGraph_mem_P`: a `TFΣ₂^P` relation with graph in `P`
  lies in `TFNP`.
* `Cslib.Complexity.mem_TFSigma2P`, `Cslib.Complexity.mem_TFSigma2P_iff_exists_bounded`:
  single-polynomial fixed-width universal-verifier characterizations of `TFSigma2P`.
* `Cslib.Complexity.mem_TFSigma2P_of_exists_univWidth`: single-polynomial normalization from
  polynomial witness balance, totality, and a unary polynomial-time universal-quantifier width.

## References

* [R. Kleinberg, O. Korten, D. Mitropolsky, C. Papadimitriou, *Total Functions in the Polynomial
  Hierarchy*][KleinbergKortenMitropolskyPapadimitriou2021]
* [O. Korten, *The Hardest Explicit Construction*, Section 2, Definition 1][Korten2021]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type}

/-- Framed binary encoding of a `TFΣ₂^P` verifier input `((a, w), z)`: the delimited instance–
witness pair `encProd enc encBits (a, w)` followed by the universally quantified bit string `z`. -/
abbrev encTFSigma2PInput (enc : α ↪ List Bool) : (α × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd enc encBits) encBits

/-- The class `TFΣ₂^P` of total polynomially balanced search problems whose graph lies in `coNP`,
with respect to an instance encoding `enc : α ↪ List Bool`
[Kleinberg, Korten, Mitropolsky and Papadimitriou][KleinbergKortenMitropolskyPapadimitriou2021],
[Korten, Section 2, Definition 1][Korten2021].

Equivalently (`mem_TFSigma2P`, `mem_TFSigma2P_iff_exists_bounded`), `R` is total and there exist a
polynomial `p` and a polynomial-time verifier `V` such that every accepted witness satisfies
`w.length ≤ p.eval (enc a).length` and
`R a w ↔ ∀ z, z.length = p.eval (enc a).length → V ((a, w), z) = true`. -/
def TFSigma2P (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | PolyBalanced enc (searchGraph R) ∧ searchGraph R ∈ coNP (encProd enc encBits) ∧
    IsTotalSearch R}

variable {enc : α ↪ List Bool} {R : α → List Bool → Prop}

theorem mem_TFSigma2P_iff : R ∈ TFSigma2P enc ↔
    PolyBalanced enc (searchGraph R) ∧ searchGraph R ∈ coNP (encProd enc encBits) ∧
      IsTotalSearch R :=
  Iff.rfl

/-- Every search problem in `TFΣ₂^P` is polynomially balanced. -/
theorem TFSigma2P.polyBalanced (hR : R ∈ TFSigma2P enc) : PolyBalanced enc (searchGraph R) :=
  hR.1

/-- The graph of every search problem in `TFΣ₂^P` lies in `coNP`. -/
theorem TFSigma2P.searchGraph_mem_coNP (hR : R ∈ TFSigma2P enc) :
    searchGraph R ∈ coNP (encProd enc encBits) :=
  hR.2.1

/-- Every search problem in `TFΣ₂^P` is total. -/
theorem TFSigma2P.isTotalSearch (hR : R ∈ TFSigma2P enc) : IsTotalSearch R :=
  hR.2.2

/-- Every `TFNP` search problem lies in `TFΣ₂^P` (since `P ⊆ coNP`). -/
theorem TFNP_subset_TFSigma2P : TFNP enc ⊆ TFSigma2P enc :=
  fun _ ⟨⟨hbal, hP⟩, htot⟩ => ⟨hbal, P_subset_coNP hP, htot⟩

/-- A `TFΣ₂^P` search problem whose graph is decidable in polynomial time collapses to `TFNP`. -/
theorem TFSigma2P.mem_TFNP_of_searchGraph_mem_P (hR : R ∈ TFSigma2P enc)
    (hP : searchGraph R ∈ P (encProd enc encBits)) : R ∈ TFNP enc :=
  ⟨⟨hR.1, hP⟩, hR.2.2⟩

private theorem exists_bounded_verifier_of_mem_TFSigma2P (hR : R ∈ TFSigma2P enc) :
    ∃ p : Polynomial ℕ,
      IsTotalSearch R ∧
      ∃ V : (α × List Bool) × List Bool → Bool,
        ComputableInPolyTime V (encTFSigma2PInput enc) encBool ∧
        ∀ a w, R a w ↔
          w.length ≤ p.eval (enc a).length ∧
            ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true := by
  obtain ⟨hbal, hcoNP, htot⟩ := hR
  obtain ⟨p_w, hp_w⟩ := polyBalanced_searchGraph_iff.1 hbal
  obtain ⟨q, W, hW, hW_iff⟩ := mem_NP.1 hcoNP
  let r : Polynomial ℕ := q.comp (2 * Polynomial.X + 1 + p_w)
  refine ⟨p_w + r, htot,
    fun x => decide (x.1.2.length ≤ p_w.eval (enc x.1.1).length) &&
      !W (x.1, x.2.take (q.eval (encProd enc encBits x.1).length)),
    by fun_prop, fun a w => ?_⟩
  have hr_bound (hw : w.length ≤ p_w.eval (enc a).length) :
      q.eval (encProd enc encBits (a, w)).length ≤ (p_w + r).eval (enc a).length := by
    have hlen_le :
        (encProd enc encBits (a, w)).length ≤
          (2 * Polynomial.X + 1 + p_w).eval (enc a).length := by
      rw [length_encProd, encBits_apply]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
    calc q.eval (encProd enc encBits (a, w)).length
        ≤ q.eval ((2 * Polynomial.X + 1 + p_w).eval (enc a).length) :=
          Polynomial.eval_mono q hlen_le
      _ = r.eval (enc a).length := (Polynomial.eval_comp ..).symm
      _ ≤ (p_w + r).eval (enc a).length := by simp [Polynomial.eval_add]
  have hnot : ¬R a w ↔
      ∃ u : List Bool, u.length = q.eval (encProd enc encBits (a, w)).length ∧
        W ((a, w), u) = true := by
    simpa [searchGraph] using hW_iff (a, w)
  constructor
  · intro hRaw
    have hlen : w.length ≤ p_w.eval (enc a).length := hp_w a w hRaw
    refine ⟨hlen.trans (by simp [Polynomial.eval_add]), fun z hz => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨hlen, ?_⟩
    by_contra htrue
    have htrue' : W ((a, w), z.take (q.eval (encProd enc encBits (a, w)).length)) = true := by
      cases hval : W ((a, w), z.take (q.eval (encProd enc encBits (a, w)).length))
      · exact (htrue hval).elim
      · rfl
    have hq_le := hr_bound hlen
    exact (hnot.2 ⟨z.take (q.eval (encProd enc encBits (a, w)).length), by
      simp only [List.length_take, hz, Nat.min_eq_left hq_le], htrue'⟩) hRaw
  · rintro ⟨-, hall⟩
    have h0 := hall (List.replicate ((p_w + r).eval (enc a).length) false) List.length_replicate
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h0
    have hq_le := hr_bound h0.1
    by_contra hnotR
    obtain ⟨u, hu, hWu⟩ := hnot.1 hnotR
    let pad := List.replicate ((p_w + r).eval (enc a).length - u.length) false
    have hlen : (u ++ pad).length = (p_w + r).eval (enc a).length := by
      simp only [List.length_append, pad, List.length_replicate]
      omega
    have hz := hall (u ++ pad) hlen
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.take_left' hu] at hz
    rw [hWu] at hz
    exact Bool.noConfusion hz.2

private theorem searchGraph_mem_coNP_of_bounded_verifier {p : Polynomial ℕ}
    {V : (α × List Bool) × List Bool → Bool}
    (hV : ComputableInPolyTime V (encTFSigma2PInput enc) encBool)
    (hR : ∀ a w, R a w ↔
      w.length ≤ p.eval (enc a).length ∧
        ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true) :
    searchGraph R ∈ coNP (encProd enc encBits) := by
  refine mem_NP.2 ⟨p,
    fun x => !decide (x.1.2.length ≤ p.eval (enc x.1.1).length) ||
      !V (x.1, x.2.take (p.eval (enc x.1.1).length)),
    by fun_prop, fun x => ?_⟩
  rcases x with ⟨a, w⟩
  have hp_le : p.eval (enc a).length ≤ p.eval (encProd enc encBits (a, w)).length :=
    Polynomial.eval_mono p (length_le_encProd_left enc encBits (a, w))
  change ¬R a w ↔ _
  rw [hR a w]
  constructor
  · intro hnot
    by_cases hlen : w.length ≤ p.eval (enc a).length
    · have hex : ∃ u : List Bool, u.length = p.eval (enc a).length ∧ V ((a, w), u) ≠ true := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hlen, hall⟩
      obtain ⟨u, hu, hVu⟩ := hex
      let pad := List.replicate (p.eval (encProd enc encBits (a, w)).length - u.length) false
      refine ⟨u ++ pad, ?_, ?_⟩
      · simp only [List.length_append, pad, List.length_replicate]
        omega
      · simp only [Bool.or_eq_true, Bool.not_eq_true', List.take_left' hu]
        exact Or.inr (Bool.eq_false_iff.2 hVu)
    · refine ⟨List.replicate (p.eval (encProd enc encBits (a, w)).length) false,
        List.length_replicate, ?_⟩
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact Or.inl hlen
  · rintro ⟨z, hz, hW⟩ ⟨hlen, hall⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hW
    rcases hW with hW | hW
    · exact hW hlen
    · have htrue := hall (z.take (p.eval (enc a).length)) (by
        simp only [List.length_take, hz, Nat.min_eq_left hp_le])
      rw [htrue] at hW
      exact Bool.noConfusion hW

/-- **`TFΣ₂^P` with the witness-length bound alongside the universal verifier.** A relation lies in
`TFSigma2P enc` exactly when it is total and a polynomial `p` and polynomial-time verifier `V`
characterize `R a w` as `w.length ≤ p(|enc a|)` together with `V ((a, w), z) = true` for all
`p(|enc a|)`-bit strings `z`. -/
theorem mem_TFSigma2P_iff_exists_bounded : R ∈ TFSigma2P enc ↔
    ∃ p : Polynomial ℕ,
      IsTotalSearch R ∧
      ∃ V : (α × List Bool) × List Bool → Bool,
        ComputableInPolyTime V (encTFSigma2PInput enc) encBool ∧
        ∀ a w, R a w ↔
          w.length ≤ p.eval (enc a).length ∧
            ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true :=
  ⟨exists_bounded_verifier_of_mem_TFSigma2P,
    fun ⟨p, htot, _, hV, hR⟩ =>
      ⟨polyBalanced_searchGraph_iff.2 ⟨p, fun a w h => ((hR a w).1 h).1⟩,
        searchGraph_mem_coNP_of_bounded_verifier hV hR, htot⟩⟩

/-- **Single-polynomial verifier characterization of `TFΣ₂^P`**
[Korten, Section 2, Definition 1][Korten2021]: `R ∈ TFSigma2P enc` iff `R` is total, polynomially
balanced within `p(|enc a|)`, and verified by a fixed-width universal polynomial-time verifier over
`p(|enc a|)`-bit strings. -/
theorem mem_TFSigma2P : R ∈ TFSigma2P enc ↔
    ∃ p : Polynomial ℕ,
      IsTotalSearch R ∧
      (∀ a w, R a w → w.length ≤ p.eval (enc a).length) ∧
      ∃ V : (α × List Bool) × List Bool → Bool,
        ComputableInPolyTime V (encTFSigma2PInput enc) encBool ∧
        ∀ a w, R a w ↔
          ∀ z : List Bool, z.length = p.eval (enc a).length → V ((a, w), z) = true := by
  rw [mem_TFSigma2P_iff_exists_bounded]
  constructor
  · rintro ⟨p, htot, V, hV, hR⟩
    refine ⟨p, htot, fun a w h => ((hR a w).1 h).1,
      fun x => decide (x.1.2.length ≤ p.eval (enc x.1.1).length) && V x,
      by fun_prop, fun a w => ?_⟩
    rw [hR a w]
    constructor
    · rintro ⟨hlen, hall⟩ z hz
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlen, hall z hz⟩
    · intro hall
      have h0 := hall (List.replicate (p.eval (enc a).length) false) List.length_replicate
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      exact ⟨h0.1, fun z hz => by
        have h := hall z hz
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2⟩
  · rintro ⟨p, htot, hbal, V, hV, hR⟩
    exact ⟨p, htot, V, hV, fun a w =>
      ⟨fun h => ⟨hbal a w h, (hR a w).1 h⟩, fun h => (hR a w).2 h.2⟩⟩

/-- Construct `R ∈ TFSigma2P enc` from a polynomial witness-length bound `p_w`, totality, and a
polynomial-time universal verifier whose quantified bit string has unary polynomial-time width
`q a`. Padding `q a` up to `p_w + p_q` and slicing `z.take (q a)` yields the single-polynomial
form of [Korten, Section 2, Definition 1][Korten2021]. -/
theorem mem_TFSigma2P_of_exists_univWidth (p_w : Polynomial ℕ)
    (hbal : ∀ a w, R a w → w.length ≤ p_w.eval (enc a).length)
    (htot : IsTotalSearch R)
    {q : α → ℕ} (hq : ComputableInPolyTime q enc encUnary)
    (V : (α × List Bool) × List Bool → Bool)
    (hV : ComputableInPolyTime V (encTFSigma2PInput enc) encBool)
    (hR : ∀ a w, R a w ↔ ∀ u : List Bool, u.length = q a → V ((a, w), u) = true) :
    R ∈ TFSigma2P enc := by
  obtain ⟨p_q, hp_q⟩ := (polyBounded hq).exists_polynomial
  refine mem_TFSigma2P.2 ⟨p_w + p_q, htot,
    fun a w hw => (hbal a w hw).trans (by simp [Polynomial.eval_add]),
    fun x => V (x.1, x.2.take (q x.1.1)), by fun_prop, fun a w => ?_⟩
  have hq_le : q a ≤ (p_w + p_q).eval (enc a).length :=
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
