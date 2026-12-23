/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Single-valued sub-relations in `NP ∩ coNP`

A sub-relation `G` in `NP` of a relation `W` in `coNP` that has exactly one `y` for each `x` with a
witness, and whose witnesses have polynomially bounded length, is in `coNP` too
(`Cslib.Complexity.mem_coNP_of_unique`): the complement of `G` is `Wᶜ`, or the pairs `(x, y)` for
which some other `y'` has `(x, y') ∈ G`. This is the step of [Fortnow2026, Theorem 19] that puts the
refinement in `NP ∩ coNP`.

`Cslib.Complexity.exists_refinement_of_selector` is the shape of the construction in that proof: a
polynomial-time rule `phi` that picks a witness for the instances where it succeeds, and for the
others the one witness that has a certificate in `NP`, give a single-valued sub-relation in
`NP ∩ coNP`.

## Main results

* `Cslib.Complexity.mem_coNP_of_unique`: a single-valued sub-relation in `NP` is in `coNP`.
* `Cslib.Complexity.exists_refinement_of_selector`: a single-valued sub-relation in `NP ∩ coNP`
  from a polynomial-time selector and an `NP` certificate that is unique where the selector fails.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-- **A sub-relation of a relation `W` in `coNP` with exactly one `y` for each `x` that has a
witness is in `coNP` when it is in `NP`**, for witnesses of length at most `ℓ (|x|)` for a
polynomial `ℓ`. The complement of `G` is `Wᶜ`, or a pair `(x, y)` for which some other `y'` has
`(x, y') ∈ G`. -/
theorem mem_coNP_of_unique {W G : Set (List Bool × List Bool)} {ℓ : Polynomial ℕ}
    (hW : W ∈ coNP (encProd encBits encBits))
    (hℓ : ∀ x y, (x, y) ∈ G → y.length ≤ ℓ.eval x.length) (hGW : G ⊆ W)
    (hGNP : G ∈ NP (encProd encBits encBits))
    (hunique : ∀ x, (∃ y, (x, y) ∈ W) → ∃! y, (x, y) ∈ G) :
    G ∈ coNP (encProd encBits encBits) := by
  have hB : {t : (List Bool × List Bool) × List Bool | t.2 ≠ t.1.2 ∧ (t.1.1, t.2) ∈ G} ∈
      NP (encProd (encProd encBits encBits) encBits) := by
    have h1 : {t : (List Bool × List Bool) × List Bool | t.2 ≠ t.1.2} ∈
        NP (encProd (encProd encBits encBits) encBits) :=
      P_subset_NP ⟨fun t => !decide (t.2 = t.1.2), by polytime, by simp⟩
    have h2 : {t : (List Bool × List Bool) × List Bool | (t.1.1, t.2) ∈ G} ∈
        NP (encProd (encProd encBits encBits) encBits) :=
      PolyTimeReducible.mem_NP ⟨fun t => (t.1.1, t.2), by polytime, fun _ => Iff.rfl⟩ hGNP
    exact inter_mem_NP h1 h2
  have hex := mem_NP_setOf_exists_mem (enc := encProd encBits encBits) Decoder.bits hB ℓ
  have hcompl : Gᶜ = Wᶜ ∪ {r | ∃ y', (encBits y').length ≤ ℓ.eval
      ((encProd encBits encBits) r).length ∧ (r, y') ∈ {t : (List Bool × List Bool) × List Bool |
        t.2 ≠ t.1.2 ∧ (t.1.1, t.2) ∈ G}} := by
    ext ⟨x, y⟩
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hnG
      by_cases hxy : (x, y) ∈ W
      · right
        obtain ⟨y₀, hy₀, -⟩ := hunique x ⟨y, hxy⟩
        refine ⟨y₀, ?_, fun h => hnG (h ▸ hy₀), hy₀⟩
        have h2 := length_le_encProd_left encBits encBits (x, y)
        simp only [encBits_apply] at h2
        rw [encBits_apply]
        exact (hℓ x y₀ hy₀).trans (ℓ.eval_mono h2)
      · exact Or.inl hxy
    · rintro (hxy | ⟨y', -, hne, hy'⟩) hG'
      · exact hxy (hGW hG')
      · obtain ⟨y₀, -, hu⟩ := hunique x ⟨y', hGW hy'⟩
        exact hne ((hu y' hy').trans (hu y hG').symm)
  change Gᶜ ∈ NP _
  rw [hcompl]
  exact union_mem_NP hW hex

/-- **A single-valued sub-relation in `NP ∩ coNP` from a selector and a certificate.** Let `W` be a
polynomial-time relation whose witnesses have length at most `ℓ (|x|)`. Suppose that polynomial-time
`found` and `phi` give a witness `phi x` for the `x` with `found x = true`, and that for the `x`
with a witness and `found x = false` there is exactly one witness that satisfies a certificate
relation `C` in `NP`. Then a sub-relation `G ⊆ W` in `NP ∩ coNP` has exactly one `y` for each `x`
with a witness: `phi x` where `found x`, and the certified witness for the other `x`. -/
theorem exists_refinement_of_selector {W C : Set (List Bool × List Bool)} {ℓ : Polynomial ℕ}
    {found : List Bool → Bool} {phi : List Bool → List Bool}
    (hW : W ∈ P (encProd encBits encBits))
    (hℓ : ∀ x y, (x, y) ∈ W → y.length ≤ ℓ.eval x.length)
    (hfound : ComputableInPolyTime found encBits encBool)
    (hphi : ComputableInPolyTime phi encBits encBits)
    (hphi_mem : ∀ x, found x = true → (x, phi x) ∈ W) (hC : C ∈ NP (encProd encBits encBits))
    (hcert : ∀ x, (∃ y, (x, y) ∈ W) → found x = false → ∃! y, (x, y) ∈ W ∧ (x, y) ∈ C) :
    ∃ G : Set (List Bool × List Bool), G ⊆ W ∧ G ∈ NP (encProd encBits encBits) ∧
      G ∈ coNP (encProd encBits encBits) ∧ ∀ x, (∃ y, (x, y) ∈ W) → ∃! y, (x, y) ∈ G := by
  let G : Set (List Bool × List Bool) := {r | found r.1 = true ∧ r.2 = phi r.1} ∪
    ({r | found r.1 = false} ∩ (W ∩ C))
  have hGW : G ⊆ W := by
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨-, hW', -⟩)
    exacts [(show y = phi x from hy) ▸ hphi_mem x hx, hW']
  have hunique : ∀ x, (∃ y, (x, y) ∈ W) → ∃! y, (x, y) ∈ G := by
    intro x hex
    cases hx : found x
    · obtain ⟨y, hy, hu⟩ := hcert x hex hx
      refine ⟨y, Or.inr ⟨hx, hy⟩, ?_⟩
      rintro y' (⟨h, -⟩ | ⟨-, hy'⟩)
      · simp [hx] at h
      · exact hu y' hy'
    · refine ⟨phi x, Or.inl ⟨hx, rfl⟩, ?_⟩
      rintro y (⟨-, hy⟩ | ⟨h, -⟩)
      · exact hy
      · simp [hx] at h
  have hGNP : G ∈ NP (encProd encBits encBits) :=
    union_mem_NP
      (P_subset_NP ⟨fun r => found r.1 && decide (r.2 = phi r.1), by polytime, by simp⟩)
      (inter_mem_NP (P_subset_NP ⟨fun r => !found r.1, by polytime, by simp⟩)
        (inter_mem_NP (P_subset_NP hW) hC))
  exact ⟨G, hGW, hGNP, mem_coNP_of_unique (P_subset_coNP hW)
    (fun x y hy => hℓ x y (hGW hy)) hGW hGNP hunique, hunique⟩

end Cslib.Complexity
