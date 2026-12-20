/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BoundaryColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords

/-!
# The boundary column for the signed parse-table processors

Each coefficient path in a column is an actual verified preorder array and link assignment.
Each matrix-entry path is an auxiliary-field evaluation point and binary word. The announced
boundary value comes from the signed universal processors on the corresponding wiring.

## Main definitions

* `codedExponent` represents a bounded monomial and `ambientExponent` adds the time slot.
* `wiringRecords` gives the checked records for a family of processor words.

## Main results

* `boundary_sum_wiringRecords` recovers the signed contraction at the boundary.
* `exists_signed_column_disagreement_bounded` gives a distinguishing column with an
  explicit bound on the Frobenius power.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 19,
  proof of Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Finset CartierRow
open scoped LaurentSeries Matrix

variable {σ k κ : Type*} [Fintype σ] [DecidableEq σ] [Field k] [Field κ]

/-- A finite canonical coordinatewise code for integer-polynomial exponents up to a degree bound. -/
noncomputable def codedExponent {L : ℕ} (m : σ → Fin (L + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i).val

omit [DecidableEq σ] in
@[simp] theorem codedExponent_apply {L : ℕ} (m : σ → Fin (L + 1)) (i : σ) :
    codedExponent m i = (m i).val := by simp [codedExponent]

/-- Parameter monomials have zero exponent in the distinguished curve parameter. -/
@[expose] def ambientExponent {L : ℕ} (m : σ → Fin (L + 1)) : Option σ → ℤ :=
  fun i => i.elim 0 (fun j => (m j).val)

omit [Fintype σ] [DecidableEq σ] in
/-- Extending the unsigned guessed exponent by a zero time coordinate and then casting
to integers gives the ambient Laurent exponent. -/
theorem intCast_indexExponent {L : ℕ} (m : σ → Fin (L + 1)) (t : Option σ) :
    ((t.elim 0 (fun j => (m j).val) : ℕ) : ℤ) = ambientExponent m t := by
  cases t <;> rfl

/-- A bounded integer polynomial evaluated at the branch is the finite sum of its
ambient monomials over canonical exponent codes; extra zero coefficients are harmless. -/
theorem eval_eq_sum_ambient {L : ℕ} (V : MvPolynomial σ ℤ) (hV : V.totalDegree ≤ L)
    (e : BranchEvaluation k κ⸨X⸩ σ) :
    eval₂Hom (Int.castRingHom κ⸨X⸩) e.coordinates V =
      ∑ m : σ → Fin (L + 1),
        e.evaluate (AddMonoidAlgebra.single (ambientExponent m)
          (V.coeff (codedExponent m) : k)) := by
  classical
  have hinj : Function.Injective (codedExponent (σ := σ) (L := L)) := by
    intro m n h
    funext i
    exact Fin.ext (congrArg (fun f : σ →₀ ℕ => f i) h)
  let all := univ.image (codedExponent (σ := σ) (L := L))
  have hs : V.support ⊆ all := by
    intro d hd
    let m : σ → Fin (L + 1) := fun i => ⟨d i, Nat.lt_succ_of_le
      ((monomial_le_degreeOf i hd).trans ((degreeOf_le_totalDegree V i).trans hV))⟩
    exact mem_image.mpr ⟨m, mem_univ _, Finsupp.ext fun _ => rfl⟩
  let evalTerm (d : σ →₀ ℕ) := (V.coeff d : κ⸨X⸩) * ∏ i, e.coordinates i ^ d i
  calc
    eval₂Hom (Int.castRingHom κ⸨X⸩) e.coordinates V = ∑ d ∈ V.support, evalTerm d := by
      rw [coe_eval₂Hom, eval₂_eq']
      rfl
    _ = ∑ d ∈ all, evalTerm d := by
      apply sum_subset hs
      intro d _ hd
      simp [evalTerm, notMem_support_iff.mp hd]
    _ = ∑ m : σ → Fin (L + 1), evalTerm (codedExponent m) :=
      sum_image fun _ _ _ _ h => hinj h
    _ = _ := by
      apply sum_congr rfl
      intro m _
      simp [evalTerm, BranchEvaluation.evaluate_single, BranchEvaluation.monomial,
        ambientExponent, codedExponent]

variable {A Q : Type*} [Fintype A] [Fintype Q] {n : ℕ}

/-- The local value of the complete sum of accepted parse-record coefficients, after the
Cartesian exponent coding used in the boundary column. -/
theorem boundary_sum_wiringRecords (s : ℕ) (word : A → Q → Fin n → Bool)
    (e : BranchEvaluation k κ⸨X⸩ (Param (n * 2) s n))
    (hx : ∀ x, (1 : WithTop ℤ) ≤
      (eval₂Hom (Int.castRingHom κ⸨X⸩) e.coordinates (coord (n * 2) s n (parseExponent x)) -
        HahnSeries.C (Turing.MultiTapeTM.Universal.Signed.universalCount
          (List.ofFn x) : κ)).orderTop) :
    let L := Fintype.card Q * (2 * n - 1)
    (1 : WithTop ℤ) ≤ ((∑ m : Param (n * 2) s n → Fin (L + 1),
      e.evaluate (AddMonoidAlgebra.single (ambientExponent m)
        ((wiringRecords s word (codedExponent m)).card : k))) -
      HahnSeries.C (signedContraction word : κ)).orderTop := by
  have h := boundary_wiringPolynomial s word (eval₂Hom (Int.castRingHom κ⸨X⸩) e.coordinates)
    (fun a i => hx (word a i))
  rw [eval_eq_sum_ambient _ (totalDegree_wiringPolynomial_le s word) e] at h
  simpa only [coeff_wiringPolynomial, Int.cast_natCast] using h

open Turing.MultiTapeTM.Universal.Signed

variable [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [PerfectRing k p]
  [Algebra (ZMod p) κ] [ExpChar κ p] [PerfectRing κ p] {β : Type*} [Finite β]

/-- The paper's finite Section 19 disagreement, specialized to the signed universal tensor.
After fixing the branch, the power and distinguished advice index are chosen before the
word wirings. Each column uses actual parse records and the explicit finite-field entry
choices. The clock-gap construction must produce a wiring contradicting this conclusion. -/
theorem exists_signed_column_disagreement_bounded (B : Module.Basis β (ZMod p) k) (s S : ℕ)
    (G P : AddMonoidAlgebra k (Option (Param (n * 2) s n) → ℤ))
    (e : BranchEvaluation k κ⸨X⸩ (Param (n * 2) s n)) (η₀ : κ⸨X⸩)
    (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S) (hP : Ordinary P)
    (hadj : ∀ u V, Ordinary V → e.evaluate (extract p u (V * G ^ (p ^ u - 1))) * η₀ =
      Cslib.ForMathlib.LaurentSeries.cartier p u (e.evaluate V * η₀))
    (hw : Cslib.ForMathlib.LaurentSeries.tracedResidue p (e.evaluate P * η₀) ≠ 0)
    (hx : ∀ x, (1 : WithTop ℤ) ≤
      (eval₂Hom (Int.castRingHom κ⸨X⸩) e.coordinates (coord (n * 2) s n (parseExponent x)) -
        HahnSeries.C (universalCount (List.ofFn x) : κ)).orderTop) :
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) β Hmax
    letI := Classical.decEq J
    ∃ u : ℕ, p ^ u ≤ testPowerLimit B e η₀ Hmax ∧ ∃ H₀ : J, residueVector B e.evaluate η₀ H₀ ≠ 0 ∧
      ∀ {A : J → Type*} [∀ i, Fintype (A i)]
        (word : (i : J) → A i → Q → Fin n → Bool), ∃ H : J,
        (signedContraction (word H) : ZMod p) ≠
          (Nat.card (ColumnChoices
            (fun i (m : Param (n * 2) s n → Fin (L + 1)) =>
              ↥(wiringRecords s (word i) (codedExponent m)))
            (fun m => MatrixEntryChoices B u S Hmax G (ambientExponent m)) H₀ H) : ZMod p) := by
  classical
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite β
  let L := Fintype.card Q * (2 * n - 1)
  let Hmax := 4 * (L + S + 2)
  let J := Index (Param (n * 2) s n) β Hmax
  let M := Param (n * 2) s n → Fin (L + 1)
  obtain ⟨u, hbudget, H₀, hH₀, hcol⟩ :=
    exists_distinguished_torus_column_of_adjunction_of_witness_bounded
      (M := M) B G P S L e η₀ hG hP hadj hw
  refine ⟨u, hbudget, H₀, hH₀, fun {_} _ word => ?_⟩
  let Z (i : J) : ZMod p := signedContraction (word i)
  let C (i : J) (m : M) := ↥(wiringRecords s (word i) (codedExponent m))
  have hμ (m : M) (j) : 0 ≤ ambientExponent m j ∧ ambientExponent m j ≤ L := by
    cases j with
    | none => simp [ambientExponent]
    | some t =>
      change 0 ≤ ((m t).val : ℤ) ∧ ((m t).val : ℤ) ≤ L
      exact ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (m t).isLt⟩
  obtain ⟨H, hH⟩ := hcol ambientExponent C Z hμ (fun i => by
    simpa only [C, Z, Fintype.card_coe, map_intCast] using
      boundary_sum_wiringRecords s (word i) e hx)
  refine ⟨H, ?_⟩
  by_cases he : H = H₀
  · simpa only [ColumnChoices, ite_eq_left he, C, Z] using hH
  · simpa only [ColumnChoices, ite_eq_right he, C, Z] using hH

end Cslib.Circuits.Arithmetic.ParseTable
