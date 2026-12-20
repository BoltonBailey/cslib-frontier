/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryPin
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.EntryChoices

/-!
# The boundary column count and the row contradiction

For an index `H`, a distinguished branch accepts precisely at `H = H⋆`.
The remaining branches guess a row and an exponent, then require one coefficient path
and one matrix-entry path to accept. Suppose the rows act by the announced values on
a common vector whose distinguished coordinate is nonzero. Then at least one column
count disagrees with its announced value.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 19, proof of Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open scoped Matrix

variable {R I M : Type*} [CommRing R] [Fintype I] [DecidableEq I] [Fintype M]

/-- The two branches of the finite accepting relation for column `H`. -/
abbrev ColumnChoices (C : I → M → Type*) (E : M → I → I → Type*) (H₀ H : I) :=
  Fin (if H = H₀ then 1 else 0) ⊕ (Σ i : I, Σ m : M, C i m × E m i H)

/-- Weighted rows from coefficient and matrix-entry path counts. -/
private noncomputable def countedRows (C : I → M → Type*) [∀ i m, Fintype (C i m)]
    (E : M → I → I → Type*) [∀ m i j, Fintype (E m i j)] (i : I) : Matrix I I R :=
  fun j h => ∑ m, (Fintype.card (C i m) : R) * (Fintype.card (E m j h) : R)

/-- A column counts the distinguished branch plus the sum of the diagonal rows' entries
in that column. Independent accepting choices multiply. -/
private theorem card_columnChoices (C : I → M → Type*) [∀ i m, Fintype (C i m)]
    (E : M → I → I → Type*) [∀ m i j, Fintype (E m i j)] (H₀ H : I) :
    (Fintype.card (ColumnChoices C E H₀ H) : R) =
      (if H = H₀ then 1 else 0) + ∑ i, countedRows C E i i H := by
  classical
  simp only [ColumnChoices, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_prod, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, countedRows]
  split_ifs <;> simp

/-- The row and column equations of Section 19 force the distinguished coordinate to vanish. -/
private theorem pin_coordinate_eq_zero_of_column {Ω Z : I → R} (W : I → Matrix I I R) (H₀ : I)
    (hrow : ∀ i, (W i *ᵥ Ω) i = Z i * Ω i)
    (hcol : ∀ H, Z H = (if H = H₀ then 1 else 0) + ∑ i, W i i H) : Ω H₀ = 0 := by
  have hcancel : ∑ H, Z H * Ω H = Ω H₀ + ∑ i, Z i * Ω i := by
    calc
      _ = ∑ H, ((if H = H₀ then 1 else 0) + ∑ i, W i i H) * Ω H :=
        Finset.sum_congr rfl fun i _ => congrArg (· * Ω i) (hcol i)
      _ = Ω H₀ + ∑ H, ∑ i, W i i H * Ω H := by
        simp [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul]
      _ = Ω H₀ + ∑ i, (W i *ᵥ Ω) i := by rw [Finset.sum_comm]; rfl
      _ = _ := by simp_rw [hrow]
  exact add_right_cancel (show Ω H₀ + ∑ i, Z i * Ω i = 0 + ∑ i, Z i * Ω i by
    simpa using hcancel.symm)

variable {k κ ι β : Type*} [Field k] [Field κ] [Finite k] [Fintype ι] [DecidableEq ι]
  [DecidableEq β] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
  [ExpChar k p] [PerfectRing k p] [Algebra (ZMod p) κ] [ExpChar κ p] [PerfectRing κ p]

open scoped LaurentSeries

omit [Finite k] [DecidableEq β] in
/-- Weighting the counted entries of the unit transitions produces the transition matrices
of the counted coefficients. -/
private theorem countedRows_eq_sum_transition (B : Module.Basis β (ZMod p) k) (u H : ℕ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) (μ : M → Option ι → ℤ)
    (C : Index ι β H → M → Type*) [∀ i m, Fintype (C i m)]
    (E : M → Index ι β H → Index ι β H → Type*) [∀ m i j, Fintype (E m i j)]
    (hE : ∀ m i j, (Fintype.card (E m i j) : ZMod p) = transition B u H 1 (μ m) G i j)
    (i : Index ι β H) :
    countedRows (R := ZMod p) C E i =
      ∑ m, transition B u H (Fintype.card (C i m) : k) (μ m) G := by
  ext j h
  simp only [countedRows, transition_natCast, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE]

/-- The Frobenius power and the distinguished nonzero coordinate can be chosen before
the coefficient choices and announced values. Both can therefore be used in the advice
that determines those choices. -/
theorem exists_distinguished_torus_column_of_adjunction_of_witness_bounded [CharP k p] [Finite β]
    (B : Module.Basis β (ZMod p) k) (G P : AddMonoidAlgebra k (Option ι → ℤ)) (S L : ℕ)
    (e : BranchEvaluation k κ⸨X⸩ ι) (η₀ : κ⸨X⸩)
    (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S) (hP : Ordinary P)
    (hadj : ∀ u V, Ordinary V → e.evaluate (extract p u (V * G ^ (p ^ u - 1))) * η₀ =
      Cslib.ForMathlib.LaurentSeries.cartier p u (e.evaluate V * η₀))
    (hw : Cslib.ForMathlib.LaurentSeries.tracedResidue p (e.evaluate P * η₀) ≠ 0) :
    let Hmax := 4 * (L + S + 2)
    let J := Index ι β Hmax
    ∃ u : ℕ, p ^ u ≤ testPowerLimit B e η₀ Hmax ∧ ∃ H₀ : J, residueVector B e.evaluate η₀ H₀ ≠ 0 ∧
      ∀ (μ : M → Option ι → ℤ) (C : J → M → Type*) [∀ i m, Fintype (C i m)]
        (Z : J → ZMod p), (∀ m i, 0 ≤ μ m i ∧ μ m i ≤ L) →
        (∀ i, (1 : WithTop ℤ) ≤
          ((∑ m, e.evaluate (AddMonoidAlgebra.single (μ m) (Fintype.card (C i m) : k))) -
            HahnSeries.C (algebraMap (ZMod p) κ (Z i))).orderTop) →
        ∃ H : J, Z H ≠ (Nat.card (ColumnChoices C
          (fun m => MatrixEntryChoices B u S Hmax G (μ m)) H₀ H) : ZMod p) := by
  classical
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite β
  obtain ⟨u, hfix, hbudget, hΩ, hpins⟩ := exists_common_pin_of_adjunction_of_witness B G P S L
    e η₀ hG hP hadj hw
  obtain ⟨H₀, hH₀⟩ : ∃ i, residueVector B e.evaluate η₀ i ≠ 0 := by
    by_contra! h
    exact hΩ (funext h)
  refine ⟨u, hbudget, H₀, hH₀, ?_⟩
  intro μ C _ Z hμ hvalue
  let E := fun m => MatrixEntryChoices B u S (4 * (L + S + 2)) G (μ m)
  let : ∀ m i j, Fintype (E m i j) := fun m i j => Fintype.ofFinite (E m i j)
  by_contra! hall
  apply hH₀
  apply pin_coordinate_eq_zero_of_column (countedRows C E) H₀ (Z := Z)
  · intro i
    rw [countedRows_eq_sum_transition B u _ G μ C E (fun m j h => by
      rw [← Nat.card_eq_fintype_card]
      exact card_matrixEntryChoices B u S _ G (μ m) j h hG
        (fun v => congrArg (B.coord h.2) (hfix v)))]
    exact congrFun (hpins Finset.univ (fun m => (Fintype.card (C i m) : k)) μ (Z i)
      (fun m _ => hμ m) (hvalue i)) i
  · intro h
    have hc := card_columnChoices (R := ZMod p) C E H₀ h
    rw [← Nat.card_eq_fintype_card] at hc
    exact (hall h).trans hc

end Cslib.CartierRow
