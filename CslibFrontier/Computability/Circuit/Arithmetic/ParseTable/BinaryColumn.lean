/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BranchApproximation
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.CartierAdjunction
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BoundaryDescription
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedBoundaryColumn

/-!
# Canonical binary guesses for the boundary column

The public program guesses a matrix row and an exponent vector of total weight at most
the wiring degree. Exactly those valid fixed-width binary guesses contribute. Each
successful pair of guesses carries its own parse and matrix-entry witnesses.

## Main results

* `exponentBitsEquiv` codes the degree-bounded exponent vectors.
* `card_guessedColumnChoices` writes the cardinality of the guessed column as the
  distinguished-row indicator plus a sum of witness-count products over rows and valid
  exponent vectors.
* `cast_card_binaryProcessorColumn` expresses the count in a ring using wiring coefficients.
* `exists_signed_binary_column_disagreement_bounded` separates signed wirings while
  retaining the Frobenius power bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 19,
  proof of Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow

variable {σ : Type*} [Fintype σ]

/-- The coefficient-query budget is the total degree of the whole wiring. -/
def InDegree {L : ℕ} (m : σ → Fin (L + 1)) : Prop := ∑ j, (m j).val ≤ L

instance {L : ℕ} (m : σ → Fin (L + 1)) : Decidable (InDegree m) :=
  inferInstanceAs (Decidable (∑ j, (m j).val ≤ L))

/-- The same degree check applied to the numbers represented by the guessed words. -/
def ValidExponentBits (L w : ℕ) (g : σ → BitString w) : Prop :=
  ∑ j, (BitString.equivFin w (g j)).val ≤ L

instance (L w : ℕ) (g : σ → BitString w) : Decidable (ValidExponentBits L w g) :=
  inferInstanceAs (Decidable (∑ j, (BitString.equivFin w (g j)).val ≤ L))

/-- Canonical fixed-length guesses for all valid total-degree-bounded exponents. A valid
sum also bounds each individual decoded coordinate. -/
def exponentBitsEquiv (L w : ℕ) (hw : L < 2 ^ w) :
    {m : σ → Fin (L + 1) // InDegree m} ≃ {g : σ → BitString w // ValidExponentBits L w g} where
  toFun m := ⟨fun j => (BitString.equivFin w).symm ⟨(m.val j).val, by
    have h := (m.val j).isLt
    omega⟩, by simpa only [ValidExponentBits, InDegree, Equiv.apply_symm_apply] using m.property⟩
  invFun g := ⟨fun j => ⟨(BitString.equivFin w (g.val j)).val, by
    have hle := Finset.single_le_sum (f := fun i => (BitString.equivFin w (g.val i)).val)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    exact Nat.lt_succ_of_le (hle.trans g.property)⟩, g.property⟩
  left_inv m := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    change ((BitString.equivFin w) ((BitString.equivFin w).symm
      ⟨(m.val j).val, _⟩)).val = (m.val j).val
    rw [Equiv.apply_symm_apply]
  right_inv g := by
    apply Subtype.ext
    funext j
    exact (BitString.equivFin w).symm_apply_apply _

variable {I M IBit MBit : Type*} [DecidableEq I] [DecidableEq IBit]

/-- The two branches when the row equality and both guesses use canonical bit codes. -/
abbrev GuessedColumnChoices (valid : M → Prop) (rowCode : I ≃ IBit)
    (expCode : Subtype valid ≃ MBit) (C : I → M → Type*) (E : M → I → I → Type*) (H₀ H : I) :=
  Fin (if rowCode H = rowCode H₀ then 1 else 0) ⊕
    (Σ i : IBit, Σ m : MBit, C (rowCode.symm i) (expCode.symm m).val ×
      E (expCode.symm m).val (rowCode.symm i) H)

/-- Enforcing a canonical degree check loses no accepting column paths if it holds for
every successful coefficient witness. The correspondence preserves the full witnesses. -/
private def columnGuessEquiv (valid : M → Prop) (rowCode : I ≃ IBit)
    (expCode : Subtype valid ≃ MBit)
    (C : I → M → Type*) (E : M → I → I → Type*) (H₀ H : I) (hvalid : ∀ i m, C i m → valid m) :
    ColumnChoices C E H₀ H ≃ GuessedColumnChoices valid rowCode expCode C E H₀ H := by
  apply Equiv.sumCongr (finCongr (by simp))
  let F (i : I) (m : M) := C i m × E m i H
  let B (i : I) := Σ m : MBit, F i (expCode.symm m).val
  refine Equiv.trans ?_ (Equiv.sigmaCongrLeft' (β := B) rowCode)
  apply Equiv.sigmaCongrRight
  intro i
  exact (Equiv.sigmaSubtypeEquivOfSubset (F i) valid (fun m x => hvalid i m x.1)).symm.trans
    (Equiv.sigmaCongrLeft' (β := fun m : Subtype valid => F i m.val) expCode)

/-- The cardinality of the guessed column is the distinguished-row indicator plus, over every
row and valid exponent vector, the product of the two witness counts. The codes do not change
the count. -/
theorem card_guessedColumnChoices [Fintype I] {valid : M → Prop} [Fintype (Subtype valid)]
    (rowCode : I ≃ IBit) (expCode : Subtype valid ≃ MBit)
    (C : I → M → Type*) (E : M → I → I → Type*) (H₀ H : I)
    [∀ i (m : Subtype valid), Finite (C i m.val)]
    [∀ (m : Subtype valid) i, Finite (E m.val i H)] :
    Nat.card (GuessedColumnChoices valid rowCode expCode C E H₀ H) =
      (if H = H₀ then 1 else 0) +
        ∑ i, ∑ m : Subtype valid, Nat.card (C i m) * Nat.card (E m.val i H) := by
  let := Fintype.ofEquiv I rowCode
  let := Fintype.ofEquiv _ expCode
  rw [GuessedColumnChoices, Nat.card_sum, Nat.card_fin, Nat.card_sigma]
  simp only [rowCode.apply_eq_iff_eq, Nat.card_sigma, Nat.card_prod]
  congr 1
  exact Fintype.sum_equiv rowCode.symm _ _ fun i =>
    Fintype.sum_equiv expCode.symm _ _ fun m => rfl

variable {Q β : Type*} [Fintype Q] {n s h b Hmax : ℕ}

/-- Replacing the abstract row and exponent guesses of a processor wiring by the binary
guesses of Section 19 preserves each accepting branch, including its particular matrix-entry
witness. The entry witness family can be the finite-field procedure for the Cartier matrix. -/
private noncomputable def wiringColumnGuessEquiv (e : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b) (w : ℕ) (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w)
    (hL : Fintype.card Q * (2 * n - 1) < 2 ^ w)
    {A : Index (Param (n * 2) s n) β Hmax → Type*} [∀ i, Fintype (A i)]
    (word : (i : Index (Param (n * 2) s n) β Hmax) → A i → Q → Fin n → Bool)
    (E : (Param (n * 2) s n → Fin (Fintype.card Q * (2 * n - 1) + 1)) →
      Index (Param (n * 2) s n) β Hmax → Index (Param (n * 2) s n) β Hmax → Type*)
    (H₀ H : Index (Param (n * 2) s n) β Hmax) :=
  letI := Classical.decEq (Index (Param (n * 2) s n) β Hmax)
  letI := Classical.decEq {bits : Fin (h + 2) → BitString w // ValidIndexWords h b Hmax
    (fun j => (BitString.equivFin w (bits j)).val)}
  let L := Fintype.card Q * (2 * n - 1)
  columnGuessEquiv InDegree (indexBitsEquiv e basisIndex w hH hb)
    (exponentBitsEquiv L w hL)
    (fun i m => ↥(wiringRecords s (word i) (codedExponent m))) E H₀ H
    (fun i m choice => by
      simpa only [InDegree, codedExponent_apply, L] using
        (checkedRecords_weight choice).le)

/-- The public accepting paths of the binary-guess column, with parse arrays and an entry
witness for every successful guess. -/
noncomputable abbrev BinaryProcessorColumn (e : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b) (w : ℕ) (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w)
    (hL : Fintype.card Q * (2 * n - 1) < 2 ^ w)
    {A : Index (Param (n * 2) s n) β Hmax → Type*} [∀ i, Fintype (A i)]
    (word : (i : Index (Param (n * 2) s n) β Hmax) → A i → Q → Fin n → Bool)
    (E : (Param (n * 2) s n → Fin (Fintype.card Q * (2 * n - 1) + 1)) →
      Index (Param (n * 2) s n) β Hmax → Index (Param (n * 2) s n) β Hmax → Type*)
    (H₀ H : Index (Param (n * 2) s n) β Hmax) :=
  letI := Classical.decEq {bits : Fin (h + 2) → BitString w // ValidIndexWords h b Hmax
    (fun j => (BitString.equivFin w (bits j)).val)}
  GuessedColumnChoices InDegree (indexBitsEquiv e basisIndex w hH hb)
    (exponentBitsEquiv (Fintype.card Q * (2 * n - 1)) w hL)
    (fun i m => ↥(wiringRecords s (word i) (codedExponent m))) E H₀ H

section

variable {R : Type*} [Ring R] [Fintype β] [DecidableEq β] {a H bits : ℕ}

local notation "Par" => Param (n * 2) s n
local notation "Idx" => Index Par β H
local notation "degree" => Fintype.card Q * (2 * n - 1)

/-- Cast the binary column count into any ring. Each term multiplies a wiring
coefficient by the number of entry witnesses. The exponent vectors are indexed in
the order of the binary input coordinates. -/
theorem cast_card_binaryProcessorColumn
    {A : Idx → Type*} [∀ i, Fintype (A i)]
    (param : Par ≃ Fin h) (basisIndex : β ≃ Fin a)
    (word : (i : Idx) → A i → Q → Fin n → Bool)
    (hH : 2 * H < 2 ^ bits) (hb : a ≤ 2 ^ bits) (hL : degree < 2 ^ bits)
    (entry : (Par → Fin (degree + 1)) → Idx → Idx → Type*)
    (seed target : Idx)
    [∀ m : {m : Par → Fin (degree + 1) // InDegree m}, ∀ x, Finite (entry m.val x target)] :
    (Nat.card (BinaryProcessorColumn param basisIndex bits hH hb hL word
      entry seed target) : R) =
      (if target = seed then 1 else 0) +
        ∑ pair : Idx × {m : Fin h → Fin (degree + 1) // InDegree m},
          let m := fun j => pair.2.val (param j)
          (((wiringPolynomial s (word pair.1)).coeff (codedExponent m) : ℤ) : R) *
            (Nat.card (entry m pair.1 target) : R) := by
  classical
  let := Classical.decEq {raw : Fin (h + 2) → BitString bits // ValidIndexWords h a H
    (fun j => (BitString.equivFin bits (raw j)).val)}
  let rowCode := indexBitsEquiv param basisIndex bits hH hb
  let expCode := exponentBitsEquiv (σ := Par) degree bits hL
  let choices (i : Idx) (m : Par → Fin (degree + 1)) :=
    ↥(wiringRecords s (word i) (codedExponent m))
  let order : {m : Fin h → Fin (degree + 1) // InDegree m} ≃
      {m : Par → Fin (degree + 1) // InDegree m} :=
    (param.symm.arrowCongr (Equiv.refl _)).subtypeEquiv fun m => by
      simp [InDegree, param.sum_comp (fun j => (m j).val)]
  unfold BinaryProcessorColumn
  change (↑(Nat.card (GuessedColumnChoices InDegree rowCode expCode choices entry seed target))
    : R) = _
  rw [card_guessedColumnChoices rowCode expCode, Nat.cast_add, Nat.cast_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  congr 1
  · by_cases eq : target = seed <;> simp [eq]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_sum]
    refine (Fintype.sum_equiv order _ _ fun m => ?_).symm
    dsimp only [choices]
    rw [Nat.cast_mul, coeff_wiringPolynomial, Int.cast_natCast, Nat.card_eq_finsetCard]
    rfl

end

open scoped LaurentSeries
open MvPolynomial Turing.MultiTapeTM.Universal.Signed

variable {k κ : Type*} [Field k] [Field κ] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] [PerfectRing k p] [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]

/-- On a complete-intersection branch with a uniformizer and residue lifts, signed wirings
disagree with a binary-guess column. The test box and basis size determine a common word width.
Its row and exponent checks preserve the full Section 19 multiplicity. -/
theorem exists_signed_binary_column_disagreement_bounded [Finite κ] (B : Module.Basis β (ZMod p) k)
    (eParam : Param (n * 2) s n ≃ Fin h) (basisIndex : β ≃ Fin b) (S : ℕ)
    (g : Param (n * 2) s n → AddMonoidAlgebra k (Option (Param (n * 2) s n) → ℤ))
    (e : BranchEvaluation k κ⸨X⸩ (Param (n * 2) s n))
    (hg : ∀ i, Ordinary (g i)) (hz : ∀ i, e.evaluate (g i) = 0) (hJ : e.jacobian g ≠ 0)
    (hG : ∀ m ∈ (∏ i, g i).coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S)
    (ht : (e.parameter : κ⸨X⸩).order ≠ 0)
    (hs : ∃ s ∈ e.functionField, s.order = 1)
    (hlift : ∀ a : κ, a ≠ 0 → ∃ w ∈ e.functionField, w.order = 0 ∧ w.leadingCoeff = a)
    (hdt : LaurentSeries.derivative κ (e.parameter : κ⸨X⸩) ≠ 0)
    (hx : ∀ x, (1 : WithTop ℤ) ≤
      (eval₂Hom (Int.castRingHom κ⸨X⸩) e.coordinates (coord (n * 2) s n (parseExponent x)) -
        HahnSeries.C (universalCount (List.ofFn x) : κ)).orderTop) :
    let G := ∏ i, g i
    let η₀ := LaurentSeries.derivative κ (e.parameter : κ⸨X⸩) / e.jacobian g
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) β Hmax
    let w := Nat.clog 2 (max (2 * Hmax + 1) b)
    letI := Fintype.ofEquiv (Fin b) basisIndex.symm
    ∃ u : ℕ, p ^ u ≤ testPowerLimit B e η₀ Hmax ∧
      ∃ (H₀ : J) (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w),
      residueVector B e.evaluate η₀ H₀ ≠ 0 ∧
        ∀ {A : J → Type*} [∀ i, Fintype (A i)]
          (word : (i : J) → A i → Q → Fin n → Bool), ∃ H : J,
          (signedContraction (word H) : ZMod p) ≠
            (Nat.card (BinaryProcessorColumn eParam basisIndex w hH hb hL word
              (fun m => MatrixEntryChoices B u S Hmax G (ambientExponent m)) H₀ H) : ZMod p) := by
  classical
  let G := ∏ i, g i
  let η₀ := LaurentSeries.derivative κ (e.parameter : κ⸨X⸩) / e.jacobian g
  have hη : η₀ ≠ 0 := div_ne_zero hdt hJ
  let _ := Fintype.ofEquiv (Fin b) basisIndex.symm
  let L := Fintype.card Q * (2 * n - 1)
  let Hmax := 4 * (L + S + 2)
  let w := Nat.clog 2 (max (2 * Hmax + 1) b)
  have hfit : max (2 * Hmax + 1) b ≤ 2 ^ w := Nat.le_pow_clog (by decide) _
  have hH : 2 * Hmax < 2 ^ w := lt_of_lt_of_le (by omega) hfit
  have hb : b ≤ 2 ^ w := (le_max_right _ _).trans hfit
  have hL : L < 2 ^ w := by dsimp only [Hmax] at hH; omega
  obtain ⟨P, hP, hres⟩ := e.exists_polynomial_tracedResidue_one ht hs hlift hη (p := p)
  obtain ⟨u, hbudget, H₀, hnz, hd⟩ := exists_signed_column_disagreement_bounded
    (Q := Q) B s S G P e η₀ hG hP (fun u => e.cartier_adjunction p u g hg hz hJ)
    (hres ▸ one_ne_zero) hx
  refine ⟨u, hbudget, H₀, hH, hb, hL, hnz, fun {_} _ word => ?_⟩
  obtain ⟨H, hne⟩ := hd word
  let E (m : Param (n * 2) s n → Fin (L + 1)) :=
    MatrixEntryChoices B u S Hmax G (ambientExponent m)
  have he := Nat.card_congr (wiringColumnGuessEquiv eParam basisIndex w hH hb hL word E H₀ H)
  refine ⟨H, fun ha => hne (ha.trans ?_)⟩
  exact congrArg (fun v : ℕ => (v : ZMod p)) he.symm

end Cslib.Circuits.Arithmetic.ParseTable
