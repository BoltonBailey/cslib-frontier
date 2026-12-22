/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PolynomialColumn
import CslibFrontier.Foundations.RingTheory.LaurentSeries.CurveValuation
import CslibFrontier.Foundations.RingTheory.LaurentSeries.PlaceBranch
import CslibFrontier.Foundations.RingTheory.LaurentSeries.ResidueDegree
import CslibFrontier.Foundations.RingTheory.MvPolynomial.JacobianFiberDegree

/-!
# A bounded binary column from a curve center

Let `h` polynomial equations over a finite field `k` vanish at a point `(t, x)` of a field
extension, with nonzero Jacobian determinant in the `x`-variables. If time `t` is nonzero and
every polynomial relation among `t` and the signed table entries of `x` also holds at time zero
and the universal counts, then one Frobenius power and one distinguished column separate every
signed word wiring from the binary-guess column. The bound on the power depends on the field
size, the numbers of coordinates and processors, the word length and the equation degrees, and
not on the point or the wiring. A discrete place of the generated function field realizes the
time-zero center, and its Laurent branch feeds the polynomial-branch count.

## Main definitions

* `SignedColumnDisagreement` fixes the power and index before quantifying over wirings.
* `HasSignedBinaryColumn`: there are a bounded Frobenius power and a distinguished processor
  column such that every signed word wiring disagrees with the binary-guess column somewhere.

## Main results

* `exists_binary_column_of_curve_center`: a nonsingular curve point whose signed table entries
  specialize to the universal counts at time zero has a signed binary column.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17–19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow MvPolynomial Cslib.ForMathlib.MvPolynomial IsLocalRing
  Turing.MultiTapeTM.Universal.Signed
open Cslib.ForMathlib.IsIntegrallyClosed (exists_finiteField_lift)
open Cslib.ForMathlib.AlgHom (finrank_le_parameterDegree)
open Cslib.ForMathlib.ValuationSubring (exists_discrete_at_coordinate_values)
open scoped LaurentSeries

variable {Q β : Type*} [Fintype Q] {n s h b : ℕ}

/-- At this Frobenius power and distinguished index, every signed word wiring
disagrees with the binary processor column at some index. -/
abbrev SignedColumnDisagreement.{v} (Q : Type*) [Fintype Q]
    {k : Type*} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (B : Module.Basis β (ZMod p) k) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k)
    (u : ℕ) (H₀ : Index (Param (n * 2) s n) β
      (4 * (Fintype.card Q * (2 * n - 1) + (∑ i, (g i).totalDegree) + 2))) : Prop :=
    let S := ∑ i, (g i).totalDegree
    let G := polynomialAmbient (∏ i, g i)
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) β Hmax
    let w := Nat.clog 2 (max (2 * Hmax + 1) b)
    ∃ (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w),
        ∀ {A : J → Type v} [∀ i, Fintype (A i)]
          (word : (i : J) → A i → Q → Fin n → Bool), ∃ H : J,
          (signedContraction (word H) : ZMod p) ≠
            (Nat.card (BinaryProcessorColumn eParam basisIndex w hH hb hL word
              (fun m => MatrixEntryChoices B u S Hmax G (ambientExponent m)) H₀ H) : ZMod p)

/-- There are a Frobenius power within the budget for equations of degree at most `d` and a
distinguished processor column such that every signed word wiring disagrees, at some column `H`,
with the binary-guess column over `k`. Each row may have its own finite assignment type, chosen
after the distinguished index. -/
abbrev HasSignedBinaryColumn.{v} (Q : Type*) [Fintype Q]
    {k : Type*} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (B : Module.Basis β (ZMod p) k) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k) (d : ℕ) : Prop :=
    let S := ∑ i, (g i).totalDegree
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) β Hmax
    ∃ u : ℕ, p ^ u ≤ Nat.card k * max 1 ((d + 1) ^ (h + 1) * ((h + 2) * Hmax + S)) ∧
      ∃ H₀ : J, SignedColumnDisagreement.{_, v} Q B eParam basisIndex g u H₀

variable {k K O : Type*} [Field k] [Field K] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] [Algebra k K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra O K] [IsFractionRing O K]

/-- A nonsingular system of bounded degree and a place with the target residues imply
a signed-count disagreement for every word wiring with one common advice column. -/
private theorem exists_binary_column_of_place (B : Module.Basis β (ZMod p) k)
    (eParam : Param (n * 2) s n ≃ Fin h) (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d)
    (t : O) (ht : t ≠ 0) (ht₀ : residue O t = 0) (x : Param (n * 2) s n → K)
    (hfin : Module.Finite (IntermediateField.adjoin k {algebraMap O K t}) K)
    (hgen : IntermediateField.adjoin k (Set.range (Option.elim' (algebraMap O K t) x)) = ⊤)
    (hz : ∀ i, aeval (Option.elim' (algebraMap O K t) x) (g i) = 0)
    (hJ : aeval (Option.elim' (algebraMap O K t) x)
      (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    (hval : ∀ v : Fin n → Bool, ∃ a : O,
      algebraMap O K a = spec x (coord (n * 2) s n (parseExponent v)) ∧
      residue O a = (universalCount (List.ofFn v) : ResidueField O)) :
    HasSignedBinaryColumn Q B eParam basisIndex g d := by
  let := charP_of_injective_algebraMap (algebraMap k K).injective p
  let := (algebraMap O K).charP (IsFractionRing.injective O K) p
  let z := Option.elim' (algebraMap O K t) x
  obtain ⟨ι, hι⟩ := exists_finiteField_lift (k := k) (R := O) (K := K)
  let := ι.toAlgebra
  let : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq' hι.symm
  let := (finrank_le_parameterDegree (K := K)
    (IsScalarTower.toAlgHom k O (ResidueField O)) residue_surjective t ht₀).1
  let := Module.finite_of_finite k (M := ResidueField O)
  let κ := ResidueField O
  let : CharP κ p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue O), CharP.cast_eq_zero O p, map_zero])
  obtain ⟨φ, e, hc, hv, ht', hs, hl, hr⟩ :=
    BranchEvaluation.exists_branch_of_place p t ht ht₀ x hgen
  have he (P : MvPolynomial (Option (Param (n * 2) s n)) k) :
      eval₂Hom e.constants e.values P = φ (aeval z P) := by
    rw [hc, hv]; exact (map_eval₂Hom _ _ _ _).symm
  have heq (i) : eval₂Hom e.constants e.values (g i) = 0 := (he _).trans (by rw [hz, map_zero])
  have hdet : eval₂Hom e.constants e.values
      (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0 :=
    he _ ▸ (map_ne_zero _).mpr hJ
  have hcard : Fintype.card (Param (n * 2) s n) = h := by simpa using Fintype.card_congr eParam
  have hco : e.coordinates = φ ∘ x := funext fun j => congrFun hv (some j)
  refine exists_binary_column_of_polynomial_branch (Q := Q) B eParam basisIndex g e heq hdet
    (fun N => hcard ▸ e.hilbertFunction_le_of_jacobian g hd heq hdet N) ht' hs hl fun v => ?_
  obtain ⟨a, ha, hb⟩ := hval v
  have hh := hr a
  rw [ha, hb] at hh
  simpa only [spec, map_eval₂Hom, (φ.comp (Int.castRingHom K)).eq_intCast', hco,
    Function.comp_def] using hh

/-- Equations over a finite field with a nonsingular point `(t, x)` in an extension give a
signed binary column when `t ≠ 0` and every relation among `t` and the signed table entries
also holds at time zero and the universal counts. -/
theorem exists_binary_column_of_curve_center (B : Module.Basis β (ZMod p) k)
    (eParam : Param (n * 2) s n ≃ Fin h) (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d)
    (t : K) (ht : t ≠ 0) (x : Param (n * 2) s n → K)
    (hz : ∀ i, aeval (Option.elim' t x) (g i) = 0)
    (hJ : aeval (Option.elim' t x) (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    (hcenter : ∀ P : MvPolynomial (Option (Fin n → Bool)) k,
      aeval (Option.elim' t (fun v => spec x (coord (n * 2) s n (parseExponent v)))) P = 0 →
        eval (Option.elim' 0 (fun v => (universalCount (List.ofFn v) : k))) P = 0) :
    HasSignedBinaryColumn Q B eParam basisIndex g d := by
  let z := Option.elim' t x
  let F := IntermediateField.adjoin k (Set.range z)
  let z₀ (i : Option (Param (n * 2) s n)) : F :=
    ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let t₀ := z₀ none
  let x₀ := z₀ ∘ some
  have hz₀ : Option.elim' t₀ x₀ = z₀ := Option.elim'_none_some z₀
  have hmap : F.val ∘ z₀ = z := rfl
  have hgen : IntermediateField.adjoin k (Set.range (Option.elim' t₀ x₀)) = ⊤ := by
    rw [hz₀]
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, hmap, IntermediateField.map_top,
      IntermediateField.fieldRange_val]
  have he (P : MvPolynomial (Option (Param (n * 2) s n)) k) :
      F.val (aeval (Option.elim' t₀ x₀) P) = aeval z P := by
    rw [hz₀]
    exact comp_aeval_apply (f := z₀) F.val P
  have ht₀ : t₀ ≠ 0 := fun h0 => ht ((congrArg F.val h0).trans (map_zero F.val))
  have hz' (i) : aeval (Option.elim' t₀ x₀) (g i) = 0 :=
    F.val.injective ((he (g i)).trans ((hz i).trans (map_zero F.val).symm))
  have hJ' : aeval (Option.elim' t₀ x₀) (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0 :=
    fun h0 => hJ ((he _).symm.trans ((congrArg F.val h0).trans (map_zero _)))
  let y := Option.elim' t₀ (fun v => spec x₀ (coord (n * 2) s n (parseExponent v)))
  have hy : (fun i => F.val (y i)) =
      Option.elim' t (fun v => spec x (coord (n * 2) s n (parseExponent v))) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change F.val.toRingHom (eval₂Hom (Int.castRingHom F) x₀ _) = eval₂Hom _ x _
      rw [map_eval₂Hom, Subsingleton.elim (F.val.toRingHom.comp (Int.castRingHom F))
        (Int.castRingHom K)]
      rfl
  let b₀ := Option.elim' (0 : k) (fun v : Fin n → Bool => (universalCount (List.ofFn v) : k))
  have hcenter' (P : MvPolynomial (Option (Fin n → Bool)) k) (hP : aeval y P = 0) :
      eval b₀ P = 0 :=
    hcenter P (by rw [← hy, ← comp_aeval_apply (f := y) F.val, hP, map_zero])
  have hfin := (projection_degree_le_of_jacobian _ g hd hz'
    (fun h0 => hJ' (((aeval _).map_det _).trans h0)) hgen).1
  let : Module.Finite (IntermediateField.adjoin k {y none}) F := hfin
  clear_value t₀ x₀
  obtain ⟨V, σ, hV, _, hv⟩ := exists_discrete_at_coordinate_values y b₀ none
    (by simpa only [b₀, y, Option.elim'_none, map_zero] using ht₀) hcenter'
  obtain ⟨τ, hτ : (τ : F) = t₀, hτ₀ : residue V τ = residue V (σ 0)⟩ := hv none
  subst hτ
  rw [map_zero, map_zero] at hτ₀
  refine exists_binary_column_of_place (Q := Q) B eParam basisIndex g hd τ
    (fun h0 => ht₀ (congrArg Subtype.val h0)) hτ₀ x₀ hfin hgen hz' hJ' fun v => ?_
  obtain ⟨a, ha, hr⟩ := hv (some v)
  exact ⟨a, ha, hr.trans (map_intCast ((residue V).comp σ) _)⟩

end Cslib.Circuits.Arithmetic.ParseTable
