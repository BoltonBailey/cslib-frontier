/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.LinearAlgebra.IntLinearMap
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.ZMod.Basic

/-!
# Piecewise Quasi-Polynomials, Faulhaber Summation, and Polynomial-Time Evaluation

This module defines quasi-polynomials, rational polyhedral chambers, and piecewise
quasi-polynomials on `ℤ^d`, establishes their algebraic closure laws and Faulhaber summation over
arbitrary integer intervals, and proves that any fixed integer-valued piecewise quasi-polynomial
is computable in polynomial time on a multi-tape Turing machine from binary-encoded inputs
(`Turing.MultiTapeTM.ComputableInPolyTime`) with positivity decidable in `Cslib.Complexity.P`.
-/

public section

namespace Cslib.Complexity.Polyhedra

open scoped BigOperators

/-! ### 1. Quasi-polynomials -/

/-- A quasi-polynomial on `ℤ^d`: a finite-index sublattice `sublattice ≤ (Fin d → ℤ)` together
with a rational multivariate polynomial `poly z ∈ ℚ[X₁, …, X_d]` for each coset
`z ∈ (Fin d → ℤ) ⧸ sublattice`. -/
structure QuasiPolynomial (d : ℕ) where
  /-- Finite-index sublattice `L ⊆ ℤ^d` of periodicity. -/
  sublattice : AddSubgroup (Fin d → ℤ)
  /-- The quotient `ℤ^d / L` is finite. -/
  finiteQuot : Finite ((Fin d → ℤ) ⧸ sublattice)
  /-- Rational polynomial assigned to each coset `z ∈ ℤ^d / L`. -/
  poly : ((Fin d → ℤ) ⧸ sublattice) → MvPolynomial (Fin d) ℚ

namespace QuasiPolynomial

/-- Evaluate a quasi-polynomial at an integer vector `y : Fin d → ℤ`. -/
@[expose] noncomputable def eval {d : ℕ} (q : QuasiPolynomial d) (y : Fin d → ℤ) : ℚ :=
  MvPolynomial.eval (fun i ↦ (y i : ℚ)) (q.poly (QuotientAddGroup.mk y))

/-- The zero quasi-polynomial. -/
noncomputable def zero (d : ℕ) : QuasiPolynomial d where
  sublattice := ⊤
  finiteQuot := by
    have : Subsingleton ((Fin d → ℤ) ⧸ (⊤ : AddSubgroup (Fin d → ℤ))) :=
      ⟨fun a b ↦ QuotientAddGroup.induction_on a fun x ↦ QuotientAddGroup.induction_on b fun y ↦
        (QuotientAddGroup.eq).2 trivial⟩
    infer_instance
  poly := fun _ ↦ 0

@[simp]
theorem eval_zero {d : ℕ} (y : Fin d → ℤ) : (zero d).eval y = 0 := by
  simp [eval, zero]

/-- A constant rational quasi-polynomial. -/
noncomputable def const (d : ℕ) (c : ℚ) : QuasiPolynomial d where
  sublattice := ⊤
  finiteQuot := (zero d).finiteQuot
  poly := fun _ ↦ MvPolynomial.C c

@[simp]
theorem eval_const {d : ℕ} (c : ℚ) (y : Fin d → ℤ) : (const d c).eval y = c := by
  simp [eval, const]

/-- A pure multivariate polynomial viewed as a quasi-polynomial with trivial period. -/
noncomputable def ofMvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℚ) : QuasiPolynomial d where
  sublattice := ⊤
  finiteQuot := (zero d).finiteQuot
  poly := fun _ ↦ p

@[simp]
theorem eval_ofMvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℚ) (y : Fin d → ℤ) :
    (ofMvPolynomial p).eval y = MvPolynomial.eval (fun i ↦ (y i : ℚ)) p := by
  simp [eval, ofMvPolynomial]

/-- The sublattice `M • ℤ^d` of integer vectors divisible entrywise by `M`. -/
def mulSublattice (d : ℕ) (M : ℕ) : AddSubgroup (Fin d → ℤ) where
  carrier := {y | ∀ i, (M : ℤ) ∣ y i}
  add_mem' ha hb i := dvd_add (ha i) (hb i)
  zero_mem' _ := dvd_zero _
  neg_mem' ha i := dvd_neg.2 (ha i)

theorem mem_mulSublattice_iff {d M : ℕ} {y : Fin d → ℤ} :
    y ∈ mulSublattice d M ↔ ∀ i, (M : ℤ) ∣ y i := Iff.rfl

private theorem intCast_zmod_eq_of_mem_mulSublattice {d M : ℕ} {a b : Fin d → ℤ}
    (h : -a + b ∈ mulSublattice d M) :
    (fun i ↦ (a i : ZMod M)) = (fun i ↦ (b i : ZMod M)) :=
  funext fun i ↦ (sub_eq_zero.1 <| by
    simpa [sub_eq_neg_add] using (ZMod.intCast_zmod_eq_zero_iff_dvd (b i - a i) M).2
      (by simpa [sub_eq_neg_add] using h i)).symm

theorem finite_quotient_mulSublattice (d : ℕ) {M : ℕ} (hM : 0 < M) :
    Finite ((Fin d → ℤ) ⧸ mulSublattice d M) := by
  let φ : (Fin d → ℤ) →+ (Fin d → ZMod M) :=
    ⟨⟨fun y i ↦ (y i : ZMod M), funext fun _ ↦ Int.cast_zero⟩,
      fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _⟩
  have : NeZero M := ⟨hM.ne'⟩
  exact (show φ.ker = mulSublattice d M from AddSubgroup.ext fun _ ↦ by
      simp [φ, mem_mulSublattice_iff, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]) ▸
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective φ)

/-- Construct a quasi-polynomial from an explicit positive modulus `M` and polynomials indexed by
`Fin d → ZMod M`. -/
noncomputable def ofPeriod {d M : ℕ} (hM : 0 < M)
    (P : (Fin d → ZMod M) → MvPolynomial (Fin d) ℚ) : QuasiPolynomial d where
  sublattice := mulSublattice d M
  finiteQuot := finite_quotient_mulSublattice d hM
  poly := Quotient.lift (fun y ↦ P (fun i ↦ (y i : ZMod M))) fun _ _ hab ↦ by
    rw [intCast_zmod_eq_of_mem_mulSublattice (QuotientAddGroup.leftRel_apply.1 hab)]

@[simp]
theorem eval_ofPeriod {d M : ℕ} (hM : 0 < M)
    (P : (Fin d → ZMod M) → MvPolynomial (Fin d) ℚ) (y : Fin d → ℤ) :
    (ofPeriod hM P).eval y =
      MvPolynomial.eval (fun i ↦ (y i : ℚ)) (P (fun i ↦ (y i : ZMod M))) := by
  simp [eval, ofPeriod]

/-- Every quasi-polynomial has a positive integer period `M` such that `M • ℤ^d ≤ q.sublattice`. -/
theorem exists_pos_period {d : ℕ} (q : QuasiPolynomial d) :
    ∃ M : ℕ, 0 < M ∧ mulSublattice d M ≤ q.sublattice := by
  have := q.finiteQuot
  refine ⟨Nat.card ((Fin d → ℤ) ⧸ q.sublattice), Nat.card_pos, fun y hy ↦ ?_⟩
  choose k hk using hy
  rw [show y = Nat.card ((Fin d → ℤ) ⧸ q.sublattice) • k from
      funext fun i ↦ by simpa [zsmul_eq_mul] using hk i,
    ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  obtain ⟨r, hr⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk k : (Fin d → ℤ) ⧸ q.sublattice)
  rw [hr, mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]

/-- Refine the sublattice of a quasi-polynomial to a smaller finite-index sublattice `L' ≤ L`. -/
noncomputable def restrictSublattice {d : ℕ} (q : QuasiPolynomial d)
    (L' : AddSubgroup (Fin d → ℤ)) (hL' : L' ≤ q.sublattice)
    (hfin : Finite ((Fin d → ℤ) ⧸ L')) : QuasiPolynomial d where
  sublattice := L'
  finiteQuot := hfin
  poly := fun z ↦ q.poly (QuotientAddGroup.map L' q.sublattice (AddMonoidHom.id _)
    (by simpa using hL') z)

@[simp]
theorem eval_restrictSublattice {d : ℕ} (q : QuasiPolynomial d)
    (L' : AddSubgroup (Fin d → ℤ)) (hL' : L' ≤ q.sublattice)
    (hfin : Finite ((Fin d → ℤ) ⧸ L')) (y : Fin d → ℤ) :
    (q.restrictSublattice L' hL' hfin).eval y = q.eval y := by
  simp [eval, restrictSublattice]

private theorem finite_quotient_inf {G : Type*} [AddCommGroup G] (L₁ L₂ : AddSubgroup G)
    [Finite (G ⧸ L₁)] [Finite (G ⧸ L₂)] : Finite (G ⧸ (L₁ ⊓ L₂)) :=
  (show ((QuotientAddGroup.mk' L₁).prod (QuotientAddGroup.mk' L₂)).ker = L₁ ⊓ L₂ from
      AddSubgroup.ext fun _ ↦ by simp [Prod.ext_iff, QuotientAddGroup.eq_zero_iff]) ▸
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective _)

/-- Pointwise sum of two quasi-polynomials. -/
noncomputable def add {d : ℕ} (q₁ q₂ : QuasiPolynomial d) : QuasiPolynomial d :=
  let L := q₁.sublattice ⊓ q₂.sublattice
  have := q₁.finiteQuot
  have := q₂.finiteQuot
  have hfin : Finite ((Fin d → ℤ) ⧸ L) := finite_quotient_inf q₁.sublattice q₂.sublattice
  { sublattice := L
    finiteQuot := hfin
    poly := fun z ↦
      (q₁.restrictSublattice L inf_le_left hfin).poly z +
        (q₂.restrictSublattice L inf_le_right hfin).poly z }

@[simp]
theorem eval_add {d : ℕ} (q₁ q₂ : QuasiPolynomial d) (y : Fin d → ℤ) :
    (q₁.add q₂).eval y = q₁.eval y + q₂.eval y := by
  simp [add, eval, restrictSublattice]

/-- Pointwise scalar multiplication of a quasi-polynomial by a rational scalar. -/
noncomputable def smul {d : ℕ} (c : ℚ) (q : QuasiPolynomial d) : QuasiPolynomial d where
  sublattice := q.sublattice
  finiteQuot := q.finiteQuot
  poly := fun z ↦ c • q.poly z

@[simp]
theorem eval_smul {d : ℕ} (c : ℚ) (q : QuasiPolynomial d) (y : Fin d → ℤ) :
    (q.smul c).eval y = c * q.eval y := by
  simp [smul, eval]

/-- Pull back a quasi-polynomial along an affine map `y ↦ B y + c`. -/
noncomputable def compAffine {d k : ℕ} (q : QuasiPolynomial k)
    (B : (Fin d → ℤ) →+ (Fin k → ℤ)) (c : Fin k → ℤ) : QuasiPolynomial d :=
  let L : AddSubgroup (Fin d → ℤ) := q.sublattice.comap B
  have := q.finiteQuot
  have hfin : Finite ((Fin d → ℤ) ⧸ L) := by
    let ψ : (Fin d → ℤ) →+ ((Fin k → ℤ) ⧸ q.sublattice) :=
      (QuotientAddGroup.mk' q.sublattice).comp B
    have hker : ψ.ker = L := by
      ext x; simp [ψ, L, QuotientAddGroup.eq_zero_iff]
    exact hker ▸ Finite.of_injective (QuotientAddGroup.kerLift ψ)
      (QuotientAddGroup.kerLift_injective ψ)
  let affPoly : Fin k → MvPolynomial (Fin d) ℚ := fun j ↦
    (∑ i : Fin d, MvPolynomial.C ((B (Pi.single i 1) j : ℤ) : ℚ) * MvPolynomial.X i) +
      MvPolynomial.C (c j : ℚ)
  { sublattice := L
    finiteQuot := hfin
    poly := Quotient.lift (fun y ↦
        MvPolynomial.aeval affPoly (q.poly (QuotientAddGroup.mk (B y + c)))) (by
      intro a b hab
      have hmem : -a + b ∈ L := QuotientAddGroup.leftRel_apply.1 hab
      have hBc : QuotientAddGroup.mk (s := q.sublattice) (B a + c) =
          QuotientAddGroup.mk (s := q.sublattice) (B b + c) := by
        rw [QuotientAddGroup.eq]
        have : -(B a + c) + (B b + c) = B (-a + b) := by
          rw [map_add, map_neg]; abel
        rw [this]
        exact hmem
      rw [hBc]) }

@[simp]
theorem eval_compAffine {d k : ℕ} (q : QuasiPolynomial k)
    (B : (Fin d → ℤ) →+ (Fin k → ℤ)) (c : Fin k → ℤ) (y : Fin d → ℤ) :
    (q.compAffine B c).eval y = q.eval (B y + c) := by
  simp only [compAffine, eval]
  exact AlgHom.congr_fun (φ₁ := (MvPolynomial.aeval _).comp (MvPolynomial.aeval _))
    (φ₂ := MvPolynomial.aeval _)
    (MvPolynomial.algHom_ext fun j ↦ by simp [Cslib.addMonoidHom_fin_apply B y j]) _

/-- Multiply a quasi-polynomial by a periodic `{0, 1}` indicator
`pred : (Fin d → ZMod M) → Prop`. -/
noncomputable def mulPeriodicIndicator {d M : ℕ} (hM : 0 < M)
    (pred : (Fin d → ZMod M) → Prop) [DecidablePred pred]
    (q : QuasiPolynomial d) : QuasiPolynomial d :=
  let L := q.sublattice ⊓ mulSublattice d M
  have := q.finiteQuot
  have := finite_quotient_mulSublattice d hM
  have hfin : Finite ((Fin d → ℤ) ⧸ L) :=
    finite_quotient_inf q.sublattice (mulSublattice d M)
  { sublattice := L
    finiteQuot := hfin
    poly := Quotient.lift (fun y ↦
        if pred (fun i ↦ (y i : ZMod M)) then q.poly (QuotientAddGroup.mk y) else 0)
      fun _ _ hab ↦ by
        have hmem : -_ + _ ∈ L := QuotientAddGroup.leftRel_apply.1 hab
        rw [(QuotientAddGroup.eq).2 hmem.1, intCast_zmod_eq_of_mem_mulSublattice hmem.2] }

@[simp]
theorem eval_mulPeriodicIndicator {d M : ℕ} (hM : 0 < M)
    (pred : (Fin d → ZMod M) → Prop) [DecidablePred pred]
    (q : QuasiPolynomial d) (y : Fin d → ℤ) :
    (q.mulPeriodicIndicator hM pred).eval y =
      if pred (fun i ↦ (y i : ZMod M)) then q.eval y else 0 := by
  dsimp only [mulPeriodicIndicator, eval]
  split_ifs with h <;> simp [h]

end QuasiPolynomial

/-! ### 2. Polyhedral Chambers and Piecewise Quasi-Polynomials -/

/-- A rational polyhedral chamber in `ℤ^d`, defined as the intersection of finitely many closed
rational half-spaces `{y ∈ ℤ^d : ∑ i, a i * y i ≤ c}`. -/
structure PolyhedralChamber (d : ℕ) where
  /-- List of linear inequality constraints `(a, c)` representing `∑ i, a i * y i ≤ c`. -/
  ineqs : List ((Fin d → ℤ) × ℤ)

namespace PolyhedralChamber

/-- The set of integer lattice points belonging to a polyhedral chamber. -/
def carrier {d : ℕ} (C : PolyhedralChamber d) : Set (Fin d → ℤ) :=
  {y | ∀ p ∈ C.ineqs, (∑ i : Fin d, p.1 i * y i) ≤ p.2}

/-- The underlying real rational convex polyhedron `{x ∈ ℝ^d : ∀ (a, c) ∈ ineqs, a · x ≤ c}`. -/
def carrierReal {d : ℕ} (C : PolyhedralChamber d) : Set (Fin d → ℝ) :=
  {x | ∀ p ∈ C.ineqs, (∑ i : Fin d, (p.1 i : ℝ) * x i) ≤ (p.2 : ℝ)}

theorem mem_carrier_iff {d : ℕ} {C : PolyhedralChamber d} {y : Fin d → ℤ} :
    y ∈ C.carrier ↔ ∀ p ∈ C.ineqs, (∑ i : Fin d, p.1 i * y i) ≤ p.2 := Iff.rfl

/-- Every polyhedral chamber's real locus is a convex polyhedron. -/
theorem convex_carrierReal {d : ℕ} (C : PolyhedralChamber d) : Convex ℝ C.carrierReal := by
  intro x hx y hy a b ha hb hab p hp
  have : (∑ i : Fin d, (p.1 i : ℝ) * (a • x + b • y) i) =
      a * (∑ i : Fin d, (p.1 i : ℝ) * x i) + b * (∑ i : Fin d, (p.1 i : ℝ) * y i) := by
    sum_ring [Pi.add_apply, Pi.smul_apply]
  linarith [mul_le_mul_of_nonneg_left (hx p hp) ha, mul_le_mul_of_nonneg_left (hy p hp) hb,
    show a * (p.2 : ℝ) + b * (p.2 : ℝ) = p.2 by linear_combination (p.2 : ℝ) * hab]

/-- The whole space `ℤ^d` as a chamber with no constraints. -/
def univ (d : ℕ) : PolyhedralChamber d := ⟨[]⟩

@[simp]
theorem carrier_univ (d : ℕ) : (univ d).carrier = Set.univ := by
  ext y
  simp [univ, carrier]

/-- Intersection of two polyhedral chambers. -/
def inter {d : ℕ} (C₁ C₂ : PolyhedralChamber d) : PolyhedralChamber d :=
  ⟨C₁.ineqs ++ C₂.ineqs⟩

@[simp]
theorem carrier_inter {d : ℕ} (C₁ C₂ : PolyhedralChamber d) :
    (C₁.inter C₂).carrier = C₁.carrier ∩ C₂.carrier := by
  ext y
  simp [inter, carrier, or_imp, forall_and]

/-- Add a single linear inequality `a · y ≤ c` to a chamber. -/
def addIneq {d : ℕ} (C : PolyhedralChamber d) (a : Fin d → ℤ) (c : ℤ) : PolyhedralChamber d :=
  ⟨(a, c) :: C.ineqs⟩

theorem mem_addIneq_iff {d : ℕ} {C : PolyhedralChamber d} {a : Fin d → ℤ} {c : ℤ}
    {y : Fin d → ℤ} :
    y ∈ (C.addIneq a c).carrier ↔ (∑ i, a i * y i) ≤ c ∧ y ∈ C.carrier := by
  simp [addIneq, carrier]

/-- Pull back a chamber along an affine map `y ↦ B y + c`. -/
def preimageAffine {d k : ℕ} (C : PolyhedralChamber k)
    (B : (Fin d → ℤ) →+ (Fin k → ℤ)) (c : Fin k → ℤ) : PolyhedralChamber d :=
  ⟨C.ineqs.map fun p ↦
    (fun i ↦ ∑ j : Fin k, p.1 j * B (Pi.single i 1) j,
      p.2 - ∑ j : Fin k, p.1 j * c j)⟩

theorem mem_preimageAffine_iff {d k : ℕ} {C : PolyhedralChamber k}
    {B : (Fin d → ℤ) →+ (Fin k → ℤ)} {c : Fin k → ℤ} {y : Fin d → ℤ} :
    y ∈ (C.preimageAffine B c).carrier ↔ B y + c ∈ C.carrier := by
  simp only [preimageAffine, carrier, List.mem_map, Set.mem_ofPred_eq, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ ↦ ?_
  have hsum : (∑ i : Fin d, (∑ j : Fin k, p.1 j * B (Pi.single i 1) j) * y i) +
      (∑ j : Fin k, p.1 j * c j) = ∑ j : Fin k, p.1 j * (B y + c) j := by
    sum_ring [Pi.add_apply, Cslib.addMonoidHom_fin_apply B y]
  omega

/-- Decidable check whether `y : Fin d → ℤ` belongs to a polyhedral chamber. -/
def decideMem {d : ℕ} (C : PolyhedralChamber d) (y : Fin d → ℤ) : Bool :=
  C.ineqs.all fun p ↦ decide ((∑ i : Fin d, p.1 i * y i) ≤ p.2)

theorem decideMem_eq_true_iff {d : ℕ} (C : PolyhedralChamber d) (y : Fin d → ℤ) :
    C.decideMem y = true ↔ y ∈ C.carrier := by
  simp [decideMem, carrier, List.all_eq_true]

/-- Decidability of membership in a rational polyhedral chamber. -/
instance instDecidableMemCarrier {d : ℕ} (C : PolyhedralChamber d) (y : Fin d → ℤ) :
    Decidable (y ∈ C.carrier) :=
  decidable_of_iff (C.decideMem y = true) (C.decideMem_eq_true_iff y)

end PolyhedralChamber

/-- A piecewise quasi-polynomial function on `ℤ^d`: a finite partition of `ℤ^d` into pairwise
disjoint rational polyhedral chambers together with a quasi-polynomial on each chamber. -/
structure PiecewiseQuasiPolynomial (d : ℕ) where
  /-- Finite list of `(chamber, quasiPolynomial)` pieces. -/
  pieces : List (PolyhedralChamber d × QuasiPolynomial d)
  /-- The chambers cover `ℤ^d`. -/
  cover : ∀ y : Fin d → ℤ, ∃ piece ∈ pieces, y ∈ piece.1.carrier
  /-- The chambers are pairwise disjoint on `ℤ^d`. -/
  disjoint : pieces.Pairwise fun a b ↦ Disjoint a.1.carrier b.1.carrier

namespace PiecewiseQuasiPolynomial

/-- Evaluate a piecewise quasi-polynomial at `y : Fin d → ℤ`. -/
noncomputable def eval {d : ℕ} (f : PiecewiseQuasiPolynomial d) (y : Fin d → ℤ) : ℚ :=
  let h := f.cover y
  h.choose.2.eval y

theorem eval_eq_of_mem {d : ℕ} (f : PiecewiseQuasiPolynomial d)
    {p : PolyhedralChamber d × QuasiPolynomial d} (hp : p ∈ f.pieces)
    {y : Fin d → ℤ} (hy : y ∈ p.1.carrier) :
    f.eval y = p.2.eval y :=
  congrArg (fun q ↦ q.2.eval y) <| by_contra fun hne ↦
    Set.disjoint_left.1 (f.disjoint.forall (f.cover y).choose_spec.1 hp hne)
      (f.cover y).choose_spec.2 hy

/-- A single quasi-polynomial viewed as a piecewise quasi-polynomial on `ℤ^d`. -/
noncomputable def ofQuasiPolynomial {d : ℕ} (q : QuasiPolynomial d) :
    PiecewiseQuasiPolynomial d where
  pieces := [(PolyhedralChamber.univ d, q)]
  cover := fun y ↦ ⟨(PolyhedralChamber.univ d, q), by simp, by simp⟩
  disjoint := by simp

@[simp]
theorem eval_ofQuasiPolynomial {d : ℕ} (q : QuasiPolynomial d) (y : Fin d → ℤ) :
    (ofQuasiPolynomial q).eval y = q.eval y :=
  eval_eq_of_mem (ofQuasiPolynomial q) (p := (PolyhedralChamber.univ d, q))
    (by simp [ofQuasiPolynomial]) (by simp)

/-- The zero piecewise quasi-polynomial. -/
noncomputable def zero (d : ℕ) : PiecewiseQuasiPolynomial d :=
  ofQuasiPolynomial (QuasiPolynomial.zero d)

@[simp]
theorem eval_zero {d : ℕ} (y : Fin d → ℤ) : (zero d).eval y = 0 := by
  simp [zero]

/-- Scalar multiplication of a piecewise quasi-polynomial by a rational scalar. -/
noncomputable def smul {d : ℕ} (c : ℚ) (f : PiecewiseQuasiPolynomial d) :
    PiecewiseQuasiPolynomial d where
  pieces := f.pieces.map fun p ↦ (p.1, p.2.smul c)
  cover := fun y ↦ by
    obtain ⟨p, hp, hy⟩ := f.cover y
    exact ⟨(p.1, p.2.smul c), List.mem_map_of_mem hp, hy⟩
  disjoint := List.pairwise_map.2 (f.disjoint.imp fun h ↦ h)

@[simp]
theorem eval_smul {d : ℕ} (c : ℚ) (f : PiecewiseQuasiPolynomial d) (y : Fin d → ℤ) :
    (f.smul c).eval y = c * f.eval y := by
  obtain ⟨p, hp, hy⟩ := f.cover y
  rw [eval_eq_of_mem (f.smul c) (p := (p.1, p.2.smul c)) (List.mem_map_of_mem hp) hy,
    eval_eq_of_mem f hp hy, QuasiPolynomial.eval_smul]

/-- Pointwise sum of two piecewise quasi-polynomials on the common refinement of their chambers. -/
noncomputable def add {d : ℕ} (f₁ f₂ : PiecewiseQuasiPolynomial d) :
    PiecewiseQuasiPolynomial d where
  pieces := f₁.pieces.flatMap fun p₁ ↦ f₂.pieces.map fun p₂ ↦ (p₁.1.inter p₂.1, p₁.2.add p₂.2)
  cover := fun y ↦ by
    obtain ⟨p₁, hp₁, hy₁⟩ := f₁.cover y
    obtain ⟨p₂, hp₂, hy₂⟩ := f₂.cover y
    exact ⟨(p₁.1.inter p₂.1, p₁.2.add p₂.2),
      List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_map_of_mem hp₂⟩, by simp [hy₁, hy₂]⟩
  disjoint := by
    refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
    · intro p₁ _
      refine List.pairwise_map.2 (f₂.disjoint.imp fun h ↦ ?_)
      simp only [PolyhedralChamber.carrier_inter]
      exact h.mono Set.inter_subset_right Set.inter_subset_right
    · refine f₁.disjoint.imp fun {p₁ p₁'} hdisj a ha b hb ↦ ?_
      obtain ⟨p₂, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨p₂', _, rfl⟩ := List.mem_map.1 hb
      simp only [PolyhedralChamber.carrier_inter]
      exact hdisj.mono Set.inter_subset_left Set.inter_subset_left

@[simp]
theorem eval_add {d : ℕ} (f₁ f₂ : PiecewiseQuasiPolynomial d) (y : Fin d → ℤ) :
    (f₁.add f₂).eval y = f₁.eval y + f₂.eval y := by
  obtain ⟨p₁, hp₁, hy₁⟩ := f₁.cover y
  obtain ⟨p₂, hp₂, hy₂⟩ := f₂.cover y
  rw [eval_eq_of_mem (f₁.add f₂) (List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_map_of_mem hp₂⟩)
      (by simp [hy₁, hy₂]), eval_eq_of_mem f₁ hp₁ hy₁, eval_eq_of_mem f₂ hp₂ hy₂,
    QuasiPolynomial.eval_add]

/-- Pull back a piecewise quasi-polynomial along an affine map `y ↦ B y + c`. -/
noncomputable def compAffine {d k : ℕ} (f : PiecewiseQuasiPolynomial k)
    (B : (Fin d → ℤ) →+ (Fin k → ℤ)) (c : Fin k → ℤ) : PiecewiseQuasiPolynomial d where
  pieces := f.pieces.map fun p ↦ (p.1.preimageAffine B c, p.2.compAffine B c)
  cover := fun y ↦ by
    obtain ⟨p, hp, hy⟩ := f.cover (B y + c)
    exact ⟨(p.1.preimageAffine B c, p.2.compAffine B c), List.mem_map_of_mem hp,
      PolyhedralChamber.mem_preimageAffine_iff.2 hy⟩
  disjoint := List.pairwise_map.2 (f.disjoint.imp fun {a b} h ↦ by
    rw [Set.disjoint_left]
    intro y hya hyb
    exact Set.disjoint_left.1 h (PolyhedralChamber.mem_preimageAffine_iff.1 hya)
      (PolyhedralChamber.mem_preimageAffine_iff.1 hyb))

@[simp]
theorem eval_compAffine {d k : ℕ} (f : PiecewiseQuasiPolynomial k)
    (B : (Fin d → ℤ) →+ (Fin k → ℤ)) (c : Fin k → ℤ) (y : Fin d → ℤ) :
    (f.compAffine B c).eval y = f.eval (B y + c) := by
  obtain ⟨p, hp, hy⟩ := f.cover (B y + c)
  rw [eval_eq_of_mem (f.compAffine B c) (p := (p.1.preimageAffine B c, p.2.compAffine B c))
      (List.mem_map_of_mem hp) (PolyhedralChamber.mem_preimageAffine_iff.2 hy),
    eval_eq_of_mem f hp hy, QuasiPolynomial.eval_compAffine]

/-- Multiply a piecewise quasi-polynomial by a periodic `{0, 1}` indicator. -/
noncomputable def mulPeriodicIndicator {d M : ℕ} (hM : 0 < M)
    (pred : (Fin d → ZMod M) → Prop) [DecidablePred pred]
    (f : PiecewiseQuasiPolynomial d) : PiecewiseQuasiPolynomial d where
  pieces := f.pieces.map fun p ↦ (p.1, p.2.mulPeriodicIndicator hM pred)
  cover := fun y ↦ by
    obtain ⟨p, hp, hy⟩ := f.cover y
    exact ⟨(p.1, p.2.mulPeriodicIndicator hM pred), List.mem_map_of_mem hp, hy⟩
  disjoint := List.pairwise_map.2 (f.disjoint.imp fun h ↦ h)

@[simp]
theorem eval_mulPeriodicIndicator {d M : ℕ} (hM : 0 < M)
    (pred : (Fin d → ZMod M) → Prop) [DecidablePred pred]
    (f : PiecewiseQuasiPolynomial d) (y : Fin d → ℤ) :
    (f.mulPeriodicIndicator hM pred).eval y =
      if pred (fun i ↦ (y i : ZMod M)) then f.eval y else 0 := by
  obtain ⟨p, hp, hy⟩ := f.cover y
  rw [eval_eq_of_mem (f.mulPeriodicIndicator hM pred)
      (p := (p.1, p.2.mulPeriodicIndicator hM pred)) (List.mem_map_of_mem hp) hy,
    eval_eq_of_mem f hp hy, QuasiPolynomial.eval_mulPeriodicIndicator]

/-- Split a chamber partition by a single linear inequality `a · y ≤ c` and its complement
`(-a) · y ≤ -c - 1`. -/
def splitPartition {d : ℕ} (chambers : List (PolyhedralChamber d))
    (a : Fin d → ℤ) (c : ℤ) : List (PolyhedralChamber d) :=
  chambers.flatMap fun C ↦ [C.addIneq a c, C.addIneq (-a) (-c - 1)]

private theorem mem_addIneq_neg_iff {d : ℕ} {C : PolyhedralChamber d} {a : Fin d → ℤ} {c : ℤ}
    {y : Fin d → ℤ} :
    y ∈ (C.addIneq (-a) (-c - 1)).carrier ↔ ¬ (∑ i, a i * y i) ≤ c ∧ y ∈ C.carrier := by
  rw [PolyhedralChamber.mem_addIneq_iff,
    show (∑ i, (-a) i * y i) = -(∑ i, a i * y i) by simp [Finset.sum_neg_distrib]]
  exact and_congr_left' (by omega)

private theorem carrier_subset_of_mem_splitPair {d : ℕ} {C C' : PolyhedralChamber d}
    {a : Fin d → ℤ} {c : ℤ} (hC' : C' ∈ [C.addIneq a c, C.addIneq (-a) (-c - 1)]) :
    C'.carrier ⊆ C.carrier := by
  rcases List.mem_pair.1 hC' with rfl | rfl <;>
    exact fun _ hy ↦ (PolyhedralChamber.mem_addIneq_iff.1 hy).2

theorem splitPartition_cover {d : ℕ} {chambers : List (PolyhedralChamber d)}
    (hcov : ∀ y, ∃ C ∈ chambers, y ∈ C.carrier) (a : Fin d → ℤ) (c : ℤ) (y : Fin d → ℤ) :
    ∃ C ∈ splitPartition chambers a c, y ∈ C.carrier := by
  obtain ⟨C, hC, hy⟩ := hcov y
  by_cases h : (∑ i, a i * y i) ≤ c
  · exact ⟨_, List.mem_flatMap.2 ⟨C, hC, by simp⟩, PolyhedralChamber.mem_addIneq_iff.2 ⟨h, hy⟩⟩
  · exact ⟨_, List.mem_flatMap.2 ⟨C, hC, by simp⟩, mem_addIneq_neg_iff.2 ⟨h, hy⟩⟩

theorem splitPartition_disjoint {d : ℕ} {chambers : List (PolyhedralChamber d)}
    (hdisj : chambers.Pairwise fun C₁ C₂ ↦ Disjoint C₁.carrier C₂.carrier)
    (a : Fin d → ℤ) (c : ℤ) :
    (splitPartition chambers a c).Pairwise fun C₁ C₂ ↦ Disjoint C₁.carrier C₂.carrier :=
  List.pairwise_flatMap.2
    ⟨fun _ _ ↦ List.pairwise_pair.2 <| Set.disjoint_left.2 fun _ h1 h2 ↦
        (mem_addIneq_neg_iff.1 h2).1 (PolyhedralChamber.mem_addIneq_iff.1 h1).1,
      hdisj.imp fun h C₁' h₁ C₂' h₂ ↦
        h.mono (carrier_subset_of_mem_splitPair (C' := C₁') h₁)
          (carrier_subset_of_mem_splitPair (C' := C₂') h₂)⟩

/-- Split a chamber partition successively by a finite list of linear inequalities. -/
def splitPartitionList {d : ℕ} (chambers : List (PolyhedralChamber d))
    (ineqs : List ((Fin d → ℤ) × ℤ)) : List (PolyhedralChamber d) :=
  ineqs.foldl (fun acc p ↦ splitPartition acc p.1 p.2) chambers

theorem splitPartitionList_cover {d : ℕ} {chambers : List (PolyhedralChamber d)}
    (hcov : ∀ y, ∃ C ∈ chambers, y ∈ C.carrier) (ineqs : List ((Fin d → ℤ) × ℤ)) :
    ∀ y, ∃ C ∈ splitPartitionList chambers ineqs, y ∈ C.carrier := by
  induction ineqs generalizing chambers with
  | nil => exact hcov
  | cons p ps ih => exact ih (splitPartition_cover hcov p.1 p.2)

theorem splitPartitionList_disjoint {d : ℕ} {chambers : List (PolyhedralChamber d)}
    (hdisj : chambers.Pairwise fun C₁ C₂ ↦ Disjoint C₁.carrier C₂.carrier)
    (ineqs : List ((Fin d → ℤ) × ℤ)) :
    (splitPartitionList chambers ineqs).Pairwise fun C₁ C₂ ↦ Disjoint C₁.carrier C₂.carrier := by
  induction ineqs generalizing chambers with
  | nil => exact hdisj
  | cons p ps ih => exact ih (splitPartition_disjoint hdisj p.1 p.2)

/-- Every chamber in `splitPartitionList` decides every inequality in `ineqs` uniformly. -/
theorem splitPartitionList_decides {d : ℕ} (chambers : List (PolyhedralChamber d))
    (ineqs : List ((Fin d → ℤ) × ℤ)) :
    ∀ C ∈ splitPartitionList chambers ineqs, ∀ p ∈ ineqs,
      (∀ y ∈ C.carrier, (∑ i, p.1 i * y i) ≤ p.2) ∨
        (∀ y ∈ C.carrier, ¬ (∑ i, p.1 i * y i) ≤ p.2) := by
  have hsub (acc : List (PolyhedralChamber d)) (rest : List ((Fin d → ℤ) × ℤ)) :
      ∀ C ∈ splitPartitionList acc rest, ∃ E ∈ acc, C.carrier ⊆ E.carrier := by
    induction rest generalizing acc with
    | nil => exact fun C hC ↦ ⟨C, hC, Set.Subset.rfl⟩
    | cons _ _ ih => exact fun C hC ↦
        let ⟨_, hE, hCE⟩ := ih _ C hC
        let ⟨F, hF, hEF⟩ := List.mem_flatMap.1 hE
        ⟨F, hF, hCE.trans (carrier_subset_of_mem_splitPair hEF)⟩
  induction ineqs generalizing chambers with
  | nil => simp
  | cons p₀ ps ih =>
    intro C hC p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨_, hE, hCE⟩ := hsub _ ps C hC
      obtain ⟨_, _, hEF⟩ := List.mem_flatMap.1 hE
      rcases List.mem_pair.1 hEF with rfl | rfl
      · exact Or.inl fun _ hy ↦ (PolyhedralChamber.mem_addIneq_iff.1 (hCE hy)).1
      · exact Or.inr fun _ hy ↦ (mem_addIneq_neg_iff.1 (hCE hy)).1
    · exact ih _ C hC p hp

/-- Predicate stating that a function `g : (Fin d → ℤ) → ℚ` is piecewise quasi-polynomial. -/
@[expose] def IsPiecewiseQuasiPolynomial {d : ℕ} (g : (Fin d → ℤ) → ℚ) : Prop :=
  ∃ f : PiecewiseQuasiPolynomial d, ∀ y, f.eval y = g y

theorem isPiecewiseQuasiPolynomial_zero (d : ℕ) :
    IsPiecewiseQuasiPolynomial (fun _ : Fin d → ℤ ↦ (0 : ℚ)) :=
  ⟨zero d, fun _ ↦ eval_zero _⟩

theorem isPiecewiseQuasiPolynomial_add {d : ℕ} {g₁ g₂ : (Fin d → ℤ) → ℚ}
    (h₁ : IsPiecewiseQuasiPolynomial g₁) (h₂ : IsPiecewiseQuasiPolynomial g₂) :
    IsPiecewiseQuasiPolynomial (fun y ↦ g₁ y + g₂ y) :=
  let ⟨f₁, hf₁⟩ := h₁
  let ⟨f₂, hf₂⟩ := h₂
  ⟨f₁.add f₂, fun y ↦ by simp [hf₁, hf₂]⟩

theorem isPiecewiseQuasiPolynomial_smul {d : ℕ} (c : ℚ) {g : (Fin d → ℤ) → ℚ}
    (h : IsPiecewiseQuasiPolynomial g) :
    IsPiecewiseQuasiPolynomial (fun y ↦ c * g y) :=
  let ⟨f, hf⟩ := h
  ⟨f.smul c, fun y ↦ by simp [hf]⟩

theorem isPiecewiseQuasiPolynomial_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin d → ℤ) → ℚ) (hg : ∀ i ∈ s, IsPiecewiseQuasiPolynomial (g i)) :
    IsPiecewiseQuasiPolynomial (fun y ↦ ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPiecewiseQuasiPolynomial_zero d
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using isPiecewiseQuasiPolynomial_add
      (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem isPiecewiseQuasiPolynomial_compAffine {d k : ℕ} {g : (Fin k → ℤ) → ℚ}
    (h : IsPiecewiseQuasiPolynomial g) (B : (Fin d → ℤ) →+ (Fin k → ℤ)) (c : Fin k → ℤ) :
    IsPiecewiseQuasiPolynomial (fun y ↦ g (B y + c)) :=
  let ⟨f, hf⟩ := h
  ⟨f.compAffine B c, fun y ↦ by simp [hf]⟩

theorem isPiecewiseQuasiPolynomial_mulPeriodicIndicator {d M : ℕ} (hM : 0 < M)
    (pred : (Fin d → ZMod M) → Prop) [DecidablePred pred] {g : (Fin d → ℤ) → ℚ}
    (h : IsPiecewiseQuasiPolynomial g) :
    IsPiecewiseQuasiPolynomial
      (fun y ↦ if pred (fun i ↦ (y i : ZMod M)) then g y else 0) :=
  let ⟨f, hf⟩ := h
  ⟨f.mulPeriodicIndicator hM pred, fun y ↦ by simp [hf]⟩

end PiecewiseQuasiPolynomial

/-! ### 3. Faulhaber Polynomial Summation over Arbitrary Integer Intervals -/

section Faulhaber

open Polynomial

/-- For each degree `j : ℕ`, there exists a rational polynomial `Q : ℚ[X]` satisfying the
forward-difference identity `Q(X + 1) - Q(X) = X ^ j`. -/
theorem exists_forwardDiff_poly (j : ℕ) :
    ∃ Q : Polynomial ℚ, Q.comp (X + 1) - Q = X ^ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    choose Q hQ using fun r : Fin j ↦ ih r.val r.isLt
    let S : Polynomial ℚ := ∑ r : Fin j, (Nat.choose (j + 1) r.val : ℚ) • Q r
    refine ⟨((j + 1 : ℚ)⁻¹) • (X ^ (j + 1) - S), ?_⟩
    have hbin : (X + 1 : Polynomial ℚ) ^ (j + 1) - X ^ (j + 1) =
        (j + 1 : ℚ) • X ^ j + ∑ r : Fin j, (Nat.choose (j + 1) r.val : ℚ) • X ^ r.val := by
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right,
        Algebra.smul_def, map_natCast, map_add, map_one, Nat.cast_add, Nat.cast_one]
      simp_rw [mul_comm (X ^ _)]
      ring
    simp only [smul_comp, sub_comp, pow_comp, X_comp, ← smul_sub]
    rw [show (X + 1) ^ (j + 1) - S.comp (X + 1) - (X ^ (j + 1) - S) =
        ((X + 1) ^ (j + 1) - X ^ (j + 1)) - (S.comp (X + 1) - S) by ring, hbin]
    simp only [S, sum_comp, smul_comp, ← Finset.sum_sub_distrib, ← smul_sub, hQ,
      add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (by positivity : (j + 1 : ℚ) ≠ 0), one_smul]

/-- Chosen Faulhaber antiderivative polynomial satisfying `Q(X + 1) - Q(X) = X ^ j`. -/
noncomputable def faulhaberPoly (j : ℕ) : Polynomial ℚ :=
  (exists_forwardDiff_poly j).choose

theorem faulhaberPoly_diff (j : ℕ) :
    (faulhaberPoly j).comp (X + 1) - faulhaberPoly j = X ^ j :=
  (exists_forwardDiff_poly j).choose_spec

theorem faulhaberPoly_eval_succ_sub (j : ℕ) (x : ℚ) :
    (faulhaberPoly j).eval (x + 1) - (faulhaberPoly j).eval x = x ^ j := by
  simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval x) (faulhaberPoly_diff j)

/-- Summing `m ^ j` over any integer interval `Finset.Icc a b` with `a ≤ b + 1` equals
`faulhaberPoly j (b + 1) - faulhaberPoly j a`. -/
theorem sum_Icc_pow_eq_faulhaber (j : ℕ) {a b : ℤ} (hab : a ≤ b + 1) :
    (∑ m ∈ Finset.Icc a b, (m : ℚ) ^ j) =
      (faulhaberPoly j).eval ((b + 1 : ℤ) : ℚ) - (faulhaberPoly j).eval (a : ℚ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b + 1 = a + n := ⟨(b + 1 - a).toNat, by omega⟩
  induction n generalizing b with
  | zero => simp [Finset.Icc_eq_empty (by omega : ¬ a ≤ b), show b + 1 = a by omega]
  | succ n ih =>
    rw [show Finset.Icc a b = insert b (Finset.Icc a (b - 1)) from Finset.ext fun _ ↦ by
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega,
      Finset.sum_insert (by simp), ih (by omega) (by omega), sub_add_cancel,
      ← faulhaberPoly_eval_succ_sub j b]
    push_cast
    ring

/-- Summing a multivariate polynomial `P(b - m • v)` over `m ∈ Finset.Icc lo hi` (`lo ≤ hi + 1`)
yields a multivariate polynomial in `(b, lo, hi)`. -/
theorem exists_mvPoly_sum_Icc_ray {k : ℕ} (P : MvPolynomial (Fin k) ℚ) (v : Fin k → ℤ) :
    ∃ Q : MvPolynomial (Fin (k + 2)) ℚ,
      ∀ (b : Fin k → ℤ) (lo hi : ℤ), lo ≤ hi + 1 →
        (∑ m ∈ Finset.Icc lo hi,
          MvPolynomial.eval (fun i ↦ ((b i - m * v i : ℤ) : ℚ)) P) =
        MvPolynomial.eval
          (fun j : Fin (k + 2) ↦
            if h : j.val < k then (b ⟨j.val, h⟩ : ℚ)
            else if j.val = k then (lo : ℚ) else (hi : ℚ)) Q := by
  let polyT : Polynomial (MvPolynomial (Fin k) ℚ) :=
    MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
      (fun i : Fin k ↦
        Polynomial.C (MvPolynomial.X i) - Polynomial.C (MvPolynomial.C (v i : ℚ)) * Polynomial.X) P
  refine ⟨∑ r ∈ polyT.support,
      MvPolynomial.rename (fun i : Fin k ↦ ⟨i.val, by omega⟩) (polyT.coeff r) *
        ((faulhaberPoly r).aeval (MvPolynomial.X ⟨k + 1, by omega⟩ + 1) -
          (faulhaberPoly r).aeval (MvPolynomial.X ⟨k, by omega⟩)), fun b lo hi hle ↦ ?_⟩
  have hterm (m : ℤ) : MvPolynomial.eval (fun i ↦ ((b i - m * v i : ℤ) : ℚ)) P =
      ∑ r ∈ polyT.support, MvPolynomial.eval (fun i ↦ (b i : ℚ)) (polyT.coeff r) * (m : ℚ) ^ r := by
    trans polyT.eval₂ (MvPolynomial.eval fun i ↦ (b i : ℚ)) (m : ℚ)
    · rw [← Polynomial.coe_eval₂RingHom, MvPolynomial.hom_eval₂,
        Subsingleton.elim (RingHom.comp _ _) (RingHom.id ℚ), MvPolynomial.eval,
        MvPolynomial.coe_eval₂Hom]
      refine congrFun (congrArg (MvPolynomial.eval₂ (RingHom.id ℚ)) (funext fun i ↦ ?_)) P
      simp only [map_sub, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, MvPolynomial.eval_X, MvPolynomial.eval_C, Int.cast_sub, Int.cast_mul]
      ring
    · rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_comm]
  simp only [map_sum, map_mul, map_sub, MvPolynomial.eval_rename, Function.comp_def, Fin.is_lt,
    ↓reduceDIte, Fin.eta, Polynomial.aeval_def, Polynomial.hom_eval₂]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, sum_Icc_pow_eq_faulhaber r hle,
    Subsingleton.elim (RingHom.comp _ _) (RingHom.id ℚ)]
  simp only [Polynomial.eval₂_id, map_add, map_one, MvPolynomial.eval_X, lt_irrefl, ↓reduceDIte,
    ↓reduceIte, show ¬ k + 1 < k by omega, show k + 1 ≠ k by omega, Int.cast_add, Int.cast_one]

end Faulhaber

/-! ### 4. Polynomial-Time Evaluation on Multi-Tape Turing Machines -/

section PolyTimeEval

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem computableInPolyTime_linearForm {d : ℕ} (a : Fin d → ℤ) :
    ComputableInPolyTime (fun y : Fin d → ℤ ↦ ∑ i : Fin d, a i * y i)
      (encFinFn d encIntBin) encIntBin := by
  simpa only [Function.comp_def, Fin.sum_univ_def] using intBin_sum.comp <|
    mapConst (List.finRange d) fun i _ ↦ intBin_mul' (const (a i)) (finFn_apply encIntBin i)

/-- Deciding membership in a fixed polyhedral chamber `C` is computable in polynomial time. -/
theorem PolyhedralChamber.computableInPolyTime_decideMem {d : ℕ} (C : PolyhedralChamber d) :
    ComputableInPolyTime C.decideMem (encFinFn d encIntBin) encBool :=
  allConst C.ineqs fun p _ ↦ intBin_le' (computableInPolyTime_linearForm p.1) (const p.2)

/-- Evaluating a fixed integer multivariate polynomial `P : MvPolynomial (Fin d) ℤ` at binary
integer inputs `y : Fin d → ℤ` is computable in polynomial time. -/
theorem computableInPolyTime_mvPoly_eval {d : ℕ} (P : MvPolynomial (Fin d) ℤ) :
    ComputableInPolyTime (fun y : Fin d → ℤ ↦ MvPolynomial.eval y P)
      (encFinFn d encIntBin) encIntBin := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    simpa only [MvPolynomial.eval_monomial, Finsupp.prod] using intBin_mul' (const c) <|
      intBin_finset_prod s.support fun i _ ↦ intBin_pow' (finFn_apply encIntBin i) (const (s i))
  | add p₁ p₂ ih₁ ih₂ =>
    simpa only [map_add] using intBin_add' ih₁ ih₂

private theorem exists_clearDenom_mvPoly {d : ℕ} (p : MvPolynomial (Fin d) ℚ) :
    ∃ (D : ℕ) (P : MvPolynomial (Fin d) ℤ), 0 < D ∧
      ∀ y : Fin d → ℤ, (D : ℚ) * MvPolynomial.eval (fun i ↦ (y i : ℚ)) p =
        (MvPolynomial.eval y P : ℚ) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    refine ⟨c.den, MvPolynomial.monomial s c.num, c.pos, fun y ↦ ?_⟩
    simp only [MvPolynomial.eval_monomial, Finsupp.prod, Int.cast_mul, Int.cast_prod,
      Int.cast_pow, ← mul_assoc, Rat.den_mul_eq_num]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨D₁, P₁, hD₁, h₁⟩ := ih₁
    obtain ⟨D₂, P₂, hD₂, h₂⟩ := ih₂
    refine ⟨D₁ * D₂, MvPolynomial.C (D₂ : ℤ) * P₁ + MvPolynomial.C (D₁ : ℤ) * P₂,
      Nat.mul_pos hD₁ hD₂, fun y ↦ ?_⟩
    simp only [map_add, map_mul, MvPolynomial.eval_C, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Nat.cast_mul]
    linear_combination (D₂ : ℚ) * h₁ y + (D₁ : ℚ) * h₂ y

/-- **Polynomial-Time Evaluation of Fixed Piecewise Quasi-Polynomials**:
any integer-valued function `g : (Fin d → ℤ) → ℤ` given by a fixed
piecewise quasi-polynomial is computable in polynomial time on a multi-tape Turing machine from
binary-encoded inputs. -/
theorem PiecewiseQuasiPolynomial.computableInPolyTime_int {d : ℕ}
    {g : (Fin d → ℤ) → ℤ} (hg : PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial
      (fun y ↦ (g y : ℚ))) :
    ComputableInPolyTime g (encFinFn d encIntBin) encIntBin := by
  obtain ⟨f, hf⟩ := hg
  suffices ∀ l : List (PolyhedralChamber d × QuasiPolynomial d),
      (∀ p ∈ l, ∀ y ∈ p.1.carrier, p.2.eval y = (g y : ℚ)) →
      ∃ evalL : (Fin d → ℤ) → ℤ,
        ComputableInPolyTime evalL (encFinFn d encIntBin) encIntBin ∧
        ∀ y, (∃ p ∈ l, y ∈ p.1.carrier) → evalL y = g y by
    obtain ⟨evalAll, hpt, heq⟩ :=
      this f.pieces fun p hp y hy ↦ (f.eval_eq_of_mem hp hy).symm.trans (hf y)
    exact hpt.of_enc_eq fun y ↦ congrArg encIntBin (heq y (f.cover y)).symm
  intro l hl
  induction l with
  | nil => exact ⟨fun _ ↦ 0, const 0, by simp⟩
  | cons p ps ih =>
    obtain ⟨M, hM, hML⟩ := p.2.exists_pos_period
    choose Dr Pr hDr hPr using fun r : Fin d → Fin M ↦
      exists_clearDenom_mvPoly (p.2.poly (QuotientAddGroup.mk fun i ↦ ((r i).val : ℤ)))
    let res (y : Fin d → ℤ) : Fin d → Fin M := fun i ↦
      ⟨(y i % (M : ℤ)).toNat, Int.toNat_lt (Int.emod_nonneg _ (by positivity)) |>.2 <|
        Int.emod_lt_of_pos _ (by positivity)⟩
    obtain ⟨evalPs, hPs_pt, hPs_eq⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    refine ⟨fun y ↦ if p.1.decideMem y then MvPolynomial.eval y (Pr (res y)) / (Dr (res y) : ℤ)
        else evalPs y, ite' p.1.computableInPolyTime_decideMem
          ((finFn (enc := (⟨Fin.val, Fin.val_injective⟩ : Fin M ↪ ℕ).trans encNat) fun i ↦
            (intBin_emodNat' (finFn_apply encIntBin i) (const M)).of_enc_eq
              fun _ ↦ rfl).finite_cases
            fun r ↦ intBin_div' (computableInPolyTime_mvPoly_eval (Pr r)) (const (Dr r : ℤ)))
          hPs_pt, fun y ⟨q, hq, hyq⟩ ↦ ?_⟩
    dsimp only
    split_ifs with hdec
    · have hcoset : QuotientAddGroup.mk (s := p.2.sublattice) y =
          QuotientAddGroup.mk (s := p.2.sublattice) (fun i ↦ ((res y i).val : ℤ)) :=
        QuotientAddGroup.eq.2 <| hML fun i ↦ ⟨-(y i / M), by
          simp only [Pi.add_apply, Pi.neg_apply, res]
          linarith [Int.toNat_of_nonneg (Int.emod_nonneg (y i) (by positivity : (M : ℤ) ≠ 0)),
            Int.mul_ediv_add_emod (y i) M]⟩
      rw [show MvPolynomial.eval y (Pr (res y)) = (Dr (res y) : ℤ) * g y by
          have hq : (MvPolynomial.eval y (Pr (res y)) : ℚ) = (Dr (res y) : ℚ) * (g y : ℚ) :=
            (hPr (res y) y).symm.trans <| hcoset ▸
              congrArg _ (hl p (List.mem_cons_self ..) y ((p.1.decideMem_eq_true_iff y).1 hdec))
          exact_mod_cast hq,
        Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.2 (hDr (res y)).ne')]
    · exact hPs_eq y ⟨q, (List.mem_cons.1 hq).resolve_left fun heq ↦
        hdec ((p.1.decideMem_eq_true_iff y).2 (heq ▸ hyq)), hyq⟩

/-- Polynomial-time evaluation of a nonnegative-integer-valued piecewise quasi-polynomial,
outputting binary natural numbers (`encNat`). -/
theorem PiecewiseQuasiPolynomial.computableInPolyTime_nat {d : ℕ}
    {g : (Fin d → ℤ) → ℕ}
    (hg : PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial (fun y ↦ (g y : ℚ))) :
    ComputableInPolyTime g (encFinFn d encIntBin) encNat := by
  simpa only [Function.comp_def, Int.toNat_natCast] using
    intBin_toNat.comp (PiecewiseQuasiPolynomial.computableInPolyTime_int
      (g := fun y ↦ (g y : ℤ)) (by simpa only [Int.cast_natCast] using hg))

/-- **Polynomial-Time Positivity Decision**:
deciding whether a fixed integer-valued piecewise quasi-polynomial is strictly positive lies in
`Cslib.Complexity.P`. -/
theorem PiecewiseQuasiPolynomial.positivity_mem_P {d : ℕ}
    {g : (Fin d → ℤ) → ℤ}
    (hg : PiecewiseQuasiPolynomial.IsPiecewiseQuasiPolynomial (fun y ↦ (g y : ℚ))) :
    {y : Fin d → ℤ | 0 < g y} ∈ Cslib.Complexity.P (encFinFn d encIntBin) :=
  Cslib.Complexity.mem_P.2 ⟨fun y ↦ decide (0 < g y),
    intBin_isPos.comp (PiecewiseQuasiPolynomial.computableInPolyTime_int hg), by simp⟩

end PolyTimeEval

end Cslib.Complexity.Polyhedra
