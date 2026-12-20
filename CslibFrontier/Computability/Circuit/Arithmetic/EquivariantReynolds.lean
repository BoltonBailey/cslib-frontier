/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Logics.Propositional.Algebraic.IPS
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.Fintype.Perm

/-!
# Finite-group Reynolds averaging and equivariant `IPS` / `IPS_LIN` symmetry reduction

For a finite group `G` acting linearly on an `R`-module `M` over a commutative ring `R` in which
`|G|` is a unit (`IsUnit (Fintype.card G : R)`), the **Reynolds averaging operator**
`reynoldsLinearMap G hG x = |G|⁻¹ • ∑ g : G, g • x` projects `M` onto the fixed submodule
`fixedSubmodule G R M` ([DerksenKemper2015]).

This module develops:

1. **General Reynolds projection theory:** orbit invariance (`reynoldsLinearMap_smul_left`,
   `reynoldsLinearMap_smul_right`), fixed-point retraction (`reynoldsLinearMap_eq_self_of_fixed`),
   idempotence and `LinearMap.IsProj` (`isProj_reynoldsLinearMap`, from which Mathlib's
   `LinearMap.IsProj.isCompl` gives direct-sum complementation `M = M^G ⊕ ker R_G`), commutation
   with equivariant linear maps (`map_reynoldsLinearMap`), the `FixedPoints.subalgebra`-module
   Reynolds identity for `MulSemiringAction G A` (`reynoldsLinearMap_mul_left_of_fixed`,
   `reynoldsLinearMap_mul_right_of_fixed`), and Hilbert's ideal-contraction property
   (`ideal_comap_map_fixedSubalgebra_eq_self`, [DerksenKemper2015]).
2. **Coordinate-permutation averaging on `MvPolynomial V R`:** averaging along a homomorphism
   `act : G →* Equiv.Perm V` (`renameReynolds`), preserving `totalDegree ≤ d`
   (`totalDegree_renameReynolds_le`), homogeneity (`IsHomogeneous.renameReynolds`), and arithmetic
   circuit size up to a `|G|` factor (`ComputedWithin.renameReynolds`, at most
   `|G| * (s + 1) + 3` nodes).
3. **Equivariant `IPS`, `IPS_LIN`, and Nullstellensatz symmetry reduction:** for a polynomial system
   `F : List (MvPolynomial V R)` equipped with an `AxiomSymmetry G F` (a variable action
   `varAct : G →* Equiv.Perm V` and an axiom-index permutation
   `axAct : G →* Equiv.Perm (Fin F.length)` satisfying
   `rename (varAct g) (F.get i) = F.get (axAct g i)`), `substZero` and `substAxioms` are
   `G`-equivariant. Averaging any `IPS` (resp. `IPS_LIN`) proof of a `G`-invariant target `q`—and
   in particular any refutation (`q = 1`)—produces a `G`-invariant `IPS` (resp. `IPS_LIN`) proof of
   no higher formal degree and with explicit circuit-size bound
   (`AxiomSymmetry.exists_invariant_ips_proof`, `AxiomSymmetry.exists_invariant_ips_refutation`,
   `AxiomSymmetry.exists_invariant_ips_linearRefutation`,
   `AxiomSymmetry.exists_equivariant_ns_proof`; see [GrochowPitassi2018], [Grochow2015],
   [DawarGradelKullmannPago2025]). A general `Nodup` constructor (`AxiomSymmetry.ofNodup`) builds
   `axAct` automatically from setwise closure of `F`.
4. **Canonical `S_m × S_n` symmetry witness on `algFPHP m n R`:** over every commutative ring `R`
   and all `m, n : ℕ`, `algFPHPSymmetry m n R` equips the functional pigeonhole system
   `algFPHP m n R` [ImpagliazzoPudlakSgall1999] with its `Perm (Fin m) × Perm (Fin n)` symmetry
   (`algFPHPSymmetry_varAct_apply`), yielding `S_m × S_n`-invariant `IPS` and `IPS_LIN` refutations
   whenever `(m! * n! : R)` is a unit (`exists_symm_invariant_ips_refutation_algFPHP`,
   `exists_symm_invariant_ips_linearRefutation_algFPHP`).

## Main definitions

* `Cslib.Circuits.Arithmetic.fixedSubmodule`: submodule of `G`-fixed vectors.
* `Cslib.Circuits.Arithmetic.reynoldsLinearMap`: finite-group Reynolds averaging projection.
* `Cslib.Circuits.Arithmetic.renameReynolds`: coordinate-permutation Reynolds average on
  `MvPolynomial V R`.
* `Cslib.Logic.PL.IPS.AxiomSymmetry`: compatible variable and axiom-index permutations of a
  polynomial system `F`, with `AxiomSymmetry.ofNodup` and `AxiomSymmetry.certAct`.
* `Cslib.Logic.PL.IPS.algFPHPSymmetry`: the canonical `S_m × S_n` symmetry of `algFPHP m n R`.

## Main results

* `Cslib.Circuits.Arithmetic.isProj_reynoldsLinearMap`: Reynolds projection onto
  `fixedSubmodule G R M`.
* `Cslib.Circuits.Arithmetic.reynoldsLinearMap_mul_left_of_fixed`,
  `Cslib.Circuits.Arithmetic.ideal_comap_map_fixedSubalgebra_eq_self`: the Reynolds `A^G`-module
  identity and ideal contraction for invariant subalgebras.
* `Cslib.Circuits.Arithmetic.totalDegree_renameReynolds_le`,
  `Cslib.Circuits.Arithmetic.IsHomogeneous.renameReynolds`,
  `Cslib.Circuits.Arithmetic.ComputedWithin.renameReynolds`: degree, homogeneity, and circuit-size
  preservation under variable-permutation Reynolds averaging.
* `Cslib.Logic.PL.IPS.AxiomSymmetry.exists_invariant_ips_refutation`,
  `Cslib.Logic.PL.IPS.AxiomSymmetry.exists_invariant_ips_linearRefutation`,
  `Cslib.Logic.PL.IPS.AxiomSymmetry.exists_equivariant_ns_proof`: equivariant symmetry reduction for
  `IPS`, `IPS_LIN`, and Nullstellensatz certificates.
* `Cslib.Logic.PL.IPS.exists_symm_invariant_ips_refutation_algFPHP`,
  `Cslib.Logic.PL.IPS.exists_symm_invariant_ips_linearRefutation_algFPHP`: `S_m × S_n`-invariant
  refutations of `algFPHP m n R`.

## References

* [A. Dawar, E. Grädel, L. Kullmann, B. Pago, *Symmetric Proofs in the Ideal Proof
  System*][DawarGradelKullmannPago2025]
* [H. Derksen, G. Kemper, *Computational Invariant Theory*][DerksenKemper2015]
* [J. A. Grochow, *Unifying and Generalizing Known Lower Bounds via Geometric Complexity
  Theory*][Grochow2015]
* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower Bounds for the Polynomial Calculus and the Gröbner
  Basis Algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

/-! ### General finite-group Reynolds averaging operator -/

section ModuleReynolds

variable (G : Type*) [Group G] (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- The `R`-submodule of vectors in `M` fixed by every element of `G`. -/
def fixedSubmodule : Submodule R M where
  carrier := {x | ∀ g : G, g • x = x}
  zero_mem' g := smul_zero g
  add_mem' hx hy g := by rw [smul_add, hx g, hy g]
  smul_mem' r x hx g := by rw [smul_comm, hx g]

variable {G R M}

@[simp]
theorem mem_fixedSubmodule {x : M} : x ∈ fixedSubmodule G R M ↔ ∀ g : G, g • x = x := by
  rfl

variable (G) [Fintype G]

/-- The finite-group **Reynolds averaging operator** `x ↦ |G|⁻¹ • ∑ g : G, g • x` on an `R`-module
`M` with a commuting `G`-action, valid whenever `(|G| : R)` is a unit (in particular over every
field of characteristic zero or prime characteristic not dividing `|G|`). -/
noncomputable def reynoldsLinearMap (hG : IsUnit (Fintype.card G : R)) : M →ₗ[R] M where
  toFun x := ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • x
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    calc
      ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • (r • x)
          = ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, r • (g • x) :=
              congrArg _ (Finset.sum_congr rfl fun g _ => smul_comm g r x)
      _ = ((hG.unit⁻¹ : Rˣ) : R) • (r • ∑ g : G, g • x) := by rw [← Finset.smul_sum]
      _ = r • (((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • x) := smul_comm _ _ _

variable {G}

theorem reynoldsLinearMap_apply (hG : IsUnit (Fintype.card G : R)) (x : M) :
    reynoldsLinearMap G hG x = ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • x := by
  rfl

/-- Every output of the Reynolds operator is fixed by `G`. -/
@[simp]
theorem reynoldsLinearMap_smul_left (hG : IsUnit (Fintype.card G : R)) (g : G) (x : M) :
    g • reynoldsLinearMap G hG x = reynoldsLinearMap G hG x := by
  simpa [reynoldsLinearMap_apply, smul_comm g, Finset.smul_sum, ← mul_smul] using
    congrArg (((hG.unit⁻¹ : Rˣ) : R) • ·) (Equiv.sum_comp (Equiv.mulLeft g) (· • x))

/-- The Reynolds operator is constant on `G`-orbits. -/
@[simp]
theorem reynoldsLinearMap_smul_right (hG : IsUnit (Fintype.card G : R)) (g : G) (x : M) :
    reynoldsLinearMap G hG (g • x) = reynoldsLinearMap G hG x := by
  simpa [reynoldsLinearMap_apply, ← mul_smul] using
    congrArg (((hG.unit⁻¹ : Rˣ) : R) • ·) (Equiv.sum_comp (Equiv.mulRight g) (· • x))

/-- The Reynolds operator lands in `fixedSubmodule G R M`. -/
theorem reynoldsLinearMap_mem_fixedSubmodule (hG : IsUnit (Fintype.card G : R)) (x : M) :
    reynoldsLinearMap G hG x ∈ fixedSubmodule G R M :=
  fun g => reynoldsLinearMap_smul_left hG g x

/-- The Reynolds operator acts as the identity on `G`-fixed vectors. -/
theorem reynoldsLinearMap_eq_self_of_fixed (hG : IsUnit (Fintype.card G : R)) {x : M}
    (hx : ∀ g : G, g • x = x) : reynoldsLinearMap G hG x = x := by
  simp only [reynoldsLinearMap_apply, hx, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, hG.unit_spec ▸ hG.unit.inv_mul, one_smul]

/-- The Reynolds operator is idempotent. -/
@[simp]
theorem reynoldsLinearMap_idempotent (hG : IsUnit (Fintype.card G : R)) (x : M) :
    reynoldsLinearMap G hG (reynoldsLinearMap G hG x) = reynoldsLinearMap G hG x :=
  reynoldsLinearMap_eq_self_of_fixed hG (reynoldsLinearMap_mem_fixedSubmodule hG x)

/-- The Reynolds operator is a linear projection onto `fixedSubmodule G R M`. -/
theorem isProj_reynoldsLinearMap (hG : IsUnit (Fintype.card G : R)) :
    LinearMap.IsProj (fixedSubmodule G R M) (reynoldsLinearMap G hG) :=
  ⟨reynoldsLinearMap_mem_fixedSubmodule hG, fun _ hx => reynoldsLinearMap_eq_self_of_fixed hG hx⟩

/-- The Reynolds operator commutes with every `G`-equivariant `R`-linear map. -/
theorem map_reynoldsLinearMap {N : Type*} [AddCommGroup N] [Module R N] [DistribMulAction G N]
    [SMulCommClass G R N] (hG : IsUnit (Fintype.card G : R)) (φ : M →ₗ[R] N)
    (hφ : ∀ (g : G) (x : M), φ (g • x) = g • φ x) (x : M) :
    φ (reynoldsLinearMap G hG x) = reynoldsLinearMap G hG (φ x) := by
  simp [reynoldsLinearMap_apply, map_sum, hφ]

end ModuleReynolds

section AlgebraReynolds

variable {G R A : Type*} [Group G] [Fintype G] [CommRing R] [CommRing A] [Algebra R A]
  [MulSemiringAction G A] [SMulCommClass G R A]

/-- **Left Reynolds `A^G`-module identity**: `G`-invariant factors pull out of the Reynolds
operator on the left. -/
theorem reynoldsLinearMap_mul_left_of_fixed (hG : IsUnit (Fintype.card G : R)) {a : A}
    (ha : ∀ g : G, g • a = a) (b : A) :
    reynoldsLinearMap G hG (a * b) = a * reynoldsLinearMap G hG b := by
  simp [reynoldsLinearMap_apply, Algebra.mul_smul_comm, Finset.mul_sum, smul_mul', ha]

/-- **Right Reynolds `A^G`-module identity**: `G`-invariant factors pull out of the Reynolds
operator on the right. -/
theorem reynoldsLinearMap_mul_right_of_fixed (hG : IsUnit (Fintype.card G : R)) (a : A) {b : A}
    (hb : ∀ g : G, g • b = b) :
    reynoldsLinearMap G hG (a * b) = reynoldsLinearMap G hG a * b := by
  rw [mul_comm, reynoldsLinearMap_mul_left_of_fixed hG hb, mul_comm]

/-- **Hilbert's ideal-contraction property** for finite-group invariant rings when `(|G| : R)` is a
unit: extending an ideal `I` of `FixedPoints.subalgebra R A G` to `A` and contracting back recovers
`I` exactly ([DerksenKemper2015]). -/
theorem ideal_comap_map_fixedSubalgebra_eq_self (hG : IsUnit (Fintype.card G : R))
    (I : Ideal (FixedPoints.subalgebra R A G)) :
    (I.map (FixedPoints.subalgebra R A G).val.toRingHom).comap
        (FixedPoints.subalgebra R A G).val.toRingHom = I := by
  refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
  let r (y : A) : FixedPoints.subalgebra R A G :=
    ⟨reynoldsLinearMap G hG y, reynoldsLinearMap_mem_fixedSubmodule hG y⟩
  have h : ∀ c : A, r (c * x) ∈ I := Submodule.span_induction
    (s := (FixedPoints.subalgebra R A G).val.toRingHom '' I) (p := fun y _ => ∀ c, r (c * y) ∈ I)
    (fun | _, ⟨a, ha, rfl⟩ => fun c =>
      (Subtype.ext (reynoldsLinearMap_mul_right_of_fixed hG c a.property) :
      r (c * a) = r c * a) ▸ I.mul_mem_left _ ha)
    (fun c => (Subtype.ext (by simp [r]) : r (c * 0) = 0) ▸ I.zero_mem)
    (fun y z _ _ hy hz c => (Subtype.ext (by simp [r, mul_add]) :
      r (c * (y + z)) = r (c * y) + r (c * z)) ▸ I.add_mem (hy c) (hz c))
    (fun d _ _ hy c => by simpa [smul_eq_mul, mul_assoc] using hy (c * d)) hx
  exact (Subtype.ext (by simp [r, reynoldsLinearMap_eq_self_of_fixed hG x.property]) :
    r (1 * x) = x) ▸ h 1

end AlgebraReynolds

/-! ### Coordinate-permutation Reynolds averaging on `MvPolynomial` -/

section RenameReynolds

variable {G V R : Type*} [Group G] [Fintype G] [CommRing R]

/-- Coordinate-permutation Reynolds average of a multivariate polynomial `P : MvPolynomial V R`
along a group homomorphism `act : G →* Equiv.Perm V`, when `(|G| : R)` is invertible. -/
noncomputable def renameReynolds (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial V R) : MvPolynomial V R :=
  C ((hG.unit⁻¹ : Rˣ) : R) * ∑ g : G, rename (act g) P

theorem renameReynolds_apply (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial V R) :
    renameReynolds act hG P = C ((hG.unit⁻¹ : Rˣ) : R) * ∑ g : G, rename (act g) P := by
  rfl

/-- Every polynomial produced by `renameReynolds` is fixed under every `act g`. -/
@[simp]
theorem rename_renameReynolds (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (g : G) (P : MvPolynomial V R) :
    rename (act g) (renameReynolds act hG P) = renameReynolds act hG P := by
  rw [renameReynolds_apply, map_mul, rename_C, map_sum]
  simpa [rename_rename, ← Equiv.Perm.coe_mul, ← map_mul] using
    congrArg (C ((hG.unit⁻¹ : Rˣ) : R) * ·)
      (Equiv.sum_comp (Equiv.mulLeft g) fun k => rename (act k) P)

/-- `renameReynolds` is constant on `G`-orbits. -/
@[simp]
theorem renameReynolds_rename (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (g : G) (P : MvPolynomial V R) :
    renameReynolds act hG (rename (act g) P) = renameReynolds act hG P := by
  simpa [renameReynolds_apply, rename_rename, ← Equiv.Perm.coe_mul, ← map_mul] using
    congrArg (C ((hG.unit⁻¹ : Rˣ) : R) * ·)
      (Equiv.sum_comp (Equiv.mulRight g) fun k => rename (act k) P)

/-- `renameReynolds` fixes every `G`-invariant polynomial. -/
theorem renameReynolds_eq_self_of_fixed (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) {P : MvPolynomial V R}
    (hP : ∀ g : G, rename (act g) P = P) : renameReynolds act hG P = P := by
  simp only [renameReynolds_apply, hP, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R, smul_eq_C_mul, ← mul_assoc, ← map_mul,
    hG.unit_spec ▸ hG.unit.inv_mul, map_one, one_mul]

/-- `renameReynolds` does not increase `totalDegree`. -/
theorem totalDegree_renameReynolds_le (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) (P : MvPolynomial V R) :
    (renameReynolds act hG P).totalDegree ≤ P.totalDegree := by
  total_degree [renameReynolds_apply]

/-- `renameReynolds` preserves homogeneity of any degree `d`. -/
theorem IsHomogeneous.renameReynolds (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) {P : MvPolynomial V R} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    (Cslib.Circuits.Arithmetic.renameReynolds act hG P).IsHomogeneous d := by
  simpa only [renameReynolds_apply, zero_add] using (isHomogeneous_C V ((hG.unit⁻¹ : Rˣ) : R)).mul
    (IsHomogeneous.sum _ _ _ fun g _ => hP.rename_isHomogeneous (f := act g))

/-- **Circuit-size bound for Reynolds averaging**: if `P` is computed within `s` arithmetic
circuit nodes, its `G`-average `renameReynolds act hG P` is computed within
`|G| * (s + 1) + 3` nodes. -/
theorem ComputedWithin.renameReynolds (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) {P : MvPolynomial V R} {s : ℕ}
    (hP : ComputedWithin P s) :
    ComputedWithin (Cslib.Circuits.Arithmetic.renameReynolds act hG P)
      (Fintype.card G * (s + 1) + 3) :=
  ((computedWithin_C ((hG.unit⁻¹ : Rˣ) : R)).mul <| by
    simpa only [Finset.card_univ] using ComputedWithin.sum univ fun g _ => hP.rename (act g)).mono
    (by omega)

end RenameReynolds

end Cslib.Circuits.Arithmetic

/-! ### Equivariant `IPS`, `IPS_LIN`, and Nullstellensatz symmetry reduction -/

namespace Cslib.Logic.PL.IPS

open Finset MvPolynomial Cslib.Circuits.Arithmetic Cslib.Logic.PL.Algebraic

section AxiomSymmetry

variable {G V R : Type*} [Group G] [CommRing R]

/-- A **symmetry action** of a group `G` on an axiom polynomial list `F : List (MvPolynomial V R)`:
variable permutations `varAct g : Equiv.Perm V` and compatible axiom-index permutations
`axAct g : Equiv.Perm (Fin F.length)` satisfying
`rename (varAct g) (F.get i) = F.get (axAct g i)`. -/
structure AxiomSymmetry (G : Type*) [Group G] {V R : Type*} [CommSemiring R]
    (F : List (MvPolynomial V R)) where
  /-- Permutation action on the input variables `V`. -/
  varAct : G →* Equiv.Perm V
  /-- Compatible permutation action on axiom indices `Fin F.length`. -/
  axAct : G →* Equiv.Perm (Fin F.length)
  /-- Compatibility: renaming the `i`-th axiom by `varAct g` yields the `(axAct g i)`-th axiom. -/
  rename_get : ∀ (g : G) (i : Fin F.length), rename (varAct g) (F.get i) = F.get (axAct g i)

/-- Induced group action of `G` on the certificate variables `V ⊕ Fin F.length`. -/
def AxiomSymmetry.certAct {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F) :
    G →* Equiv.Perm (V ⊕ Fin F.length) where
  toFun g := Equiv.sumCongr (S.varAct g) (S.axAct g)
  map_one' := by
    ext u
    cases u <;> simp
  map_mul' g h := by
    ext u
    cases u <;> simp

@[simp]
theorem AxiomSymmetry.certAct_inl {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (v : V) : S.certAct g (Sum.inl v) = Sum.inl (S.varAct g v) := by
  rfl

@[simp]
theorem AxiomSymmetry.certAct_inr {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (i : Fin F.length) : S.certAct g (Sum.inr i) = Sum.inr (S.axAct g i) := by
  rfl

private noncomputable def ofNodupFun {F : List (MvPolynomial V R)} (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (g : G) (i : Fin F.length) : Fin F.length :=
  (List.mem_iff_get.1 (hclosed g (F.get i) (List.get_mem F i))).choose

private theorem ofNodupFun_spec {F : List (MvPolynomial V R)} (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (g : G) (i : Fin F.length) :
    F.get (ofNodupFun varAct hclosed g i) = rename (varAct g) (F.get i) :=
  (List.mem_iff_get.1 (hclosed g (F.get i) (List.get_mem F i))).choose_spec

private theorem ofNodupFun_comp {F : List (MvPolynomial V R)} (hF : F.Nodup)
    (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (g h : G) (i : Fin F.length) :
    ofNodupFun varAct hclosed g (ofNodupFun varAct hclosed h i) =
      ofNodupFun varAct hclosed (g * h) i :=
  (List.Nodup.get_inj_iff hF).1 <| by
    simp only [ofNodupFun_spec, rename_rename, map_mul]
    rfl

private theorem ofNodupFun_one {F : List (MvPolynomial V R)} (hF : F.Nodup)
    (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (i : Fin F.length) : ofNodupFun varAct hclosed 1 i = i :=
  (List.Nodup.get_inj_iff hF).1 <| by
    simp only [ofNodupFun_spec, map_one, Equiv.Perm.coe_one, rename_id, AlgHom.id_apply]

/-- Automatic `AxiomSymmetry` constructor for any duplicate-free (`F.Nodup`) list of polynomials
closed setwise under `rename (varAct g)`. -/
noncomputable def AxiomSymmetry.ofNodup {F : List (MvPolynomial V R)} (hF : F.Nodup)
    (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F) :
    AxiomSymmetry G F where
  varAct := varAct
  axAct :=
    { toFun := fun g =>
        { toFun := ofNodupFun varAct hclosed g
          invFun := ofNodupFun varAct hclosed g⁻¹
          left_inv := fun i => by
            rw [ofNodupFun_comp hF, inv_mul_cancel, ofNodupFun_one hF]
          right_inv := fun i => by
            rw [ofNodupFun_comp hF, mul_inv_cancel, ofNodupFun_one hF] }
      map_one' := Equiv.ext fun i => ofNodupFun_one hF varAct hclosed i
      map_mul' := fun g h => Equiv.ext fun i => (ofNodupFun_comp hF varAct hclosed g h i).symm }
  rename_get := fun g i => (ofNodupFun_spec varAct hclosed g i).symm

/-- `substZero` is `G`-equivariant with respect to any `AxiomSymmetry G F`. -/
theorem AxiomSymmetry.substZero_rename {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substZero (rename (S.certAct g) P) = rename (S.varAct g) (substZero P) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (aeval (Sum.elim X 0)).comp (rename (S.certAct g)))
    (g := (rename (S.varAct g)).comp (aeval (Sum.elim X 0))) fun u => by cases u <;> simp) P

/-- `substAxioms F` is `G`-equivariant with respect to any `AxiomSymmetry G F`. -/
theorem AxiomSymmetry.substAxioms_rename {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substAxioms F (rename (S.certAct g) P) = rename (S.varAct g) (substAxioms F P) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (aeval (Sum.elim X F.get)).comp (rename (S.certAct g)))
    (g := (rename (S.varAct g)).comp (aeval (Sum.elim X F.get))) fun u => by
      cases u <;> simp only [AlgHom.comp_apply, rename_X, certAct_inl, certAct_inr, aeval_X,
        Sum.elim_inl, Sum.elim_inr, S.rename_get]) P

/-- Permuting certificate variables along `S.certAct g` preserves `IsLinearInAxioms`. -/
theorem AxiomSymmetry.isLinearInAxioms_rename {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (g : G) {P : MvPolynomial (V ⊕ Fin F.length) R}
    (hP : IsLinearInAxioms P) : IsLinearInAxioms (rename (S.certAct g) P) := by
  intro d hd
  have he : d.equivMapDomain (S.certAct g).symm ∈ P.support := mem_support_iff.2 <| by
    rw [← coeff_rename_mapDomain (S.certAct g) (S.certAct g).injective,
      ← Finsupp.equivMapDomain_eq_mapDomain]
    simpa [← Finsupp.equivMapDomain_trans] using mem_support_iff.1 hd
  simpa [Equiv.sum_comp (S.axAct g) fun i => d (Sum.inr i)] using hP _ he

section FiniteSymmetry

variable [Fintype G]

/-- `substZero` commutes with `renameReynolds S.certAct hG`. -/
theorem AxiomSymmetry.substZero_renameReynolds {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substZero (renameReynolds S.certAct hG P) = renameReynolds S.varAct hG (substZero P) := by
  simp only [renameReynolds_apply, substZero, map_mul, aeval_C, algebraMap_eq, map_sum]
  exact congrArg _ <| Finset.sum_congr rfl fun g _ => S.substZero_rename g P

/-- `substAxioms F` commutes with `renameReynolds S.certAct hG`. -/
theorem AxiomSymmetry.substAxioms_renameReynolds {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substAxioms F (renameReynolds S.certAct hG P) =
      renameReynolds S.varAct hG (substAxioms F P) := by
  simp only [renameReynolds_apply, substAxioms, map_mul, aeval_C, algebraMap_eq, map_sum]
  exact congrArg _ <| Finset.sum_congr rfl fun g _ => S.substAxioms_rename g P

/-- Reynolds averaging along `S.certAct` preserves `IsLinearInAxioms` (`IPS_LIN`). -/
theorem AxiomSymmetry.isLinearInAxioms_renameReynolds {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {P : MvPolynomial (V ⊕ Fin F.length) R} (hP : IsLinearInAxioms P) :
    IsLinearInAxioms (renameReynolds S.certAct hG P) :=
  IsLinearInAxioms.C_mul _ <| Finset.sum_induction _ _ (fun _ _ => IsLinearInAxioms.add)
    isLinearInAxioms_zero fun g _ => S.isLinearInAxioms_rename g hP

/-- **Equivariant `IPS` proof reduction**: if `C` is an `IPS` proof of a `G`-invariant target `q`
from `F` and `(|G| : R)` is invertible, there exists a `G`-invariant `IPS` proof `C'` of `q` from
`F` with `C'.degree ≤ C.degree` and `C'.size ≤ |G| * (C.size + 1) + 3`. -/
theorem AxiomSymmetry.exists_invariant_ips_proof {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {C : Certificate V R F.length} {q : MvPolynomial V R}
    (hC : IsProof F C q) (hq : ∀ g : G, rename (S.varAct g) q = q) :
    ∃ C' : Certificate V R F.length,
      IsProof F C' q ∧
      C'.poly = renameReynolds S.certAct hG C.poly ∧
      (∀ g : G, rename (S.certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ Fintype.card G * (C.size + 1) + 3 := by
  obtain ⟨C', hC'poly, hC'size⟩ := (exists_certificate_iff_computedWithin _ _).2 <|
    ((exists_certificate_iff_computedWithin _ _).1 ⟨C, rfl, le_rfl⟩).renameReynolds S.certAct hG
  refine ⟨C', ⟨?_, ?_⟩, hC'poly, fun g => by simp [hC'poly],
    show C'.poly.totalDegree ≤ C.poly.totalDegree from
      hC'poly.symm ▸ totalDegree_renameReynolds_le S.certAct hG C.poly, hC'size⟩
  · simp [hC'poly, S.substZero_renameReynolds, hC.1,
      renameReynolds_eq_self_of_fixed S.varAct hG fun _ => map_zero _]
  · simp [hC'poly, S.substAxioms_renameReynolds, hC.2, renameReynolds_eq_self_of_fixed _ _ hq]

/-- **Equivariant `IPS` refutation reduction**: every `IPS` refutation `C` of a `G`-symmetric
system `F` averages (when `(|G| : R)` is invertible) to a `G`-invariant `IPS` refutation `C'` of
degree at most `C.degree` and size at most `|G| * (C.size + 1) + 3`. -/
theorem AxiomSymmetry.exists_invariant_ips_refutation {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {C : Certificate V R F.length} (hC : IsRefutation F C) :
    ∃ C' : Certificate V R F.length,
      IsRefutation F C' ∧
      C'.poly = renameReynolds S.certAct hG C.poly ∧
      (∀ g : G, rename (S.certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ Fintype.card G * (C.size + 1) + 3 :=
  S.exists_invariant_ips_proof hG hC (fun _ => map_one _)

/-- **Equivariant `IPS_LIN` refutation reduction**: every linear-in-axioms `IPS` refutation `C` of
a `G`-symmetric system `F` averages (when `(|G| : R)` is invertible) to a `G`-invariant `IPS_LIN`
refutation `C'` of degree at most `C.degree` and size at most `|G| * (C.size + 1) + 3`. -/
theorem AxiomSymmetry.exists_invariant_ips_linearRefutation {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {C : Certificate V R F.length} (hC : IsLinearRefutation F C) :
    ∃ C' : Certificate V R F.length,
      IsLinearRefutation F C' ∧
      C'.poly = renameReynolds S.certAct hG C.poly ∧
      (∀ g : G, rename (S.certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ Fintype.card G * (C.size + 1) + 3 := by
  obtain ⟨C', href, hpoly, hinv, hdeg, hsize⟩ := S.exists_invariant_ips_refutation hG hC.1
  exact ⟨C', ⟨href, hpoly ▸ S.isLinearInAxioms_renameReynolds hG hC.2⟩, hpoly, hinv, hdeg, hsize⟩

/-- **Equivariant Nullstellensatz multiplier reduction**: any Nullstellensatz proof
`∑ i, F.get i * P i = q` of a `G`-invariant target `q` averages (when `(|G| : R)` is invertible)
to an equivariant multiplier family `P' (S.axAct g i) = rename (S.varAct g) (P' i)` of no higher
Nullstellensatz degree (`NS.degree F P' ≤ NS.degree F P`). -/
theorem AxiomSymmetry.exists_equivariant_ns_proof {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {P : Fin F.length → MvPolynomial V R} {q : MvPolynomial V R}
    (hP : NS.IsProof F P q) (hq : ∀ g : G, rename (S.varAct g) q = q) :
    ∃ P' : Fin F.length → MvPolynomial V R,
      NS.IsProof F P' q ∧
      (∀ (g : G) (i : Fin F.length), P' (S.axAct g i) = rename (S.varAct g) (P' i)) ∧
      NS.degree F P' ≤ NS.degree F P := by
  let P' i := C ((hG.unit⁻¹ : Rˣ) : R) * ∑ g : G, rename (S.varAct g) (P ((S.axAct g).symm i))
  refine ⟨P', ?_, ?_, ?_⟩
  · rw [← renameReynolds_eq_self_of_fixed S.varAct hG hq, renameReynolds_apply]
    simp only [NS.IsProof, P', mul_left_comm (F.get _), ← Finset.mul_sum]
    refine congrArg _ <| (Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _).trans <|
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun g _ =>
        (Equiv.sum_comp (S.axAct g) _).symm.trans <| by
          simpa only [Equiv.symm_apply_apply, ← S.rename_get, ← map_mul, ← map_sum] using
            congrArg (rename (S.varAct g)) hP
  · intro g i
    simp only [P', map_mul, rename_C, map_sum, rename_rename]
    refine congrArg _ <| (Equiv.sum_comp (Equiv.mulLeft g) fun k =>
      rename (S.varAct k) (P ((S.axAct k).symm (S.axAct g i)))).symm.trans <|
      Finset.sum_congr rfl fun h _ => by simp [Equiv.Perm.mul_def]
  · refine NS.degree_le_iff.2 fun i hi => ?_
    have hterm (g : G) (hg : P ((S.axAct g).symm i) ≠ 0) :
        (F.get i).totalDegree + (P ((S.axAct g).symm i)).totalDegree ≤ NS.degree F P :=
      (Nat.add_le_add_right (by simpa only [S.rename_get, Equiv.apply_symm_apply] using
            totalDegree_rename_le (S.varAct g) (F.get ((S.axAct g).symm i))) _).trans
        (NS.degree_le_iff.1 le_rfl _ hg)
    obtain ⟨g₀, hg₀⟩ := Classical.not_forall.1 fun h : ∀ g, P ((S.axAct g).symm i) = 0 =>
      hi (by simp [P', h])
    refine (Nat.add_le_add_left ?_ _).trans_eq
      (Nat.add_sub_of_le <| (Nat.le_add_right _ _).trans (hterm g₀ hg₀))
    total_degree
    exact (Classical.em _).elim (fun hg => by simp [hg])
      fun hg => Nat.le_sub_of_add_le' (hterm _ hg)

end FiniteSymmetry

end AxiomSymmetry

/-! ### Canonical `S_m × S_n` symmetry of `algFPHP m n R` -/

section AlgFPHPSymmetry

variable {m n : ℕ} {R : Type*} [CommRing R]

private def algFPHPVarAct (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin m × Fin n) where
  toFun g := Equiv.prodCongr g.1 g.2
  map_one' := by ext p <;> rfl
  map_mul' g h := by ext p <;> rfl

private theorem algFPHP_closed_under_symm (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n))
    {p : MvPolynomial (Fin m × Fin n) R} (hp : p ∈ algFPHP m n R) :
    rename (algFPHPVarAct m n g) p ∈ algFPHP m n R := by
  rcases mem_algFPHP.1 hp with h | ⟨⟨i, j⟩, rfl⟩
  · rcases mem_algFPHPConstraints.1 h with ⟨i, rfl⟩ | ⟨i, j, j', hjj', rfl⟩ | ⟨i, i', j, hii', rfl⟩
    · refine (?_ : rename (algFPHPVarAct m n g) (algPHPPigeonPoly (R := R) i) =
          algPHPPigeonPoly (g.1 i)) ▸
        algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP _)
      simpa [algFPHPVarAct, algPHPPigeonPoly, sumEqOnePoly, map_sum] using
        Equiv.sum_comp g.2 fun j : Fin n => (X (g.1 i, j) : MvPolynomial (Fin m × Fin n) R)
    · simpa [algFPHPVarAct] using
        algPHPFunctionalityAxiom_mem_algFPHP (R := R) (g.1 i) (g.2.injective.ne hjj'.ne)
    · simpa [algFPHPVarAct] using algPHP_sublist_algFPHP.subset
        (algPHPHoleAxiom_mem_algPHP (R := R) (g.1.injective.ne hii'.ne) (g.2 j))
  · simpa [algFPHPVarAct, boolAxiom] using
      algPHP_sublist_algFPHP.subset (boolAxiom_mem_algPHP (R := R) (g.1 i, g.2 j))

/-- Canonical `S_m × S_n` symmetry of `algFPHP m n R` over every commutative ring `R` and all
`m, n : ℕ`. -/
noncomputable def algFPHPSymmetry (m n : ℕ) (R : Type*) [CommRing R] :
    AxiomSymmetry (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (algFPHP m n R) :=
  open scoped Classical in
  if hR : Nontrivial R then
    if hn : 0 < n then
      AxiomSymmetry.ofNodup (@nodup_algFPHP m n R _ hR hn) (algFPHPVarAct m n)
        (fun g _ hp => algFPHP_closed_under_symm g hp)
    else
      { varAct := algFPHPVarAct m n
        axAct := 1
        rename_get := fun _ i => by
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
          subst hn0
          have hmem : (algFPHP m 0 R).get i ∈ algFPHP m 0 R := List.get_mem _ i
          rcases mem_algFPHP.1 hmem with hc | ⟨v, _⟩
          · rcases mem_algFPHPConstraints.1 hc with ⟨k, hk⟩ | ⟨_, j, _, _, _⟩ | ⟨_, _, j, _, _⟩
            · have heq : (algFPHP m 0 R).get i = 1 := hk.symm.trans (algPHPPigeonPoly_zero k)
              rw [MonoidHom.one_apply, Equiv.Perm.one_apply, heq, map_one]
            · exact j.elim0
            · exact j.elim0
          · exact v.2.elim0 }
  else
    { varAct := algFPHPVarAct m n
      axAct := 1
      rename_get := fun _ _ =>
        haveI : Subsingleton R := not_nontrivial_iff_subsingleton.1 hR
        Subsingleton.elim _ _ }

/-- `algFPHPSymmetry m n R` acts on coordinates by permuting pigeons and holes independently. -/
@[simp]
theorem algFPHPSymmetry_varAct_apply (m n : ℕ) (R : Type*) [CommRing R]
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (p : Fin m × Fin n) :
    (algFPHPSymmetry m n R).varAct g p = (g.1 p.1, g.2 p.2) := by
  dsimp only [algFPHPSymmetry]
  split_ifs <;> rfl

/-- **`S_m × S_n`-invariant `IPS` refutation reduction for `algFPHP m n R`**: whenever
`((m.factorial * n.factorial : ℕ) : R)` is invertible (e.g., over any field of characteristic `0`
or prime characteristic `> max m n`), any `IPS` refutation `C` of `algFPHP m n R` averages to an
`S_m × S_n`-invariant `IPS` refutation `C'` of no higher formal degree. -/
theorem exists_symm_invariant_ips_refutation_algFPHP
    (hunit : IsUnit ((m.factorial * n.factorial : ℕ) : R))
    {C : Certificate (Fin m × Fin n) R (algFPHP m n R).length}
    (hC : IsRefutation (algFPHP m n R) C) :
    ∃ C' : Certificate (Fin m × Fin n) R (algFPHP m n R).length,
      IsRefutation (algFPHP m n R) C' ∧
      (∀ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
        rename ((algFPHPSymmetry m n R).certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ m.factorial * n.factorial * (C.size + 1) + 3 := by
  obtain ⟨C', href, _, hinv, hdeg, hsize⟩ := (algFPHPSymmetry m n R).exists_invariant_ips_refutation
    (by simpa [Fintype.card_perm] using hunit) hC
  exact ⟨C', href, hinv, hdeg, by simpa [Fintype.card_perm] using hsize⟩

/-- **`S_m × S_n`-invariant `IPS_LIN` refutation reduction for `algFPHP m n R`**: linear-in-axioms
variant of `exists_symm_invariant_ips_refutation_algFPHP`. -/
theorem exists_symm_invariant_ips_linearRefutation_algFPHP
    (hunit : IsUnit ((m.factorial * n.factorial : ℕ) : R))
    {C : Certificate (Fin m × Fin n) R (algFPHP m n R).length}
    (hC : IsLinearRefutation (algFPHP m n R) C) :
    ∃ C' : Certificate (Fin m × Fin n) R (algFPHP m n R).length,
      IsLinearRefutation (algFPHP m n R) C' ∧
      (∀ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
        rename ((algFPHPSymmetry m n R).certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ m.factorial * n.factorial * (C.size + 1) + 3 := by
  obtain ⟨C', href, _, hinv, hdeg, hsize⟩ :=
    (algFPHPSymmetry m n R).exists_invariant_ips_linearRefutation
    (by simpa [Fintype.card_perm] using hunit) hC
  exact ⟨C', href, hinv, hdeg, by simpa [Fintype.card_perm] using hsize⟩

end AlgFPHPSymmetry

end Cslib.Logic.PL.IPS
