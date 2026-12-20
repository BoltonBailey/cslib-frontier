/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.CapacitanceRange.Netlist
import CslibFrontier.Foundations.Analysis.ODE.PolytopicLyapunov
import CslibFrontier.Tactic.LinarithCast

/-!
# Certified stability of a circuit for every capacitance in an interval

The checker `Cslib.Electrical.Text.NetlistCert.check` certifies a circuit with fixed element
values. This module certifies the circuits obtained from one netlist by giving one capacitor every
real capacitance `C` in an interval `[lo, hi]`, with a decay rate `α` that does not depend on `C`.
What is certified is **free-response stability of the full netlist**: with zero input, every
trajectory converges to the operating point at the rate `α`, in all node potentials and branch
currents. Nothing is said about the response to an input, such as the overshoot of a step or the
damping of a resonance.

Netlists store element values as rationals, so a real capacitance is not a netlist. The circuit
with a real capacitance `C` on branch `b` is given by its modified nodal equations
(`Cslib.Electrical.Netlist.mnaWithCapacitance`): those of the netlist, with the capacitor's
stamp `eV = C` in row `nodes + b` of `E` and nothing else changed; its trajectories are
`Cslib.Electrical.Netlist.IsTrajectoryOnWithCapacitance`. For a well-formed netlist
(`Netlist.check`), a capacitor on branch `b`, a rational `C > 0` and a time set on which
derivatives are unique (such as `[0, ∞)`), they are exactly the Kirchhoff trajectories of the
netlist rebuilt with that capacitance (`Cslib.Electrical.Netlist.setCapacitance`,
`Cslib.Electrical.Netlist.isTrajectoryOn_setCapacitance_iff`).

## The generalized Lyapunov inequality

A structured decoupling (`Cslib.LinearAlgebra.SparseDecouplingCert`) reduces the modified nodal
equations to `E₁₁ ẋ = Â x` with `Â = F₁₁ - F₁₂ K`, and the reduced state matrix is
`A = E₁₁⁻¹ Â`. A capacitance `C` enters only `E`, as `E + (C - C₀) ΔE` with the stamp `ΔE` of
the capacitor (`Cslib.Electrical.Netlist.capacitanceRows`), and when the transforms of the
decoupling map `ΔE` into the differential block (`T ΔE U = [[Δ₁₁, 0], [0, 0]]`, checked), the
same transforms decouple every value
(`Cslib.LinearAlgebra.SparseDecouplingCert.exists_decoupling_of_add`), with
`E₁₁ (C) = E₁₁ + (C - C₀) Δ₁₁` and the same `Â`. So `A (C)` depends on `C` through `E₁₁ (C)⁻¹`,
and a check of `A (C)` at the ends of an interval says nothing about its inside.

The energy `V = (E₁₁ x)ᵀ Q (E₁₁ x)`, a quadratic form in the charges and fluxes `E₁₁ x` with a
fixed `Q ≻ 0`, decays at the rate `α` along `E₁₁ ẋ = Â x` when the *generalized Lyapunov
residual*

  `R (E₁₁) = -(Âᵀ Q E₁₁ + (Âᵀ Q E₁₁)ᵀ + 2 α E₁₁ᵀ Q E₁₁)`

is positive definite. Then `E₁₁` is invertible and `A = E₁₁⁻¹ Â` satisfies
`Aᵀ P + P A + 2 α P = -R ⪯ 0` for `P = E₁₁ᵀ Q E₁₁ ≻ 0`. For a fixed `Q` the residual is concave
in `E₁₁` along a line: `R (E₀ + c Δ)` is a combination of its values at `a` and `b` with
nonnegative weights, plus `2 α (c - a) (b - c) Δᵀ Q Δ ⪰ 0`, so positivity at the two ends of
`[a, b]` gives positivity on all of it. This is the generalized (descriptor) Lyapunov inequality
in the reduced coordinates, with the Lyapunov matrix taken in the coordinates `E₁₁ x`, where it
can be held fixed; the parameter is fixed but unknown (frozen), not varying in time.

## The certificate

`Cslib.Electrical.CapacitanceRangeCert` holds a structured decoupling of the nominal netlist, its
operating point, the branch of the capacitor, the blocks `E₁₁` and `Δ₁₁`, the rate `α`, the
interval `[lo, hi]` and a cover of it by consecutive intervals, each with its own `Q`. The checker
recomputes everything else in exact rational arithmetic; the positivity of `Q` and of the two
residuals of each interval is checked on factorizations that the kernel computes itself
(`Cslib.LinearAlgebra.LDLCert.checkPosDefComputed`).

## Main definitions

* `Cslib.Electrical.Netlist.setCapacitance`; `Cslib.Electrical.Netlist.capacitanceRows`, the
  stamp of a capacitance, which the checker uses.
* `Cslib.Electrical.Netlist.mnaWithCapacitance`,
  `Cslib.Electrical.Netlist.IsTrajectoryOnWithCapacitance`: a real capacitance.
* `Cslib.Electrical.CapacitanceRangeCert`, `CapacitanceRangeCert.check`,
  `CapacitanceRangeCert.Guarantee`.

## Main results

* `Cslib.Electrical.Netlist.isTrajectoryOn_setCapacitance_iff`: for a well-formed netlist, a
  capacitor, a rational capacitance `C > 0` and a time set with unique derivatives, the
  trajectories with the real capacitance `C` are those of the rebuilt netlist.
* `Cslib.Electrical.CapacitanceRangeCert.guarantee_of_check`: for every real capacitance in
  `[lo, hi]`, the free response of the full netlist decays to the operating point at the rate `α`;
  `Cslib.Electrical.CapacitanceRangeCert.Guarantee.setCapacitance`: the same for the rebuilt
  netlists, for every rational capacitance.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The residual `-(Âᵀ Q E + (Âᵀ Q E)ᵀ + 2 α Eᵀ Q E)` of the generalized Lyapunov inequality of
`E ẋ = Â x` for the energy `(E x)ᵀ Q (E x)` and the rate `α`. -/
private def genLyapunovResidual {R : Type*} [CommRing R] (Â Q E : Matrix n n R) (α : R) :
    Matrix n n R :=
  -(Âᵀ * Q * E + (Âᵀ * Q * E)ᵀ + (2 * α) • (Eᵀ * Q * E))

private theorem genLyapunovResidual_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Â Q E : Matrix n n R) (α : R) :
    (genLyapunovResidual Â Q E α).map f =
      genLyapunovResidual (Â.map f) (Q.map f) (E.map f) (f α) := by
  simp only [genLyapunovResidual, Matrix.map_neg _ (map_neg f), Matrix.map_add _ (map_add f),
    Matrix.map_mul, Matrix.transpose_map, Matrix.map_smul' _ _ _ (map_mul f), map_mul, map_ofNat]

/-- The residual along `E₀ + c Δ` is concave in `c`: an identity for `a ≤ c ≤ b`. -/
private theorem genLyapunovResidual_combination (Â Q E₀ Δ : Matrix n n ℝ) (α a b c : ℝ) :
    (b - a) • genLyapunovResidual Â Q (E₀ + c • Δ) α =
      (b - c) • genLyapunovResidual Â Q (E₀ + a • Δ) α +
        (c - a) • genLyapunovResidual Â Q (E₀ + b • Δ) α +
          (2 * α * (c - a) * (b - c) * (b - a)) • (Δᵀ * Q * Δ) := by
  simp only [genLyapunovResidual, transpose_add, transpose_smul, transpose_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, transpose_transpose, smul_add, smul_neg,
    smul_smul]
  module

/-- **The generalized Lyapunov inequality on a segment.** For a fixed `Q ⪰ 0` and `α ≥ 0`, if
the residual is positive definite at `E₀ + a Δ` and at `E₀ + b Δ`, it is positive definite at
`E₀ + c Δ` for every `c ∈ [a, b]`. -/
private theorem posDef_genLyapunovResidual_of_mem_Icc {Â Q E₀ Δ : Matrix n n ℝ} {α a b c : ℝ}
    (hQ : Q.PosSemidef) (hα : 0 ≤ α) (hc : c ∈ Icc a b)
    (ha : (genLyapunovResidual Â Q (E₀ + a • Δ) α).PosDef)
    (hb : (genLyapunovResidual Â Q (E₀ + b • Δ) α).PosDef) :
    (genLyapunovResidual Â Q (E₀ + c • Δ) α).PosDef := by
  obtain ⟨hac, hcb⟩ := hc
  rcases eq_or_lt_of_le hcb with rfl | hcb'
  · exact hb
  have hba : 0 < b - a := by linarith
  have hD : (Δᵀ * Q * Δ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same Δ
  have hw : 0 ≤ 2 * α * (c - a) * (b - c) * (b - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα) (sub_nonneg.2 hac))
      (sub_nonneg.2 hcb)) hba.le
  have hsum : ((b - c) • genLyapunovResidual Â Q (E₀ + a • Δ) α +
      (c - a) • genLyapunovResidual Â Q (E₀ + b • Δ) α +
        (2 * α * (c - a) * (b - c) * (b - a)) • (Δᵀ * Q * Δ)).PosDef :=
    ((ha.smul (by linarith)).add_posSemidef (hb.posSemidef.smul (by linarith))).add_posSemidef
      (hD.smul hw)
  rw [← genLyapunovResidual_combination] at hsum
  simpa [smul_smul, inv_mul_cancel₀ hba.ne'] using hsum.smul (inv_pos.2 hba)

variable [DecidableEq n]

/-- **The generalized Lyapunov criterion.** If `Q ≻ 0` and the residual
`-(Âᵀ Q E + (Âᵀ Q E)ᵀ + 2 α Eᵀ Q E)` is positive definite, then `E` is invertible, and every
trajectory of `ẋ = E⁻¹ Â x` on `[0, ∞)` satisfies `‖x t‖ ≤ M exp (-α t) ‖x 0‖` in the Euclidean
norm, for a constant `M`: with `P = Eᵀ Q E ≻ 0`, `Aᵀ P + P A + 2 α P` is minus the residual. -/
private theorem exists_norm_le_exp_of_genLyapunovResidual {Â Q E : Matrix n n ℝ} {α : ℝ}
    (hQ : Q.PosDef) (hR : (genLyapunovResidual Â Q E α).PosDef) :
    IsUnit E.det ∧ ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ n,
      (toEuclideanCLM (𝕜 := ℝ) (E⁻¹ * Â)).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖ := by
  have hQt : Qᵀ = Q := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hE : IsUnit E.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hEv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hpos := hR.dotProduct_mulVec_pos hv
    have h1 : (Âᵀ * Q * E) *ᵥ v = 0 := by rw [← mulVec_mulVec, hEv, mulVec_zero]
    have h2 : v ⬝ᵥ (Âᵀ * Q * E)ᵀ *ᵥ v = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, h1, zero_dotProduct]
    have h3 : (Eᵀ * Q * E) *ᵥ v = 0 := by rw [← mulVec_mulVec, hEv, mulVec_zero]
    simp only [genLyapunovResidual, star_trivial, neg_mulVec, add_mulVec, smul_mulVec, h1, h3,
      dotProduct_neg, h2, zero_add, smul_zero, add_zero, neg_zero, lt_irrefl] at hpos
  refine ⟨hE, ?_⟩
  have hP : (Eᵀ * Q * E).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hQ.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.1 hE))
  refine Cslib.ForMathlib.Matrix.exists_norm_le_exp_toEuclideanCLM_of_posSemidef_decay hP ?_
  have hEE : (E⁻¹)ᵀ * Eᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hE, transpose_one]
  have hAP : (E⁻¹ * Â)ᵀ * (Eᵀ * Q * E) = Âᵀ * Q * E :=
    calc (E⁻¹ * Â)ᵀ * (Eᵀ * Q * E) = Âᵀ * ((E⁻¹)ᵀ * Eᵀ) * Q * E := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Âᵀ * Q * E := by rw [hEE, Matrix.mul_one]
  have hPA : Eᵀ * Q * E * (E⁻¹ * Â) = (Âᵀ * Q * E)ᵀ :=
    calc Eᵀ * Q * E * (E⁻¹ * Â) = Eᵀ * Q * (E * E⁻¹) * Â := by simp only [Matrix.mul_assoc]
      _ = (Âᵀ * Q * E)ᵀ := by
          rw [mul_nonsing_inv _ hE, Matrix.mul_one]
          simp only [transpose_mul, transpose_transpose, hQt, Matrix.mul_assoc]
  rw [hAP, hPA]
  exact hR.posSemidef

end Matrix

namespace Cslib.Electrical

/-! ### The certificate -/

/-- One interval `[lo, hi]` of a cover, with its Lyapunov matrix `Q` in the coordinates
`E₁₁ x`. -/
structure CapacitanceInterval where
  /-- The lower end. -/
  lo : ℚ
  /-- The upper end. -/
  hi : ℚ
  /-- The rows of the Lyapunov matrix. -/
  Q : List (List ℚ)

/-- Whether consecutive intervals `ps` cover `[a, b]`: the first starts at `a`, each starts where
the previous one ends, and the last ends at `b`. -/
@[expose] def coversIcc : ℚ → ℚ → List CapacitanceInterval → Bool
  | _, _, [] => false
  | a, b, p :: ps => p.lo == a && match ps with
    | [] => p.hi == b
    | _ :: _ => coversIcc p.hi b ps

private theorem exists_mem_of_coversIcc :
    ∀ {a b : ℚ} {ps : List CapacitanceInterval}, coversIcc a b ps = true → ∀ {C : ℝ},
      (a : ℝ) ≤ C → C ≤ b → ∃ p ∈ ps, (p.lo : ℝ) ≤ C ∧ C ≤ p.hi
  | _, _, [], h, _, _, _ => absurd h Bool.false_ne_true
  | a, b, p :: ps, h, C, haC, hCb => by
    simp only [coversIcc, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlo, h⟩ := h
    rcases ps with _ | ⟨q, qs⟩
    · simp only [beq_iff_eq] at h
      exact ⟨p, List.mem_singleton_self p, hlo ▸ haC, h ▸ hCb⟩
    · rcases le_or_gt C p.hi with hC | hC
      · exact ⟨p, List.mem_cons_self .., hlo ▸ haC, hC⟩
      · obtain ⟨r, hr, h'⟩ := exists_mem_of_coversIcc h hC.le hCb
        exact ⟨r, List.mem_cons_of_mem _ hr, h'⟩

/-- The rows of the generalized Lyapunov residual `-(Âᵀ Q E + (Âᵀ Q E)ᵀ + 2 α Eᵀ Q E)` for the
`n × n` matrices with rows `Â`, `Q` and `E`. -/
@[expose] def genLyapunovResidualRows (n : ℕ) (Â Q E : List (List ℚ)) (α : ℚ) :
    List (List ℚ) :=
  let QE := rowsMul n n n Q E
  let X := rowsMul n n n (ListMatrix.transpose n Â) QE
  let Z := rowsMul n n n (ListMatrix.transpose n E) QE
  rowsMap₂ (fun x y => -(x + y)) n n X
    (rowsMap₂ (fun y z => y + 2 * α * z) n n (ListMatrix.transpose n X) Z)

private theorem ofLists_genLyapunovResidualRows (n : ℕ) (Â Q E : List (List ℚ)) (α : ℚ) :
    ofLists n n (genLyapunovResidualRows n Â Q E α) =
      genLyapunovResidual (ofLists n n Â) (ofLists n n Q) (ofLists n n E) α := by
  ext i j
  simp only [genLyapunovResidualRows, ofLists_rowsMap₂, of_apply, ofLists_transpose,
    ofLists_rowsMul, genLyapunovResidual, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    transpose_apply, smul_eq_mul, Matrix.mul_assoc]
  ring

/-- Whether the interval `p` is accepted for the reduced data `Â`, `E₁₁`, `Δ₁₁` (all `k × k`),
the nominal capacitance `C₀` and the rate `α`: `Q ≻ 0` and both residuals
`R (E₁₁ + (lo - C₀) Δ₁₁)`, `R (E₁₁ + (hi - C₀) Δ₁₁)` are positive definite. -/
@[expose] def CapacitanceInterval.check (p : CapacitanceInterval) (k : ℕ)
    (Â E₁₁ Δ₁₁ : List (List ℚ)) (C₀ α : ℚ) : Bool :=
  LDLCert.checkPosDefComputed k p.Q &&
    LDLCert.checkPosDefComputed k
      (genLyapunovResidualRows k Â p.Q (rowsLin k 1 (C₀ - p.lo) E₁₁ Δ₁₁) α) &&
    LDLCert.checkPosDefComputed k
      (genLyapunovResidualRows k Â p.Q (rowsLin k 1 (C₀ - p.hi) E₁₁ Δ₁₁) α)

/-- An untrusted certificate of stability of a netlist for every capacitance of one capacitor in
`[lo, hi]`, at the rate `α`: a structured decoupling and the operating point of the nominal
netlist, the capacitor's branch, the differential blocks `E₁₁` of `T E U` and `Δ₁₁` of
`T ΔE U` (dense `k × k` rows, checked), and a cover of `[lo, hi]` by intervals with their
Lyapunov matrices. -/
structure CapacitanceRangeCert where
  /-- The structured decoupling of the nominal netlist. -/
  dec : SparseDecouplingCert
  /-- The operating point: all node potentials, then all branch currents. -/
  z₀ : List ℚ
  /-- The branch of the capacitor (0-based). -/
  branch : ℕ
  /-- The differential block of `T E U`. -/
  E₁₁ : List (List ℚ)
  /-- The differential block of `T ΔE U`, for the stamp `ΔE` of the capacitance. -/
  Δ₁₁ : List (List ℚ)
  /-- The decay rate. -/
  α : ℚ
  /-- The lower end of the range of capacitances. -/
  lo : ℚ
  /-- The upper end of the range of capacitances. -/
  hi : ℚ
  /-- The intervals of the cover, with their Lyapunov matrices. -/
  pieces : List CapacitanceInterval

namespace CapacitanceRangeCert

variable (cert : CapacitanceRangeCert)

/-- Whether `cert` is accepted for the netlist `c`: branch `cert.branch` is a capacitor, of
capacitance `C₀`; the netlist is well formed, the decoupling and the operating point are
accepted for it (`SparseDecouplingCert.check`, `isEquilibriumSparse`); the transforms map the
stamp of the capacitance into the differential block, where it is `Δ₁₁`, and the differential
block of `T E U` is `E₁₁`; `α > 0`, `0 < lo ≤ hi`; the intervals cover `[lo, hi]`; and every
interval is accepted with `Â = E₁₁ A` for the reduced matrix `A` of the decoupling. -/
@[expose] def check (c : Netlist) : Bool :=
  match c.capacitance? cert.branch with
  | none => false
  | some C₀ =>
    let barΔ := cert.dec.bar (c.capacitanceRows cert.branch)
    let Â := rowsMul cert.dec.k cert.dec.k cert.dec.k cert.E₁₁ cert.dec.A
    c.check && Nat.blt cert.branch c.branches.length &&
      cert.dec.check c.size c.eSparse c.fSparse &&
      isEquilibriumSparse c.size c.fSparse c.bList cert.z₀ &&
      isZeroSparse (blk₁₂ cert.dec.k barΔ) &&
      isZeroSparse (blk₂₁ cert.dec.k barΔ) &&
      isZeroSparse (blk₂₂ cert.dec.k barΔ) &&
      eqSparse (sparseOfRows cert.E₁₁) (blk₁₁ cert.dec.k (cert.dec.bar c.eSparse)) &&
      eqSparse (sparseOfRows cert.Δ₁₁) (blk₁₁ cert.dec.k barΔ) &&
      decide (0 < cert.α) && decide (0 < cert.lo) && decide (cert.lo ≤ cert.hi) &&
      coversIcc cert.lo cert.hi cert.pieces &&
      cert.pieces.all fun p => p.check cert.dec.k Â cert.E₁₁ cert.Δ₁₁ C₀ cert.α

/-- **The guarantee of an accepted range certificate** for the netlist `c`, free-response
stability of the full netlist for every capacitance in the range: `c` is well formed,
branch `cert.branch` is a capacitor, `0 < α`, `0 < lo ≤ hi`, and for every **real** capacitance
`C ∈ [lo, hi]` of that capacitor, the circuit `c` with that capacitance
(`Netlist.IsTrajectoryOnWithCapacitance`: the modified nodal equations of `c` with the
capacitance replaced by `C` and nothing else changed) satisfies, with the operating point
`z₀ = cert.z₀`:

1. `z₀` is a constant trajectory with zero input;
2. every differential state, read through the first `cert.dec.k` rows of `cert.dec.Uᵢ`, starts a
   trajectory on `[0, ∞)`;
3. every trajectory with zero input converges to `z₀` at the rate `cert.α`:
   `‖z t - z₀‖ ≤ M exp (-α t) ‖z 0 - z₀‖` in the Euclidean norm of all node potentials and
   branch currents, for a constant `M` that may depend on `C` but not on the trajectory.

Nothing is stated about the response to a nonzero input. For a rational `C` these are statements
about the Kirchhoff trajectories of the rebuilt netlist `c.setCapacitance cert.branch C`
(`Netlist.isTrajectoryOn_setCapacitance_iff`, `Guarantee.setCapacitance`). -/
@[expose] def Guarantee (c : Netlist) : Prop :=
  c.check = true ∧ cert.branch < c.branches.length ∧
    (∃ C₀, c.capacitance? cert.branch = some C₀) ∧ 0 < cert.α ∧ 0 < cert.lo ∧ cert.lo ≤ cert.hi ∧
    ∀ C : ℝ, (cert.lo : ℝ) ≤ C → C ≤ (cert.hi : ℝ) →
      c.IsTrajectoryOnWithCapacitance cert.branch C 0
        (fun _ j => realOfList c.size cert.z₀ (Fin.castAdd _ j))
        (fun _ b => realOfList c.size cert.z₀ (Fin.natAdd _ b)) (Ici 0) ∧
      (∀ x₀ : Fin cert.dec.k → ℝ, ∃ φ i,
        c.IsTrajectoryOnWithCapacitance cert.branch C 0 φ i (Ici 0) ∧
        realOfSparse cert.dec.k c.size cert.dec.Uᵢ *ᵥ Fin.append (φ 0) (i 0) = x₀) ∧
      ∃ M : ℝ, ∀ φ i, c.IsTrajectoryOnWithCapacitance cert.branch C 0 φ i (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - realOfList c.size cert.z₀)‖ ≤
          M * Real.exp (-(cert.α * t)) *
            ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - realOfList c.size cert.z₀)‖

private theorem realOfRows_genLyapunovResidualRows (n : ℕ) (Â Q E : List (List ℚ)) (α : ℚ) :
    realOfRows n n (genLyapunovResidualRows n Â Q E α) =
      genLyapunovResidual (realOfRows n n Â) (realOfRows n n Q) (realOfRows n n E) (α : ℝ) := by
  rw [realOfRows, ofLists_genLyapunovResidualRows]
  exact genLyapunovResidual_map (Rat.castHom ℝ) _ _ _ _

variable {cert} {c : Netlist}

/-- **Soundness of the range checker.** If `cert` is accepted for the netlist `c`, then for
every real capacitance `C ∈ [cert.lo, cert.hi]` of the capacitor on branch `cert.branch`, the
free response of the full netlist `c` with that capacitance decays to the operating point at the
rate `cert.α` (`CapacitanceRangeCert.Guarantee`). The proof decouples its modified nodal
equations with the transforms of `cert.dec` (`SparseDecouplingCert.exists_decoupling_of_add`),
finds an interval of the cover containing `C`, and applies the generalized Lyapunov inequality on
that interval. -/
theorem guarantee_of_check (h : cert.check c = true) : cert.Guarantee c := by
  unfold check at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i C₀ hcap
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨hc, hb, hd, hz, h₁₂, h₂₁, h₂₂, hE₁₁, hΔ₁₁, hα, hlo, hhi, hcov, hps⟩ := h
  refine ⟨hc, hb, ⟨C₀, hcap⟩, hα, hlo, hhi, fun C hCl hCh => ?_⟩
  obtain ⟨p, hp, hpl, hph⟩ := exists_mem_of_coversIcc hcov hCl hCh
  have hpc := hps p hp
  simp only [CapacitanceInterval.check, Bool.and_eq_true] at hpc
  obtain ⟨⟨hQ, hRl⟩, hRh⟩ := hpc
  set k := cert.dec.k
  set E₀ : Matrix (Fin k) (Fin k) ℝ := realOfRows k k cert.E₁₁
  set Δ : Matrix (Fin k) (Fin k) ℝ := realOfRows k k cert.Δ₁₁
  set Â : Matrix (Fin k) (Fin k) ℝ := E₀ * realOfRows k k cert.dec.A
  set S := c.mnaWithCapacitance cert.branch C
  have hQ' : (realOfRows k k p.Q).PosDef := LDLCert.posDef_of_checkPosDefComputed hQ
  have hres : ∀ s : ℚ, LDLCert.checkPosDefComputed k (genLyapunovResidualRows k
      (rowsMul k k k cert.E₁₁ cert.dec.A) p.Q (rowsLin k 1 (-s) cert.E₁₁ cert.Δ₁₁) cert.α) =
        true → (genLyapunovResidual Â (realOfRows k k p.Q) (E₀ + (s : ℝ) • Δ) cert.α).PosDef := by
    intro s hs
    have hlin : realOfRows k k (rowsLin k 1 (-s) cert.E₁₁ cert.Δ₁₁) = E₀ + (s : ℝ) • Δ := by
      rw [realOfRows, ofLists_rowsLin]
      ext i j
      simp [E₀, Δ]
    have := LDLCert.posDef_of_checkPosDefComputed hs
    rwa [← realOfRows, realOfRows_genLyapunovResidualRows, ← realOfRows_mul, hlin] at this
  have hRC : (genLyapunovResidual Â (realOfRows k k p.Q) (E₀ + (C - C₀) • Δ) cert.α).PosDef :=
    Matrix.posDef_genLyapunovResidual_of_mem_Icc hQ'.posSemidef (by exact_mod_cast hα.le)
      ⟨by cast_linarith, by cast_linarith⟩ (hres (p.lo - C₀) (by rwa [neg_sub]))
      (hres (p.hi - C₀) (by rwa [neg_sub]))
  obtain ⟨hunit, M, hM⟩ := Matrix.exists_norm_le_exp_of_genLyapunovResidual hQ' hRC
  have hF : S.F = realOfSparse c.size c.size c.fSparse := Netlist.mna_F_eq
  have hblk {X Y} (h : eqSparse (sparseOfRows Y) X = true) :
      realOfSparse k k X = realOfRows k k Y := by
    rw [← realOfSparse_sparseOfRows]
    exact congrArg (Matrix.map · _) (ofSparse_eq_of_eqSparse h).symm
  have hE₁₁' : realOfSparse k k (blk₁₁ k (cert.dec.bar c.eSparse)) = E₀ := hblk hE₁₁
  have hΔ₁₁' : realOfSparse k k (blk₁₁ k (cert.dec.bar (c.capacitanceRows cert.branch))) = Δ :=
    hblk hΔ₁₁
  obtain ⟨D, hDA, hDQ⟩ := SparseDecouplingCert.exists_decoupling_of_add hd
    (Netlist.length_capacitanceRows hb) h₁₂ h₂₁ h₂₂ (Netlist.mnaWithCapacitance_E hcap) hF
    (hE₁₁'.symm ▸ hΔ₁₁'.symm ▸ hunit)
  have hDA' : D.A = (E₀ + (C - C₀) • Δ)⁻¹ * Â := by
    rw [hDA, ← (SparseDecouplingCert.spec hd).hA, hE₁₁', hΔ₁₁']
  have heq : S.IsEquilibrium (realOfList c.size cert.z₀) :=
    isEquilibrium_of_isEquilibriumSparse (b := c.bList) hF rfl hz
  obtain ⟨M', hM''⟩ := D.exists_norm_le_exp heq (hDA' ▸ hM)
  refine ⟨?_, fun x₀ => ?_, M', fun φ i hφ t ht => hM'' _ hφ t ht⟩
  · simpa only [Netlist.IsTrajectoryOnWithCapacitance, Fin.append_castAdd_natAdd] using
      heq.isSolutionOn (Ici 0)
  · obtain ⟨z, hz, h0⟩ := (D.exists_isSolutionOn_Ici_iff (u := 0) continuousOn_const
      (D.reconstruct x₀ 0)).2
      (congrArg (D.reconstruct · 0) (D.Q₁'_mulVec_reconstruct x₀ 0).symm)
    refine ⟨fun t j => z t (Fin.castAdd _ j), fun t b => z t (Fin.natAdd _ b), ?_, ?_⟩
    · simpa only [Netlist.IsTrajectoryOnWithCapacitance, Fin.append_castAdd_natAdd] using hz
    · rw [Fin.append_castAdd_natAdd, h0, ← hDQ]
      exact DescriptorSystem.IndexOneDecoupling.Q₁'_mulVec_reconstruct (D := D) x₀ 0

private theorem realOfList_cast {N N' : ℕ} (h : N' = N) (l : List ℚ) (r : Fin N') :
    realOfList N' l r = realOfList N l (Fin.cast h r) := by
  subst h
  rfl

private theorem norm_append_cast {n k k' : ℕ} (hk : k' = k) (φ : Fin n → ℝ) (i : Fin k' → ℝ)
    (z₀ : List ℚ) :
    ‖WithLp.toLp 2 (Fin.append φ i - realOfList (n + k') z₀)‖ =
      ‖WithLp.toLp 2 (Fin.append φ (fun j => i (Fin.cast hk.symm j)) - realOfList (n + k) z₀)‖ := by
  subst hk
  rfl

private theorem mulVec_append_cast {m n k k' : ℕ} (hk : k' = k) (A : List (List (ℕ × ℚ)))
    (φ : Fin n → ℝ) (i : Fin k → ℝ) :
    realOfSparse m (n + k') A *ᵥ Fin.append φ (fun j => i (Fin.cast hk j)) =
      realOfSparse m (n + k) A *ᵥ Fin.append φ i := by
  subst hk
  rfl

/-- **The guarantee for the rebuilt netlists.** If `cert.Guarantee c` holds, then for every
rational capacitance `C ∈ [lo, hi]`, the netlist `c.setCapacitance cert.branch C` is well formed
and, with its Kirchhoff semantics (`Netlist.IsTrajectoryOn`), its operating point `cert.z₀` is a
trajectory, every differential state starts a trajectory on `[0, ∞)`, and every trajectory with
zero input converges to `cert.z₀` at the rate `cert.α`. This is `Guarantee` at `C` read through
`Netlist.isTrajectoryOn_setCapacitance_iff`. -/
theorem Guarantee.setCapacitance (hg : cert.Guarantee c) {C : ℚ} (hCl : cert.lo ≤ C)
    (hCh : C ≤ cert.hi) :
    (c.setCapacitance cert.branch C).check = true ∧
    (c.setCapacitance cert.branch C).IsTrajectoryOn 0
      (fun _ j => realOfList (c.setCapacitance cert.branch C).size cert.z₀ (Fin.castAdd _ j))
      (fun _ b => realOfList (c.setCapacitance cert.branch C).size cert.z₀ (Fin.natAdd _ b))
      (Ici 0) ∧
    (∀ x₀ : Fin cert.dec.k → ℝ, ∃ φ i,
      (c.setCapacitance cert.branch C).IsTrajectoryOn 0 φ i (Ici 0) ∧
      realOfSparse cert.dec.k (c.setCapacitance cert.branch C).size cert.dec.Uᵢ *ᵥ
        Fin.append (φ 0) (i 0) = x₀) ∧
    ∃ M : ℝ, ∀ φ i, (c.setCapacitance cert.branch C).IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
      ‖WithLp.toLp 2 (Fin.append (φ t) (i t) -
          realOfList (c.setCapacitance cert.branch C).size cert.z₀)‖ ≤
        M * Real.exp (-(cert.α * t)) *
          ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) -
            realOfList (c.setCapacitance cert.branch C).size cert.z₀)‖ := by
  obtain ⟨hc, hb, ⟨C₀, hcap⟩, -, hlo, -, hg⟩ := hg
  have hC : 0 < C := hlo.trans_le hCl
  obtain ⟨h1, h2, M, hM⟩ := hg C (by exact_mod_cast hCl) (by exact_mod_cast hCh)
  have hN : (c.setCapacitance cert.branch C).size = c.size := Netlist.size_setCapacitance
  have hl : c.branches.length = (c.setCapacitance cert.branch C).branches.length := by
    simp [Netlist.setCapacitance]
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  have hiff := fun {φ} {i} => Netlist.isTrajectoryOn_setCapacitance_iff (u := 0) (φ := φ)
    (i := i) hc hb hcap hC hs
  refine ⟨Netlist.check_setCapacitance hc hb hC, hiff.2 ?_, fun x₀ => ?_, M,
    fun φ i hφ t ht => ?_⟩
  · refine (congrArg₂ (fun f g => c.IsTrajectoryOnWithCapacitance cert.branch C 0 f g (Ici 0))
      ?_ ?_).mp h1 <;> funext t j
    · exact (realOfList_cast hN cert.z₀ (Fin.castAdd _ j)).symm
    · exact (realOfList_cast hN cert.z₀ (Fin.natAdd _ (Fin.cast hl j))).symm
  · obtain ⟨φ, i, hφ, hx⟩ := h2 x₀
    refine ⟨φ, fun t j => i t (Fin.cast hl.symm j), hiff.2 ?_, ?_⟩
    · simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hφ
    · rw [← hx]
      exact mulVec_append_cast hl.symm _ _ _
  · have key := hM φ (fun t j => i t (Fin.cast hl j)) (hiff.1 hφ) t ht
    have e := fun τ => norm_append_cast hl.symm (φ τ) (i τ) cert.z₀
    exact (e t).trans_le (key.trans_eq (congrArg (fun x => _ * x) (e 0)).symm)

end CapacitanceRangeCert

end Cslib.Electrical
