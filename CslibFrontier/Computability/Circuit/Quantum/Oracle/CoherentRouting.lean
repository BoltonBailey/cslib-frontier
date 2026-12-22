/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry

/-!
# A coherent switch for an ordinary XOR oracle

Compute the port address into clean wires, and swap the public and port answers where the
public address selects the port. Invoke the ordinary XOR oracle and reverse the switch.
The port answer starts in a uniform plus state, which is fixed under the bypass XOR.
The same scratch is restored after each invocation, even for a superposition over both
branches or a joint mixed state with a reference.

The routing identities are original. The switch specifies the reversible action of the
address decoder and controlled swap. Implementing the decoder and selector efficiently
requires separate circuit bounds.

## Main results

* `routedGate` is a unitary on the workspace, with one occurrence of the port query.
  `routedMatrix` tensors it with the identity on the reference.
* `routed_prepare` follows the amplitudes through both branches of the switch.
* `prepareMatrix_isometry` proves that adjoining the initial scratch preserves norms.
* `routedMatrix_prepareMatrix` allows the same scratch to serve another call.
* `routed_density` transfers the identity to joint density matrices.
-/

@[expose] public noncomputable section

namespace Cslib.Quantum.CoherentRouting

open Cslib.Quantum Matrix
open scoped Kronecker

/-- The port's address and answer followed by the public address and answer. -/
abbrev Workspace (p a b : ℕ) := BitString (p + b) × BitString (a + b)

variable {a b p : ℕ} {Ref : Type*}

/-- Reversibly compute the port address and conditionally exchange the answer registers. -/
def wiring (c : BitString a → Bool) (d : BitString a → BitString p)
    (w : Workspace p a b) : Workspace p a b :=
  let x := BitString.fstBits w.2
  let s := BitString.fstBits w.1 + d x
  let t := BitString.sndBits w.1
  let y := BitString.sndBits w.2
  (Fin.append s (if c x then y else t), Fin.append x (if c x then t else y))

/-- Applying the same wiring a second time undoes both operations. -/
theorem wiring_involutive (c : BitString a → Bool) (d : BitString a → BitString p) :
    Function.Involutive (wiring (b := b) c d) := by
  rintro ⟨u, v⟩
  cases h : c (BitString.fstBits v) <;> simp [wiring, h]

variable [Fintype Ref] [DecidableEq Ref]

/-- The standard XOR oracle matrix tensored with the identity on the reference. -/
def queryMatrix {n : ℕ} (f : BitString n → BitString b) :
    Matrix (BitString (n + b) × Ref) (BitString (n + b) × Ref) ℂ :=
  (xorGate f : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)

/-- An ordinary XOR evaluation on joint amplitudes. -/
def query {n : ℕ} (f : BitString n → BitString b)
    (ψ : BitString (n + b) × Ref → ℂ) : BitString (n + b) × Ref → ℂ :=
  queryMatrix f *ᵥ ψ

/-- The XOR evaluation permutes amplitudes without changing the reference index. -/
theorem query_apply {n : ℕ} (f : BitString n → BitString b)
    (ψ : BitString (n + b) × Ref → ℂ) (z : BitString (n + b)) (r : Ref) :
    query f ψ (z, r) = ψ (xorPerm f z, r) := by
  rw [query, queryMatrix, kronecker_one_mulVec_apply, mulVec, dotProduct]
  have h (i : BitString (n + b)) : z = xorPerm f i ↔ i = xorPerm f z :=
    (xorPerm_involutive f).eq_iff.symm.trans eq_comm
  simp [xorGate_apply, h]

/-- The wiring permutation on the workspace alone. -/
def switchGate (c : BitString a → Bool) (d : BitString a → BitString p) :
    unitaryGroup (Workspace p a b) ℂ :=
  ⟨((wiring_involutive (b := b) c d).toPerm _).permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
      ← permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩

/-- Switch, query the port once, then undo the switch. During the middle operation
the public wires are spectators. The device unitary does not depend on `Ref`. -/
def routedGate (c : BitString a → Bool) (d : BitString a → BitString p)
    (f : BitString p → BitString b) : unitaryGroup (Workspace p a b) ℂ :=
  switchGate c d * ⟨queryMatrix f, kronecker_mem_unitary (xorGate f).property (one_mem _)⟩ *
    switchGate c d

/-- Tensor the device operation with the identity on the reference. -/
def routedMatrix (c : BitString a → Bool) (d : BitString a → BitString p)
    (f : BitString p → BitString b) : Matrix (Workspace p a b × Ref) (Workspace p a b × Ref) ℂ :=
  (routedGate c d f : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)

private theorem switchGate_mulVec (c : BitString a → Bool) (d : BitString a → BitString p)
    (ψ : Workspace p a b → ℂ) (w : Workspace p a b) :
    ((switchGate (b := b) c d : Matrix _ _ ℂ) *ᵥ ψ) w = ψ (wiring c d w) := by
  rw [switchGate, Subtype.coe_mk, permMatrix_mulVec]
  rfl

/-- The action of the switched query on the scratch, public query and reference. -/
def routed (c : BitString a → Bool) (d : BitString a → BitString p) (f : BitString p → BitString b)
    (ψ : Workspace p a b × Ref → ℂ) : Workspace p a b × Ref → ℂ :=
  routedMatrix c d f *ᵥ ψ

/-- Amplitude of the initial port state at one basis string. -/
def scratchAmplitude (u : BitString (p + b)) : ℂ :=
  if BitString.fstBits u = 0 then ((Real.sqrt (2 ^ b))⁻¹ : ℝ) else 0

/-- Adjoin the zero port address and a uniform plus state on the port answer. -/
def prepare (p : ℕ) (ψ : BitString (a + b) × Ref → ℂ)
    (z : Workspace p a b × Ref) : ℂ :=
  let ((port, data), ref) := z
  scratchAmplitude port * ψ (data, ref)

/-- The scratch is restored and the public answer receives the port value exactly on
the selected addresses. The amplitudes can correlate the query with any finite reference. -/
theorem routed_prepare (c : BitString a → Bool) (d : BitString a → BitString p)
    (f : BitString p → BitString b) (ψ : BitString (a + b) × Ref → ℂ) :
    routed c d f (prepare p ψ) =
      prepare p (query (fun x => if c x then f (d x) else 0) ψ) := by
  funext ⟨⟨u, v⟩, r⟩
  rw [routed, routedMatrix, kronecker_one_mulVec_apply, routedGate, Submonoid.coe_mul,
    Submonoid.coe_mul, Subtype.coe_mk, ← mulVec_mulVec, ← mulVec_mulVec, switchGate_mulVec,
    ← query, query_apply, switchGate_mulVec]
  by_cases hu : BitString.fstBits u = 0
  · cases hc : c (BitString.fstBits v) <;>
      simp [prepare, scratchAmplitude, wiring, xorPerm_apply, hc, hu, query_apply]
  · cases hc : c (BitString.fstBits v) <;>
      simp [prepare, scratchAmplitude, wiring, xorPerm_apply, hc, hu]

/-- The matrix of scratch initialization, retaining the public coordinates and the reference. -/
def prepareMatrix (p a b : ℕ) (Ref : Type*) [DecidableEq Ref] :
    Matrix (Workspace p a b × Ref) (BitString (a + b) × Ref) ℂ :=
  fun ((port, data), ref) x => if (data, ref) = x then scratchAmplitude port else 0

/-- The initialization matrix acts by adjoining the specified port state. -/
theorem prepareMatrix_mulVec (ψ : BitString (a + b) × Ref → ℂ) :
    prepareMatrix p a b Ref *ᵥ ψ = prepare p ψ := by
  funext ⟨⟨port, data⟩, ref⟩
  simp only [prepareMatrix, prepare, Matrix.mulVec, dotProduct, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem scratchAmplitude_norm :
    ∑ u : BitString (p + b), star (scratchAmplitude (p := p) u) * scratchAmplitude u = 1 := by
  rw [← Equiv.sum_comp (Fin.appendEquiv p b), Fintype.sum_prod_type]
  change (∑ x : BitString p, ∑ y : BitString b,
    star (scratchAmplitude (Fin.append x y)) * scratchAmplitude (Fin.append x y)) = 1
  let w : ℝ := (Real.sqrt ((2 : ℝ) ^ b))⁻¹
  have h (x : BitString p) : (∑ y : BitString b,
      star (scratchAmplitude (Fin.append x y)) * scratchAmplitude (Fin.append x y)) =
        if x = 0 then (2 ^ b : ℕ) • ((w : ℂ) * w) else 0 := by
    by_cases hx : x = 0 <;> simp [scratchAmplitude, hx, w]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hn : (0 : ℝ) < 2 ^ b := by positivity
  rw [nsmul_eq_mul, ← Complex.ofReal_mul]
  have hsq : w * w = ((2 : ℝ) ^ b)⁻¹ := by
    dsimp only [w]
    rw [← mul_inv, Real.mul_self_sqrt hn.le]
  rw [hsq]
  simp [pow_ne_zero b (by norm_num : (2 : ℂ) ≠ 0)]

/-- Scratch initialization preserves the trace of physical states. -/
theorem prepareMatrix_isometry :
    (prepareMatrix p a b Ref)ᴴ * prepareMatrix p a b Ref = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp (Equiv.prodAssoc (BitString (p + b)) (BitString (a + b)) Ref).symm,
    Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simpa [prepareMatrix, apply_ite star, mul_ite, ite_mul] using
      (scratchAmplitude_norm (p := p) (b := b))
  · simp only [prepareMatrix, h, ite_false]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v = i
    · subst v
      simp [h]
    · simp [hv]

/-- The complete switched call equals the public masked XOR on the initialized subspace. -/
theorem routedMatrix_prepareMatrix (c : BitString a → Bool) (d : BitString a → BitString p)
    (f : BitString p → BitString b) :
    routedMatrix (Ref := Ref) c d f * prepareMatrix p a b Ref =
      prepareMatrix p a b Ref * queryMatrix (fun x => if c x then f (d x) else 0) := by
  ext i j
  have h := congrFun (routed_prepare c d f (Pi.single j 1)) i
  rw [← prepareMatrix_mulVec, ← prepareMatrix_mulVec, routed, query,
    mulVec_mulVec, mulVec_mulVec] at h
  simpa only [mulVec_single_one, col_apply] using h

/-- The switched query restores scratch on arbitrary joint density matrices as well. -/
theorem routed_density (c : BitString a → Bool) (d : BitString a → BitString p)
    (f : BitString p → BitString b) (ρ : Matrix (BitString (a + b) × Ref)
      (BitString (a + b) × Ref) ℂ) :
    densityConj (routedMatrix c d f) (densityConj (prepareMatrix p a b Ref) ρ) =
      densityConj (prepareMatrix p a b Ref)
        (densityConj (queryMatrix (fun x => if c x then f (d x) else 0)) ρ) := by
  rw [← densityConj_mul, routedMatrix_prepareMatrix, densityConj_mul]

end Cslib.Quantum.CoherentRouting
