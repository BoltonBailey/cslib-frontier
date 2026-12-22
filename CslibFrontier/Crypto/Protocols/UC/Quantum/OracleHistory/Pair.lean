/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Sparse
public import Mathlib.Data.Sym.Sym2
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.OuterCell
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation

/-!
# Bounding a continuation on outputs that select a pair

Each output of a closed program selects an unordered pair of addresses. Fix a pair
and give all other outputs score zero. A pointwise bound on the remaining scores
lets us drop the continuation and weight each table by the squared norm of its
initial slice. This works on unnormalized branches, including after a classical read.
The two addresses may coincide. Distinctness enters later when tracking the two cells
through the program.

## Main results

* `pathMass_pair_le_of_outerCell` bounds this sum for sparse inputs when the value at a
  uniform cell selects an address injectively. The selected address may be the cell itself.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

open Cslib.Quantum Cslib.Quantum.PurifiedOracle Cslib.Quantum.TableRegister

variable {X : Type} [Fintype X] [DecidableEq X] {A : X → Type} [∀ x, Fintype (A x)]
  {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- Score the pair `{z,w}` when the value at the uniform cell `z` selects the cell to
average over. The continuation may use adaptive measurements. -/
theorem pathMass_pair_le_of_outerCell [∀ x, DecidableEq (A x)]
    (Y : Table A → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table A))
    (t : α → Sym2 X) (G : α → Table A → ℝ) (z w : X)
    {c : A z → X} (hinj : Function.Injective c)
    {Γ : Table A → ℝ} {ε : ℝ} {k : ℕ}
    (hG : ∀ a, t a = s(z, w) → ∀ T, G a T ≤ Γ T)
    (hΓ₀ : ∀ T, 0 ≤ Γ T) (hΓ₁ : ∀ T, Γ T ≤ 1)
    (hΓ : ∀ T, (Fintype.card (A (c (T z))) : ℝ)⁻¹ *
      ∑ v, Γ (Function.update T (c (T z)) v) ≤ ε)
    (hz : (uniformAt A _ z).toEuclideanLin φ = φ) (hk : Sparse k φ) :
    pathMass Y φ (fun a T => if t a = s(z, w) then G a T else 0) ≤
      (Real.sqrt ε + Real.sqrt (k / Fintype.card (A z) : ℝ)) ^ 2 * ‖φ‖ ^ 2 := by
  refine (pathMass_le_of_le Y φ ?_).trans
    (sum_mul_norm_sq_slice_le_of_outerCell hinj hΓ₀ hΓ₁ hΓ hz (sum_norm_sq_occupiedAt_le hk))
  intro a T
  split
  · next h => exact hG a h T
  · exact hΓ₀ T

end Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
