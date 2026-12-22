/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BareissPSD

/-! # Tests for Exact Integer Bareiss PSD Verification -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BareissPSD

open Cslib.Matrix

/-- Positive rank-2 `K₃` Laplacian, rank-3 PD, rank-1 singular, and zero-diagonal PSD
matrices pass `bareissIsPSD`. -/
example :
    bareissIsPSD (!![2, -1, -1; -1, 2, -1; -1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ) = true ∧
    bareissIsPSD (!![2, -1, 1; -1, 2, -1; 1, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ) = true ∧
    bareissIsPSD (!![1, -2; -2, 4] : Matrix (Fin 2) (Fin 2) ℤ) = true ∧
    bareissIsPSD (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = true := by
  decide

/-- Negative indefinite (`[[1, 2], [2, 1]]`, zero-diagonal `[[0, 1], [1, 0]]`, non-leading
negative Schur `[[1, 1, 0], [1, 1, 1], [0, 1, 1]]`) and asymmetric matrices fail `bareissIsPSD`. -/
example :
    bareissIsPSD (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) = false ∧
    bareissIsPSD (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = false ∧
    bareissIsPSD (!![1, 1, 0; 1, 1, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ) = false ∧
    bareissIsPSD (!![2, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) = false := by
  decide

/-- Hadamard entry bound check on `[[2, -1], [-1, 2]]`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
    bareissMaxEntry A (fun _ => false) 1 2 ≤ bareissEntryBound 2 2 :=
  bareissMaxEntry_le (A := !![2, -1; -1, 2]) (K := 2) (by decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.BareissPSD
