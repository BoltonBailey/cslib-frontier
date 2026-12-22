/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.RoutingPlacement
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutingAccounting

/-!
# A clean circuit for an adaptive public query

The local correction uses only the current assignment lists and public encodings.
Each entry of the schedule contributes one switched call to its own immutable
table. All stages share one zero-address, plus-answer register. The matrix
identity includes that register and every external reference.

## Main results

* `implementation_prepare` identifies the scheduled product with the native XOR gate
  on the initialized subspace. It uses the same port list counted by `calls`.
* `implementation_place` allows the caller to choose any embedding of the query wires.
* `eval_implementation` keeps the classical reply and the projected state as well.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing

open Cslib.Quantum CoherentRouting Matrix
open scoped Kronecker

variable {a b : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]

private theorem queryMatrix_mul (f g : BitString a → BitString b) :
    queryMatrix (Ref := Ref) f * queryMatrix g = queryMatrix (fun u => f u + g u) := by
  rw [queryMatrix, queryMatrix, ← mul_kronecker_mul, mul_one, ← Submonoid.coe_mul,
    xorGate_mul, queryMatrix]
  rfl

variable {domains : ℕ} (plan : BitString a → Plan domains b)
  (f : Port domains → BitString a → BitString b)

/-- Device unitary for the requested ports, acting right to left. The base case computes
the correction from the write log. Each step invokes its component once, even on a
bypass. Neither the unitary nor the schedule depends on the external reference. -/
@[expose]
def circuit : List (Port domains) → unitaryGroup (Workspace a a b) ℂ
  | [] => routedGate (fun _ => true) id (fun u => (plan u).correction)
  | j :: js => routedGate (fun u => decide ((plan u).port = some j)) id (f j) * circuit js

/-- Every stage restores the shared scratch space. -/
theorem circuit_prepare (js : List (Port domains)) :
    ((circuit plan f js : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) * prepareMatrix a a b Ref =
      prepareMatrix a a b Ref * queryMatrix (combine plan f js) := by
  induction js with
  | nil =>
    rw [circuit]
    exact routedMatrix_prepareMatrix (fun _ => true) id (fun u => (plan u).correction)
  | cons j js ih =>
    rw [circuit, Submonoid.coe_mul, ← Matrix.one_mul (1 : Matrix Ref Ref ℂ),
      mul_kronecker_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    rw [← routedMatrix, routedMatrix_prepareMatrix, Matrix.mul_assoc, queryMatrix_mul]
    simp only [decide_eq_true_eq]
    rfl

variable {Sid X : Type} [DecidableEq Sid] [DecidableEq X] {V : X → Type}
  {t : Sid} {tag : X → Fin domains}
  (enc : ∀ x, V x ↪ BitString b) (addr : BitString a → Option (Sid × X))
  (m : Memory t tag V)

/-- Public routing after any transcript. The matrices multiply right to left, so
the first port in execution order is the last matrix factor before the correction. -/
@[expose]
def implementation : Matrix (Workspace a a b × Ref) (Workspace a a b × Ref) ℂ :=
  (circuit (select t tag enc addr m.cache) (fun j => raw t tag enc addr j (m.tables j))
    (ports (V := V) .eval).reverse : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)

/-- The compiled operation implements the exact gate used by the native resource. -/
theorem implementation_prepare :
    implementation enc addr m * prepareMatrix a a b Ref =
      prepareMatrix a a b Ref * queryMatrix (m.project.answer enc addr) := by
  rw [implementation, ports, List.reverse_reverse, circuit_prepare]
  change prepareMatrix a a b Ref * queryMatrix (answer t tag enc addr m.tables m.cache) = _
  rw [answer_eq]
  rfl

/-- The joint density matrix agrees with the native query, including coherences
between sessions. -/
theorem implementation_density (ρ : Matrix (BitString (a + b) × Ref)
    (BitString (a + b) × Ref) ℂ) :
    densityConj (implementation enc addr m) (densityConj (prepareMatrix a a b Ref) ρ) =
      densityConj (prepareMatrix a a b Ref)
        (densityConj (queryMatrix (m.project.answer enc addr)) ρ) := by
  rw [← densityConj_mul, implementation_prepare, densityConj_mul]

/-- The scratch register is restored even when the query wires are a nonconsecutive
subset of a larger device, entangled with the remaining wires and a reference. -/
theorem implementation_place {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {k : ℕ} (e : Fin (a + b) ↪ Fin k)
    (ρ : DeviceState k Ref Unit) :
    let E := placedPrepareMatrix e a Ref
    let U := (implementation (Ref := Retained e Ref) enc addr m).submatrix
      (routedSplit e a Ref) (routedSplit e a Ref)
    densityConj U (densityConj E ρ.density) =
      densityConj E (ρ.evolve (place e (xorGate (m.project.answer enc addr)))).density := by
  dsimp only
  rw [DeviceState.evolve_density]
  exact routed_density_place e _ _ (implementation_prepare enc addr m) ρ.density

open Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position)

variable [Fintype Sid] [Fintype X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- After a native evaluation, adjoining fresh scratch gives precisely the joint
state of the physical implementation. The output also retains the caller's
classical reply and the complete mutable state. -/
theorem eval_implementation {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {n : ℕ} {W : Type} [Wires W] (c : Caller (Position Sid n))
    (f : Empty ⊕ Fin (a + b) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    let e := (Function.Embedding.inr.trans f).trans Wires.equiv.toEmbedding
    let E := placedPrepareMatrix e a Ref
    let U := (implementation (Ref := Retained e Ref) enc addr m).submatrix
      (routedSplit e a Ref) (routedSplit e a Ref)
    (ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap f)
        (((resource n enc addr).handle (c, .eval)).run m.project)) ρ).map
        (fun r => (r.1, densityConj E r.2.density)) =
      PMF.pure (((), m.project), densityConj U (densityConj E ρ.density)) := by
  dsimp only
  rw [runWith_eval, PMF.pure_map, implementation_place]

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.Routing
