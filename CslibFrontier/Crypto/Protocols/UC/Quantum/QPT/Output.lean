/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Prefix
import CslibFrontier.Tactic.RealizePPT

/-!
# Output laws of closed quantum programs

A linked environment runs on a device with a register large enough for its wire positions.
The elementary-gate and zero-initialization clauses of the certificate identify the resulting
word program's output law with the typed execution. The wire-prefix theorem gives a polynomial
bound on the size of the device. This bounds the workspace needed to realize the output
law, even if the original typed register has more wires.

## Main definitions

* `IsQPT` expresses uniform strict quantum polynomial time for an output law.

## Main results

* `runClosed_large` identifies the output law of a closed elementary program on a large enough
  zero-initialized device.
* `isQPT_closed` certifies the output law of a closed QPT environment.
* `IsQPT.exists_polyBounded_size` bounds the required device size polynomially.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-- Library construction (no cited definition). The quantum counterpart of
`Cslib.Probability.IsPPT` for output laws on a closed device. It requires one uniform strict
oracle-PPT word program over the device channels alone (unary security parameter, auxiliary word),
and a device size, such that on every device of at least that many wires, started in `|0⟩`, the
program's output has the law `law κ z`. The threshold can depend on the input.
`IsQPT.exists_polyBounded_size` shows that a polynomial threshold always suffices. -/
@[expose] def IsQPT {β : Type} (output : β ↪ List Bool) (law : ℕ → List Bool → PMF β) : Prop :=
  ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
    (size : ℕ → List Bool → ℕ),
    IsOraclePPT output program ∧
    ∀ κ z m, size κ z ≤ m →
      (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z) (basis fun _ => false)).map
        Prod.fst = law κ z

/-- A uniform strict-QPT law has a polynomial wire bound in the unary security parameter and
auxiliary input length. -/
theorem IsQPT.exists_polyBounded_size {β : Type} {output : β ↪ List Bool}
    {law : ℕ → List Bool → PMF β} (h : IsQPT output law) :
    ∃ (program : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) β)
      (p : Polynomial ℕ), IsOraclePPT output program ∧
      ∀ κ z m, p.eval (κ + z.length) ≤ m →
        (ProbOracleComp.runWith (deviceOracle m Unit) (program κ z)
          (basis fun _ => false)).map Prod.fst = law κ z := by
  obtain ⟨program, size, hprogram, hlaw⟩ := h
  obtain ⟨p, hp⟩ := exists_poly_size_of_law hprogram hlaw
  exact ⟨program, p, hprogram, hp⟩

-- A uniform controller can read wire κ on every device with at least κ + 1 wires.
private example : IsQPT encBool (fun _ _ => PMF.pure false) := by
  refine ⟨fun κ _ => DeviceProgram.requestBit (Operation := Empty) (.inl .measure) (encUnary κ),
    fun κ _ => κ + 1, ?_, ?_⟩
  · apply IsOraclePPTOn.isOraclePPT
    have hword : ComputableInPolyTime (fun x : ℕ × List Bool => encUnary x.1)
        (encProd encUnary encBits) encBits :=
      (ComputableInPolyTime.fst encUnary encBits).of_enc_eq fun _ => rfl
    exact DeviceProgram.isOraclePPTOn_requestBit (Operation := Empty) _ (.inl .measure) hword
  · intro κ z m hm
    rw [runWith_deviceOracle_requestBit (⟨κ, hm⟩ : Fin m), measure_basis, PMF.pure_map]

/-- Placing a zero register among fresh wires gives the zero state on the entire device. -/
theorem padState_zero {V : Type} [Wires V] (pos : WirePos V) (m : ℕ)
    (hm : ∀ v, pos v < m) :
    padState pos m hm (basis fun _ => false) = basis fun _ => false := by
  let _ := padWires pos m
  unfold padState
  rw [zeroExtend_basis, zeroIndex_zeros]
  exact relabelState_basis_zero _

/-! ## Closed runs -/

/-- A finite register fits in some device, even for sparse placements.
This bound need not be polynomial in the number of wires. -/
theorem WirePos.exists_lt {V : Type} [Wires V] (pos : WirePos V) :
    ∃ b : ℕ, ∀ v, pos v < b := by
  let _ : Finite V := Finite.of_injective Wires.equiv Wires.equiv.injective
  obtain ⟨n, hn⟩ := (Set.finite_range pos).bddAbove
  exact ⟨n + 1, fun v => Nat.lt_succ_of_le (hn (Set.mem_range_self v))⟩

/-- On every sufficiently large zero-initialized device, a closed program and its
word lowering have the same output distribution. The threshold depends only on
the placement of the typed register. -/
theorem runClosed_large {V α : Type} [Wires V] (pos : WirePos V)
    (prog : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (helem : OracleComp.QueriesSatisfy IsElementaryReq prog) :
    ∃ b : ℕ, ∀ m, b ≤ m →
      (ProbOracleComp.runWith (deviceOracle m Unit)
        (qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun i => i.elim) pos 0 prog)
        (basis fun _ => false)).map Prod.fst =
      (ProbOracleComp.runWith (closedHandler V) prog
        (basis (fun _ => false) : DeviceState (Wires.card V) Unit Unit)).map Prod.fst := by
  obtain ⟨bound, hb⟩ := WirePos.exists_lt pos
  refine ⟨bound, fun m hm => ?_⟩
  have hpos (v : V) : pos v < m := (hb v).trans_le hm
  have h := runWith_qLowerWith_closed pos m hpos 0 prog helem
    (basis (fun _ => false) : DeviceState (Wires.card V) Unit Unit)
  rw [padState_zero] at h
  exact h

/-- A closed, zero-initialized environment has a strict-QPT output law. This step applies
after the last link, independently of the types of the original ports. -/
theorem isQPT_closed (linked : QEnvironmentOn (fun _ _ => Empty) OracleSpec.empty)
    (h : linked.IsQPT WordInterface.empty (cardS := fun _ _ => 0) (fun _ e => e.elim)) :
    IsQPT encBool (fun κ z => (ProbOracleComp.runWith (closedHandler (linked.Reg κ))
      (linked κ z) (linked.init κ z)).map Prod.fst) := by
  classical
  obtain ⟨pos, hword, helem, hzero⟩ := h
  let program κ z := qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun e => e.elim)
    (pos κ) 0 (linked κ z)
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (⟨x.1, 0, x.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by realize_ppt
  choose bound hbound using fun κ z =>
    runClosed_large (pos κ) (linked κ z) (helem κ z)
  refine ⟨program, bound, IsOraclePPTOn.isOraclePPT (hword.preprocess hprep), ?_⟩
  intro κ z m hm
  change _ = (ProbOracleComp.runWith (closedHandler (linked.Reg κ)) (linked κ z)
    (linked.init κ z)).map Prod.fst
  rw [show linked.init κ z = basis fun _ => false from hzero κ z]
  exact hbound κ z m hm

end Cslib.Crypto.Protocols.UC.Quantum
