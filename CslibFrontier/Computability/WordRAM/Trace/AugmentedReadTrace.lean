/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Computability.WordRAM.Trace.StreamReadback

/-!
# Fixed read slots in a public memory trace

A single memory checker consumes the chronological probes of the original run and
the final reads of its reserved output cells. The appended read values are individual
Boolean wires, which can be connected directly to the private processor inputs.

`eval_augmentedReadCheck` characterizes acceptance for any fixed address map, including
repeated addresses. Each claimed bit must agree with the final memory at its address.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Circuits Circuits.Boolean Probe BitString

/-- One probe row with tag `tag` at the fixed address `addr`: its value is zero except for the
low bit, which is the input `claim`. -/
@[expose] def claimRowPins {a w m : ℕ} (tag : Bool) (addr : Fin (2 ^ a)) (claim : Fin m) :
    Fin ((a + (w + 1)) + 1) → Fin m ⊕ Bool :=
  Fin.cons (.inr tag) (Fin.append (fun j => .inr (highBits a addr j))
    (fun j => if j = Fin.last w then .inl claim else .inr false))

/-- Keep the chronological rows and append one read row per fixed address. -/
@[expose] def readTracePins {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a)) :
    Fin ((u + n) * ((a + (w + 1)) + 1)) → Fin (u * ((a + (w + 1)) + 1) + n) ⊕ Bool :=
  blocksEquiv.symm
    (Fin.append (fun i j => .inl (Fin.castAdd n (finProdFinEquiv (i, j))))
      (fun i => claimRowPins false (addr i) (Fin.natAdd _ i)))

/-- Keep the writer's chronological probes, append one read at each reserved address,
and test the entire sequence from the same fixed advice memory. The last inputs
claim the individual bits delivered to the private processors. -/
@[expose] def augmentedReadCheck (a w u n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (addr : Fin n → Fin (2 ^ a)) : Circuit signature (u * ((a + (w + 1)) + 1) + n) 1 :=
  (adviceTraceCheck a (w + 1) (u + n) advice).comp
    (substituteCircuit (readTracePins addr))

private theorem readRow_value {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a))
    (i : Fin n) (x : BitString (u * ((a + (w + 1)) + 1) + n)) :
    readProbe a (w + 1)
        (substitute (claimRowPins (w := w) false (addr i) (Fin.natAdd _ i)) x) =
      .read (addr i) (x (Fin.natAdd _ i)).toNat := by
  have ha : (readHigh (highBits a (addr i)) : ℕ) = addr i :=
    congrArg Fin.val (readHigh_highBits (addr i))
  have hb : (fun j => Sum.elim x id
      (if j = Fin.last w then .inl (Fin.natAdd _ i) else .inr false)) =
      fun j => if j = Fin.last w then x (Fin.natAdd _ i) else false := by
    funext j
    split <;> rfl
  simp only [readProbe, substitute, claimRowPins, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right, Sum.elim_inr, id_eq, Bool.false_eq_true, ↓reduceIte, ha]
  rw [hb, readHigh_eq_bit]

private theorem readTrace_probes {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a))
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    List.ofFn (readProbe a (w + 1) ∘ block
        (substitute (readTracePins addr) (Fin.append xs ys))) =
      List.ofFn (readProbe a (w + 1) ∘ block xs) ++
        List.ofFn (fun i => Probe.read (addr i) (ys i).toNat) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
    apply congrArg (readProbe a (w + 1))
    funext k
    simp only [block, substitute, readTracePins, blocksEquiv_symm_apply,
      Equiv.symm_apply_apply, Fin.append_left, Sum.elim_inl]
  · rw [Function.comp_apply, Fin.append_right]
    have hrow :
        block (substitute (readTracePins addr) (Fin.append xs ys)) (Fin.natAdd u j) =
          substitute (claimRowPins (w := w) false (addr j) (Fin.natAdd _ j))
            (Fin.append xs ys) := by
      funext k
      simp only [block, substitute, readTracePins, blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Fin.append_right]
    rw [hrow, readRow_value, Fin.append_right]

/-- Acceptance means that replay succeeds and each final read agrees with the resulting
memory at its specified address. -/
theorem eval_augmentedReadCheck {a w u n : ℕ}
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (addr : Fin n → Fin (2 ^ a))
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    (augmentedReadCheck a w u n advice addr).eval interpretation (Fin.append xs ys) 0 = true ↔
      ∃ mem, replayMemory (List.ofFn (readProbe a (w + 1) ∘ block xs))
        (adviceMemory advice) = some mem ∧ ∀ i : Fin n, mem (addr i) = (ys i).toNat := by
  simp only [augmentedReadCheck, Circuit.eval_comp, eval_substituteCircuit, eval_adviceTraceCheck]
  rw [readTrace_probes addr, replayMemory_append]
  cases h : replayMemory (List.ofFn (readProbe a (w + 1) ∘ block xs))
      (adviceMemory advice) with
  | none => simp
  | some mem =>
    simpa using isSome_replayMemory_reads_iff (fun i => (addr i).val) (fun i => (ys i).toNat) mem

/-- The advice and the appended reads each use a pair of constant gates, adding four
gates to the trace checker for the longer sequence. -/
theorem size_augmentedReadCheck (a w u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (addr : Fin n → Fin (2 ^ a)) :
    (augmentedReadCheck a w u n advice addr).size =
      (traceCheck (Nat.clog 2 (advice.length + (u + n))) a (w + 1)).size + 4 := by
  rw [augmentedReadCheck, Circuit.size_comp, size_adviceTraceCheck, size_substituteCircuit]
  omega

end Cslib.WordRAM.RegisterTrace.Jobs
