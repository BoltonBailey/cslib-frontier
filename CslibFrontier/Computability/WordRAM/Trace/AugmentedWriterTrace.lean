/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedReadTrace
import CslibFrontier.Foundations.Logic.Function.FoldlUpdate

/-!
# Bit-valued source words in the writer's memory trace

Publicly selected command wires are initialization writes to fixed native source
addresses. Their values, the writer's live probes, and the final output reads go
through the same sorted memory checker. Source and destination addresses may repeat.
The final reads check the requested bits against the memory left by replay.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Circuits Circuits.Boolean Probe BitString

/-- Command wires are written into the finite source template before the live writer runs. -/
def commandMemory {a d : ℕ} (src : Fin d → Fin (2 ^ a)) (zs : BitString d) (m : ℕ → ℕ) :
    ℕ → ℕ :=
  (List.ofFn fun i => ((src i).val, (zs i).toNat)).foldl
    (fun mem cell => Function.update mem cell.1 cell.2) m

/-- A source template with unique addresses installs exactly its Boolean input words
and preserves all memory outside those addresses. -/
theorem commandMemory_eq_extend {a d : ℕ} (src : Fin d → Fin (2 ^ a))
    (hsrc : Function.Injective src) (zs : BitString d) (m : ℕ → ℕ) :
    commandMemory src zs m = Function.extend (Fin.val ∘ src) (Bool.toNat ∘ zs) m := by
  have hrows : (List.ofFn fun i => ((src i).val, (zs i).toNat)) =
      (List.ofFn (id : Fin d → Fin d)).map (fun i => ((src i).val, (zs i).toNat)) := by
    rw [List.map_ofFn]
    rfl
  rw [commandMemory, hrows, List.foldl_map]
  exact Cslib.ForMathlib.Function.foldl_update_eq_extend (Fin.val_injective.comp hsrc) _
    (fun i => List.mem_ofFn.mpr ⟨i, rfl⟩) m

private theorem replay_commandWrites {a d : ℕ} (src : Fin d → Fin (2 ^ a)) (zs : BitString d)
    (m : ℕ → ℕ) :
    replayMemory (List.ofFn fun i => .write (src i) (zs i).toNat) m =
      some (commandMemory src zs m) := by
  simpa [commandMemory, List.map_ofFn, Function.comp_def] using replay_writes
    (List.ofFn fun i => ((src i).val, (zs i).toNat)) Prod.fst Prod.snd m

private def commandPins {a w d u n : ℕ} (src : Fin d → Fin (2 ^ a)) :
    Fin ((d + u) * ((a + (w + 1)) + 1) + n) →
      Fin (d + (u * ((a + (w + 1)) + 1) + n)) ⊕ Bool :=
  Fin.addCases
    (BitString.blocksEquiv.symm <| Fin.append
      (fun i => Fin.cons (.inr true) (Fin.append (fun j => .inr (highBits a (src i) j))
        (fun j => if j = Fin.last w then .inl (Fin.castAdd _ i) else .inr false)))
      (fun i j => .inl (Fin.natAdd d (Fin.castAdd n (finProdFinEquiv (i, j))))))
    (fun i => .inl (Fin.natAdd d (Fin.natAdd _ i)))

/-- A single sorter checks all writer memory accesses and final reads after the command
wires have been written to their prescribed source cells. -/
def augmentedWriterCheck (a w d u n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (src : Fin d → Fin (2 ^ a)) (dst : Fin n → Fin (2 ^ a)) :
    Circuit signature (d + (u * ((a + (w + 1)) + 1) + n)) 1 :=
  (augmentedReadCheck a w (d + u) n advice dst).comp (substituteCircuit (commandPins src))

private def prefixRows {a w d u : ℕ} (src : Fin d → Fin (2 ^ a)) (zs : BitString d)
    (xs : BitString (u * ((a + (w + 1)) + 1))) : BitString ((d + u) * ((a + (w + 1)) + 1)) :=
  BitString.blocksEquiv.symm <| Fin.append (fun i => Fin.cons true
    (Fin.append (highBits a (src i)) (fun j => if j = Fin.last w then zs i else false)))
    (BitString.block xs)

private theorem eval_commandPins {a w d u n : ℕ} (src : Fin d → Fin (2 ^ a)) (zs : BitString d)
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    substitute (commandPins src) (Fin.append zs (Fin.append xs ys)) =
      Fin.append (prefixRows src zs xs) ys := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [substitute, commandPins, Fin.addCases_left, Fin.append_left, prefixRows]
    simp only [BitString.blocksEquiv_symm_apply]
    generalize finProdFinEquiv.symm j = qk
    obtain ⟨q, k⟩ := qk
    dsimp only
    refine Fin.addCases (fun v => ?_) (fun v => ?_) q
    · rw [Fin.append_left, Fin.append_left]
      refine Fin.cases ?_ (fun l => ?_) k
      · rfl
      · simp only [Fin.cons_succ]
        refine Fin.addCases (fun b => ?_) (fun b => ?_) l
        · simp only [Fin.append_left, Sum.elim_inr, id_eq]
        · rw [Fin.append_right, Fin.append_right]
          split <;> simp
    · simp only [Fin.append_right, Fin.append_left, Sum.elim_inl, BitString.block_apply]
  · simp only [substitute, commandPins, Fin.addCases_right, Sum.elim_inl, Fin.append_right]

private theorem prefixRows_probes {a w d u : ℕ} (src : Fin d → Fin (2 ^ a)) (zs : BitString d)
    (xs : BitString (u * ((a + (w + 1)) + 1))) :
    List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block (prefixRows src zs xs)) =
      (List.ofFn fun i => .write (src i) (zs i).toNat) ++
      List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  have hb : BitString.block (prefixRows src zs xs) = Fin.append (fun j => Fin.cons true
      (Fin.append (highBits a (src j)) (fun k => if k = Fin.last w then zs j else false)))
      (BitString.block xs) := by
    funext j k
    simp only [prefixRows, BitString.block, BitString.blocksEquiv_symm_apply,
      Equiv.symm_apply_apply]
  rw [Function.comp_def, hb]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Probe.readProbe, Fin.cons_zero, Fin.cons_succ,
      Fin.append_right, ↓reduceIte, Probe.readHigh_highBits, readHigh_eq_bit]
  · simp only [Fin.append_right, Function.comp_apply]

/-- The suffix of the memory trace reads the actual final values after checking
all live probes from the memory seeded by the command wires. -/
theorem eval_augmentedWriterCheck {a w d u n : ℕ}
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (dst : Fin n → Fin (2 ^ a))
    (src : Fin d → Fin (2 ^ a)) (zs : BitString d)
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    (augmentedWriterCheck a w d u n advice src dst).eval interpretation
      (Fin.append zs (Fin.append xs ys)) 0 = true ↔
      ∃ mem, replayMemory (List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs))
        (commandMemory src zs (adviceMemory advice)) = some mem ∧
        ∀ i : Fin n, mem (dst i) = (ys i).toNat := by
  have he := eval_augmentedReadCheck advice dst (prefixRows src zs xs) ys
  simp only [augmentedWriterCheck, Circuit.eval_comp, eval_substituteCircuit, eval_commandPins]
  rw [he, prefixRows_probes, replayMemory_append, replay_commandWrites, Option.bind_some]

/-- Initializing the command source needs only two more constants. All other wires
are routed into the common memory circuit before the writer's timed probes. -/
theorem size_augmentedWriterCheck (a w d u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (src : Fin d → Fin (2 ^ a)) (dst : Fin n → Fin (2 ^ a)) :
    (augmentedWriterCheck a w d u n advice src dst).size =
      (traceCheck (Nat.clog 2 (advice.length + ((d + u) + n))) a (w + 1)).size + 6 := by
  rw [augmentedWriterCheck, Circuit.size_comp, size_augmentedReadCheck, size_substituteCircuit]
  omega

-- Two commands write false and then true to cell zero. With no live probes, both
-- reads see the last write, so a disagreeing second claim is rejected.
private example (b : Bool) :
    (augmentedWriterCheck 1 0 2 0 2 [] (fun _ => 0) (fun _ => 0)).eval interpretation
      (Fin.append ![false, true] (Fin.append (fun _ : Fin 0 => false) ![true, b])) 0 = true ↔
      b = true := by
  rw [eval_augmentedWriterCheck (u := 0)]
  cases b <;> simp [List.ofFn_succ, replayMemory, commandMemory, Fin.forall_fin_succ]

end Cslib.WordRAM.RegisterTrace.Jobs
