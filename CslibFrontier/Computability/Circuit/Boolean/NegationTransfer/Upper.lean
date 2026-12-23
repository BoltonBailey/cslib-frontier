/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter
public import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Basic
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Monotone.Formula
import CslibFrontier.Computability.Circuit.Parallel

/-!
# Two ways to compute the attached function

For the inputs `(a, z, x)`, first compute all complements of `z` together with the seed
value `h x`. A monotone formula finishes the computation using two gates per control pair.
The first block `a` therefore contributes nothing to the input length of the inverter.

## Main results

* `exists_attach_of_monotone` inverts only the second control block and realizes the
  monotone seed separately, with no size restriction.
* `exists_attach_of_circuit` applies the multi-output Fischer compiler to the second
  control block and the seed together, with quasilinear overhead in their combined length.
-/

public section

namespace Cslib.Circuits.Boolean.NegationTransfer

open MarkovFischer

variable {b n : ℕ}

/-- On inputs `(a, !z, v)` the last wire supplies the seed value. -/
private theorem finish_formula (s : Finset (Fin b)) :
    ∃ f : Formula signature (b + (b + 1)), f.cost notCost = 0 ∧ f.size = 2 * s.card ∧
      ∀ (a z : BitString b) (v : BitString 1),
        f.eval interpretation (Fin.append a (Fin.append (fun i => !(z i)) v)) =
          (decide (∃ i ∈ s, a i = true ∧ z i = false) || v 0) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.input (Fin.natAdd b (Fin.natAdd b 0)), rfl, by simp, ?_⟩
    intro a z v
    simp
  | insert i s hi ih =>
    obtain ⟨f, hnot, hsize, heval⟩ := ih
    let pair : Formula signature (b + (b + 1)) :=
      .and (.input (Fin.castAdd (b + 1) i)) (.input (Fin.natAdd b (Fin.castAdd 1 i)))
    refine ⟨pair.or f, by simp [pair, hnot], ?_, ?_⟩
    · simp [pair, hsize, Finset.card_insert_of_notMem hi]
      omega
    · intro a z v
      rw [Formula.eval_or, heval, Bool.eq_iff_iff]
      simp [pair, or_assoc]

/-- The same final formula works with either choice of the circuit for `(!z, h x)`. -/
private theorem finish {h : BooleanFunction n} (c : Circuit signature (b + n) (b + 1))
    (hc : ∀ (z : BitString b) (x : BitString n),
      c.eval interpretation (Fin.append z x) =
        Fin.append (fun i => !(z i)) (fun _ : Fin 1 => h x)) :
    ∃ d : Circuit signature (b + (b + n)) 1, d.program.cost notCost = c.program.cost notCost ∧
      d.size = c.size + 2 * b ∧ ∀ y, d.eval interpretation y 0 = attach b h y := by
  obtain ⟨f, hnot, hsize, heval⟩ := finish_formula (Finset.univ : Finset (Fin b))
  refine ⟨f.toCircuit.comp ((Circuit.wiring signature (id : Fin b → Fin b)).parallel c), ?_, ?_, ?_⟩
  · rw [Circuit.cost_program_comp, Circuit.cost_program_parallel, Circuit.cost_program_wiring,
      Formula.cost_toCircuit, hnot, zero_add, add_zero]
  · simp [hsize]
  · intro y
    rw [← BitString.append_fstBits_sndBits y,
      ← BitString.append_fstBits_sndBits (BitString.sndBits y)]
    simp only [Circuit.eval_comp, Circuit.eval_parallel,
      Circuit.eval_wiring, Fin.append_comp_castAdd, Fin.append_comp_natAdd, Function.comp_id,
      hc, Formula.eval_toCircuit, heval, Finset.mem_univ, true_and, attach_append]

/-- A monotone seed permits the smaller NOT budget. Only the `b` inputs of the
second control block need an inverter. -/
theorem exists_attach_of_monotone (b : ℕ) {h : BooleanFunction n} (hm : Monotone h) :
    ∃ d : Circuit signature (b + (b + n)) 1, d.program.cost notCost = Nat.clog 2 (b + 1) ∧
      ∀ x, d.eval interpretation x 0 = attach b h x := by
  obtain ⟨f, hf⟩ := Monotone.exists_computes_of_monotone hm
  let c := f.toCircuit.mapOp Monotone.toDeMorgan
  have hc (x : BitString n) : c.eval interpretation x = fun _ => h x := by
    funext j
    dsimp only [c]
    rw [Circuit.eval_mapOp (I := Monotone.interpretation), Formula.eval_toCircuit, hf]
  have hs := markovFischer_inverter b
  obtain ⟨d, hcost, _, heval⟩ := finish (h := h) ((windowedInverter b 0 (b + 1)).parallel c)
    (fun z x => by
      rw [Circuit.eval_parallel, Fin.append_comp_castAdd, Fin.append_comp_natAdd,
        hs.computes z, hc])
  refine ⟨d, ?_, heval⟩
  have hn : c.program.cost notCost = 0 := cost_notCost_mapOp_toDeMorgan _
  rw [hcost, Circuit.cost_program_parallel, hs.notCost_eq, hn, add_zero]

/-- Compiling `(!z, h x)` jointly gives an explicit total size bound from any circuit
computing the seed. The first block of controls bypasses the compiler. -/
theorem exists_attach_of_circuit (b : ℕ) {h : BooleanFunction n} (c : Circuit signature n 1)
    (hc : ∀ x, c.eval interpretation x 0 = h x) :
    ∃ d : Circuit signature (b + (b + n)) 1, d.program.cost notCost = Nat.clog 2 (b + n + 1) ∧
      d.size ≤ 2 * c.size + 4 * b + windowedInverterBinaryBound (b + n) (b + n + 1) +
        Nat.clog 2 (b + n + 1) + 3 ∧
      ∀ x, d.eval interpretation x 0 = attach b h x := by
  let inv : Circuit signature b b := Circuit.pi fun i => Circuit.oneGate .not fun _ => i
  let core := inv.parallel c
  have heval (z : BitString b) (x : BitString n) :
      core.eval interpretation (Fin.append z x) =
        Fin.append (fun i => !(z i)) (fun _ : Fin 1 => h x) := by
    have cx : c.eval interpretation x = fun _ => h x := by
      funext i
      rw [Subsingleton.elim i 0, hc]
    simp only [core, Circuit.eval_parallel, Fin.append_comp_castAdd, Fin.append_comp_natAdd,
      inv, Circuit.eval_pi, Circuit.eval_oneGate, cx]
    rfl
  have hs := fischerCompile_spec core
  obtain ⟨d, hcost, hsize, hd⟩ := finish (h := h) (fischerCompile core)
    (fun z x => (hs.computes _).trans (heval z x))
  refine ⟨d, hcost.trans hs.notCost_eq, ?_, hd⟩
  have hcore : core.size = b + c.size := by simp [core, inv]
  have hbound := hs.size_le
  rw [hcore] at hbound
  omega

end Cslib.Circuits.Boolean.NegationTransfer
