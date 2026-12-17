/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer
import Mathlib.Tactic.FinCases

/-!
# Tests for canonical Markov–Fischer negation-limited circuit compilation

Non-vacuous concrete witnesses verifying:
* constant-free `Boolean.DeMorgan.signature` boundary (`one_le_deMorgan_notCost_of_inverts_const`);
* `windowedInverter` on full `[0, 3)`, 0-NOT Berkowitz slice `[0, 1)`, and interior `[1, 3)`;
* `fischerCompile` reducing a 4-NOT 3-bit parity circuit to 2 NOTs;
* `compileBand` across opposite boundary polarities `(false, true)` and `(true, false)` across all
  three Hamming-weight regions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.MarkovFischer

/-! ### Constant-free `DeMorgan.signature` boundary and `windowedInverter` witnesses -/

example :
    1 ≤ (Circuit.oneGate (σ := DeMorgan.signature) .not id).program.cost
      (notCost ∘ DeMorgan.toBoolean) ∧
    (windowedInverter 2 0 3).program.cost notCost = 2 ∧
    (windowedInverter 2 0 3).eval interpretation ![true, false] = ![false, true] ∧
    (windowedInverter 2 0 1).program.cost notCost = 0 ∧
    (windowedInverter 2 0 1).eval interpretation ![false, false] = ![true, true] ∧
    (windowedInverter 3 1 3).program.cost notCost = 1 ∧
    (windowedInverter 3 1 3).eval interpretation ![true, false, false] = ![false, true, true] := by
  have hfull := markovFischer_inverter 2
  have hsl := berkowitz_slice_inverter (n := 2) (t₁ := 0) (by decide)
  have hint := windowedInverter_spec (n := 3) (t₁ := 1) (t₂ := 3) (by decide) (by decide)
  refine ⟨one_le_deMorgan_notCost_of_inverts_const (n := 1) le_rfl false
      (Circuit.oneGate (σ := DeMorgan.signature) .not id) (fun i => by fin_cases i; rfl),
    hfull.notCost_eq.trans (by decide), by rw [hfull.computes]; decide, hsl.1, ?_,
    hint.notCost_eq.trans (by decide), ?_⟩
  · funext i
    rw [hsl.2 ![false, false] (by decide) i]
    match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  · funext i
    rw [hint.eval_inv ![true, false, false] (by decide) (by decide) i]
    match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

/-! ### `fischerCompile` and `compileBand` on a 4-NOT 3-bit parity circuit -/

private def xor2 : Circuit signature 2 1 :=
  let na := Circuit.oneGate (σ := signature) .not ![0]
  let nb := Circuit.oneGate (σ := signature) .not ![1]
  let t1 := (Circuit.oneGate (σ := signature) .and id).comp
    ((Circuit.wiring signature ![0]).append nb)
  let t2 := (Circuit.oneGate (σ := signature) .and id).comp
    (na.append (Circuit.wiring signature ![1]))
  (Circuit.oneGate (σ := signature) .or id).comp (t1.append t2)

private def parity3 : Circuit signature 3 1 :=
  let xy := xor2.comp (Circuit.wiring signature ![0, 1])
  xor2.comp (xy.append (Circuit.wiring signature ![2]))

example :
    parity3.program.cost notCost = 4 ∧
    (fischerCompile parity3).program.cost notCost = 2 ∧
    (fischerCompile parity3).Computes interpretation (parity3.eval interpretation) ∧
    (compileBand false true 1 3 parity3).program.cost notCost = 1 ∧
    (compileBand true false 1 3 parity3).program.cost notCost = 2 ∧
    (compileBand true false 1 3 parity3).eval interpretation ![false, false, false] 0 = true ∧
    (compileBand true false 1 3 parity3).eval interpretation ![true, true, false] 0 = false ∧
    (compileBand true false 1 3 parity3).eval interpretation ![true, true, true] 0 = false := by
  have hf := fischerCompile_spec parity3
  have h1 := compileBand_spec (n := 3) false true (t₁ := 1) (t₂ := 3)
    (by decide) (by decide) parity3
  have h4 := compileBand_spec (n := 3) true false (t₁ := 1) (t₂ := 3)
    (by decide) (by decide) parity3
  refine ⟨by decide, hf.notCost_eq, hf.computes, h1.notCost_eq.trans (by decide),
    h4.notCost_eq.trans (by decide),
    by rw [h4.eval_eq, bandEval_of_weight_lt _ _ _ (by decide)],
    by rw [h4.eval_eq, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]; decide,
    by rw [h4.eval_eq, bandEval_of_le_weight _ _ (by decide) _ (by decide)]⟩

end CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer
