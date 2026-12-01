/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Hastad.ParityCorrelation

/-!
# Collected results: Cai's average-case parity error lower bound for alternating formulas
-/

register_result "cai-parity-correlation" where
  title := "Cai: small constant-depth alternating formulas err on nearly half of inputs on parity"
  topic := "circuit complexity"
  sources := [
    { paper := Cai1989, theorem := "Theorem 2.1", locator := "Section 2, pp. 69–72" }
  ]
  theorems := [Cslib.Circuits.Boolean.Hastad.cai_parity_altFormula_error_lower_bound]
  scope := "For every k ≥ 2, there exists α : ℕ → ℝ tending to 1/2 such that for every input \
    width n : ℕ, depth d ≤ k, root operation op : AltOp, and alternating formula \
    f : AltFormula n d whose literal-occurrence count (AltFormula.toFormula op f).leafSize \
    (counting 1 at each literal leaf and summing through the alternating gates, matching \
    Cai §2 pp. 69–72; nullary constant subtrees contribute 0 leaves) is at most \
    exp(n^(1 / (4(k + 1)))), f disagrees with parity n on strictly more than α n · 2^n inputs. \
    Proved by pruning zero-leaf constant subtrees, compiling to an Unbounded.signature DAG \
    circuit via AltFormula.exists_circuit (absorbing the k · leafSize + n + 1 gate overhead \
    into the 1/k > 1/(4(k + 1)) exponent margin), and applying the library's Håstad \
    switching-lemma correlation estimate (abs_parity_agree_sub_half_le)."
