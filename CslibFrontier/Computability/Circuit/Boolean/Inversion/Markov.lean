/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Inversion.Decrease
public import CslibFrontier.Computability.Circuit.Boolean.Inversion.LowerBound
public import CslibFrontier.Computability.Circuit.Boolean.Inversion.UpperBound
public import Mathlib.Data.Nat.Log

/-!
# Markov's inversion-complexity theorem

For a system `target : BitString n → BitString m`, the least number of NOT gates is
`Nat.clog 2 (decrease target + 1)`. Here `decrease` is the maximum number of adjacent output
drops along an increasing input chain, and `Nat.clog` is the ceiling logarithm.

This is Markov's inversion-complexity theorem for multi-output Boolean operators
([Jukna2012, §10.2, Theorem 10.5 and Remark 10.6], printed pp. 289–290, with the p. 290 erratum
correcting `d(f) = 2^{I(f)} - 1` to `I(f) = ⌈log₂(d(f) + 1)⌉`; originally [Markov1963]). The
exact budget characterization `exists_computes_notCost_le_iff` states that a circuit with
at most `k` NOT gates exists iff `decrease target < 2 ^ k`. The equality
`ecomplexityFrom_notCost_eq_clog` expresses the minimum using the existing weighted
native-circuit complexity API, and `exists_computes_notCost_eq_clog` attains it.

The circuits are the native finite acyclic circuits over AND, OR, NOT and constants, with
unrestricted gate sharing and any finite number of outputs. Only NOT gates have nonzero cost
(`notCost`). Relative to [Jukna2012, §10.2] (shared circuits over `{∧, ∨, ¬}` counting NOT
gates `I(F)`), `Boolean.signature` also includes free `.const b` gates and the theorem covers
zero inputs (`n = 0`) and zero outputs (`m = 0`): for `I(F) = 0`, free constants realize
constant monotone functions with `0` negations (matching `d(F) = 0 ↔ I(F) = 0`), while for
`n ≥ 1` and `I(F) ≥ 1` constants are derivable from a negated input. The upper proof synthesizes
monotone functions using AND, OR and constants without additional negations. The chain maximum
is attained on a nonempty strictly increasing chain (`exists_strict_chain_decrease`), matching
the strict-chain convention of [Jukna2012, §10.2].

## Main results

* `Cslib.Circuits.Boolean.decrease_lt_two_pow_notCost`: a circuit with `k` negations has
  decrease strictly less than `2 ^ k` ([Jukna2012, §10.2, Lemma 10.7 and Remark 10.6]).
* `Cslib.Circuits.Boolean.exists_computes_notCost_le_iff`: a circuit with at most `k`
  negations exists exactly when the system's decrease is less than `2 ^ k`.
* `Cslib.Circuits.Boolean.ecomplexityFrom_notCost_eq_clog`: the exact minimum number
  of negations is the ceiling logarithm of one plus the decrease.
* `Cslib.Circuits.Boolean.exists_computes_notCost_eq_clog`: attainment of the exact bound.
* `Cslib.Circuits.Boolean.exists_computes_notCost_le_clog_numInputs`: every system on
  `n` inputs is computable with at most `Nat.clog 2 (n + 1)` negations, independently of its
  number of outputs.

## References

* [Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012],
  §10.2, Theorem 10.5 and Remark 10.6 (printed pp. 289–290, with the p. 290 erratum;
  `bool-V7.pdf` pp. 283–284, PDF pp. 290–291), and Lemmas 10.7–10.8 (`bool-V7.pdf` pp. 284–287,
  PDF pp. 291–294).
* [A. A. Markov, *On the Inversion Complexity of a System of Boolean Functions*][Markov1963]
  (original multi-output theorem; internal locators not verified at the Russian source).
-/

public section

namespace Cslib.Circuits.Boolean

variable {n m : ℕ}

/-- A circuit with `k` negations has fewer than `2 ^ k` decreases along every increasing
input chain. See [Jukna2012, §10.2, Lemma 10.7 and Remark 10.6]. -/
theorem decrease_lt_two_pow_notCost (c : Circuit signature n m) :
    decrease (c.eval interpretation) < 2 ^ c.program.cost notCost := by
  obtain ⟨rank, hrank, hbound⟩ := exists_descentRank_lt_two_pow_notCost c
  have hle : decrease (c.eval interpretation) ≤ 2 ^ c.program.cost notCost - 1 :=
    decrease_le_of_descentRank hrank (fun x => by have := hbound x; omega)
  have hpos := Nat.two_pow_pos (c.program.cost notCost)
  omega

/-- **Markov's inversion theorem, budget form**: exactly the systems with fewer than
`2 ^ k` chain decreases can be computed using at most `k` negations.
See [Jukna2012, §10.2, Theorem 10.5 and Remark 10.6] (with the p. 290 erratum) and
[Markov1963]. -/
theorem exists_computes_notCost_le_iff (target : BitString n → BitString m) (k : ℕ) :
    (∃ c : Circuit signature n m,
      c.Computes interpretation target ∧ c.program.cost notCost ≤ k) ↔
      decrease target < 2 ^ k := by
  constructor
  · rintro ⟨c, hc, hcost⟩
    have heval : c.eval interpretation = target := funext hc
    have h := decrease_lt_two_pow_notCost c
    rw [heval] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) hcost)
  · intro h
    exact exists_computesFrom_of_descentRank id target (decreaseTo target)
      (isDescentRank_decreaseTo target) (fun x => (decreaseTo_le_decrease target x).trans_lt h)

/-- **Markov's inversion theorem, exact complexity form**: the minimum weighted cost on
the native Boolean circuit syntax is `⌈log₂ (decrease target + 1)⌉`.
This uses the existing `ecomplexityFrom` minimum, with the identity source family.
See [Jukna2012, §10.2, Theorem 10.5 and Remark 10.6] (with the p. 290 erratum) and
[Markov1963]. -/
theorem ecomplexityFrom_notCost_eq_clog (target : BitString n → BitString m) :
    ecomplexityFrom interpretation notCost target id =
      (Nat.clog 2 (decrease target + 1) : ℕ∞) := by
  apply le_antisymm
  · apply ecomplexityFrom_le_iff.mpr
    apply (exists_computes_notCost_le_iff target _).mpr
    exact Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  · apply le_ecomplexityFrom_iff.mpr
    intro c hc
    have heval : c.eval interpretation = target := funext hc
    have h := decrease_lt_two_pow_notCost c
    rw [heval] at h
    exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.succ_le_of_lt h)

/-- The exact ceiling-logarithm bound is attained by a native multioutput circuit. -/
theorem exists_computes_notCost_eq_clog (target : BitString n → BitString m) :
    ∃ c : Circuit signature n m, c.Computes interpretation target ∧
      c.program.cost notCost = Nat.clog 2 (decrease target + 1) := by
  obtain ⟨c, hc, hcost⟩ := (exists_computes_notCost_le_iff target
    (Nat.clog 2 (decrease target + 1))).mpr
      (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
  refine ⟨c, hc, hcost.antisymm ?_⟩
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have heval : c.eval interpretation = target := funext hc
  have h := decrease_lt_two_pow_notCost c
  rw [heval] at h
  exact Nat.succ_le_of_lt h

/-- Every Boolean system on `n` inputs is computable with at most `⌈log₂ (n + 1)⌉`
negations, regardless of its number of outputs. -/
theorem exists_computes_notCost_le_clog_numInputs (target : BitString n → BitString m) :
    ∃ c : Circuit signature n m, c.Computes interpretation target ∧
      c.program.cost notCost ≤ Nat.clog 2 (n + 1) := by
  obtain ⟨c, hc, hcost⟩ := exists_computes_notCost_eq_clog target
  refine ⟨c, hc, hcost.le.trans ?_⟩
  exact Nat.clog_monotone 2 (Nat.add_le_add_right (decrease_le_numInputs target) 1)

end Cslib.Circuits.Boolean
