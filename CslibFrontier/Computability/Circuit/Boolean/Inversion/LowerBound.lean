/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Inversion.Basic
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import Cslib.Computability.Circuit.Simulation
public import Cslib.Foundations.Data.BitString
import CslibFrontier.Computability.Circuit.Monotone.Basic

/-!
# Descent ranks from circuits with few negations

A circuit over the De Morgan basis with `k` NOT gates admits a natural-valued descent rank below
`2 ^ k`: increasing the inputs cannot decrease the rank, and equal ranks force the entire
output vector to increase. This gives the lower-bound direction `d(F) < 2 ^ I(F)` of Markov's
inversion theorem ([Jukna2012, §10.2, Theorem 10.5, Remark 10.6 and Lemma 10.7]; originally
[Markov1963]). The rank-to-chain conversion and matching synthesis yield the exact minimum in
the companion Markov module.

The proof tracks all input and gate values, so a shared subcircuit is charged only once.
An AND, OR or constant gate keeps the rank. Appending a NOT gate replaces `r` by `2 r + b`,
where `b` is the input to that gate. At equal new ranks, both the old rank and `b` agree;
thus the new NOT output also agrees. Distinct old ranks remain ordered after the update.

## Main results

* `Cslib.Circuits.Boolean.transcriptRank_spec`: the rank formed by reading NOT inputs
  in program order is a descent rank for the whole trace, bounded by the transcript count.

* `Cslib.Circuits.Boolean.exists_descentRank_lt_two_pow_notCost`: every native circuit
  over the De Morgan basis has a descent rank bounded by the exponential of its NOT-gate count.

## References

* [Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012],
  §10.2, Theorem 10.5, Remark 10.6 and Lemma 10.7, printed pp. 289–290; `bool-V7.pdf`
  pp. 283–284 (PDF pp. 290–291).
* [A. A. Markov, *On the Inversion Complexity of a System of Boolean Functions*][Markov1963]
  (original multi-output theorem; internal locators not verified at the Russian source).
-/

public section

namespace Cslib.Circuits.Boolean

variable {n g m : ℕ}

private theorem isDescentRank_gate {p : Program signature n g} {line : Line signature n g}
    {rank : BitString n → ℕ} (h : IsDescentRank id (p.trace interpretation) rank)
    (hgate : ∀ ⦃x y⦄, x ≤ y → rank x = rank y →
      interpretation line.op (p.trace interpretation x ∘ line.wires) ≤
        interpretation line.op (p.trace interpretation y ∘ line.wires)) :
    IsDescentRank id ((p.gate line).trace interpretation) rank where
  monotone := h.monotone
  preserves_eq {x y} hxy heq w := by
    induction w using Wire.lastCases with
    | last =>
      rw [Program.trace_gate_last, Program.trace_gate_last]
      exact hgate hxy heq
    | castSucc w =>
      simpa only [Program.trace_gate_castSucc] using h.preserves_eq hxy heq w

private theorem interpretation_monotone_of_ne_not {op : Op} (hop : op ≠ .not) :
    Monotone (interpretation op) := by
  cases op with
  | const b => exact fun _ _ _ => le_refl b
  | not => exact (hop rfl).elim
  | and => exact fun _ _ h => Cslib.Circuits.Monotone.interpretation_mono .and h
  | or => exact fun _ _ h => Cslib.Circuits.Monotone.interpretation_mono .or h

/-- The input bits of the NOT gates, read as a binary integer with the
earliest bit most significant. The empty transcript has rank zero. -/
@[expose] def transcriptRank : {g : ℕ} → Program signature n g → BitString n → ℕ
  | _, .empty, _ => 0
  | _, .gate p l, x => if h : l.op = .not then
      2 * transcriptRank p x + (p.trace interpretation x (l.wires ⟨0, by rw [h]; decide⟩)).toNat
    else transcriptRank p x

/-- The explicit rank used in Markov's lower bound, including internal wires. -/
theorem transcriptRank_spec (p : Program signature n g) :
    IsDescentRank id (p.trace interpretation) (transcriptRank p) ∧
      ∀ x, transcriptRank p x < 2 ^ p.cost notCost := by
  induction p with
  | empty =>
    refine ⟨⟨fun {_ _} _ => le_rfl, ?_⟩, fun _ => by simp [transcriptRank]⟩
    intro x y hxy _ w
    cases w with
    | input i => exact hxy i
    | gate i => exact i.elim0
  | @gate g p line ih =>
    let rank := transcriptRank p
    change IsDescentRank id _ rank ∧ ∀ x, rank x < _ at ih
    obtain ⟨hrank, hbound⟩ := ih
    by_cases hop : line.op = .not
    · obtain ⟨op, wires⟩ := line
      dsimp only at hop
      subst op
      let bit (x : BitString n) := p.trace interpretation x (wires 0)
      let rank' (x : BitString n) := 2 * rank x + (bit x).toNat
      have hle (x : BitString n) : (bit x).toNat ≤ 1 := Bool.toNat_le _
      have heq {x y : BitString n} (h : rank' x = rank' y) :
          rank x = rank y ∧ bit x = bit y := by
        dsimp only [rank'] at h
        cases hx : bit x <;> cases hy : bit y <;> simp [hx, hy] at h ⊢ <;> omega
      have hold : IsDescentRank id (p.trace interpretation) rank' := by
        constructor
        · intro x y hxy
          rcases (hrank.monotone hxy).eq_or_lt with h | h
          · exact Nat.add_le_add (by rw [h])
              (Bool.toNat_le_toNat (hrank.preserves_eq hxy h (wires 0)))
          · have := hle x
            dsimp only [rank']
            omega
        · exact fun {_ _} hxy h => hrank.preserves_eq hxy (heq h).1
      change IsDescentRank _ _ rank' ∧ ∀ x, rank' x < _
      refine ⟨isDescentRank_gate hold ?_, ?_⟩
      · intro x y _ h
        change Bool.not (bit x) ≤ Bool.not (bit y)
        rw [(heq h).2]
      · intro x
        have hb := hbound x
        have := hle x
        simp only [Program.cost_gate, notCost_not, pow_succ]
        dsimp only [rank']
        omega
    · have hcost : notCost line.op = 0 := by
        cases h : line.op <;> simp_all [notCost]
      have same : transcriptRank (p.gate line) = rank := by
        funext x
        rw [transcriptRank, dite_eq_right hop]
      rw [same]
      refine ⟨isDescentRank_gate hrank ?_, ?_⟩
      · intro x y hxy heq
        apply interpretation_monotone_of_ne_not hop
        exact fun i => hrank.preserves_eq hxy heq (line.wires i)
      · simpa only [Program.cost_gate, hcost, Nat.add_zero] using hbound

/-- A circuit with `k` NOT gates has a descent rank below `2 ^ k`. This is the rank invariant
in Markov's lower bound, including shared gates and any number of designated outputs. -/
theorem exists_descentRank_lt_two_pow_notCost (c : Circuit signature n m) :
    ∃ rank : BitString n → ℕ, IsDescentRank id (c.eval interpretation) rank ∧
      ∀ x, rank x < 2 ^ c.program.cost notCost := by
  obtain ⟨hrank, hbound⟩ := transcriptRank_spec c.program
  exact ⟨transcriptRank c.program,
    ⟨hrank.monotone, fun {_ _} hxy heq o => hrank.preserves_eq hxy heq (c.outputs o)⟩,
    hbound⟩

end Cslib.Circuits.Boolean
