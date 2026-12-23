/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedGraphVolume
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordWidth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Processor reservation for the augmented public graph

The augmented public graph runs a second clock for the stream writer. At the border word width
the writer fits, and the packed processor words of the graph fit the reservation of `R`
processors, uniformly over programs and advice within a polynomial budget. One reservation
exponent below any given bound works for every smaller border exponent.

## Main definitions

* `AugmentedGraphReservation`: at the border word width the writer fits and the packed
  processor words of the augmented public graph are at most `R`.

## Main results

* `exists_augmented_reservation_below`: a reservation exponent below any given bound at which
  `AugmentedGraphReservation` holds.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler Jobs
open PublicCount PublicControl PublicWiring Filter Real

/-- At a word holding `2048 * X ^ 2`, the writer fits, and so do the rows of every description
of length at most `X`. -/
private theorem fits_writer_at_border {r W n t X : ℕ}
    (hw : W ≤ 20 * X) (hbits : Fits W (2048 * X ^ 2)) (hX : 4096 ≤ X)
    (hr : r ≤ W) (hn : n ≤ X) (ht : t ≤ X) :
    WriterFits r W n t ∧ ∀ {length advice prog : ℕ}, length + advice + prog ≤ X →
      Fits W (augmentedRows W n t length advice prog) := by
  have hn' : n / 8 ≤ X := (Nat.div_le_self n 8).trans hn
  have hwt := Nat.mul_le_mul hw ht
  have htn := Nat.mul_le_mul ht hn'
  have hrt := Nat.mul_le_mul ht (hr.trans hw)
  have hx : X ≤ X * X := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · apply writerFits_of_fits (hbits.of_le ?_)
    unfold writerBase writerInput commandSource
    simp only [EventOutput.outputWidth, EventOutput.probeWidth, Nat.mul_one, Nat.zero_add]
    nlinarith only [hwt, htn, hrt, ht, hn', hw, hx, Nat.mul_self_le_mul_self hX]
  · intro length advice prog hd
    apply hbits.of_le ((augmentedRows_le W n t length advice prog).trans ?_)
    nlinarith only [hwt, ht, hn', hd, hx, Nat.mul_self_le_mul_self hX]

/-- For every border exponent `0 < σ < ρ` and polynomially bounded description budget `desc`,
for all large `n`, with `R = 2 ^ ⌈n ^ ρ⌉`, border word width `W = ⌈20 log₂ (n R)⌉`,
description scale `M = ⌊2 ^ (n ^ σ)⌋ + n + W` and shorter clock `⌊R n ^ (1 - b)⌋`, the writer
operands fit `W`. For every register count `r ≤ W` and clock `t` up to the shorter clock, the
writer fits, and every program and advice of total length at most `desc M` with a program
counter that fits `W` give an augmented public graph with at most `R` packed processor
words. -/
abbrev AugmentedGraphReservation (b ρ : ℝ) (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ desc : ℕ → ℕ, PolynomiallyBounded desc → ∀ᶠ n : ℕ in atTop,
    let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
    let W := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + W
    let small := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
    Fits W writerOperandBound ∧ ∀ w, w + 1 = W → ∀ r ≤ W, ∀ t ≤ small,
      ∃ fit : WriterFits r (w + 1) n t,
        ∀ (prog : List (Instruction .exact r)) (reg : Registers r)
          (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23),
          Fits W reg.pc → prog.length + advice.length ≤ desc M →
          packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n t prog
            reg advice dst fit) (w + 1) n t ≤ R

/-- Below `b` and any given positive bound there is a reservation exponent at which the writer
of the augmented public graph fits the border word width and its packed processor words fit the
reservation. -/
theorem exists_augmented_reservation_below {b limit : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hlimit : 0 < limit) (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min b limit ∧
      AugmentedGraphReservation b ρ emit addr sel cmp family alu := by
  obtain ⟨Q, vol⟩ := exists_augmentedAllocation_word emit addr sel cmp family alu
  let cost (w : ℕ) := (34 * w + 114) * Q.eval w
  obtain ⟨ρ, hρ, hρb, H⟩ := exists_short_volume_evaluator_below hb hlimit cost
    (by dsimp [cost]; fun_prop) 49
  refine ⟨ρ, hρ, hρb, fun σ hσ hσρ desc hd => ?_⟩
  let writerLength := ∑ j : Fin 23, (writerInstructions j).length
  let budget (m : ℕ) := desc m + 11 * m + writerLength + 25 + writerOperandBound
  have hbudget : PolynomiallyBounded budget := by dsimp [budget]; fun_prop
  filter_upwards [H σ hσ hσρ (fun _ => 0) (by fun_prop), eventually_short_rows_le hb' hσ hσρ
    ((hρb.trans_le (min_le_left ..)).trans hb').le hbudget, eventually_ge_atTop 4096]
    with n H rows hn
  intro R W M small
  let X := n * R
  have hnX : n ≤ X := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
  have hX := hn.trans hnX
  obtain ⟨_, hw, _, hbits⟩ := NativeVerifier.border_word_estimates
    (n := n) (R := R) ((by decide : 4 ≤ 4096).trans hX)
  change ∀ t ≤ small, t + budget M + 1 ≤ 2 * small at rows
  have hsmall : small ≤ X := short_clock_le (by omega) hb.le
  have hbase : budget M ≤ X := by have := rows small le_rfl; omega
  have hconst : writerOperandBound ≤ X := by unfold budget at hbase; omega
  have hXfit : Fits W X := hbits.of_le
    ((Nat.le_self_pow (by decide : 2 ≠ 0) X).trans (Nat.le_mul_of_pos_left _ (by decide)))
  refine ⟨hXfit.of_le hconst, ?_⟩
  intro w hwsize r hr t ht
  obtain ⟨fit, hrows⟩ := fits_writer_at_border (W := W) hw hbits hX hr hnX (ht.trans hsmall)
  have hactual : WriterFits r (w + 1) n t := hwsize ▸ fit
  refine ⟨hactual, ?_⟩
  intro prog reg advice dst hpc hdsize
  have hlen : (writerInstructions dst).length ≤ writerLength :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (writerInstructions j).length)
      (Finset.mem_univ dst)
  have hdesc : prog.length + advice.length + (writerInstructions dst).length ≤ X := by grind
  rw [← hwsize] at hrows
  have v := vol w n t prog reg advice dst hactual (by omega) (hwsize ▸ hr) (hwsize ▸ hpc)
    (hrows hdesc)
  have hf : 11 * (n / 8) + prog.length + advice.length + (writerInstructions dst).length + 25 ≤
      budget M := by grind
  have hm := Nat.le_mul_of_pos_right (budget M) (show 0 < 34 * (w + 1) + 114 by omega)
  have hcharge := v.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (Q.eval (w + 1))
    (show _ ≤ (t + budget M + 1) * (34 * (w + 1) + 114) by nlinarith only [hf, hm])) _)
  rw [Nat.mul_assoc] at hcharge
  exact (H _ (rows t ht) (hcharge.trans_eq (by rw [hwsize]))).1

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
