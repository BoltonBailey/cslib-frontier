/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.InputTime
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.EndpointCheckpoints
import CslibFrontier.Computability.Circuit.Boolean.BinaryField
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Label
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Ranked
import CslibFrontier.Computability.Circuit.Boolean.Iteration.ResidueAdd
import CslibFrontier.Computability.Circuit.Boolean.Iteration.SparseLookup
import CslibFrontier.Computability.Circuit.Boolean.Minterms
import CslibFrontier.Computability.Circuit.Boolean.Word.Rewire
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.CycleBlocks
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.ForestIntervals
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.KWiseIndependent.Minwise
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Tactic.NatLog
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Endpoint-checkpoint circuits for fixed and binary-input powers

This module proves square-root circuit-size bounds for iterating an arbitrary `n`-bit Boolean
transition circuit `c` of size `s` on `N = 2 ^ n` states, both for fixed exponents and for live
`m`-bit binary input exponents, charging all NOT, AND, OR, and constant gates:

* **Tradeoff balancing:** optimizes integer window lengths `L` against the dense full-lookup cap
  `19 * 2 ^ n` for fixed powers (`exists_circuit_of_endpoint_tradeoff`) and live input times
  (`exists_inputTime_of_endpoint_tradeoff`).
* **Fixed powering by endpoint checkpoints:** a five-wise independent quartic ranking in a binary
  field yields a quadratic-size rank circuit with a sparse endpoint-checkpoint set across all
  orbits (`exists_endpointRank`), giving `O(min(N, √(N (s + (n + 1)²))))` fixed-power circuits
  (`fixed_power_endpoint_tradeoff`, `fixed_power_endpoint`).
* **Live-time branch circuits:** handles short times and short returns from a single `2 * K`-step
  prefix (`LiveShortReady`, `live_short_circuit`), cyclic targets via streaming remainder and
  power-of-two sampled cycle markers (`exists_checkpointCyclePower`), and transient targets via
  Reitwiessner's ancestry-and-depth selection rule [Reitwiessner2026InputTime] implemented with
  shared half-word decoders (`transient_window_circuit`).
* **Input-time endpoint powering:** combines the least-rank prefix scan with the short, transient,
  and cyclic branches to obtain one circuit of size
  `O(min(N, √(N (s + (n + 1)²))) + n * m)` for all `m`-bit input times
  (`input_time_endpoint_tradeoff`, `input_time_endpoint`). This size-dependent bound is an original
  result of this development; circuits are nonuniform in the transition.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.LiveShortReady`: predicate for input-time queries answered by
  the `2 * K`-step prefix directly or via a short return.

## Main results

* `Cslib.Circuits.Boolean.Iteration.exists_circuit_of_endpoint_tradeoff`,
  `Cslib.Circuits.Boolean.Iteration.exists_inputTime_of_endpoint_tradeoff`: balancing window
  length against the dense full-lookup cap.
* `Cslib.Circuits.Boolean.Iteration.exists_endpointRank`,
  `Cslib.Circuits.Boolean.Iteration.fixed_power_endpoint_tradeoff`,
  `Cslib.Circuits.Boolean.Iteration.fixed_power_endpoint`: fixed-power square-root circuit bounds
  by endpoint checkpoints.
* `Cslib.Circuits.Boolean.Iteration.injective_of_not_liveShortReady`,
  `Cslib.Circuits.Boolean.Iteration.live_short_circuit`: short-prefix and short-return branch.
* `Cslib.Circuits.Boolean.Iteration.exists_checkpointCyclePower`: cyclic-target branch from
  hardwired checkpoints.
* `Cslib.Circuits.Boolean.Iteration.transient_window_circuit`: transient-target branch from a
  checkpoint forest.
* `Cslib.Circuits.Boolean.Iteration.input_time_endpoint_tradeoff`,
  `Cslib.Circuits.Boolean.Iteration.input_time_endpoint`: square-root circuit bounds for live
  `m`-bit binary input exponents.
-/

public section

/-! ### Balancing a linear table against orbit length -/

section

namespace Cslib.Circuits.Boolean.Iteration

private theorem exists_endpointBudget_le {n a : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ n) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 2 ^ n ∧
      (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) : ℕ) ≤
        (5 : ℝ) * Real.sqrt ((2 : ℝ) ^ n * a) := by
  obtain ⟨L, hL, hLN, h⟩ := exists_le_add_add_two_mul_sqrt a 1 (2 ^ n) (2 ^ n)
    (by decide) ha le_rfl (by positivity)
  refine ⟨L, hL, hLN, ?_⟩
  have hhalf : (2 : ℝ) ^ ((n + 1) / 2) ≤ 2 * Real.sqrt ((2 : ℝ) ^ n * a) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have : ((2 : ℝ) ^ ((n + 1) / 2)) ^ 2 ≤ 2 * 2 ^ n := by
      exact_mod_cast (pow_mul 2 _ 2).symm.le.trans
        ((Nat.pow_le_pow_right (by decide) (by lia)).trans_eq (pow_succ' 2 n))
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) ^ n * a by positivity),
      show (1 : ℝ) ≤ a from by exact_mod_cast ha, show (0 : ℝ) ≤ 2 ^ n by positivity]
  push_cast at h ⊢
  simp only [one_mul] at h
  nlinarith [Real.le_sqrt_of_sq_le
    (sq (a : ℝ) ▸ mul_le_mul_of_nonneg_right
      (show (a : ℝ) ≤ 2 ^ n by exact_mod_cast haN) (by positivity))]

/-- A full lookup has at most `19 * 2 ^ n` gates, including constants, at every width. -/
private theorem exists_denseLookup {n : ℕ} (f : BitString n → BitString n) :
    ∃ d : Circuit signature n n, d.Computes interpretation f ∧ d.size ≤ 19 * 2 ^ n := by
  obtain ⟨d, hd, hs⟩ := exists_sparseLookup Finset.univ f
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (n + 1) / 2 ≤ n by lia)
  exact ⟨d, fun _ => hd (by simp), by simp only [Finset.card_univ, BitString.card] at hs; lia⟩

/-- Optimize an endpoint tradeoff for an `n`-bit map with positive per-step cost `a`.
The direct full table gives the dense cap at every width. -/
theorem exists_circuit_of_endpoint_tradeoff {n a C : ℕ} (f : BitString n → BitString n)
    (ha : 0 < a) (tradeoff : ∀ L : ℕ, 0 < L → L ≤ 2 ^ n →
      ∃ d : Circuit signature n n, d.Computes interpretation f ∧
        d.size ≤ C * (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2))) :
    ∃ d : Circuit signature n n, d.Computes interpretation f ∧
      (d.size : ℝ) ≤ max 19 (5 * (C : ℝ)) *
        min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * a)) := by
  by_cases haN : a ≤ 2 ^ n
  · obtain ⟨L, hL, hLN, hopt⟩ := exists_endpointBudget_le ha haN
    obtain ⟨d, hd, hs⟩ := tradeoff L hL hLN
    refine ⟨d, hd, ?_⟩
    rw [min_eq_right ((Real.sqrt_le_left (by positivity)).mpr
      (sq ((2 : ℝ) ^ n) ▸ mul_le_mul_of_nonneg_left (by exact_mod_cast haN) (by positivity)))]
    have hs' : (d.size : ℝ) ≤ (C : ℝ) * (L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) : ℕ) := by
      exact_mod_cast hs
    nlinarith [le_max_right (19 : ℝ) (5 * (C : ℝ)), Real.sqrt_nonneg ((2 : ℝ) ^ n * a)]
  · obtain ⟨d, hd, hs⟩ := exists_denseLookup f
    refine ⟨d, hd, ?_⟩
    rw [min_eq_left (Real.le_sqrt_of_sq_le (sq ((2 : ℝ) ^ n) ▸
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_not_ge haN) (by positivity)))]
    exact (by exact_mod_cast hs : (d.size : ℝ) ≤ 19 * (2 : ℝ) ^ n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Balance the live-power tradeoff, retaining the additive cost of reading the time.
Above the dense threshold, replace the transition circuit by a full lookup before applying the
one-step tradeoff. -/
theorem exists_inputTime_of_endpoint_tradeoff {n : ℕ} (c : Circuit signature n n) (m C : ℕ)
    (tradeoff : ∀ (g : Circuit signature n n) (L : ℕ), 0 < L → L ≤ 2 ^ n →
      ∃ d : Circuit signature (n + m) n, d.Computes interpretation
        (inputTimeIterate (g.eval interpretation) m) ∧
        d.size ≤ C * (L * (g.size + (n + 1) ^ 2) + 2 ^ n / L + 2 ^ ((n + 1) / 2) +
          (n + 1) * (m + 1))) :
    ∃ d : Circuit signature (n + m) n,
      d.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      (d.size : ℝ) ≤ (32 * C) *
        (min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * (c.size + (n + 1) ^ 2 : ℕ))) + n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨Circuit.wiring signature Fin.elim0, fun _ => funext fun i => i.elim0,
      by simp only [Circuit.size_wiring, Nat.cast_zero]; positivity⟩
  let a := c.size + (n + 1) ^ 2
  have hnoise : (n + 1) * (m + 1) ≤ 2 * (n * m) + (n + 1) := by
    nlinarith [Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hn)]
  by_cases hsmall : a ≤ 2 ^ n
  · obtain ⟨L, hL, hLN, hbudget⟩ := exists_endpointBudget_le (by positivity) hsmall
    obtain ⟨d, hd, hs⟩ := tradeoff c L hL hLN
    refine ⟨d, hd, ?_⟩
    rw [min_eq_right ((Real.sqrt_le_left (by positivity)).mpr
      (sq ((2 : ℝ) ^ n) ▸ mul_le_mul_of_nonneg_left (by exact_mod_cast hsmall) (by positivity)))]
    nlinarith [Real.le_sqrt_of_sq_le (sq (a : ℝ) ▸ mul_le_mul_of_nonneg_right
        (show (a : ℝ) ≤ 2 ^ n by exact_mod_cast hsmall) (by positivity)),
      show ((n + 1) * (m + 1) : ℕ) ≤ (2 : ℝ) * (n * m) + a by
        exact_mod_cast hnoise.trans (Nat.add_le_add_left (by dsimp [a]; nlinarith) _),
      show (d.size : ℝ) ≤ (C : ℝ) * ((L * a + 2 ^ n / L + 2 ^ ((n + 1) / 2) : ℕ) +
          ((n + 1) * (m + 1) : ℕ)) by exact_mod_cast hs,
      Real.sqrt_nonneg ((2 : ℝ) ^ n * a), show (0 : ℝ) ≤ n * m by positivity,
      show (0 : ℝ) ≤ C by positivity]
  · obtain ⟨g, hg, hsize⟩ := exists_denseLookup (c.eval interpretation)
    obtain ⟨d, hd, hs⟩ := tradeoff g 1 (by decide) Nat.one_le_two_pow
    refine ⟨d, (funext hg : g.eval interpretation = _) ▸ hd, ?_⟩
    rw [min_eq_left (Real.le_sqrt_of_sq_le (sq ((2 : ℝ) ^ n) ▸
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_not_ge hsmall) (by positivity)))]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show (n + 1) / 2 ≤ n by lia)
    have hsquare : (n + 1) ^ 2 ≤ 3 * 2 ^ n := by
      clear * -
      induction n with
      | zero => decide
      | succ k ih =>
        rcases k with _ | _ | k <;> try decide
        have : (k + 1 + 1 + 1 + 1) ^ 2 ≤ 2 * (k + 1 + 1 + 1) ^ 2 := by
          ring_nf
          omega
        rw [pow_succ 2 (k + 1 + 1)]
        omega
    have := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    exact_mod_cast (hs.trans <| Nat.mul_le_mul_left C
      (show 1 * (g.size + (n + 1) ^ 2) + 2 ^ n / 1 + 2 ^ ((n + 1) / 2) +
          (n + 1) * (m + 1) ≤ 32 * (2 ^ n + n * m) by
        simp only [one_mul, Nat.div_one]; lia)).trans_eq (by ring)

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Square-root fixed powering by endpoint checkpoints -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Cslib.FunctionalGraph Cslib.Probability

/-- One quadratic-size rank circuit simultaneously gives a sparse set of endpoint checkpoints
for *all* orbits of `f`. Bit strings are compared in the scan's lexicographic order. -/
theorem exists_endpointRank {n : ℕ} (hn : n ≠ 0) (f : BitString n → BitString n)
    {L : ℕ} (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ (q : Circuit signature n n) (H : Finset (BitString n)),
      q.size ≤ n + 5 * (13 * n ^ 2 + 8 * n) ∧ H.card * L ≤ 512 * 2 ^ n ∧
        ∀ x, x ∈ H ↔ IsEndpointCheckpoint f (fun z => toLex (q.eval interpretation z)) L x := by
  classical
  let B := BinaryField.equivBits hn
  let order := (Fintype.orderIsoFinOfCardEq (Lex (BitString n)) (k := 2 ^ n)
    ((Fintype.card_congr (toLex : BitString n ≃ Lex (BitString n)).symm).trans BitString.card)).symm
  let e := B.toEquiv.trans (toLex.trans order.toEquiv)
  obtain ⟨coeff, hcount⟩ := (((isKWiseIndependentHash_polynomialHash (F := BinaryField n) 5).comp
    B.symm.injective).map_equiv e).exists_card_endpoint_min_le
    (fun x (j : Fin (L + 1)) => f^[j.val] x) hL hLN
  obtain ⟨q, hq, hs⟩ := exists_binaryFieldPolynomial_circuit hn coeff
  have hr x : e (polynomialHash coeff (B.symm x)) = order (toLex (q.eval interpretation x)) :=
    congrArg (fun y => order (toLex y)) (hq x).symm
  refine ⟨q, _, hs, BitString.card ▸ hcount, fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr, OrderIso.le_iff_le,
    Fin.val_zero, Function.iterate_zero_apply, Fin.val_last, IsEndpointCheckpoint]

/-- At window length `L`, the local walk costs `O(L * (s + n²))` gates and its one lookup costs
`O(2^n / L + 2^⌈n/2⌉)` gates. -/
theorem fixed_power_endpoint_tradeoff {n : ℕ} (c : Circuit signature n n) (T L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature n n, out.Computes interpretation (c.eval interpretation)^[T] ∧
      out.size ≤ 1600 * (L * (c.size + (n + 1) ^ 2) + 2 ^ n / L + 2 ^ ((n + 1) / 2)) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨out, hc, hs⟩ := exists_sparseLookup Finset.univ (c.eval interpretation)^[T]
    exact ⟨out, fun x => hc (Finset.mem_univ x), by simp at hs; lia⟩
  obtain ⟨q, H, hq, hsize, hH⟩ := exists_endpointRank hn (c.eval interpretation) hL hLN
  obtain ⟨p, hp, hpSize⟩ := exists_sparseLookup H (c.eval interpretation)^[T - 2 * L]
  obtain ⟨out, ho, hout⟩ := fixed_power_of_ranked_checkpoints c q p Set.univ H T L hL
    (fun _ _ hi i hm => (hH _).mpr (isEndpointCheckpoint_of_min _ _ hi i hm)) hp
  refine ⟨out, (out.computesOn_univ_iff _ _).mp ho, hout.trans ?_⟩
  have hcard : H.card ≤ 512 * (2 ^ n / L + 1) := Nat.le_of_lt <|
    Nat.lt_of_mul_lt_mul_right (a := L) (by nlinarith [Nat.lt_mul_div_succ (2 ^ n) hL])
  nlinarith [Nat.mul_le_mul_left L (show 2 * (3 * c.size + q.size + 16 * n + 18 * n + 3) ≤
    160 * (c.size + (n + 1) ^ 2) by nlinarith), Nat.one_le_two_pow (n := (n + 1) / 2)]

/-- Every fixed power of an arbitrary `n`-bit transition circuit has size at most
`8000 * min (2^n) (√(2^n * (s + (n+1)^2)))`, independently of the exponent. -/
theorem fixed_power_endpoint {n : ℕ} (c : Circuit signature n n) (T : ℕ) :
    ∃ out : Circuit signature n n, out.Computes interpretation (c.eval interpretation)^[T] ∧
      (out.size : ℝ) ≤ 8000 * min ((2 : ℝ) ^ n)
        (Real.sqrt ((2 : ℝ) ^ n * (c.size + (n + 1) ^ 2 : ℕ))) := by
  convert exists_circuit_of_endpoint_tradeoff ((c.eval interpretation)^[T])
    (show 0 < c.size + (n + 1) ^ 2 by positivity) (fixed_power_endpoint_tradeoff c T) using 4
  norm_num

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Input-time queries with a short prefix or short return -/

section

namespace Cslib.Circuits.Boolean.Iteration

open Function FunctionalGraph

variable {a n m w K : ℕ}

/-- The prefix answers this input-time query directly or contains a full return from time `K`. -/
@[expose]
def LiveShortReady (f : BitString n → BitString n) (K : ℕ) (x : BitString n) (t : ℕ) : Prop :=
  t < K ∨ ∃ j : Fin K, f^[j.val + 1] (f^[K] x) = f^[K] x

/-- If the short-query branch is unavailable, the orbit has a simple prefix of length `K`. -/
theorem injective_of_not_liveShortReady {f : BitString n → BitString n} {x : BitString n}
    {t : ℕ} (h : ¬ LiveShortReady f K x t) :
    Function.Injective (fun j : Fin K => f^[j.val] x) :=
  injective_of_no_return_period f x (fun e => h (.inr e))

private theorem shortLength_of_return (f : BitString n → BitString n) (z : BitString n)
    (hKw : K < 2 ^ w) (hr : ∃ j : Fin K, f^[j.val + 1] z = z) :
    let p := (shortLength (w := w) f K z).toNat
    0 < p ∧ p ≤ K ∧ f^[p] z = z := by
  obtain ⟨j, hj⟩ := hr
  have hp := mk_mem_periodicPts (Nat.succ_pos j.val) (show IsPeriodicPt f _ z from hj)
  have hm := cycleLength_eq_minimalPeriod_of_mem_periodicPts f hp
  have hK : cycleLength f z ≤ K :=
    hm ▸ (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos j.val) hj).trans j.isLt
  simp only [shortLength_eq f K hp hK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hK.trans_lt hKw)]
  exact ⟨cycleLength_pos f z, hK, hm ▸ isPeriodicPt_minimalPeriod f z⟩

private theorem shortLength_of_no_return (f : BitString n → BitString n) (z : BitString n)
    (hr : ¬ ∃ j : Fin K, f^[j.val + 1] z = z) : shortLength (w := w) f K z = 0 := by
  have hz (i : Fin (K + 1)) : decide (0 < i.rev.val ∧ f^[i.rev.val] z = z) = false :=
    decide_eq_false fun ⟨hp, he⟩ =>
      let ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      hr ⟨⟨j, by omega⟩, hj ▸ he⟩
  unfold shortLength firstIndex chooseFirst
  rw [chooseRecord_of_forall_eq_false _ _ _ hz,
    show (fun _ : Fin w => false) = fun i => (0 : BitVec w).getLsbD i.val from
      funext fun _ => BitVec.getLsbD_zero.symm, BitString.equivBitVec_getLsbD]

private theorem synthesis_time_lt (s : Set (BooleanFunction a)) (bits : BitString a → BitString m)
    (hb : wires bits ⊆ s) (hc : ∀ b : Bool, (fun _ : BitString a => b) ∈ s) (K : ℕ) :
    Synthesis interpretation s {fun x => decide ((BitString.equivBitVec (bits x)).toNat < K)}
      (5 * m + 2) := by
  by_cases hk : K < 2 ^ m
  · simpa only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] using
      Synthesis.word_ult (s := s) (fun x => BitString.equivBitVec (bits x))
        (fun _ => BitVec.ofNat m K)
        (fun i => by simpa only [BitString.getLsbD_equivBitVec] using hb ⟨i, rfl⟩) (fun _ => hc _)
  · have h (x : BitString a) : (BitString.equivBitVec (bits x)).toNat < K :=
      (BitString.equivBitVec (bits x)).isLt.trans_le (le_of_not_gt hk)
    simpa only [h, decide_true] using
      (Synthesis.of_mem (I := interpretation) (hc true)).mono Set.Subset.rfl Set.Subset.rfl
        (Nat.zero_le _)

private theorem liveShortReady_iff (f : BitString n → BitString n) (x : BitString n) (t : ℕ)
    (hKw : K < 2 ^ w) :
    (decide (t < K) || !decide (shortLength (w := w) f K (f^[K] x) = 0)) = true ↔
      LiveShortReady f K x t := by
  simp only [LiveShortReady, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  by_cases hr : ∃ j : Fin K, f^[j.val + 1] (f^[K] x) = f^[K] x
  · exact ⟨fun _ => .inr hr, fun _ => .inr fun h => by
      simpa [h] using (shortLength_of_return f _ hKw hr).1⟩
  · simp only [shortLength_of_no_return f _ hr, not_true_eq_false, or_false, hr]

private theorem liveShortValue (f : BitString n → BitString n) (x : BitString n)
    (bits : BitString m) (hK : 0 < K) (hw : 2 * K ≤ 2 ^ w)
    (hready : LiveShortReady f K x (BitString.equivBitVec bits).toNat) :
    let d := shortLength (w := w) f K (f^[K] x)
    let index := periodicTimeIndex K d bits (decide ((BitString.equivBitVec bits).toNat < K))
    selectBits index (fun j : Fin (2 * K) => f^[j.val] x) =
      f^[(BitString.equivBitVec bits).toNat] x := by
  intro d index
  have hKw : K < 2 ^ w := by lia
  by_cases ht : (BitString.equivBitVec bits).toNat < K
  · have he : index.toNat = (BitString.equivBitVec bits).toNat := by
      simp [index, periodicTimeIndex, ht, Nat.mod_eq_of_lt (ht.trans hKw)]
    rw [selectBits_of_toNat_lt _ _ (by lia)]
    exact congrArg (f^[·] x) he
  · obtain ⟨hp, hpK, hret⟩ := shortLength_of_return f _ hKw (hready.resolve_left ht)
    have he : index.toNat = K + ((BitString.equivBitVec bits).toNat - K) % d.toNat := by
      simpa only [index, decide_eq_false ht] using
        toNat_periodicTimeIndex_long K d bits (le_of_not_gt ht) hp (by lia) (by lia)
    have := Nat.mod_lt ((BitString.equivBitVec bits).toNat - K) hp
    rw [selectBits_of_toNat_lt _ _ (by lia)]
    change f^[index.toNat] x = f^[(BitString.equivBitVec bits).toNat] x
    rw [he, Nat.add_comm K, iterate_add_apply, IsPeriodicPt.iterate_mod_apply hret,
      ← iterate_add_apply, Nat.sub_add_cancel (le_of_not_gt ht)]

/-- A joint circuit returns a ready bit followed by `n` state bits. Whenever the time is below
`K` or the orbit returns from its `K`-th state within `K` steps, the state bits give the input-time
iterate. The scan advances the circuit exactly `2 * K` times, and the cost of reading the
`m`-bit input time is additive. -/
theorem live_short_circuit (c : Circuit signature n n) (m K : ℕ) (hK : 0 < K)
    (hKn : K ≤ 2 * 2 ^ n) :
    ∃ out : Circuit signature (n + m) (1 + n),
      (∀ y : BitString (n + m),
        let x := fun i : Fin n => y (Fin.castAdd m i)
        let t := (BitString.equivBitVec (fun j : Fin m => y (Fin.natAdd n j))).toNat
        ((out.eval interpretation y (Fin.castAdd n 0) = true) ↔
          LiveShortReady (c.eval interpretation) K x t) ∧
        (LiveShortReady (c.eval interpretation) K x t →
          (fun i => out.eval interpretation y (Fin.natAdd 1 i)) =
            inputTimeIterate (c.eval interpretation) m y)) ∧
      out.size ≤ 2 * K * c.size + 1200 * (K + 1) * (n + 1) ^ 2 + 100 * (m + 1) * (n + 1) := by
  let f := c.eval interpretation
  let x (y : BitString (n + m)) (i : Fin n) := y (Fin.castAdd m i)
  let bits (y : BitString (n + m)) (i : Fin m) := y (Fin.natAdd n i)
  let period y := shortLength (w := n + 2) f K (f^[K] (x y))
  let short y := decide ((BitString.equivBitVec (bits y)).toNat < K)
  let packed y := Fin.append (fun _ : Fin 1 => short y || !decide (period y = 0))
    (selectBits (periodicTimeIndex K (period y) (bits y) (short y))
      (fun j : Fin (2 * K) => f^[j.val] (x y)))
  let s₁ := inputs (n + m) ∪ (({fun _ => false} ∪ {fun _ => true}) ∪
    Synthesis.stages (fun j => wires fun y => f^[j] (x y)) (2 * K))
  let s₂ := s₁ ∪ (wordWires period ∪ {short})
  have hc (v : Bool) : (fun _ : BitString (n + m) => v) ∈ s₁ :=
    Or.inr (Or.inl (by cases v <;> [exact Or.inl rfl; exact Or.inr rfl]))
  have hs (j : ℕ) (hj : j ≤ 2 * K) (i : Fin n) : (fun y => f^[j] (x y) i) ∈ s₁ :=
    Or.inr (Or.inr (Synthesis.subset_stages _ hj ⟨i, rfl⟩))
  obtain ⟨out, he, hsize⟩ :=
    (((((Synthesis.const false (s := inputs (n + m))).union (Synthesis.const true)).comp
        (Synthesis.orbit c x (fun i => Or.inl ⟨Fin.castAdd m i, rfl⟩) (2 * K))).trans <|
      ((synthesis_shortLength (w := n + 2) s₁ f (fun y => f^[K] (x y)) K
          (fun j i => by
            simpa only [← iterate_add_apply] using hs (j.val + K) (by omega) i) hc).union
        (synthesis_time_lt s₁ bits
          (fun _ ⟨i, h⟩ => h ▸ Or.inl ⟨Fin.natAdd n i, rfl⟩) hc K)).trans <|
      ((Synthesis.word_eq_const (s := s₂) period (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) 0).trans
        ((Synthesis.of_mem (Or.inr rfl)).not.trans
          ((Synthesis.of_mem (Or.inl (Or.inl (Or.inr (Or.inr rfl))))).or
            (Synthesis.of_mem (Or.inr rfl))))).union
      ((synthesis_periodicTimeIndex s₂ K period bits short (fun _ h => Or.inr (Or.inl h))
          (fun j => Or.inl (Or.inl ⟨Fin.natAdd n j, rfl⟩)) (fun v => Or.inl (hc v))
          (Or.inr (Or.inr rfl))).trans
        (Synthesis.selectBits (fun y => periodicTimeIndex K (period y) (bits y) (short y))
          (fun (j : Fin (2 * K)) y => f^[j.val] (x y))
          (fun i => Or.inr ⟨i, rfl⟩) fun j i => Or.inl (Or.inl (hs j.val j.isLt.le i))))).mono
      Set.Subset.rfl
      (fun _ ⟨i, h⟩ => h ▸ Fin.addCases (fun _ => Or.inl (funext fun _ => by simp [packed]))
        (fun j => Or.inr ⟨j, funext fun _ => by simp [packed]⟩) i)
      (by
        ring_nf
        lia) : Synthesis interpretation (inputs (n + m)) (wires packed)
        (2 * K * c.size + 1200 * (K + 1) * (n + 1) ^ 2 +
          100 * (m + 1) * (n + 1))).exists_circuit_outputs
  have hw : 2 * K ≤ 2 ^ (n + 2) := by
    rw [pow_add]
    omega
  refine ⟨out, fun y => ?_, hsize⟩
  simp only [he y, packed, Fin.append_left, Fin.append_right]
  exact ⟨liveShortReady_iff (w := n + 2) f (x y) _ (by lia), liveShortValue f (x y) (bits y) hK hw⟩

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Cyclic targets from hardwired checkpoints -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph Function

attribute [local instance] lexOrder

variable {a n : ℕ}

private theorem exists_markerPayload (f : BitString n → BitString n)
    (rows : Finset (BitString n × ℕ)) (hrows : ∀ row ∈ rows, row.2 < 2 ^ n)
    (B : ℕ) (s : Set (BooleanFunction a)) (rep : BitString a → BitString n)
    (address : BitString a → BitVec n) (hr : wires rep ⊆ s) (ha : wordWires address ⊆ s) :
    ∃ value : BitString a → BitString n,
      Synthesis interpretation s (wires value) (5 * rows.card + 24 * 2 ^ ((n + 1) / 2)) ∧
      ∀ x z j, (z, j) ∈ rows → rep x = z → (address x).toNat = j →
        value x = f^[j * B] z := by
  classical
  let e := Fintype.equivFin ↥rows
  let row i := (e.symm i).val
  let marked i : BooleanFunction a := fun x =>
    decide ((row i).1 = rep x) &&
      decide (BitString.equivBitVec.symm (BitVec.ofNat n (row i).2) =
        BitString.equivBitVec.symm (address x))
  refine ⟨fun x bit => decide (∃ i, marked i x = true ∧ f^[(row i).2 * B] (row i).1 bit = true),
    ((((synthesis_tableMatches s rep hr fun i => (row i).1).union
        (synthesis_tableMatches s (fun x => BitString.equivBitVec.symm (address x)) ha
          fun i => BitString.equivBitVec.symm (BitVec.ofNat n (row i).2))).trans
      (Synthesis.family (I := interpretation) marked (fun _ => 1) fun j =>
        (Synthesis.of_mem (Or.inr (Or.inl ⟨j, rfl⟩))).and
          (Synthesis.of_mem (Or.inr (Or.inr ⟨j, rfl⟩))))).trans
      (synthesis_tablePayload _ marked (fun j => Or.inr ⟨j, rfl⟩) fun i =>
        f^[(row i).2 * B] (row i).1)).mono Set.Subset.rfl Set.Subset.rfl
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
        smul_eq_mul]; omega),
    fun x z j hrow hrep haddr => funext fun bit => ?_⟩
  have hmatch (i) : marked i x = true ↔ row i = (z, j) := by
    simp only [marked, Bool.and_eq_true, decide_eq_true_eq, hrep, Prod.ext_iff,
      BitString.equivBitVec.symm.apply_eq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hrows (row i) (e.symm i).property), haddr]
  have hi : row (e ⟨(z, j), hrow⟩) = (z, j) := congrArg Subtype.val (e.symm_apply_apply _)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, hmatch]
  exact ⟨fun ⟨_, hi, hb⟩ => by simpa [hi] using hb, fun hb => ⟨_, hi, by simpa [hi] using hb⟩⟩

/-- Select a cycle marker by its representative and the high bits of the phase, then advance
by the value of the low `b` bits. -/
private theorem exists_cycleBlockQuery (c : Circuit signature n n)
    (H : Finset (BitString n)) (b : ℕ) (s : Set (BooleanFunction a))
    (rep : BitString a → BitString n) (target : BitString a → BitVec (n + 3))
    (hr : wires rep ⊆ s) (ht : wordWires target ⊆ s) (hz : (fun _ => false) ∈ s) :
    ∃ value : BitString a → BitString n,
      Synthesis interpretation s (wires value)
        (5 * (H.card + 2 ^ n / 2 ^ b) + 24 * 2 ^ ((n + 1) / 2) +
          2 ^ b * c.size + n * (2 ^ b * (2 * b + 3) + 1)) ∧
      ∀ x, ∀ h ∈ H, rep x = canonicalCycle (c.eval interpretation) h →
        (target x).toNat < cycleLength (c.eval interpretation) h →
        value x = (c.eval interpretation)^[(target x).toNat] (rep x) := by
  classical
  obtain ⟨rows, hcount, hbound, hcover⟩ :=
    exists_cycleBlocks (c.eval interpretation) H (2 ^ b) (Nat.two_pow_pos _)
  simp only [BitString.card] at hcount hbound
  obtain ⟨start, hs, hstart⟩ := exists_markerPayload (c.eval interpretation) rows hbound (2 ^ b) s
    rep (fun x => (target x >>> b).setWidth n) hr
    (wordWires_setWidth_subset (wordWires_ushiftRight_subset ht hz) hz)
  refine ⟨fun x => selectBits ((target x).setWidth b)
      (fun j : Fin (2 ^ b) => (c.eval interpretation)^[j.val] (start x)),
    (hs.trans ((Synthesis.orbit c start (fun i => Or.inr ⟨i, rfl⟩) (2 ^ b)).trans
      (Synthesis.selectBits (fun x => (target x).setWidth b)
        (fun (j : Fin (2 ^ b)) x => (c.eval interpretation)^[j.val] (start x))
        (fun i => Or.inl (Or.inl (wordWires_setWidth_subset ht hz ⟨i, rfl⟩)))
        fun j i => Or.inr (Synthesis.subset_stages _ j.isLt.le ⟨i, rfl⟩)))).mono
      Set.Subset.rfl Set.Subset.rfl (by lia), fun x h hh hrep hp => ?_⟩
  simp only [selectBits_of_toNat_lt _ _ ((target x).setWidth b).isLt,
    hstart x (canonicalCycle (c.eval interpretation) h) ((target x).toNat / 2 ^ b)
      (hcover h hh _ hp) hrep
      (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt
          (hp.trans_le (cycleLength_le_two_pow (c.eval interpretation) h)))]),
    ← hrep, ← iterate_add_apply, BitVec.toNat_setWidth, Nat.mul_comm ((target x).toNat / 2 ^ b),
    Nat.mod_add_div]

/-- A live exponent at a named checkpoint, once its trajectory is cyclic. Input coordinates
are the checkpoint followed by `w` low-bit-first time bits. Reading its canonical cycle label,
a streaming remainder, one sampled cycle marker, and the short final walk are all charged. -/
theorem exists_checkpointCyclePower {n : ℕ} (c : Circuit signature n n)
    (H : Finset (BitString n)) (w L : ℕ) (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ d : Circuit signature (n + w) n,
      (∀ h ∈ H, ∀ u : BitVec w, transientDepth (c.eval interpretation) h ≤ u.toNat →
        d.eval interpretation (Fin.append h (BitString.equivBitVec.symm u)) =
          (c.eval interpretation)^[u.toNat] h) ∧
      d.size ≤ 2000 * (H.card + 2 ^ n / L + 2 ^ ((n + 1) / 2) +
        L * (c.size + (n + 1) ^ 2) + (n + 1) * (w + 1)) := by
  classical
  let f := c.eval interpretation
  let key (x : BitString (n + w)) := x ∘ Fin.castAdd w
  have hk : wires key ⊆ inputs (n + w) := fun _ ⟨i, h⟩ => h ▸ ⟨Fin.castAdd w i, rfl⟩
  obtain ⟨rep, hr, hr_spec⟩ :=
    exists_synthesis_sparseLookup H (canonicalCycle f) (inputs (n + w)) key hk
  obtain ⟨phaseBits, hp, hp_spec⟩ := exists_synthesis_sparseLookup H
    (fun y => BitString.equivBitVec.symm (BitVec.ofNat (n + 3) (phase f y))) (inputs (n + w)) key hk
  obtain ⟨lengthBits, hl, hl_spec⟩ := exists_synthesis_sparseLookup H
    (fun y => BitString.equivBitVec.symm (BitVec.ofNat (n + 3) (cycleLength f y)))
    (inputs (n + w)) key hk
  let phi x := BitString.equivBitVec (phaseBits x)
  let ell x := BitString.equivBitVec (lengthBits x)
  let s₁ := inputs (n + w) ∪ ((wires rep ∪ wires phaseBits ∪ wires lengthBits) ∪ {fun _ => false})
  have hell : wordWires ell ⊆ s₁ := fun _ ⟨i, h⟩ => h ▸ Or.inr (Or.inl (Or.inr ⟨i, by simp [ell]⟩))
  let rem x := streamRemainder (ell x) (x ∘ Fin.natAdd n)
  let target x := addResidue (ell x) (phi x) (rem x)
  obtain ⟨out, hout, hout_spec⟩ := exists_cycleBlockQuery c H (Nat.log 2 L)
    ((s₁ ∪ wordWires rem) ∪ wordWires target) rep target
    (fun _ hi => Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hi)))))) Set.subset_union_right
    (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
  obtain ⟨d, hd, hs⟩ :=
    ((((hr.union hp).union hl).union (Synthesis.const false)).trans <|
      (synthesis_streamRemainder s₁ ell (· ∘ Fin.natAdd n) (fun i => hell ⟨i, rfl⟩)
        (fun i => Or.inl ⟨Fin.natAdd n i, rfl⟩) (Or.inr (Or.inr rfl))).trans <|
      (synthesis_addResidue (s₁ ∪ wordWires rem) ell phi rem
        (hell.trans Set.subset_union_left)
        (Set.Subset.trans (fun _ ⟨i, h⟩ => h ▸ Or.inr (Or.inl (Or.inl (Or.inr ⟨i, by simp [phi]⟩))))
          Set.subset_union_left)
        Set.subset_union_right).trans hout).exists_circuit_outputs
  refine ⟨d, fun h hh u hcyc => ?_, hs.trans ?_⟩
  · let x := Fin.append h (BitString.equivBitVec.symm u)
    have hkey : key x = h := funext (Fin.append_left _ _)
    have hl' : (ell x).toNat = cycleLength f h := by
      simp only [ell, hl_spec x (hkey ▸ hh), hkey, Equiv.apply_symm_apply, toNat_ofNat_cycleLength]
    have hp' : (phi x).toNat = phase f h := by
      simp only [phi, hp_spec x (hkey ▸ hh), hkey, Equiv.apply_symm_apply, toNat_ofNat_phase]
    have hrem' : (rem x).toNat = u.toNat % cycleLength f h := by
      simpa only [rem, show x ∘ Fin.natAdd n = BitString.equivBitVec.symm u from
          funext (Fin.append_right _ _),
        Equiv.apply_symm_apply, hl'] using toNat_streamRemainder (ell x) (x ∘ Fin.natAdd n)
          (hl' ▸ cycleLength_pos f h) (by linarith [hl', cycleLength_le_two_pow f h, pow_add 2 n 3])
    have ht : (target x).toNat = (phase f h + u.toNat) % cycleLength f h := by
      rw [toNat_addResidue _ _ _ (by simpa only [hp', hl'] using phase_lt f h)
        (by simpa only [hrem', hl'] using Nat.mod_lt u.toNat (cycleLength_pos f h)),
        hp', hrem', hl', Nat.add_mod_mod]
    have hr' := (hr_spec x (hkey ▸ hh)).trans (congrArg (canonicalCycle f) hkey)
    exact (hd x).trans <| by
      simpa only [hout_spec x h hh hr' (ht ▸ Nat.mod_lt _ (cycleLength_pos f h)), hr', ht] using
        (iterate_eq_iterate_phase f h hcyc).symm
  · set lg := Nat.log 2 L
    have hB : 2 ^ lg ≤ L := Nat.pow_log_le_self _ hL.ne'
    have hbn : lg ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hB.trans hLN)
    grw [show 2 ^ ((n + 3 + 1) / 2) ≤ 4 * 2 ^ ((n + 1) / 2) by nat_log,
      show 2 ^ n / 2 ^ lg ≤ 2 * (2 ^ n / L + 1) from le_of_lt <|
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr <| (Nat.lt_mul_div_succ _ hL).trans_le
          ((Nat.mul_le_mul_right _ (by simpa only [lg, pow_succ, Nat.mul_comm] using
            (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le)).trans_eq (by ring)),
      show n * (2 ^ lg * (2 * lg + 3) + 1) ≤ n * (L * (2 * n + 3) + 1) by gcongr,
      Nat.mul_le_mul_right c.size hB]
    ring_nf
    lia

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Transient targets from a checkpoint forest -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {a b k M : ℕ}

private theorem synthesis_prefixThresholds (s : Set (BooleanFunction a))
    (v : BitString a → Fin k) (hv : ∀ j, (fun x => decide (v x = j)) ∈ s)
    (hz : (fun _ : BitString a => false) ∈ s) :
    Synthesis interpretation s (Set.range fun j : Fin k => fun x => decide (v x ≤ j)) k := by
  let q (t : ℕ) : Set (BooleanFunction a) := {fun x => decide ((v x).val < t)}
  refine (Synthesis.steps (I := interpretation) (s := s) q 1 k (by simpa [q] using hz)
    fun t ht => ((Synthesis.of_mem (Or.inr (Synthesis.subset_stages q le_rfl rfl)) :
        Synthesis interpretation (s ∪ Synthesis.stages q t) {fun x => decide ((v x).val < t)} 0).or
      (Synthesis.of_mem (Or.inl (hv ⟨t, ht⟩)))).congr_iff fun _ => by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]; lia).mono
    Set.Subset.rfl (fun _ ⟨j, hj⟩ => hj ▸ Synthesis.subset_stages q j.isLt
      (Set.mem_singleton_iff.mpr (funext fun _ => decide_eq_decide.mpr Nat.lt_succ_iff.symm)))
    (by simp)

private abbrev thresholdWires (v : BitString a → Fin k) : Set (BooleanFunction a) :=
  (Set.range fun j x => decide (v x ≤ j)) ∪
  (Set.range fun j x => decide (j ≤ v x)) ∪
  (Set.range fun j x => decide (v x = j))

private theorem synthesis_thresholdWires (s : Set (BooleanFunction a))
    (v : BitString a → Fin (2 ^ k)) (hv : wires (fun x => (BitString.equivFin k).symm (v x)) ⊆ s) :
    Synthesis interpretation s (thresholdWires v) (6 * 2 ^ k + 1) := by
  have he : Synthesis interpretation s (Set.range fun j x => decide (v x = j)) (4 * 2 ^ k - 3) :=
    (synthesis_mintermCircuit s (fun x => (BitString.equivFin k).symm (v x))
      fun i => hv ⟨i, rfl⟩).mono Set.Subset.rfl
      (fun _ ⟨j, hj⟩ => hj ▸ ⟨(BitString.equivFin k).symm j, funext fun _ => by simp⟩) le_rfl
  let src := s ∪ ({fun _ : BitString a => false} ∪ Set.range fun j x => decide (v x = j))
  refine (((Synthesis.const false).union he).comp
    ((synthesis_prefixThresholds src v (fun j => Or.inr (Or.inr ⟨j, rfl⟩))
        (Or.inr (Or.inl rfl))).union
      (synthesis_prefixThresholds src (fun x => (v x).rev)
        (fun j => by
          have : (fun x => decide (v x = j.rev)) ∈ src := Or.inr (Or.inr ⟨j.rev, rfl⟩)
          simpa only [Fin.rev_eq_iff] using this)
        (Or.inr (Or.inl rfl))))).mono Set.Subset.rfl ?_ (by lia)
  rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  exacts [Or.inr (Or.inl ⟨j, rfl⟩), Or.inr (Or.inr ⟨j.rev, funext fun _ => by simp⟩),
    Or.inl (Or.inr ⟨j, rfl⟩)]

private def lowPart (k : ℕ) (x : Fin (2 ^ b)) : Fin (2 ^ k) :=
  ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private def highPart (k : ℕ) (hk : k ≤ b) (x : Fin (2 ^ b)) : Fin (2 ^ (b - k)) :=
  ⟨x.val / 2 ^ k, by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add, Nat.sub_add_cancel hk]
    exact x.isLt⟩

private theorem le_split (k : ℕ) (hk : k ≤ b) (x y : Fin (2 ^ b)) :
    x ≤ y ↔ highPart k hk x ≤ highPart k hk y ∧
      (highPart k hk x = highPart k hk y → lowPart k x ≤ lowPart k y) := by
  simp only [Fin.le_def, Fin.ext_iff, highPart, lowPart]
  have hx := Nat.mod_add_div x.val (2 ^ k)
  have hy := Nat.mod_add_div y.val (2 ^ k)
  exact ⟨fun h => ⟨Nat.div_le_div_right h, fun he => by linarith [congrArg (2 ^ k * ·) he]⟩,
    fun ⟨h, he⟩ => h.lt_or_eq.elim
      (fun hlt => le_of_not_gt fun hn => hlt.not_ge (Nat.div_le_div_right hn.le))
      fun hq => by linarith [he hq, congrArg (2 ^ k * ·) hq]⟩

private theorem synthesis_splitTests (s : Set (BooleanFunction a)) (v : BitString a → Fin (2 ^ b))
    (hv : wires (fun x => (BitString.equivFin b).symm (v x)) ⊆ s)
    (c : Fin M → Fin (2 ^ b)) (reverse : Bool) :
    Synthesis interpretation s (Set.range fun j x => decide
      (if reverse then c j ≤ v x else v x ≤ c j))
      (6 * (2 ^ (b / 2) + 2 ^ (b - b / 2)) + 2 + 3 * M) := by
  let k := b / 2
  have hk : k ≤ b := Nat.div_le_self _ _
  let lo x := lowPart k (v x)
  let hi x := highPart k hk (v x)
  let src := s ∪ (thresholdWires lo ∪ thresholdWires hi)
  refine (((synthesis_thresholdWires s lo fun _ ⟨i, h⟩ => h ▸ by
      simpa only [lo, lowPart, BitString.equivFin_symm_apply, Nat.testBit_mod_two_pow,
        i.isLt, decide_true, Bool.true_and, Fin.val_castLE] using hv ⟨Fin.castLE hk i, rfl⟩).union
    (synthesis_thresholdWires s hi fun _ ⟨i, h⟩ => h ▸ by
      simpa only [hi, highPart, BitString.equivFin_symm_apply, Nat.testBit_div_two_pow]
        using hv ⟨⟨i.val + k, by have := i.isLt; lia⟩, rfl⟩)).trans
    (Synthesis.family (s := src) _ (fun _ => 3) fun j => ?_)).mono
    Set.Subset.rfl Set.Subset.rfl (by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul, k]; omega)
  let C := highPart k hk (c j)
  let D := lowPart k (c j)
  refine ((Synthesis.of_mem (I := interpretation) (s := src)
      (show (fun x => decide (if reverse then C ≤ hi x else hi x ≤ C)) ∈ src by
        cases reverse <;> simp [src, thresholdWires])).and <|
    (Synthesis.of_mem (Or.inr (Or.inr (Or.inr ⟨C, rfl⟩)))).not.or
      (Synthesis.of_mem (show (fun x => decide (if reverse then D ≤ lo x else lo x ≤ D)) ∈ src by
        cases reverse <;> simp [src, thresholdWires]))).congr_iff fun x => by
    cases reverse <;> simp only [le_split k hk, Bool.false_eq_true, ite_false, ite_true,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] <;> grind

private def beforeFlag (flags : Fin M → Bool) (t : ℕ) : Bool :=
  decide (∃ i : Fin M, i.val < t ∧ flags i = true)

private def firstFlag (flags : Fin M → Bool) (j : Fin M) : Bool :=
  flags j && !beforeFlag flags j.val

private theorem firstFlag_spec (flags : Fin M → Bool) (h : ∃ j, flags j = true) :
    ∃ j, flags j = true ∧ ∀ i, firstFlag flags i = true ↔ i = j := by
  classical
  let hits := Finset.univ.filter fun j => flags j = true
  have hh : hits.Nonempty := by simpa [hits, Finset.Nonempty] using h
  refine ⟨hits.min' hh, (Finset.mem_filter.mp (hits.min'_mem hh)).2, fun i => ?_⟩
  have hm {i} (hi : flags i = true) : hits.min' hh ≤ i :=
    hits.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  simp only [firstFlag, beforeFlag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun ⟨hi, hnone⟩ => le_antisymm (le_of_not_gt fun hlt =>
      hnone ⟨hits.min' hh, hlt, (Finset.mem_filter.mp (hits.min'_mem hh)).2⟩) (hm hi),
    fun h => h ▸ ⟨(Finset.mem_filter.mp (hits.min'_mem hh)).2,
      fun ⟨_, hil, hi⟩ => (hm hi).not_gt hil⟩⟩

private theorem synthesis_firstFlag (s : Set (BooleanFunction a))
    (flags : BitString a → Fin M → Bool) (hf : ∀ j, (fun x => flags x j) ∈ s) :
    Synthesis interpretation s (Set.range fun j x => firstFlag (flags x) j) (1 + 3 * M) := by
  let q (t : ℕ) : Set (BooleanFunction a) := {fun x => beforeFlag (flags x) t}
  refine ((Synthesis.const false).trans <|
    (Synthesis.steps (I := interpretation) (s := s ∪ {fun _ => false}) q 1 M
      (Set.singleton_subset_iff.mpr (Or.inr (by simp [beforeFlag]))) fun t ht =>
      ((Synthesis.of_mem (Or.inr (Synthesis.subset_stages q le_rfl rfl)) :
          Synthesis interpretation ((s ∪ {fun _ => false}) ∪ Synthesis.stages q t)
            {fun x => beforeFlag (flags x) t} 0).or
        (Synthesis.of_mem (Or.inl (Or.inl (hf ⟨t, ht⟩))))).congr_iff fun x => by
          simp only [beforeFlag, Bool.or_eq_true, decide_eq_true_eq, Nat.lt_succ_iff,
            le_iff_lt_or_eq]
          exact ⟨fun h => h.elim (fun ⟨j, hj, he⟩ => ⟨j, .inl hj, he⟩) (⟨⟨t, ht⟩, .inr rfl, ·⟩),
            fun ⟨j, hj, he⟩ => hj.imp (⟨j, ·, he⟩) fun h =>
              (Fin.ext (Eq.symm h) : (⟨t, ht⟩ : Fin M) = j) ▸ he⟩).trans <|
    Synthesis.family (fun j x => firstFlag (flags x) j) (fun _ => 2) fun j =>
      (Synthesis.of_mem (Or.inl (Or.inl (hf j)))).and
        (Synthesis.of_mem (Or.inr (Synthesis.subset_stages q j.isLt.le rfl))).not).mono
    Set.Subset.rfl Set.Subset.rfl (by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]; lia)

private def windowFlags (q target : Fin (2 ^ b)) (lo hi floor height : Fin M → Fin (2 ^ b))
    (j : Fin M) : Bool := decide (lo j ≤ q ∧ q ≤ hi j ∧ floor j ≤ target ∧ target ≤ height j)

private theorem synthesis_windowFlags (s : Set (BooleanFunction a))
    (v d : BitString a → Fin (2 ^ b)) (lo hi floor height : Fin M → Fin (2 ^ b))
    (hv : wires (fun x => (BitString.equivFin b).symm (v x)) ⊆ s)
    (hd : wires (fun x => (BitString.equivFin b).symm (d x)) ⊆ s) :
    Synthesis interpretation s (Set.range fun j x => windowFlags (v x) (d x) lo hi floor height j)
      (15 * M + 48 * 2 ^ ((b + 1) / 2) + 8) := by
  refine ((((synthesis_splitTests s v hv lo true).union
      (synthesis_splitTests s v hv hi false)).union
    ((synthesis_splitTests s d hd floor true).union
      (synthesis_splitTests s d hd height false))).trans
    (Synthesis.family _ (fun _ => 3) fun j =>
      ((Synthesis.of_mem (Or.inr (Or.inl (Or.inl ⟨j, rfl⟩)))).and <|
        (Synthesis.of_mem (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))).and <|
        (Synthesis.of_mem (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))).and
        (Synthesis.of_mem (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))).congr_iff
        (by simp [windowFlags]))).mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  nat_log

private def chosenWord (flags : Fin M → Bool) (rows : Fin M → BitString b) : BitString b :=
  fun bit => decide (∃ j, firstFlag flags j = true ∧ rows j bit = true)

private theorem chosenWord_eq (flags : Fin M → Bool) (j : Fin M)
    (huniq : ∀ i, firstFlag flags i = true ↔ i = j) (rows : Fin M → BitString b) :
    chosenWord flags rows = rows j :=
  funext fun bit => by simp [chosenWord, huniq]

attribute [local instance] lexOrder

private noncomputable def depthCode (f : BitString b → BitString b)
    (x : BitString b) : Fin (2 ^ b) :=
  ⟨transientDepth f x, by simpa using transientDepth_lt_card f x⟩

private noncomputable def rankCode (f : BitString b → BitString b)
    (x : BitString b) : Fin (2 ^ b) :=
  ⟨(forestRank f x).val, by simpa using (forestRank f x).isLt⟩

private noncomputable def upperCode (f : BitString b → BitString b)
    (x : BitString b) : Fin (2 ^ b) :=
  ⟨(forestUpper f x).val, by simpa using (forestUpper f x).isLt⟩

private def bitCode (i : Fin (2 ^ b)) : BitString b := (BitString.equivFin b).symm i

private theorem code_toNat (i : Fin (2 ^ b)) :
    (BitString.equivBitVec (bitCode i)).toNat = i.val := by
  rw [BitString.toNat_equivBitVec_eq_equivFin, bitCode, Equiv.apply_symm_apply]

private def shortWalk (f : BitString b → BitString b) (K : ℕ) (start : BitString b)
    (height target : BitString b) : BitString b :=
  selectBits (BitString.equivBitVec height - BitString.equivBitVec target)
    fun j : Fin (K + 1) => f^[j.val] start

private theorem shortWalk_spec (f : BitString b → BitString b) (K : ℕ) (start : BitString b)
    (height target : Fin (2 ^ b)) (h : target ≤ height) (hs : height.val - target.val ≤ K) :
    shortWalk f K start (bitCode height) (bitCode target) = f^[height.val - target.val] start := by
  have hd : (BitString.equivBitVec (bitCode height) - BitString.equivBitVec (bitCode target)).toNat
      = height.val - target.val := by
    rw [BitVec.toNat_sub_of_le (by simpa only [BitVec.le_def, code_toNat] using Fin.le_def.mp h),
      code_toNat, code_toNat]
  rw [shortWalk, selectBits_of_toNat_lt _ _ (by rw [hd]; omega)]
  simp only [hd]

private theorem synthesis_shortWalk (s : Set (BooleanFunction a)) (c : Circuit signature b b)
    (K : ℕ) (start height target : BitString a → BitString b) (hx : wires start ⊆ s)
    (hh : wires height ⊆ s) (ht : wires target ⊆ s) :
    Synthesis interpretation s (wires fun x => shortWalk (c.eval interpretation) K (start x)
      (height x) (target x)) (K * c.size + (13 * b + 1) + b * ((K + 1) * (2 * b + 3) + 1)) :=
  ((Synthesis.orbit c start (fun i => hx ⟨i, rfl⟩) K).union
    (Synthesis.word_sub (fun x => BitString.equivBitVec (height x))
      (fun x => BitString.equivBitVec (target x))
      (fun i => by simpa only [BitString.getLsbD_equivBitVec] using hh ⟨i, rfl⟩)
      (fun i => by simpa only [BitString.getLsbD_equivBitVec] using ht ⟨i, rfl⟩))).trans <|
    Synthesis.selectBits
      (fun x => BitString.equivBitVec (height x) - BitString.equivBitVec (target x))
      (fun (j : Fin (K + 1)) x => (c.eval interpretation)^[j.val] (start x))
      (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
      (fun j bit => Or.inr (Or.inl
        (Synthesis.subset_stages _ (Nat.le_of_lt_succ j.isLt) ⟨bit, rfl⟩)))

private theorem transient_from_labels (s : Set (BooleanFunction a)) (c : Circuit signature b b)
    (K : ℕ) (marks : Fin M → BitString b) (start : BitString a → BitString b)
    (v target : BitString a → Fin (2 ^ b)) (hv : wires (fun x => bitCode (v x)) ⊆ s)
    (ht : wires (fun x => bitCode (target x)) ⊆ s) :
    ∃ output : BitString a → BitString b, (Synthesis interpretation s (wires output)
      (22 * M + 64 * 2 ^ ((b + 1) / 2) + 9 +
        (K * c.size + (13 * b + 1) + b * ((K + 1) * (2 * b + 3) + 1)))) ∧
      ∀ x t, v x = rankCode (c.eval interpretation) (start x) →
      (target x).val = transientDepth (c.eval interpretation) (start x) - t →
      t < transientDepth (c.eval interpretation) (start x) →
      (∃ i, (∃ j ≤ transientDepth (c.eval interpretation) (start x),
        (c.eval interpretation)^[j] (start x) = marks i) ∧
        (target x).val ≤ transientDepth (c.eval interpretation) (marks i) ∧
        transientDepth (c.eval interpretation) (marks i) ≤ (target x).val + K) →
      output x = (c.eval interpretation)^[t] (start x) := by
  let dep i := depthCode (c.eval interpretation) (marks i)
  let flags x := windowFlags (v x) (target x) (fun i => rankCode (c.eval interpretation) (marks i))
    (fun i => upperCode (c.eval interpretation) (marks i))
    (fun i => ⟨(dep i).val - K, lt_of_le_of_lt (Nat.sub_le _ _) (dep i).isLt⟩) dep
  refine ⟨fun x => shortWalk (c.eval interpretation) K (chosenWord (flags x) marks)
      (chosenWord (flags x) (fun i => bitCode (dep i))) (bitCode (target x)),
    ((synthesis_windowFlags s v target _ _ _ dep hv ht).trans
      ((synthesis_firstFlag _ flags fun j => Or.inr ⟨j, rfl⟩).trans
        (((synthesis_tablePayload _ _ (fun j => Or.inr ⟨j, rfl⟩) marks).union
          (synthesis_tablePayload _ _ (fun j => Or.inr ⟨j, rfl⟩) fun i => bitCode (dep i))).trans
          (synthesis_shortWalk _ c K (fun x => chosenWord (flags x) marks)
            (fun x => chosenWord (flags x) fun i => bitCode (dep i)) (fun x => bitCode (target x))
            (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
            (fun _ h => Or.inl (Or.inl (Or.inl (ht h)))))))).mono Set.Subset.rfl Set.Subset.rfl
      (by lia),
    fun x t hpre htarget ht' ⟨hit, hhit⟩ => ?_⟩
  have flag_iff (i : Fin M) : flags x i = true ↔
      (∃ j ≤ transientDepth (c.eval interpretation) (start x),
        (c.eval interpretation)^[j] (start x) = marks i) ∧
      (target x).val ≤ (dep i).val ∧ (dep i).val ≤ (target x).val + K := by
    simp only [flags, windowFlags, decide_eq_true_eq, hpre, Fin.le_def, dep, rankCode,
      upperCode, depthCode]
    rw [← and_assoc, ← Fin.le_def, ← Fin.le_def, forest_interval_spec]
    exact and_congr_right fun _ => by lia
  obtain ⟨i, hi, huniq⟩ := firstFlag_spec _ ⟨hit, (flag_iff hit).mpr hhit⟩
  obtain ⟨hanc, hlo, hhi⟩ := (flag_iff i).mp hi
  have hdepth : transientDepth (c.eval interpretation) ((c.eval interpretation)^[t] (start x)) =
      (target x).val := (transientDepth_iterate _ (start x) t).trans htarget.symm
  obtain ⟨hk, he⟩ := iterate_of_ancestor_depth_window (c.eval interpretation) ht'.le hanc
    (by rwa [hdepth]) (by rwa [hdepth])
  rw [hdepth] at hk he
  change shortWalk _ _ (chosenWord _ _) (chosenWord _ _) _ = _
  rwa [chosenWord_eq _ i huniq, chosenWord_eq _ i huniq, shortWalk_spec _ _ _ (dep i) _ hlo hk]

private theorem bitCode_toFin (v : BitVec b) (i : Fin b) : bitCode v.toFin i = v.getLsbD i.val := by
  simp only [bitCode, BitString.equivFin_symm_apply, BitVec.getLsbD]; rfl

/-- A live transient target from a marked starting state. The first output bit decides whether
the live time precedes the cycle. In that case the remaining outputs are the target state.
Two sparse lookups recover the starting depth and forest rank. Each marked ancestor is tested
against the target-depth window using shared half-word decoders. For a short query the start
itself is eligible. Walk at most `K` steps from the first matching ancestor. -/
theorem transient_window_circuit {n : ℕ} (c : Circuit signature n n) (H : Finset (BitString n))
    (K m : ℕ) (hcover : ∀ h ∈ H, ∀ u, K < u → u < transientDepth (c.eval interpretation) h →
      ∃ y ∈ H, (∃ j ≤ transientDepth (c.eval interpretation) h, (c.eval interpretation)^[j] h = y) ∧
      transientDepth (c.eval interpretation) h - u ≤ transientDepth (c.eval interpretation) y ∧
      transientDepth (c.eval interpretation) y ≤ transientDepth (c.eval interpretation) h - u + K) :
    ∃ out : Circuit signature (n + m) (n + 1),
      (∀ h ∈ H, ∀ t : BitString m, out.eval interpretation (Fin.append h t) 0 =
        decide ((BitString.equivBitVec t).toNat < transientDepth (c.eval interpretation) h)) ∧
      (∀ h ∈ H, ∀ t : BitString m,
        (BitString.equivBitVec t).toNat < transientDepth (c.eval interpretation) h →
        Fin.tail (out.eval interpretation (Fin.append h t)) =
          (c.eval interpretation)^[(BitString.equivBitVec t).toNat] h) ∧
      out.size ≤ 28 * H.card + 96 * 2 ^ ((n + 1) / 2) + K * c.size +
        n * ((K + 1) * (2 * n + 3) + 1) + 39 * n + 5 * m + 14 := by
  classical
  let f := c.eval interpretation
  let start (z : BitString (n + m)) := z ∘ Fin.castAdd m
  let time (z : BitString (n + m)) := BitString.equivBitVec (z ∘ Fin.natAdd n)
  obtain ⟨pre, hpre, hpreSize⟩ := exists_sparseLookup H fun x => bitCode (rankCode f x)
  obtain ⟨dep, hdep, hdepSize⟩ := exists_sparseLookup H fun x => bitCode (depthCode f x)
  let htWord z := BitString.equivBitVec (dep.eval interpretation (start z))
  let targetWord z := htWord z - (time z).setWidth n
  let flag z := ((time z).setWidth (n + m)).ult ((htWord z).setWidth (n + m))
  let equiv := (Fintype.equivFin ↥H).trans (finCongr (Fintype.card_coe H))
  let src := inputs (n + m) ∪ ({fun _ : BitString (n + m) => false} ∪
    (wires (fun z => pre.eval interpretation (start z)) ∪
      wires fun z => dep.eval interpretation (start z)))
  have htimes : wordWires time ⊆ src := fun _ ⟨i, h⟩ => h ▸ Or.inl ⟨Fin.natAdd n i, by simp [time]⟩
  have hheight : wordWires htWord ⊆ src :=
    fun _ ⟨i, h⟩ => h ▸ Or.inr (Or.inr (Or.inr ⟨i, by simp [htWord]⟩))
  obtain ⟨result, hr, hresult⟩ := transient_from_labels (src ∪ ({flag} ∪ wordWires targetWord)) c K
    (fun i => (equiv.symm i).val) start
    (fun z => BitString.equivFin n (pre.eval interpretation (start z)))
    (fun z => (targetWord z).toFin)
    (fun _ ⟨i, h⟩ =>
      h ▸ Or.inl (Or.inr (Or.inr (Or.inl ⟨i, by simp only [bitCode, Equiv.symm_apply_apply]⟩))))
    (fun _ ⟨i, h⟩ => h ▸ Or.inr (Or.inr ⟨i, by simp [bitCode_toFin]⟩))
  obtain ⟨out, heval, hs⟩ :=
    ((((Synthesis.const false (s := inputs (n + m))).union
        ((Synthesis.circuit (s := inputs (n + m)) pre (fun i z => start z i)
            fun i => ⟨Fin.castAdd m i, rfl⟩).union
          (Synthesis.circuit (s := inputs (n + m)) dep (fun i z => start z i)
            fun i => ⟨Fin.castAdd m i, rfl⟩))).trans
      (((Synthesis.word_ult (s := src) (fun z => (time z).setWidth (n + m))
          (fun z => (htWord z).setWidth (n + m))
          (fun i => wordWires_setWidth_subset htimes (Or.inr (Or.inl rfl)) ⟨i, rfl⟩)
          (fun i => wordWires_setWidth_subset hheight (Or.inr (Or.inl rfl)) ⟨i, rfl⟩)).union
        (Synthesis.word_sub (s := src) htWord (fun z => (time z).setWidth n)
          (fun i => hheight ⟨i, rfl⟩)
          (fun i =>
            wordWires_setWidth_subset htimes (Or.inr (Or.inl rfl)) ⟨i, rfl⟩))).comp hr)).mono
      Set.Subset.rfl
      (fun _ ⟨i, h⟩ => h ▸ Fin.cases (Or.inl (Or.inl rfl)) (fun i => Or.inr ⟨i, by simp⟩) i)
      (by lia) : Synthesis interpretation (inputs (n + m))
        (wires fun z => Fin.cons (flag z) (result z))
        (28 * H.card + 96 * 2 ^ ((n + 1) / 2) + K * c.size +
          n * ((K + 1) * (2 * n + 3) + 1) + 39 * n + 5 * m + 14)).exists_circuit_outputs
  have hStart h t : start (Fin.append h t) = h := funext (Fin.append_left _ _)
  refine ⟨out, fun h hh t => ?_, fun h hh t htrans => ?_, hs⟩
  · rw [heval]
    simp only [Fin.cons_zero, flag, time, htWord, Function.comp_def, Fin.append_right,
      hStart, hdep hh, BitVec.ult, BitVec.toNat_setWidth, code_toNat,
      Nat.mod_eq_of_lt ((BitString.equivBitVec t).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left m n))),
      Nat.mod_eq_of_lt ((depthCode f h).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n m)))]
    rfl
  · rw [heval]
    simp only [Fin.tail_cons]
    have htrunc := Nat.mod_eq_of_lt (htrans.trans (depthCode f h).isLt)
    have htarget :
        (targetWord (Fin.append h t)).toFin.val =
          transientDepth f h - (BitString.equivBitVec t).toNat := by
      simp only [BitVec.val_toFin, targetWord, time, htWord, Function.comp_def, Fin.append_right,
        hStart, hdep hh]
      rw [BitVec.toNat_sub_of_le (by simpa only [BitVec.le_def, code_toNat, BitVec.toNat_setWidth,
        htrunc, depthCode] using htrans.le)]
      simp only [code_toNat, BitVec.toNat_setWidth, htrunc, depthCode]
    conv_rhs => rw [← hStart h t]
    refine hresult (Fin.append h t) (BitString.equivBitVec t).toNat
      (by simp only [hStart, hpre hh, bitCode, Equiv.apply_symm_apply]; rfl)
      (by rwa [hStart]) (by rwa [hStart]) ?_
    obtain ⟨y, hy, ha, hl, hb⟩ :=
      if short : (BitString.equivBitVec t).toNat ≤ K then
        ⟨h, hh, ⟨0, Nat.zero_le _, rfl⟩, Nat.sub_le _ _, by lia⟩
      else hcover h hh _ (Nat.lt_of_not_ge short) htrans
    exact ⟨equiv ⟨y, hy⟩,
      by simpa only [Equiv.symm_apply_apply, hStart, htarget] using ⟨ha, hl, hb⟩⟩

end Cslib.Circuits.Boolean.Iteration

end

/-! ### Powers of a Boolean circuit with a binary input exponent -/

section

namespace Cslib.Circuits.Boolean.Iteration

open FunctionalGraph

variable {n m L : ℕ}

private theorem exists_endpointPrefix (c q : Circuit signature n n) (hL : 0 < L) :
    ∃ (out : Circuit signature n (n + n)) (delay : BitString n → ℕ),
      out.Computes interpretation (fun x => Fin.append ((c.eval interpretation)^[delay x] x)
        (fun j : Fin n => (BitVec.ofNat n (delay x)).getLsbD j.val)) ∧
      (∀ x, delay x < L ∧
        (Function.Injective (fun j : Fin (2 * L) => (c.eval interpretation)^[j.val] x) →
          IsEndpointCheckpoint (c.eval interpretation) (fun z => toLex (q.eval interpretation z))
            L ((c.eval interpretation)^[delay x] x))) ∧
      out.size ≤ 2 * L * (c.size + q.size + 24 * n + 2) + 2 := by
  let f := c.eval interpretation
  let first : Fin (2 * L) := ⟨0, by lia⟩
  let cut (i : Fin (2 * L)) := if i.val < L then i.val else i.val - L
  have hcut (i : Fin (2 * L)) : cut i < L := by grind [i.isLt]
  let flags x := leastRankFlag (fun i : Fin (2 * L) => q.eval interpretation (f^[i.val] x)) first
  let row (x : BitString n) (i : Fin (2 * L)) := Fin.append (f^[cut i] x)
    (fun j : Fin n => (BitVec.ofNat n (cut i)).getLsbD j.val)
  let src := (inputs n ∪ prefixWires f (2 * L) ∪ Set.range fun j x => flags x j) ∪
    ({fun _ => false} ∪ {fun _ => true} : Set (BooleanFunction n))
  have hrow (i : Fin (2 * L)) (j : Fin (n + n)) : (fun x => row x i j) ∈ src := by
    cases j using Fin.addCases <;> simp only [row, Fin.append_left, Fin.append_right]
    · exact Or.inl (Or.inl (Or.inr (prefix_mem f
        ((hcut i).le.trans (Nat.le_mul_of_pos_left L two_pos)) _)))
    · cases (BitVec.ofNat n (cut i)).getLsbD _ <;> simp [src]
  obtain ⟨out, hout, hs⟩ :=
    ((Synthesis.orbit (s := inputs n) c id (fun j => ⟨j, rfl⟩) (2 * L)).trans
      ((synthesis_leastRankFlag _ q (fun x (i : Fin (2 * L)) => f^[i.val] x) first
          fun i j => Or.inr (prefix_mem f i.isLt.le j)).trans
        (((Synthesis.const false).union (Synthesis.const true)).trans
          (synthesis_chooseRecord src flags row (fun x => row x first)
            (fun j => Or.inl (Or.inr ⟨j, rfl⟩)) hrow (hrow first))))).exists_circuit_outputs
  refine ⟨out, fun x => cut (chooseRecord (flags x) id first (2 * L)),
    fun x => (hout x).trans (chooseRecord_map (row x) (flags x) id first (2 * L)).symm,
    fun x => ⟨hcut _, fun hi => ?_⟩, hs.trans (le_of_eq (by ring))⟩
  obtain ⟨⟨j, hj⟩, hmin⟩ :=
    leastRankFlag_spec (fun i : Fin (2 * L) => q.eval interpretation (f^[i.val] x)) first
  obtain ⟨i, _, hflag, he⟩ := chooseRecord_spec (flags x) id first (2 * L) ⟨j, j.isLt, hj⟩
  exact (congrArg (fun k => IsEndpointCheckpoint f _ L (f^[cut k] x)) he).mpr
    (isEndpointCheckpoint_of_min f _ hi i (hmin i hflag))

/-- Feed the selected checkpoint and the unspent time to a circuit that answers queries
starting at a mark. Both operands of the subtraction are widened, so the time may have any
number of bits. -/
private theorem exists_shiftedQuery (c q : Circuit signature n n) (hL : 0 < L) (hLN : L ≤ 2 ^ n)
    (query : Circuit signature (n + (n + m)) n)
    (hq : ∀ h, IsEndpointCheckpoint (c.eval interpretation)
        (fun z => toLex (q.eval interpretation z)) L h → ∀ u : BitVec (n + m),
      query.eval interpretation (Fin.append h (BitString.equivBitVec.symm u)) =
        (c.eval interpretation)^[u.toNat] h) :
    ∃ out : Circuit signature (n + m) n,
      (∀ x (t : BitVec m), 2 * L ≤ t.toNat →
        Function.Injective (fun j : Fin (2 * L) => (c.eval interpretation)^[j.val] x) →
        out.eval interpretation (Fin.append x (BitString.equivBitVec.symm t)) =
          (c.eval interpretation)^[t.toNat] x) ∧
      out.size ≤ 2 * L * (c.size + q.size + 24 * n + 2) + query.size + 13 * (n + m) + 4 := by
  obtain ⟨scan, delay, hp, hd, hsize⟩ := exists_endpointPrefix c q hL
  let time (y : BitString (n + m)) := BitString.equivBitVec fun j : Fin m => y (Fin.natAdd n j)
  let raw (y : BitString (n + m)) := scan.eval interpretation (y ∘ Fin.castAdd m)
  let offset y := BitString.equivBitVec fun j : Fin n => raw y (Fin.natAdd n j)
  let remTime y := (time y).setWidth (n + m) - (offset y).setWidth (n + m)
  let src := (inputs (n + m) ∪ wires raw) ∪ {fun _ => false}
  obtain ⟨out, ho, hs⟩ :=
    ((Synthesis.circuit (s := inputs (n + m)) scan (fun j y => y (Fin.castAdd m j))
        fun j => ⟨_, rfl⟩).trans
      ((Synthesis.const false).trans
        ((Synthesis.word_sub (s := src) (fun y => (time y).setWidth (n + m))
            (fun y => (offset y).setWidth (n + m))
            (fun j => wordWires_setWidth_subset
              (fun _ ⟨i, h⟩ => h ▸ Or.inl (Or.inl ⟨Fin.natAdd n i, by simp [time]⟩))
              (Or.inr rfl) ⟨j, rfl⟩)
            (fun j => wordWires_setWidth_subset
              (fun _ ⟨i, h⟩ => h ▸ Or.inl (Or.inr ⟨Fin.natAdd n i, by simp [offset]⟩))
              (Or.inr rfl) ⟨j, rfl⟩)).trans
          (Synthesis.circuit query (fun i y => Fin.append (raw y ∘ Fin.castAdd n)
              (BitString.equivBitVec.symm (remTime y)) i) fun i => by
            cases i using Fin.addCases <;>
              simp only [Fin.append_left, Fin.append_right, BitString.equivBitVec_symm_apply,
                ← BitVec.getLsbD_eq_getElem]
            exacts [Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)), Or.inr ⟨_, rfl⟩])))).exists_circuit_outputs
  refine ⟨out, fun x t ht0 hinj => ?_, by lia⟩
  let y := Fin.append x (BitString.equivBitVec.symm t)
  have hraw : raw y = Fin.append ((c.eval interpretation)^[delay x] x)
      (fun j : Fin n => (BitVec.ofNat n (delay x)).getLsbD j.val) :=
    (congrArg (scan.eval interpretation) (funext (Fin.append_left _ _))).trans (hp x)
  have hsub : (remTime y).toNat = t.toNat - delay x := by
    have htw : (t.setWidth (n + m)).toNat = t.toNat := BitVec.toNat_setWidth_of_le (by lia)
    have hdw : ((BitVec.ofNat n (delay x)).setWidth (n + m)).toNat = delay x := by
      rw [BitVec.toNat_setWidth_of_le (by lia), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ((hd x).1.trans_le hLN)]
    simp only [remTime, time, offset, y, hraw, Fin.append_right, Equiv.apply_symm_apply,
      BitString.equivBitVec_getLsbD]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by linarith [htw, hdw, (hd x).1])), htw, hdw]
  rw [ho y]
  dsimp only
  rw [show (raw y ∘ Fin.castAdd n) = (c.eval interpretation)^[delay x] x from
      funext fun j => by simp [hraw],
    hq _ ((hd x).2 hinj), hsub, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (by linarith [(hd x).1])]

/-- Select the state returned by a flagged branch or the value of the fallback circuit. -/
private theorem exists_branch {a b : ℕ} (branch : Circuit signature a b)
    (fallback : Circuit signature a n) (flag : Fin b) (state : Fin n → Fin b) :
    ∃ out : Circuit signature a n, out.Computes interpretation (fun x =>
      if branch.eval interpretation x flag then fun j => branch.eval interpretation x (state j)
      else fallback.eval interpretation x) ∧ out.size ≤ branch.size + fallback.size + 4 * n := by
  obtain ⟨out, ho, hsize⟩ :=
    (((Synthesis.circuit (s := inputs a) (I := interpretation) branch (fun i x => x i)
        fun i => ⟨i, rfl⟩).union
      (Synthesis.circuit (s := inputs a) (I := interpretation) fallback (fun i x => x i)
        fun i => ⟨i, rfl⟩)).trans <|
      synthesis_bits_mux _ (fun x j => branch.eval interpretation x (state j))
        (fallback.eval interpretation) (fun x => branch.eval interpretation x flag)
        (fun _ ⟨j, hj⟩ => hj ▸ Or.inr (Or.inl ⟨state j, rfl⟩))
        (fun _ h => Or.inr (Or.inr h)) (Or.inr (Or.inl ⟨_, rfl⟩))).exists_circuit_outputs
  exact ⟨out, ho, by lia⟩

/-- A single input-time query from a checkpoint can end either in its transient tree or on
its eventual cycle. The transient circuit also supplies the branch bit. -/
private theorem exists_markedPower {w : ℕ} (c q : Circuit signature n n)
    (H : Finset (BitString n)) (hL : 0 < L) (hLN : L ≤ 2 ^ n)
    (hH : ∀ x, x ∈ H ↔ IsEndpointCheckpoint (c.eval interpretation)
      (fun z => toLex (q.eval interpretation z)) L x) :
    ∃ out : Circuit signature (n + w) n, (∀ h ∈ H, ∀ u : BitVec w,
      out.eval interpretation (Fin.append h (BitString.equivBitVec.symm u)) =
        (c.eval interpretation)^[u.toNat] h) ∧
      out.size ≤ 2200 * (H.card + 2 ^ n / L + 2 ^ ((n + 1) / 2) +
        L * (c.size + (n + 1) ^ 2) + (n + 1) * (w + 1)) := by
  obtain ⟨tree, hflag, htree, htreeSize⟩ :=
    transient_window_circuit c H (2 * L) w fun h _ u hfar ht =>
    let ⟨a, ha, hanc, hlo, hhi⟩ := exists_endpointCheckpoint_near_transient (c.eval interpretation)
      (fun z => toLex (q.eval interpretation z)) hL h hfar.le ht.le
    ⟨a, (hH a).mpr ha, hanc, by simpa only [transientDepth_iterate] using hlo,
      by simpa only [transientDepth_iterate] using hhi⟩
  obtain ⟨cycle, hcycle, hcycleSize⟩ := exists_checkpointCyclePower c H w L hL hLN
  obtain ⟨out, hval, hs⟩ := exists_branch tree cycle 0 Fin.succ
  refine ⟨out, fun h hh u => ?_, ?_⟩
  · simp only [hval _, hflag h hh, Equiv.apply_symm_apply]
    by_cases hu : u.toNat < transientDepth (c.eval interpretation) h
    · simpa only [hu, decide_true, ite_true, Equiv.apply_symm_apply, Fin.tail_def] using
        htree h hh (BitString.equivBitVec.symm u) (by simpa using hu)
    · simpa only [hu, decide_false, Bool.false_eq_true, ite_false] using
        hcycle h hh u (Nat.le_of_not_gt hu)
  · have hc := Nat.mul_le_mul_right (n * n) hL
    have hd := Nat.mul_le_mul_right n hL
    ring_nf at htreeSize hcycleSize hs hc hd ⊢
    lia

/-- The input exponent adds a streaming arithmetic term to the same window-length tradeoff
as fixed powering. The circuit reads the state first, then the little-endian time bits. -/
theorem input_time_endpoint_tradeoff (c : Circuit signature n n) (m L : ℕ)
    (hL : 0 < L) (hLN : L ≤ 2 ^ n) :
    ∃ out : Circuit signature (n + m) n,
      out.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      out.size ≤ 2000000 * (L * (c.size + (n + 1) ^ 2) + 2 ^ n / L +
        2 ^ ((n + 1) / 2) + (n + 1) * (m + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨Circuit.wiring signature Fin.elim0, fun _ => funext fun i => i.elim0,
      (Circuit.size_wiring _).le.trans (Nat.zero_le _)⟩
  obtain ⟨q, H, hq, hsize, hH⟩ := exists_endpointRank hn (c.eval interpretation) hL hLN
  obtain ⟨query, hquery, querySize⟩ := exists_markedPower (w := n + m) c q H hL hLN hH
  obtain ⟨long, hlong, longSize⟩ := exists_shiftedQuery c q hL hLN query fun h hcp =>
    hquery h ((hH h).mpr hcp)
  obtain ⟨short, hshort, shortSize⟩ := live_short_circuit c m (2 * L) (by lia)
    (Nat.mul_le_mul_left 2 hLN)
  obtain ⟨out, hout, outSize⟩ := exists_branch short long (Fin.castAdd n 0) (Fin.natAdd 1)
  refine ⟨out, fun y => ?_, ?_⟩
  · have hs := hshort y
    rw [hout y]
    dsimp only
    by_cases ready : LiveShortReady (c.eval interpretation) (2 * L) (y ∘ Fin.castAdd m)
        (BitString.equivBitVec (y ∘ Fin.natAdd n)).toNat
    · exact (ite_eq_left (hs.1.mpr ready)).trans (hs.2 ready)
    · rw [ite_eq_right fun he => ready (hs.1.mp he)]
      simpa only [inputTimeIterate, Equiv.symm_apply_apply, Fin.append_castAdd_natAdd] using
        hlong (fun i => y (Fin.castAdd m i)) (BitString.equivBitVec fun j => y (Fin.natAdd n j))
          (Nat.le_of_not_gt fun ht => ready (.inl ht)) (injective_of_not_liveShortReady ready)
  · have hcard : H.card ≤ 512 * (2 ^ n / L + 1) := Nat.le_of_lt <|
      Nat.lt_of_mul_lt_mul_right (a := L) (by nlinarith [Nat.lt_mul_div_succ (2 ^ n) hL])
    have hRank := Nat.mul_le_mul_left L hq
    have hSquare := Nat.mul_le_mul_right (n * n) hL
    have hLinear := Nat.mul_le_mul_right n hL
    have hHalf : 1 ≤ 2 ^ ((n + 1) / 2) := Nat.one_le_two_pow
    ring_nf at querySize longSize shortSize outSize hcard hRank hSquare hLinear ⊢
    lia

/-- An `m`-bit input exponent costs an additive `n*m` term on top of the optimized fixed-power
bound. The circuit is nonuniform in the transition and computes every representable time. -/
theorem input_time_endpoint (c : Circuit signature n n) (m : ℕ) :
    ∃ out : Circuit signature (n + m) n,
      out.Computes interpretation (inputTimeIterate (c.eval interpretation) m) ∧
      (out.size : ℝ) ≤ 64000000 *
        (min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * (c.size + (n + 1) ^ 2 : ℕ))) + n * m) := by
  convert exists_inputTime_of_endpoint_tradeoff c m 2000000
    (fun g L => input_time_endpoint_tradeoff g m L) using 4
  norm_num

end Cslib.Circuits.Boolean.Iteration

end
