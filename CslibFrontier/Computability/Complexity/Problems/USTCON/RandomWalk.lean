/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Problems.USTCON
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.QueryMachineProb
import CslibFrontier.Computability.Complexity.Problems.STCON.LogSpace
import CslibFrontier.Computability.Complexity.Problems.USTCON.UniversalTraversal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Undirected connectivity in `RL` by a random walk

Aleliunas, Karp, Lipton, Lovász and Rackoff (IEEE FOCS 1979 proceedings [AleliunasEtAl1979];
preliminary UC Berkeley Memo UCB/ERL M79/54, Aug 1979, where Theorem 4 bounds cover time and the
undirected reachability conclusion appears in the discussion on printed p. 2 and §6 on printed
p. 6; see also Arora and Barak, §7.7, Theorem 7.19, p. 139 [AroraBarak09]) decide undirected `s`–`t`
connectivity in randomized logarithmic space by a random walk from `s`: if `t` is reachable, the
walk visits it within polynomially many steps with constant probability, and otherwise never. This
module proves the theorem for the native fair-coin machines of `Cslib.Complexity.RL` without using
Reingold's deterministic algorithm (`Cslib.Complexity.USTCON_mem_L`). As an implementation
difference from the source walk on raw vertex neighborhoods, the Lean walk samples
self-loop-padded ports of uniform degree `D = 2 ^ ⌈log₂ n⌉` and uses its own `4 n³` step bound
and `1 / 2` success threshold.

The walk moves on the self-loop-padded regular multigraph
`Cslib.Complexity.USTCONInstance.toRotationMap` of degree `D = 2 ^ ⌈log₂ n⌉`, so a uniform port
costs `⌈log₂ n⌉` fair coins. A step draws a port `p` bit by bit, reads the matrix entry `(v, p)`,
moves to `p` if it is an edge, and stays at `v` otherwise. The machine stores the current vertex,
the partial port, the number of ports drawn from so far, and a clock, each of `O(log n)` bits.

The probability that the machine accepts within `T` steps of the walk is one minus the survival
probability `Cslib.Probability.MarkovChain.survival` of the random walk. The expected hitting time
of `t` is at most `(n - 1) D n ≤ 2 n³` when `t` is reachable
(`Cslib.RotationMap.hittingTime_randomWalk_le_of_reachable`), so by Markov's inequality a walk of
`4 n³` steps visits `t` with probability at least `1 / 2`.

## Main results

* `Cslib.Complexity.USTCON_mem_RL_via_randomWalk`: undirected `s`–`t` connectivity is in `RL`, by
  a random walk.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.7,
  Theorem 7.19, p. 139][AroraBarak09]
* [R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász, C. Rackoff, *Random Walks, Universal
  Traversal Sequences, and the Complexity of Maze Problems*, *20th Annual Symposium on Foundations
  of Computer Science (FOCS 1979)*, IEEE, pp. 218–223][AleliunasEtAl1979] (historical credit;
  preliminary UC Berkeley Memo UCB/ERL M79/54, Aug 1979: Theorem 4 bounds cover time, and the
  undirected reachability conclusion appears in the discussion on printed p. 2 and §6 on printed
  p. 6)
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
  _root_.Turing.NondeterministicQueryMachine
open Cslib.Probability.MarkovChain

/-! ### The random-walk query machine -/

/-- Registers of the random-walk query machine. -/
private structure WalkRegs where
  /-- The number of vertices. -/
  n : ℕ
  /-- The target. -/
  t : ℕ
  /-- The position of the adjacency matrix in the encoded instance. -/
  off : ℕ
  /-- The steps left in the walk. -/
  clock : ℕ
  /-- The current vertex. -/
  v : ℕ
  /-- The port drawn so far. -/
  p : ℕ
  /-- The number of ports `p` was drawn from, a power of two. -/
  q : ℕ

private enc_structure encWalkRegs : WalkRegs where
  n : encNat, t : encNat, off : encNat, clock : encNat, v : encNat, p : encNat, q : encNat

/-- The random-walk query machine: while fewer than `n` ports are drawn from, append the coin to the
port; then move along the port, if it is an edge, and start the next step. It accepts at `t`. -/
private def walkNQM : NondeterministicQueryMachine WalkRegs where
  init := ⟨0, 0, 0, 0, 0, 0, 0⟩
  query s := s.off + (s.v * s.n + s.p)
  next := fun (s, sym, coin) =>
    if s.q < s.n then ⟨s.n, s.t, s.off, s.clock, s.v, 2 * s.p + (if coin then 1 else 0), 2 * s.q⟩
    else ⟨s.n, s.t, s.off, s.clock - 1,
      if s.p < s.n then (if sym = some true then s.p else s.v) else s.v, 0, 1⟩
  halted s := if s.v = s.t then true else decide (s.clock = 0)
  accept s := decide (s.v = s.t)

namespace USTCONInstance

variable (I : USTCONInstance)

/-- The state of the walk on `I` at `v`, with port `p` drawn from `q` ports. -/
private def walkRegs (clock : ℕ) (v : Fin I.n) (p q : ℕ) : WalkRegs :=
  ⟨I.n, I.t, I.n + I.s + I.t + 3, clock, v, p, q⟩

/-- The end of port `p` at `v`: the vertex `p` if it is a neighbour of `v`, and `v` otherwise. -/
private def move (v : Fin I.n) (p : ℕ) : Fin I.n :=
  if h : p < I.n then if I.adj v ⟨p, h⟩ then ⟨p, h⟩ else v else v

/-- The coins of a port. -/
private def portBits : ℕ := Nat.clog 2 I.n

private theorem n_le_two_pow_portBits : I.n ≤ 2 ^ I.portBits :=
  Nat.le_pow_clog one_lt_two I.n

/-- The random walk on `I`, on the padded multigraph of degree `2 ^ portBits`. -/
private noncomputable def walkGraph : RotationMap (Fin I.n) (Fin (2 ^ I.portBits)) :=
  I.toRotationMap _ I.n_le_two_pow_portBits

variable {I}

private theorem neighbor_walkGraph (v : Fin I.n) (p : Fin (2 ^ I.portBits)) :
    I.walkGraph.neighbor v p = I.move v p :=
  I.neighbor_toRotationMap _ _ v p

private theorem reachable_move {v : Fin I.n} (h : I.graph.Reachable I.s v) (p : ℕ) :
    I.graph.Reachable I.s (I.move v p) := by
  unfold move
  split_ifs with hp hadj
  · exact h.trans (SimpleGraph.Adj.reachable hadj)
  · exact h
  · exact h

private theorem halted_walkRegs (clock : ℕ) (v : Fin I.n) (p q : ℕ) :
    walkNQM.halted (I.walkRegs clock v p q) = decide (v = I.t ∨ clock = 0) := by
  by_cases h : v = I.t <;> simp [walkNQM, walkRegs, h, Fin.val_inj]

/-- Drawing one more bit of the port. -/
private theorem step_walkRegs_draw {clock : ℕ} {v : Fin I.n} (hv : v ≠ I.t) {p q : ℕ}
    (hq : q < I.n) (coin : Bool) :
    walkNQM.step (encUSTCON I) (I.walkRegs (clock + 1) v p q) coin =
      I.walkRegs (clock + 1) v (2 * p + if coin then 1 else 0) (2 * q) := by
  rw [NondeterministicQueryMachine.step, halted_walkRegs]
  simp [hv, walkNQM, walkRegs, hq]

/-- Moving along a complete port. -/
private theorem step_walkRegs_move {clock : ℕ} {v : Fin I.n} (hv : v ≠ I.t) {p q : ℕ}
    (hq : I.n ≤ q) (coin : Bool) :
    walkNQM.step (encUSTCON I) (I.walkRegs (clock + 1) v p q) coin =
      I.walkRegs clock (I.move v p) 0 1 := by
  rw [NondeterministicQueryMachine.step, halted_walkRegs]
  simp only [hv, Nat.succ_ne_zero, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hp : p < I.n
  · have hread : (encUSTCON I)[I.n + I.s + I.t + 3 + (v * I.n + p)]? = some (I.adj v ⟨p, hp⟩) :=
      I.toSTCONInstance.getElem?_encode_matrix v.isLt hp
    cases hadj : I.adj v ⟨p, hp⟩ <;>
      simp [walkNQM, walkRegs, NondeterministicQueryMachine.read, move, hq, hp, hread, hadj]
  · simp [walkNQM, walkRegs, move, hq, hp]

/-- Every branch halts at the end of the current step of the walk plus the later ones. -/
private theorem haltsFrom_draw {clock f : ℕ} {v : Fin I.n} (hv : v ≠ I.t)
    (hf : ∀ v', walkNQM.HaltsFrom (encUSTCON I) (I.walkRegs clock v' 0 1) f) :
    ∀ j ≤ I.portBits, ∀ p, walkNQM.HaltsFrom (encUSTCON I)
      (I.walkRegs (clock + 1) v p (2 ^ (I.portBits - j))) (j + 1 + f)
  | 0, _, p => by
    rw [Nat.zero_add, Nat.add_comm 1 f, Nat.sub_zero]
    refine haltsFrom_succ _ _ fun coin => ?_
    rw [step_walkRegs_move hv I.n_le_two_pow_portBits]
    exact hf _
  | j + 1, hj, p => by
    rw [show j + 1 + 1 + f = (j + 1 + f) + 1 by omega]
    refine haltsFrom_succ _ _ fun coin => ?_
    rw [step_walkRegs_draw hv ((Nat.lt_clog_iff_pow_lt one_lt_two).mp
      (by unfold portBits at hj ⊢; omega)), ← pow_succ',
      show I.portBits - (j + 1) + 1 = I.portBits - j by omega]
    exact haltsFrom_draw hv hf j (by omega) _

private theorem haltsFrom_walkRegs (clock : ℕ) (v : Fin I.n) :
    walkNQM.HaltsFrom (encUSTCON I) (I.walkRegs clock v 0 1) (clock * (I.portBits + 1)) := by
  induction clock generalizing v with
  | zero => exact haltsFrom_of_halted _ _ (by simp [halted_walkRegs]) _
  | succ clock ih =>
    by_cases hv : v = I.t
    · exact haltsFrom_of_halted _ _ (by simp [halted_walkRegs, hv]) _
    · rw [Nat.succ_mul, Nat.add_comm (clock * _)]
      simpa using haltsFrom_draw hv ih I.portBits le_rfl 0

/-- The acceptance probability with `j` bits of the port missing is the average over the ports that
complete it. -/
private theorem nqmProb_draw {clock f : ℕ} {v : Fin I.n} (hv : v ≠ I.t) :
    ∀ j ≤ I.portBits, ∀ p, nqmProb walkNQM (encUSTCON I)
      (I.walkRegs (clock + 1) v p (2 ^ (I.portBits - j))) (j + 1 + f) =
        (∑ x ∈ Finset.range (2 ^ j), nqmProb walkNQM (encUSTCON I)
          (I.walkRegs clock (I.move v (p * 2 ^ j + x)) 0 1) f) / 2 ^ j
  | 0, _, p => by
    have hlive : walkNQM.halted (I.walkRegs (clock + 1) v p (2 ^ I.portBits)) = false := by
      simp [halted_walkRegs, hv]
    rw [Nat.zero_add, Nat.add_comm 1 f, Nat.sub_zero, nqmProb_succ_of_not_halted _ _ hlive,
      step_walkRegs_move hv I.n_le_two_pow_portBits,
      step_walkRegs_move hv I.n_le_two_pow_portBits, add_self_div_two]
    simp
  | j + 1, hj, p => by
    have hlive : walkNQM.halted
        (I.walkRegs (clock + 1) v p (2 ^ (I.portBits - (j + 1)))) = false := by
      simp [halted_walkRegs, hv]
    have hq : 2 ^ (I.portBits - (j + 1)) < I.n :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by unfold portBits at hj ⊢; omega)
    rw [show j + 1 + 1 + f = (j + 1 + f) + 1 by omega, nqmProb_succ_of_not_halted _ _ hlive,
      step_walkRegs_draw hv hq, step_walkRegs_draw hv hq, ← pow_succ',
      show I.portBits - (j + 1) + 1 = I.portBits - j by omega,
      nqmProb_draw hv j (by omega), nqmProb_draw hv j (by omega), pow_succ, mul_two,
      Finset.sum_range_add, ← add_div, div_div, ← mul_two, ← pow_succ]
    congr 2
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (2 * p + if false = true then 1 else 0) * 2 ^ j + x = p * (2 ^ j * 2) + x by
        simp; ring]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (2 * p + if true = true then 1 else 0) * 2 ^ j + x =
        p * (2 ^ j * 2) + (2 ^ j + x) by simp; ring]

/-- **One step of the walk** averages the acceptance probability over the ports of the current
vertex. -/
private theorem nqmProb_walkRegs_succ (clock : ℕ) {v : Fin I.n} (hv : v ≠ I.t) :
    nqmProb walkNQM (encUSTCON I) (I.walkRegs (clock + 1) v 0 1)
        ((clock + 1) * (I.portBits + 1)) =
      (∑ p : Fin (2 ^ I.portBits), nqmProb walkNQM (encUSTCON I)
        (I.walkRegs clock (I.walkGraph.neighbor v p) 0 1) (clock * (I.portBits + 1))) /
          2 ^ I.portBits := by
  have h := nqmProb_draw (clock := clock) (f := clock * (I.portBits + 1)) hv I.portBits le_rfl 0
  simp only [Nat.sub_self, pow_zero, Nat.zero_mul, Nat.zero_add] at h
  simp only [neighbor_walkGraph]
  rw [Nat.succ_mul, Nat.add_comm (clock * _), h, Finset.sum_range]

/-- At the target, the machine accepts. -/
private theorem nqmProb_walkRegs_target (clock f : ℕ) :
    nqmProb walkNQM (encUSTCON I) (I.walkRegs clock I.t 0 1) f = 1 := by
  rw [nqmProb_of_halted _ _ (by simp [halted_walkRegs])]
  simp [walkNQM, walkRegs]

/-- With no steps left, the machine rejects away from the target. -/
private theorem nqmProb_walkRegs_zero {v : Fin I.n} (hv : v ≠ I.t) (f : ℕ) :
    nqmProb walkNQM (encUSTCON I) (I.walkRegs 0 v 0 1) f = 0 := by
  rw [nqmProb_of_halted _ _ (by simp [halted_walkRegs])]
  simp [walkNQM, walkRegs, Fin.val_inj, hv]

/-- **The machine follows the random walk**: it accepts with the probability that the walk visits
the target. -/
private theorem toReal_survival_walkGraph (clock : ℕ) (v : Fin I.n) :
    (survival I.walkGraph.randomWalk I.t clock v).toReal =
      1 - (nqmProb walkNQM (encUSTCON I) (I.walkRegs clock v 0 1)
        (clock * (I.portBits + 1)) : ℝ) := by
  induction clock generalizing v with
  | zero =>
    by_cases hv : v = I.t
    · simp [hv, nqmProb_walkRegs_target]
    · simp [survival_zero_of_ne hv, nqmProb_walkRegs_zero hv]
  | succ clock ih =>
    by_cases hv : v = I.t
    · simp [hv, nqmProb_walkRegs_target]
    rw [survival_succ_of_ne hv, ENNReal.toReal_sum fun u _ => ENNReal.mul_ne_top
      (PMF.apply_ne_top _ _) (survival_ne_top _ _ _), nqmProb_walkRegs_succ clock hv]
    simp only [ENNReal.toReal_mul, ih]
    rw [RotationMap.randomWalk_apply_eq_map, Probability.PMF.sum_map_mul]
    simp only [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    push_cast
    field_simp

/-- When the target is reachable, the machine accepts with probability at least `1 / 2`. -/
private theorem one_le_two_mul_nqmProb (h : I ∈ USTCON) :
    1 ≤ 2 * nqmProb walkNQM (encUSTCON I) (I.walkRegs (4 * I.n ^ 3) I.s 0 1)
      (4 * I.n ^ 3 * (I.portBits + 1)) := by
  have hdeg : 2 ^ I.portBits ≤ 2 * I.n := by
    rcases Nat.lt_or_ge 1 I.n with hn | hn
    · have hlt := Nat.pow_pred_clog_lt_self 2 hn
      have hpos := Nat.clog_pos one_lt_two hn
      calc 2 ^ I.portBits = 2 * 2 ^ (Nat.clog 2 I.n).pred := by
            rw [← pow_succ', portBits, Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
        _ ≤ 2 * I.n := Nat.mul_le_mul_left 2 hlt.le
    · have := I.n_pos
      simp [portBits, Nat.clog_of_right_le_one hn]
      omega
  have hreach : I.walkGraph.toSimpleGraph.Reachable I.s I.t := by
    rw [walkGraph, toRotationMap_toSimpleGraph]
    exact h
  have hhit := (mul_survival_le_hittingTime I.t (4 * I.n ^ 3) I.s).trans
    (RotationMap.hittingTime_randomWalk_le_of_reachable hreach)
  have hnat : (I.n - 1) * (2 ^ I.portBits * I.n) ≤ 2 * I.n ^ 3 := by
    calc _ ≤ I.n * (2 * I.n * I.n) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_right _ hdeg)
      _ = 2 * I.n ^ 3 := by ring
  have hreal := ENNReal.toReal_mono (b := ((2 * I.n ^ 3 : ℕ) : ENNReal))
    (ENNReal.natCast_ne_top _) (hhit.trans (by
      simp only [Fintype.card_fin]
      exact_mod_cast hnat))
  rw [ENNReal.toReal_mul, toReal_survival_walkGraph, ENNReal.toReal_natCast,
    show ((4 * I.n ^ 3 : ℕ) + 1 : ENNReal) = ((4 * I.n ^ 3 + 1 : ℕ) : ENNReal) by push_cast; rfl,
    ENNReal.toReal_natCast] at hreal
  push_cast at hreal
  have hcube : (0 : ℝ) < I.n ^ 3 := by have := I.n_pos; positivity
  have hle : (1 : ℝ) ≤ 2 * nqmProb walkNQM (encUSTCON I) (I.walkRegs (4 * I.n ^ 3) I.s 0 1)
      (4 * I.n ^ 3 * (I.portBits + 1)) := by nlinarith
  exact_mod_cast hle

/-- When the target is not reachable, the machine never accepts. -/
private theorem nqmProb_walkRegs_eq_zero (h : I ∉ USTCON) (clock : ℕ) {v : Fin I.n}
    (hv : I.graph.Reachable I.s v) :
    nqmProb walkNQM (encUSTCON I) (I.walkRegs clock v 0 1) (clock * (I.portBits + 1)) = 0 := by
  have hne {u : Fin I.n} (hu : I.graph.Reachable I.s u) : u ≠ I.t := by
    rintro rfl
    exact h hu
  induction clock generalizing v with
  | zero => exact nqmProb_walkRegs_zero (hne hv) _
  | succ clock ih =>
    rw [nqmProb_walkRegs_succ clock (hne hv), Finset.sum_eq_zero fun p _ => ih ?_, zero_div]
    rw [neighbor_walkGraph]
    exact reachable_move hv p

/-- The registers stay at most `(N + 1) ^ 4`, where `N` is the length of the encoding. -/
private theorem walkNQM_replay_bounds (choices : List Bool) :
    ∀ s : WalkRegs, (s.n = I.n ∧ s.t = I.t ∧ s.off = I.n + I.s + I.t + 3 ∧
      s.clock ≤ 4 * I.n ^ 3 ∧ s.v < I.n ∧ s.p < s.q ∧ s.q ≤ 2 * I.n) →
    let s' := walkNQM.replay (encUSTCON I) choices s
    s'.n = I.n ∧ s'.t = I.t ∧ s'.off = I.n + I.s + I.t + 3 ∧
      s'.clock ≤ 4 * I.n ^ 3 ∧ s'.v < I.n ∧ s'.p < s'.q ∧ s'.q ≤ 2 * I.n := by
  induction choices with
  | nil => exact fun _ hs => hs
  | cons coin choices ih =>
    rintro ⟨n, t, off, clock, v, p, q⟩ hs
    rw [NondeterministicQueryMachine.replay_cons]
    refine ih _ ?_
    obtain ⟨rfl, rfl, rfl, hclock, hv, hp, hq⟩ := hs
    dsimp only at hclock hv hp hq
    simp only [NondeterministicQueryMachine.step, walkNQM]
    split_ifs <;> dsimp only <;> refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> omega

end USTCONInstance

/-! ### The logspace machine -/

private theorem walkNQM_size : ∃ K, ∀ (I : USTCONInstance) choices,
    (encWalkRegs (walkNQM.replay (encUSTCON I) choices
      (I.walkRegs (4 * I.n ^ 3) I.s 0 1))).length ≤
        K * (Nat.log2 (encUSTCON I).length + 1) := by
  refine ⟨71, fun I choices => ?_⟩
  have hpos := I.n_pos
  obtain ⟨hn, ht, hoff, hclock, hv, hp, hq⟩ := USTCONInstance.walkNQM_replay_bounds choices
    (I.walkRegs (4 * I.n ^ 3) I.s 0 1) ⟨rfl, rfl, rfl, le_rfl, I.s.isLt, one_pos, by
      dsimp only [USTCONInstance.walkRegs]; omega⟩
  set s := walkNQM.replay (encUSTCON I) choices (I.walkRegs (4 * I.n ^ 3) I.s 0 1)
  set N := (encUSTCON I).length
  have hN : N = I.n + I.s + I.t + 3 + I.n * I.n := I.toSTCONInstance.length_encode
  have hsq : 2 * I.n ≤ I.n * I.n + 1 := by nlinarith [Nat.sub_add_cancel hpos]
  have htlt := I.t.isLt
  have hlin {x : ℕ} (hx : x ≤ N + 1) : (encNat x).length ≤ 5 * (Nat.log2 N + 1) :=
    length_encNat_le_of_le_pow (d := 4) (hx.trans (Nat.le_self_pow (by norm_num) _))
  have h₄ : (encNat s.clock).length ≤ 5 * (Nat.log2 N + 1) := by
    refine length_encNat_le_of_le_pow (d := 4) (hclock.trans ?_)
    rw [pow_succ' (N + 1)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
  have h₁ := hlin (x := s.n) (by omega)
  have h₂ := hlin (x := s.t) (by omega)
  have h₃ := hlin (x := s.off) (by omega)
  have h₅ := hlin (x := s.v) (by omega)
  have h₆ := hlin (x := s.p) (by omega)
  have h₇ := hlin (x := s.q) (by omega)
  enc_len [encWalkRegs_apply, encWalkRegsFields]

private theorem walkNQM_start_inSpace : ComputableInSpaceWithOutput
    (fun I : USTCONInstance => I.walkRegs (4 * I.n ^ 3) I.s 0 1) encUSTCON encWalkRegs
      fun I => Nat.log2 (encUSTCON I).length + 1 := by
  have hI : ComputableInLogSpace USTCONInstance.toSTCONInstance encUSTCON encSTCON :=
    .of_eq fun _ => rfl
  have hn : ComputableInSpaceWithOutput (fun I : USTCONInstance => I.n) encUSTCON encNat
      fun I => Nat.log2 (encUSTCON I).length + 1 :=
    (ComputableInLogSpace.unaryToBinary_inSpace
      (STCONInstance.computableInLogSpace_n_unary hI)).mono_le
      fun _ => Nat.le_succ _
  have hs : ComputableInSpaceWithOutput (fun I : USTCONInstance => I.s.val) encUSTCON encNat
      fun I => Nat.log2 (encUSTCON I).length + 1 :=
    (ComputableInLogSpace.unaryToBinary_inSpace
      (STCONInstance.computableInLogSpace_s_val_unary hI)).mono_le
      fun _ => Nat.le_succ _
  have ht : ComputableInSpaceWithOutput (fun I : USTCONInstance => I.t.val) encUSTCON encNat
      fun I => Nat.log2 (encUSTCON I).length + 1 :=
    (ComputableInLogSpace.unaryToBinary_inSpace
      (STCONInstance.computableInLogSpace_t_val_unary hI)).mono_le
      fun _ => Nat.le_succ _
  space [USTCONInstance.walkRegs]

private theorem walkNQM_next_inSpace : ComputableInSpaceWithOutput walkNQM.next
    (encProd encWalkRegs encReadChoice) encWalkRegs
      fun p => (encProd encWalkRegs encReadChoice p).length := by
  have hrc := snd encWalkRegs encReadChoice
  have := fst' hrc
  have := snd' hrc
  exact (by space [walkNQM] : ComputableInSpaceWithOutput
    (fun p : WalkRegs × Option Bool × Bool => walkNQM.next (p.1, p.2.1, p.2.2))
    (encProd encWalkRegs encReadChoice) encWalkRegs
    fun p => (encProd encWalkRegs encReadChoice p).length).of_enc_eq fun ⟨_, _, _⟩ => rfl

/-- **Undirected `s`–`t` connectivity is in `RL`, by a random walk** (matching Arora and Barak,
§7.7, Theorem 7.19, p. 139 [AroraBarak09]; historical credit: Aleliunas–Karp–Lipton–Lovász–Rackoff,
IEEE FOCS 1979 proceedings [AleliunasEtAl1979] and UC Berkeley Memo UCB/ERL M79/54, discussion on
printed p. 2 and §6 on printed p. 6, with Theorem 4 bounding cover time): a logspace fair-coin
machine walks `4 n³` steps from `s` on self-loop-padded ports of degree `2 ^ ⌈log₂ n⌉` (an
implementation difference from raw-neighborhood walks with textbook step and success constants)
and accepts when it visits `t`. It halts on every branch, accepts connected instances with
probability at least `1 / 2`, and never accepts disconnected ones, without using Reingold's
theorem that `USTCON` is in `L`. -/
theorem USTCON_mem_RL_via_randomWalk : USTCON ∈ RL encUSTCON := by
  obtain ⟨k, State, hfin, M, c, hM⟩ := exists_acceptCoins_div_eq_nqmProb (Q := walkNQM)
    (by space [walkNQM]) walkNQM_next_inSpace (by space [walkNQM]) (by space [walkNQM])
    walkNQM_start_inSpace walkNQM_size
    fun I => USTCONInstance.haltsFrom_walkRegs (4 * I.n ^ 3) I.s
  refine ⟨k, State, hfin, M, c, fun I => ⟨(hM I).1, ?_⟩⟩
  obtain ⟨t, ht, hprob⟩ := (hM I).2
  rw [div_eq_iff (by positivity)] at hprob
  refine ⟨t, ht, fun h => ?_, fun h => ?_⟩
  · have hhalf := mul_le_mul_of_nonneg_right (USTCONInstance.one_le_two_mul_nqmProb h)
      (by positivity : (0 : ℚ) ≤ 2 ^ t)
    rw [one_mul, mul_assoc, ← hprob] at hhalf
    exact_mod_cast hhalf
  · rw [USTCONInstance.nqmProb_walkRegs_eq_zero h _ (.refl _), zero_mul] at hprob
    exact_mod_cast hprob

end Cslib.Complexity
