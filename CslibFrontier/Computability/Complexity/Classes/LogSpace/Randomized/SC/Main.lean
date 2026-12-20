/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.StevesClass
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Certificates
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Trajectory
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nisan's Theorem: `BPL ⊆ SC²` ([Nisan1994])

Assembles the deterministic simulation `nisanQM` from `SC.Machine`, its exact halting trajectory
from `SC.Trajectory`, its `ComputableInOWithOutput` / `ComputableInSpaceWithOutput` component
certificates from
`SC.Certificates`, and the multi-pass `QueryMachine` simulation bridge from
`SC.SimultaneousBridges` to prove Nisan's simultaneous time-space derandomization ([Nisan1994];
building on [Nisan1992]):
* every language in `Cslib.Complexity.BPL` lies in `Cslib.Complexity.SCk 2`
  (`Cslib.Complexity.BPL_subset_SC_two`), hence in `Cslib.Complexity.SC`
  (`Cslib.Complexity.BPL_subset_SC`);
* consequently `Cslib.Complexity.RL` lies in `Cslib.Complexity.SCk 2`
  (`Cslib.Complexity.RL_subset_SC_two`).

## Main results

* `Cslib.Complexity.BPL_subset_SC_two`: `BPL enc ⊆ SCk 2 enc`.
* `Cslib.Complexity.RL_subset_SC_two`: `RL enc ⊆ SCk 2 enc`.
* `Cslib.Complexity.BPL_subset_SC`: `BPL enc ⊆ SC enc`.

## Implementation notes

All `SC.*` helper modules are imported privately so downstream clients of `SC` / `SC.Main` see
only the three complexity-class inclusions without inheriting internal machine or encoding
dependencies. Parameter-size bounds and per-step time/space envelopes are routed through
`NisanParamsPolyBounds`, `ValidStateLengths`, `NisanQMComponentsInO`, `QueryMachineStepBound`,
and `FullRunResult`.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [N. Nisan, *RL ⊆ SC*][Nisan1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Complexity.NisanSC Finset
open scoped BigOperators

section MainTheorems

/-- `2 ^ x` is bounded by a fixed polynomial in `m + 1` whenever `x ≤ C * (Nat.log2 m + 1)`. -/
private theorem two_pow_le_poly {x C m : ℕ} (hx : x ≤ C * (Nat.log2 m + 1)) :
    2 ^ x ≤ 2 ^ C * (m + 1) ^ C := by
  rw [← mul_pow]
  refine (Nat.pow_le_pow_right two_pos hx).trans ?_
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le m) C

/-- Fiber decomposition of a list filter over a finite codomain. -/
private theorem length_filter_comp_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (l : List ℕ) (f : ℕ → V) (P : V → Bool) :
    (l.filter fun x => P (f x)).length =
      ∑ v ∈ Finset.univ.filter fun v : V => P v = true,
        (l.filter fun x => decide (f x = v)).length := by
  simp_rw [← List.countP_eq_length_filter]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, ih, Finset.sum_add_distrib, decide_eq_true_eq,
      Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The pseudorandom acceptance fraction at halting is within `1 / 8` of the exact `2 ^ dLvl`-step
acceptance probability of `M`. -/
private theorem nisan_acc_approx_exact {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (c_sp d : ℕ) (w : List Bool)
    (hs_run : M.toNTM.RunsInSpace w (c_sp * (Nat.log2 w.length + 1)))
    (hsFinal : List ℕ) (acc : ℕ)
    (hlenF : hsFinal.length = (pOf M (radixExponent State c_sp) d w).dLvl)
    (hgoodF : GoodSeedList M (radixExponent State c_sp) d w hsFinal)
    (haccEnd : acc = ((List.range (pOf M (radixExponent State c_sp) d w).twoPowB).filter fun x =>
      bad (k := k) (State := State) (pOf M (radixExponent State c_sp) d w).B
        (pOf M (radixExponent State c_sp) d w).m
        (walkOfSeeds (compactCoinStep M (radixExponent State c_sp) w)
          (pOf M (radixExponent State c_sp) d w).b hsFinal x
          ⟨(pOf M (radixExponent State c_sp) d w).u0,
            pOf_u0_lt M d w c_sp hs_run⟩).val).length) :
    |(acc : ℝ) / (2 : ℝ) ^ (pOf M (radixExponent State c_sp) d w).b -
        (M.acceptCoins w (2 ^ (pOf M (radixExponent State c_sp) d w).dLvl) : ℝ) /
          (2 : ℝ) ^ (2 ^ (pOf M (radixExponent State c_sp) d w).dLvl)| ≤ (1 : ℝ) / 8 := by
  let D := radixExponent State c_sp
  let P := pOf M D d w
  let Vfin := Fin (vertexBound (k := k) (radix D w.length))
  let u0V : Vfin := compactStartVertex M c_sp hs_run
  have hgood_real : ∀ (j : ℕ) (hj : j < hsFinal.length),
      (squaringErrNat (compactCoinStep M D w) P.b (hsFinal.drop (j + 1)) hsFinal[j] : ℝ) /
        ((2 : ℝ) ^ P.b) ^ 2 ≤ 1 / (8 * (2 : ℝ) ^ P.dLvl) := fun j hj => by
    have hg : (8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b
        (hsFinal.drop (j + 1)) hsFinal[j] : ℝ) ≤ (P.twoPow2B : ℝ) := by exact_mod_cast hgoodF j hj
    rw [pOf_twoPowDLvl, pOf_twoPow2B] at hg
    push_cast at hg
    rw [mul_comm 2 P.b, pow_mul] at hg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hL1 := rowL1_transMat_sub_stepMatPow_le (compactCoinStep M D w)
    ((by decide : 1 ≤ 6).trans (pOf_b_ge_six M D d w)) hsFinal hgood_real u0V
  rw [hlenF] at hL1
  have hL1_lt : ∑ v : Vfin,
      |transMat (compactCoinStep M D w) P.b hsFinal u0V v -
        stepMatPow (compactCoinStep M D w) (2 ^ P.dLvl) u0V v| ≤ (1 : ℝ) / 8 := by
    refine hL1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hacc_real : (acc : ℝ) / (2 : ℝ) ^ P.b =
      ∑ v ∈ Finset.univ.filter fun v : Vfin =>
          bad (k := k) (State := State) (radix D w.length) w.length v.val = true,
        transMat (compactCoinStep M D w) P.b hsFinal u0V v := by
    have hfilt : acc = ((List.range P.twoPowB).filter fun x =>
        bad (k := k) (State := State) (radix D w.length) w.length
          (walkOfSeeds (compactCoinStep M D w) P.b hsFinal x u0V).val).length := by
      simpa only [pOf_B, pOf_m, pOf_u0, u0V, compactStartVertex] using haccEnd
    rw [hfilt, length_filter_comp_eq_sum _ (walkOfSeeds (compactCoinStep M D w) P.b hsFinal · u0V)
      (fun v : Vfin => bad (k := k) (State := State) (radix D w.length) w.length v.val)]
    simp only [P, Nat.cast_sum, Finset.sum_div, transMat, transCount_eq, pOf_twoPowB]
    rfl
  rw [hacc_real, ← sum_bad_stepMatPow_eq_acceptCoins_div M c_sp hs_run (2 ^ P.dLvl),
    ← Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hL1_lt)

/-- Majority threshold decision (`2^b < 2 * acc`) decides `a ∈ A` from the `1/8` approximation
and the `(1/3, 2/3)` `BPL` gap. -/
private theorem nisan_decideFn_iff {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (c_sp d : ℕ) (w : List Bool) {P_mem : Prop}
    (ht_clk : M.toNTM.RunsInTime w (polyClock d w.length))
    (hacc : (P_mem → 2 * 2 ^ polyClock d w.length ≤ 3 * M.acceptCoins w (polyClock d w.length)) ∧
      (¬ P_mem → 3 * M.acceptCoins w (polyClock d w.length) ≤ 2 ^ polyClock d w.length))
    (acc : ℕ)
    (hdiff : |(acc : ℝ) / (2 : ℝ) ^ (pOf M (radixExponent State c_sp) d w).b -
        (M.acceptCoins w (2 ^ (pOf M (radixExponent State c_sp) d w).dLvl) : ℝ) /
          (2 : ℝ) ^ (2 ^ (pOf M (radixExponent State c_sp) d w).dLvl)| ≤ (1 : ℝ) / 8) :
    decide ((pOf M (radixExponent State c_sp) d w).twoPowB < acc + acc) = true ↔ P_mem := by
  let P := pOf M (radixExponent State c_sp) d w
  have ht_2d : M.toNTM.RunsInTime w (2 ^ P.dLvl) := ht_clk.mono <| by
    rw [pOf_dLvl, polyClock, pow_succ', mul_comm d, pow_mul]
    refine Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ?_ d)
    have := Nat.lt_log2_self (n := w.length)
    rw [pow_succ]
    omega
  have habs := abs_le.mp hdiff
  have hmid : (1 : ℝ) / 2 < (acc : ℝ) / (2 : ℝ) ^ P.b ↔ 2 ^ P.b < acc + acc := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, mul_two]
    norm_cast
  rw [decide_eq_true_eq, pOf_twoPowB, ← hmid]
  constructor
  · intro hgt
    by_contra hnot
    have hle_nat := (M.mul_le_two_pow_iff ht_clk ht_2d 1 3).mp
      (by simpa only [one_mul] using hacc.2 hnot)
    have hle_r : (M.acceptCoins w (2 ^ P.dLvl) : ℝ) / (2 : ℝ) ^ (2 ^ P.dLvl) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (by linarith : M.acceptCoins w (2 ^ P.dLvl) * 3 ≤ 1 * 2 ^ (2 ^ P.dLvl))
    linarith
  · intro hmem
    have hge_nat := (M.two_pow_mul_le_iff ht_clk ht_2d 2 3).mp (hacc.1 hmem)
    have hge_r : (2 : ℝ) / 3 ≤ (M.acceptCoins w (2 ^ P.dLvl) : ℝ) / (2 : ℝ) ^ (2 ^ P.dLvl) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      exact_mod_cast (by linarith : 2 * 2 ^ (2 ^ P.dLvl) ≤ M.acceptCoins w (2 ^ P.dLvl) * 3)
    linarith

/-- Per-step state-length envelope for `nisanQM` as a function of input length. -/
private def nisanLOf (C_st n : ℕ) : ℕ := (C_st + 1) * (Nat.log2 n + 1) ^ 2

/-- Per-step workspace envelope for `nisanQM` as a function of input length. -/
private def nisanQOf (C_st C_b n : ℕ) : ℕ := (C_st + C_b + 1) * (Nat.log2 n + 1) ^ 2

/-- Per-step time envelope for `nisanQM` as a function of input length. -/
private def nisanROf (Kqm C_sc C_st C_d n : ℕ) : ℕ :=
  (C_d * (Nat.log2 n + 1) + 1) *
    (nisanLOf C_st n + (C_sc * (Nat.log2 n + 1) + 2) * 2 ^ (Kqm * (C_sc * (Nat.log2 n + 1)))) +
  (C_sc * (Nat.log2 n + 1) + 8) * 2 ^ (Kqm * (C_sc * (Nat.log2 n + 1) + 6)) +
  (nisanLOf C_st n + 1) ^ 2

/-- Every visited `ValidState` satisfies the per-step `nisanROf` time bound for `query`, `halted`,
and `next`. -/
private theorem nisanQM_step_time_le {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM k Bool State} {D d Kqm C_sc C_st : ℕ} {w : List Bool} {st : NisanState}
    {active : Prop} (hv : ValidState M D d w st) (hlen : ValidStateLengths C_sc C_st w st) :
    QueryMachineStepBound (nisanQM M)
      (fun s => (encNisanState s).length +
        ((encNisanScalars s.sc).length + 2) * 2 ^ (Kqm * (encNisanScalars s.sc).length))
      (fun s => (encNisanState s).length)
      (fun p =>
        (p.1.hs.length + 1) *
          ((encNisanState p.1).length + (p.1.coinBound + 2) * 2 ^ (Kqm * p.1.coinBound)) +
        ((encNisanScalars p.1.sc).length + 8) *
          2 ^ (Kqm * ((encNisanScalars p.1.sc).length + 6)))
      w st active (nisanROf Kqm C_sc C_st (nisanLevelSlope d) w.length) := by
  dsimp only [nisanROf]
  set ℓ := Nat.log2 w.length
  set C_d := nisanLevelSlope d
  have hsc := hlen.scalars_len_le
  have hmc := hlen.coinBound_le
  have hstL : (encNisanState st).length ≤ nisanLOf C_st w.length :=
    hlen.state_len_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ C_st))
  have hhs_len : st.hs.length ≤ C_d * (ℓ + 1) :=
    hv.lvl_eq.symm.le.trans (hv.lvl_le.trans (pOf_dLvl M D d w ▸ dLvl_le_mul_log2_succ d w.length))
  refine ⟨?_, ?_, fun _ => ?_⟩
  · have hq1 : (encNisanState st).length +
        ((encNisanScalars st.sc).length + 2) * 2 ^ (Kqm * (encNisanScalars st.sc).length) ≤
        nisanLOf C_st w.length +
          (C_sc * (ℓ + 1) + 2) * 2 ^ (Kqm * (C_sc * (ℓ + 1))) := by gcongr
    exact hq1.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < C_d * (ℓ + 1) + 1)).trans (by omega))
  · exact hstL.trans ((Nat.le_add_right _ 1).trans
      ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_add_left ..)))
  · have hn : (st.hs.length + 1) *
          ((encNisanState st).length + (st.coinBound + 2) * 2 ^ (Kqm * st.coinBound)) +
        ((encNisanScalars st.sc).length + 8) *
          2 ^ (Kqm * ((encNisanScalars st.sc).length + 6)) ≤
        (C_d * (ℓ + 1) + 1) *
          (nisanLOf C_st w.length + (C_sc * (ℓ + 1) + 2) * 2 ^ (Kqm * (C_sc * (ℓ + 1)))) +
        (C_sc * (ℓ + 1) + 8) * 2 ^ (Kqm * (C_sc * (ℓ + 1) + 6)) := by gcongr
    exact hn.trans (Nat.le_add_right _ _)

/-- Polynomial upper bounds on the numerical values of `pOf M D d w` as functions of `w.length`. -/
private structure NisanParamsPolyBounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) (w : List Bool) : Prop where
  dLvl_le : (pOf M D d w).dLvl ≤ nisanLevelSlope d * (w.length + 1)
  twoPowDLvl_le :
    (pOf M D d w).twoPowDLvl ≤ 2 ^ nisanLevelSlope d * (w.length + 1) ^ nisanLevelSlope d
  twoPowB_le :
    (pOf M D d w).twoPowB ≤ 2 ^ nisanBlockSlope k D d * (w.length + 1) ^ nisanBlockSlope k D d
  twoPow3B1_le :
    (pOf M D d w).twoPow3B1 ≤
      2 ^ (3 * nisanBlockSlope k D d) * (w.length + 1) ^ (3 * nisanBlockSlope k D d)
  N_le :
    (pOf M D d w).N ≤ 2 ^ (2 * nisanVertexExp k D) * (w.length + 1) ^ (2 * nisanVertexExp k D)

/-- Polynomial upper bounds on the `pOf M D d w` parameter values as functions of `w.length`. -/
private theorem nisan_params_poly_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) (w : List Bool) :
    NisanParamsPolyBounds M D d w := by
  set n := w.length
  set ℓ := Nat.log2 n
  have hd_le : (pOf M D d w).dLvl ≤ nisanLevelSlope d * (ℓ + 1) :=
    pOf_dLvl M D d w ▸ dLvl_le_mul_log2_succ d n
  have hb_le : (pOf M D d w).b ≤ nisanBlockSlope k D d * (ℓ + 1) :=
    pOf_b M D d w ▸ b_le_Cb_mul_log2_succ (nisanVertexExp k D) d n
  refine ⟨hd_le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self n) 1)),
    (pOf_twoPowDLvl M D d w).le.trans (two_pow_le_poly hd_le),
    (pOf_twoPowB M D d w).le.trans (two_pow_le_poly hb_le),
    (pOf_twoPow3B1 M D d w).le.trans (two_pow_le_poly ((Nat.sub_le _ 1).trans (by linarith))), ?_⟩
  rw [pOf_N, vertexBound_eq_pow]
  have hm2 : n + 2 ≤ 2 ^ (2 * (ℓ + 1)) := by
    have hlt : n < 2 ^ (ℓ + 1) := Nat.lt_log2_self
    have h2 : n + 2 ≤ 2 ^ (ℓ + 2) := by
      rw [pow_succ]
      omega
    exact h2.trans (Nat.pow_le_pow_right two_pos (by omega))
  exact (Nat.pow_le_pow_left hm2 _).trans <| by
    rw [← pow_mul]
    exact two_pow_le_poly (le_of_eq (mul_right_comm 2 (ℓ + 1) (nisanVertexExp k D)))

/-- Polynomial bound on the total deterministic simulation time of `nisanQM`. -/
private theorem nisan_total_time_poly {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)
    (D d Kinit Kqm C_sc C_st : ℕ) (steps : α → ℕ)
    (hsteps_le : ∀ a,
      steps a ≤
        (pOf M D d (enc a)).dLvl *
          ((pOf M D d (enc a)).twoPow3B1 *
            ((pOf M D d (enc a)).N * (pOf M D d (enc a)).N *
              pairStepsOf (pOf M D d (enc a)).N (pOf M D d (enc a)).twoPowB
                (pOf M D d (enc a)).twoPowDLvl)) +
        ((pOf M D d (enc a)).twoPowB * ((pOf M D d (enc a)).twoPowDLvl + 1) + 1)) :
    ∃ C_t c_exp : ℕ, ∀ a : α,
      ((enc a).length + 2) * 2 ^ (Kinit * Nat.log2 (enc a).length) +
        nisanROf Kqm C_sc C_st (nisanLevelSlope d) (enc a).length +
        steps a * ((enc a).length + 1) *
          (nisanROf Kqm C_sc C_st (nisanLevelSlope d) (enc a).length +
            nisanLOf C_st (enc a).length ^ 2 + 1) ≤
      C_t * ((enc a).length + 1) ^ c_exp + C_t := by
  let E_N := nisanVertexExp k D
  let C_b := nisanBlockSlope k D d
  let C_d := nisanLevelSlope d
  let poly (C n : ℕ) : ℕ := 2 ^ C * (n + 1) ^ C
  let boundR (n : ℕ) : ℕ :=
    (C_d * (n + 1) + 1) * ((C_st + 1) * (n + 1) ^ 2 + (C_sc * (n + 1) + 2) * poly (Kqm * C_sc) n) +
    (C_sc * (n + 1) + 8) * poly (Kqm * (C_sc + 6)) n +
    ((C_st + 1) * (n + 1) ^ 2 + 1) ^ 2
  let boundS (n : ℕ) : ℕ :=
    C_d * (n + 1) * (poly (3 * C_b) n *
      (poly (2 * E_N) n * poly (2 * E_N) n *
        pairStepsOf (poly (2 * E_N) n) (poly C_b n) (poly C_d n))) +
    (poly C_b n * (poly C_d n + 1) + 1)
  let boundT (n : ℕ) : ℕ :=
    (n + 2) * poly Kinit n + boundR n +
    boundS n * (n + 1) * (boundR n + ((C_st + 1) * (n + 1) ^ 2) ^ 2 + 1)
  have hpb : PolynomiallyBounded boundT := by
    dsimp only [boundT, boundR, boundS, pairStepsOf, poly]
    fun_prop
  obtain ⟨C_t, c_exp, hCt⟩ := polynomiallyBounded_iff_le.mp hpb
  refine ⟨C_t, c_exp, fun a => ?_⟩
  set n := (enc a).length
  have hℓn : Nat.log2 n + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.log2_le_self n) 1
  have hL_le : nisanLOf C_st n ≤ (C_st + 1) * (n + 1) ^ 2 := by
    dsimp only [nisanLOf]
    gcongr
  have hR_le : nisanROf Kqm C_sc C_st C_d n ≤ boundR n := by
    have h1 : 2 ^ (Kqm * (C_sc * (Nat.log2 n + 1))) ≤ poly (Kqm * C_sc) n :=
      two_pow_le_poly (le_of_eq (Nat.mul_assoc ..).symm)
    have h2 : 2 ^ (Kqm * (C_sc * (Nat.log2 n + 1) + 6)) ≤ poly (Kqm * (C_sc + 6)) n :=
      two_pow_le_poly (by nlinarith)
    dsimp only [nisanROf, boundR, poly] at h1 h2 ⊢
    gcongr
  obtain ⟨hP_dLvl, hP_2d, hP_2b, hP_23b, hP_N⟩ := nisan_params_poly_bounds M D d (enc a)
  have hsteps_bd : steps a ≤ boundS n := by
    refine (hsteps_le a).trans ?_
    dsimp only [pairStepsOf, boundS, poly]
    gcongr
  have hinit_bd : 2 ^ (Kinit * Nat.log2 n) ≤ poly Kinit n := two_pow_le_poly (by nlinarith)
  have hall_le : (n + 2) * 2 ^ (Kinit * Nat.log2 n) + nisanROf Kqm C_sc C_st C_d n +
      steps a * (n + 1) * (nisanROf Kqm C_sc C_st C_d n + nisanLOf C_st n ^ 2 + 1) ≤ boundT n := by
    dsimp only [boundT, poly] at hinit_bd ⊢
    gcongr
  exact hall_le.trans ((hCt n).trans (Nat.le_add_right _ _))

/-- Simultaneous `ComputableInOWithOutput` certificate for the halting majority decision of
`nisanQM M`. -/
private theorem nisanQM_decideFn_inO {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)
    (D d Kinit Kqm C_sc C_st : ℕ) (steps : α → ℕ)
    (hstartO :
      ComputableInOWithOutput (fun a : α => mkNisanStart k M D d (enc a).length) enc encNisanState
      (fun a => ((enc a).length + 2) * 2 ^ (Kinit * Nat.log2 (enc a).length))
      (fun a => Nat.log2 (enc a).length))
    (hcomp : NisanQMComponentsInO M Kqm)
    (hlen_bd : ∀ (w : List Bool) (s : NisanState),
      ValidState M D d w s → (pOf M D d w).u0 < (pOf M D d w).N →
      ValidStateLengths C_sc C_st w s)
    (hu0 : ∀ a, (pOf M D d (enc a)).u0 < (pOf M D d (enc a)).N)
    (hsteps_pos : ∀ a, 1 ≤ steps a)
    (hhalt : ∀ a, (nisanQM M).halted
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)) = true)
    (hpre : ∀ a, ∀ t < steps a, (nisanQM M).halted
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) t) = false)
    (hvalid : ∀ a, ∀ t ≤ steps a,
      ValidState M D d (enc a)
        ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) t))
    (hpEnd : ∀ a,
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.p =
        pOf M D d (enc a)) :
    ComputableInOWithOutput
      (fun a : α => decide ((pOf M D d (enc a)).twoPowB <
        ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt +
        ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt))
      enc encBool
      (fun a => ((enc a).length + 2) * 2 ^ (Kinit * Nat.log2 (enc a).length) +
        nisanROf Kqm C_sc C_st (nisanLevelSlope d) (enc a).length +
        steps a * ((enc a).length + 1) *
          (nisanROf Kqm C_sc C_st (nisanLevelSlope d) (enc a).length +
            nisanLOf C_st (enc a).length ^ 2 + 1))
      (fun a => Nat.log2 (enc a).length +
        nisanQOf C_st (nisanBlockSlope k D d) (enc a).length +
        nisanLOf C_st (enc a).length) := by
  let E_N := nisanVertexExp k D
  let C_b := nisanBlockSlope k D d
  let C_d := nisanLevelSlope d
  refine queryMachine_computableInOFrom (nisanQM M) (fun _ => rfl)
    hstartO hcomp.query_inO hcomp.next_inO hcomp.halted_inO hcomp.finish_inO steps
    (fun a => nisanROf Kqm C_sc C_st C_d (enc a).length)
    (fun a => nisanQOf C_st C_b (enc a).length) (fun a => nisanLOf C_st (enc a).length)
    hsteps_pos hhalt hpre (fun a => ?_) (fun a => ?_) (fun a t ht => ?_) (fun a t ht => ?_)
    (fun a t ht => ?_) (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ (fun _ => rfl)]
    change encBool (decide ((pOf M D d (enc a)).twoPowB < _)) =
      encBool (decide (((nisanQM M).runFrom (enc a) _ (steps a)).sc.p.twoPowB < _))
    rw [hpEnd a]
  · exact (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · exact (hlen_bd (enc a) _ (hvalid a t ht) (hu0 a)).state_len_le.trans
      (Nat.mul_le_mul_right _ (Nat.le_succ C_st))
  · exact nisanQM_step_time_le (Kqm := Kqm) (hvalid a t ht)
      (hlen_bd (enc a) _ (hvalid a t ht) (hu0 a))
  · have hv := hvalid a t ht
    have hstQ := (hlen_bd (enc a) _ hv (hu0 a)).state_len_le
    have hb_le : ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) t).sc.p.b ≤
        C_b * (Nat.log2 (enc a).length + 1) ^ 2 := by
      rw [hv.p_eq, pOf_b]
      exact (b_le_Cb_mul_log2_succ E_N d (enc a).length).trans
        (Nat.mul_le_mul_left C_b (Nat.le_self_pow two_ne_zero _))
    dsimp only [nisanQOf]
    exact ⟨by nlinarith, by nlinarith, fun _ => by nlinarith⟩
  · have hstL : (encNisanState ((nisanQM M).runFrom (enc a)
        (mkNisanStart k M D d (enc a).length) (steps a))).length ≤ nisanLOf C_st (enc a).length :=
      (hlen_bd (enc a) _ (hvalid a (steps a) le_rfl) (hu0 a)).state_len_le.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ C_st))
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right hstL 1) 2).trans (Nat.le_add_left ..)
  · have hst := (hlen_bd (enc a) _ (hvalid a (steps a) le_rfl) (hu0 a)).state_len_le
    dsimp only [nisanQOf]
    nlinarith
  · simp only [encBool_apply, List.length_singleton, nisanLOf]
    exact (Nat.one_le_pow 2 _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Internal `TISP` form of `BPL_subset_SC_two` ([Nisan1994]). -/
private theorem BPL_subset_TISP_poly_log2_sq {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ BPL enc) :
    ∃ c : ℕ, A ∈ TISP enc (fun n => (n + 1) ^ c) (fun n => (Nat.log2 n + 1) ^ 2) := by
  classical
  -- Step 1: obtain the polynomial-clock `BPL` machine and all `nisanQM` resource certificates.
  obtain ⟨k, State, hfin, M, c_sp, d, hlog, hacc⟩ := exists_polyClock_of_mem_BPL hA
  let := Fintype.ofFinite State
  let D := radixExponent State c_sp
  obtain ⟨Kinit, hstartO⟩ :=
    computableInSpace_exists_inO_two_pow (nisanStart_inSpace (enc := enc) M D d)
  obtain ⟨Kqm, hcomp⟩ := nisanQM_components_inO M
  obtain ⟨C_sc, C_st, hlen_bd⟩ := validState_lengths_le M D d
  have htraj (a : α) := runFrom_full M d (enc a) c_sp (hlog.runsInSpace a)
  choose hsFinal steps hrun using htraj
  -- Step 2: verify correctness of the halting majority decision against `A`.
  let decideFn (a : α) : Bool :=
    decide ((pOf M D d (enc a)).twoPowB <
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt +
      ((nisanQM M).runFrom (enc a) (mkNisanStart k M D d (enc a).length) (steps a)).sc.accCnt)
  have hdec_iff (a : α) : decideFn a = true ↔ a ∈ A :=
    nisan_decideFn_iff M c_sp d (enc a) (hlog.runsInTime a) (hacc a) _
      (nisan_acc_approx_exact M c_sp d (enc a) (hlog.runsInSpace a) (hsFinal a) _
        (hrun a).hs_length (hrun a).good_seeds (hrun a).accCnt_end)
  -- Step 3: combine `ComputableInOWithOutput` with polynomial time and `O(log² n)` space bounds.
  let C_b := nisanBlockSlope k D d
  have hO_dec := nisanQM_decideFn_inO M D d Kinit Kqm C_sc C_st steps hstartO hcomp hlen_bd
    (fun a => pOf_u0_lt M d (enc a) c_sp (hlog.runsInSpace a))
    (fun a => (hrun a).steps_pos) (fun a => (hrun a).halted_end)
    (fun a => (hrun a).notHalted_lt) (fun a => (hrun a).valid_le) (fun a => (hrun a).params_end)
  obtain ⟨C_t, c_exp, hCt⟩ :=
    nisan_total_time_poly M D d Kinit Kqm C_sc C_st steps (fun a => (hrun a).steps_le)
  have hspace_le (a : α) : Nat.log2 (enc a).length + nisanQOf C_st C_b (enc a).length +
      nisanLOf C_st (enc a).length ≤
      (2 * C_st + C_b + 3) * (Nat.log2 (enc a).length + 1) ^ 2 + (2 * C_st + C_b + 3) := by
    dsimp only [nisanQOf, nisanLOf]
    nlinarith
  have hmem_tisp : A ∈ TISP enc (fun n => C_t * (n + 1) ^ c_exp + C_t)
      (fun n => (2 * C_st + C_b + 3) * (Nat.log2 n + 1) ^ 2 + (2 * C_st + C_b + 3)) :=
    (Set.ext hdec_iff : {a | decideFn a = true} = A) ▸
      setOf_mem_TISP_of_computableInO hO_dec hCt hspace_le
  exact ⟨c_exp, TISP_mono_of_le_mul_add (C := max C_t (2 * C_st + C_b + 3))
    (fun _ => by gcongr <;> exact le_max_left ..)
    (fun _ => by gcongr <;> exact le_max_right ..) hmem_tisp⟩

/-- **`BPL ⊆ SC²`** ([Nisan1994]; cf. [AroraBarak09]): every two-sided-error randomized
logarithmic-space language is decided deterministically in simultaneous polynomial time and
`O((log₂ n + 1) ^ 2)` space. -/
theorem BPL_subset_SC_two {α : Type} {enc : α ↪ List Bool} :
    BPL enc ⊆ SCk 2 enc :=
  fun _ hA => mem_SCk.mpr (BPL_subset_TISP_poly_log2_sq hA)

/-- **`RL ⊆ SC²`** ([Nisan1994]): one-sided-error randomized logarithmic space lies in the second
level of Steve's Class. -/
theorem RL_subset_SC_two {α : Type} {enc : α ↪ List Bool} :
    RL enc ⊆ SCk 2 enc :=
  RL_subset_BPL.trans BPL_subset_SC_two

/-- **`BPL ⊆ SC`** ([Nisan1994]): two-sided-error randomized logarithmic space lies in Steve's
Class. -/
theorem BPL_subset_SC {α : Type} {enc : α ↪ List Bool} :
    BPL enc ⊆ SC enc :=
  BPL_subset_SC_two.trans (SCk_subset_SC 2)

end MainTheorems

end Cslib.Complexity
