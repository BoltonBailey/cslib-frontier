/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.Hastad.AverageCase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Parity Correlation Bounds for Bounded-Depth Circuits and Alternating Formulas

Establishes asymptotic average-case parity inapproximability for unbounded fan-in bounded-depth
Boolean circuits and alternating formulas, derived from the library's finite Håstad
switching-lemma correlation estimate
`Cslib.Circuits.Boolean.Hastad.abs_parity_agree_sub_half_le` ([Hastad1986]):

- `Cslib.Circuits.Boolean.Hastad.cai_parity_circuit_error_lower_bound`: DAG-circuit library
  derivation for `Circuit Unbounded.signature n 1` of AND/OR depth at most `k` (`k ≥ 2`,
  negations free via `Circuit.depthWith Unbounded.andOrCost`, generalizing `Circuit.depth ≤ k`)
  and total gate count `C.size ≤ Real.exp (n ^ (1 / (4 * (k + 1))))`.
- `Cslib.Circuits.Boolean.Hastad.cai_parity_altFormula_error_lower_bound`: [Cai1989],
  Theorem 2.1 (§2, pp. 69–72) in the alternating-formula literal-occurrence model. For every
  `k ≥ 2`, there exists `α : ℕ → ℝ` converging to `1 / 2` such that for every input width
  `n : ℕ`, depth `d ≤ k`, root operation `op : AltOp`, and alternating formula
  `f : AltFormula n d` whose literal-occurrence count `(AltFormula.toFormula op f).leafSize` is
  at most `Real.exp (n ^ (1 / (4 * (k + 1))))`, `f` disagrees with `parity n` on strictly more
  than `α n * 2 ^ n` inputs.

## Comparison with Cai (1989), §2 (pp. 69–72) and Theorem 2.1

* **Input width:** Both theorems quantify over arbitrary input width `n : ℕ` (so power-of-two
  widths `2 ^ m` follow directly by composition with `2 ^ ·`).
* **Alternating-formula model and literal-occurrence size:** [Cai1989], §2 (pp. 69–72) defines
  alternating formulas with literals (`xᵢ`, `¬xᵢ`) at the bottom and defines formula size by
  counting `1` at each literal occurrence and summing through the gates of the formula. In Lean,
  `AltFormula n d` models depth-`d` alternating formulas with literals at depth `0`, and
  `(AltFormula.toFormula op f).leafSize` sums `1` at every literal occurrence through the tree
  (nullary constant gates `[]` contribute `0` leaves, making the bound strictly stronger on
  padded formulas). Pruning zero-leaf constant subtrees bounds equivalent AND/OR gates by
  `d * leafSize`, and `AltFormula.exists_circuit` compiles the pruned formula to an
  `Unbounded.signature` circuit of AND/OR depth at most `d ≤ k` and total gate count at most
  `k * leafSize + n + 1` (sharing `n` input negations via `AltFormula.literalsCircuit`). The
  exponent margin `1 / k > 1 / (4 * (k + 1))` absorbs this polynomial compilation overhead
  asymptotically.
* **DAG-circuit model:** `cai_parity_circuit_error_lower_bound` applies to general DAG circuits
  `C : Circuit Unbounded.signature n 1` with `C.depthWith Unbounded.andOrCost ≤ k` (negations
  free; every circuit with `C.depth ≤ k` satisfies this via `Circuit.depthWith_le_depth`) and
  total gate count `C.size` (counting `.not`, `.and`, `.or`, and nullary gates, excluding input
  wires). Both theorems use the base-`e` threshold `Real.exp (n ^ (1 / (4 * (k + 1))))`, which
  strictly implies the base-2 threshold `2 ^ (n ^ (1 / (4 * (k + 1))))`.

## Main results

* `Cslib.Circuits.Boolean.Hastad.cai_parity_circuit_error_lower_bound`: asymptotic average-case
  parity error lower bound for `Unbounded.signature` DAG circuits of AND/OR depth at most `k` and
  gate count at most `Real.exp (n ^ (1 / (4 * (k + 1))))`.
* `Cslib.Circuits.Boolean.Hastad.cai_parity_altFormula_error_lower_bound`: [Cai1989],
  Theorem 2.1 for alternating formulas `AltFormula n d` (`d ≤ k`) measured by literal occurrences
  `(AltFormula.toFormula op f).leafSize`.

## References

* [J.-Y. Cai, *With probability one, a random oracle separates PSPACE from the polynomial-time
  hierarchy*][Cai1989], Section 2 (pp. 69–72) and Theorem 2.1
* [J. Håstad, *Almost Optimal Lower Bounds for Small Depth Circuits*][Hastad1986]
-/

public section

namespace Cslib.Circuits.Boolean.Hastad

open Filter Finset
open Cslib Cslib.BitString Cslib.Circuits
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open scoped Topology

/-! ### Alternating-formula zero-leaf pruning and circuit compilation -/

/-- The neutral Boolean value of an alternating gate (`true` for `.and`, `false` for `.or`). -/
private def altNeutral : AltOp → Bool
  | .and => true
  | .or => false

private theorem eval_eq_altNeutral_iff {n d : ℕ} (op : AltOp) (fs : AltFormula n (d + 1))
    (x : BitString n) :
    AltFormula.eval op fs x = altNeutral op ↔
      ∀ g ∈ fs, AltFormula.eval op.dual g x = altNeutral op := by
  cases op <;> simp [AltFormula.eval, altNeutral, AltOp.dual]

private theorem eval_eq_not_altNeutral_iff {n d : ℕ} (op : AltOp) (fs : AltFormula n (d + 1))
    (x : BitString n) :
    AltFormula.eval op fs x = !altNeutral op ↔
      ∃ g ∈ fs, AltFormula.eval op.dual g x = !altNeutral op := by
  cases op <;> simp [AltFormula.eval, altNeutral, AltOp.dual]

private theorem leafSize_toFormula_succ {n d : ℕ} (op : AltOp) (fs : AltFormula n (d + 1)) :
    (AltFormula.toFormula op fs).leafSize =
      (fs.map fun g => (AltFormula.toFormula op.dual g).leafSize).sum := by
  cases op <;> simp only [AltFormula.toFormula, Formula.leafSize_gate, AltOp.dual] <;>
    (rw [← List.sum_ofFn]; (conv_rhs => rw [← List.ofFn_get fs, List.map_ofFn]); rfl)

/-- Every alternating formula of depth `d` either computes a constant Boolean function or is
equivalent to an alternating formula of depth `d` whose gate count is at most
`d * (AltFormula.toFormula op f).leafSize`, with at least one literal leaf. -/
private theorem altFormula_const_or_pruned {n d : ℕ} (op : AltOp) (f : AltFormula n d) :
    (∃ b : Bool, ∀ x, AltFormula.eval op f x = b) ∨
      ∃ f' : AltFormula n d,
        (∀ x, AltFormula.eval op f' x = AltFormula.eval op f x) ∧
          AltFormula.size f' ≤ d * (AltFormula.toFormula op f).leafSize ∧
          1 ≤ (AltFormula.toFormula op f).leafSize := by
  induction d generalizing op with
  | zero =>
    right
    exact ⟨f, fun _ => rfl, by simp [AltFormula.size], by simp [AltFormula.toFormula]⟩
  | succ d ih =>
    by_cases habs : ∃ g ∈ f, ∀ x, AltFormula.eval op.dual g x = !altNeutral op
    · left
      obtain ⟨g, hg, hgx⟩ := habs
      exact ⟨!altNeutral op, fun x => (eval_eq_not_altNeutral_iff op f x).2 ⟨g, hg, hgx x⟩⟩
    · classical
      let isNonConst (g : AltFormula n d) : Prop :=
        ¬ ∃ b : Bool, ∀ x, AltFormula.eval op.dual g x = b
      let kept : List (AltFormula n d) := f.filter fun g => decide (isNonConst g)
      have hdrop_neutral :
          ∀ g ∈ f, ¬ isNonConst g → ∀ x, AltFormula.eval op.dual g x = altNeutral op := by
        intro g hg hnc
        obtain ⟨b, hb⟩ := not_not.1 hnc
        by_cases hbn : b = altNeutral op
        · exact hbn ▸ hb
        · have hb' : b = !altNeutral op := by
            cases op <;> cases b <;> simp_all [altNeutral]
          exact (habs ⟨g, hg, hb' ▸ hb⟩).elim
      by_cases hnil : kept = []
      · left
        refine ⟨altNeutral op, fun x => (eval_eq_altNeutral_iff op f x).2 fun g hg => ?_⟩
        apply hdrop_neutral g hg
        intro hnc
        have hmem : g ∈ kept := List.mem_filter.2 ⟨hg, decide_eq_true hnc⟩
        rw [hnil] at hmem
        cases hmem
      · right
        have hprune_ex (g : AltFormula n d) :
            ∃ g' : AltFormula n d, isNonConst g →
              (∀ x, AltFormula.eval op.dual g' x = AltFormula.eval op.dual g x) ∧
                AltFormula.size g' ≤ d * (AltFormula.toFormula op.dual g).leafSize ∧
                1 ≤ (AltFormula.toFormula op.dual g).leafSize := by
          rcases ih op.dual g with hc | ⟨g', hev, hsz, hlf⟩
          · exact ⟨g, fun hnc => (hnc hc).elim⟩
          · exact ⟨g', fun _ => ⟨hev, hsz, hlf⟩⟩
        choose prune hprune using hprune_ex
        let L (g : AltFormula n d) : ℕ := (AltFormula.toFormula op.dual g).leafSize
        have hkept_mem (g : AltFormula n d) (hg : g ∈ kept) : g ∈ f ∧ isNonConst g := by
          simpa [kept] using hg
        have hkept_pos : 1 ≤ (kept.map L).sum := by
          cases hkeq : kept with
          | nil => exact (hnil hkeq).elim
          | cons g₀ tl =>
            have hg₀ : g₀ ∈ kept := hkeq ▸ List.mem_cons_self
            have h1 : 1 ≤ L g₀ := (hprune g₀ (hkept_mem g₀ hg₀).2).2.2
            simp only [List.map_cons, List.sum_cons]
            omega
        have hkept_le : (kept.map L).sum ≤ (AltFormula.toFormula op f).leafSize := by
          rw [leafSize_toFormula_succ]
          exact (List.filter_sublist.map L).sum_le_sum fun _ _ => Nat.zero_le _
        refine ⟨kept.map prune, fun x => ?_, ?_, hkept_pos.trans hkept_le⟩
        · suffices hiff : AltFormula.eval (d := d + 1) op (kept.map prune) x = altNeutral op ↔
              AltFormula.eval (d := d + 1) op f x = altNeutral op by
            cases ha : AltFormula.eval (d := d + 1) op (kept.map prune) x <;>
              cases hb : AltFormula.eval (d := d + 1) op f x <;>
              cases hc : altNeutral op <;> simp_all
          rw [eval_eq_altNeutral_iff, eval_eq_altNeutral_iff]
          constructor
          · intro h g hg
            by_cases hnc : isNonConst g
            · have hgk : g ∈ kept := List.mem_filter.2 ⟨hg, decide_eq_true hnc⟩
              have hev := (hprune g hnc).1 x
              rw [← hev]
              exact h (prune g) (List.mem_map_of_mem hgk)
            · exact hdrop_neutral g hg hnc x
          · intro h g' hg'
            obtain ⟨g, hgk, rfl⟩ := List.mem_map.1 hg'
            obtain ⟨hgf, hnc⟩ := hkept_mem g hgk
            rw [(hprune g hnc).1 x]
            exact h g hgf
        · have hsum_sz :
              ((kept.map prune).map AltFormula.size).sum ≤ d * (kept.map L).sum := by
            rw [List.map_map, ← List.sum_map_mul_left]
            exact List.sum_le_sum fun g hgk => (hprune g (hkept_mem g hgk).2).2.1
          have hstep : 1 + d * (kept.map L).sum ≤ (d + 1) * (kept.map L).sum := by
            rw [Nat.add_mul, one_mul]
            omega
          have hmul_le : (d + 1) * (kept.map L).sum ≤
              (d + 1) * (AltFormula.toFormula op f).leafSize :=
            Nat.mul_le_mul_left (d + 1) hkept_le
          simpa only [AltFormula.size] using (Nat.add_le_add_left hsum_sz 1).trans
            (hstep.trans hmul_le)

/-- Every alternating formula of depth `d ≤ k` (`1 ≤ k`) compiles to an equivalent
`Unbounded.signature` circuit of AND/OR depth at most `k` and total gate count at most
`k * (AltFormula.toFormula op f).leafSize + n + 1`, pruning zero-leaf constant subtrees and
sharing `n` input negations via `AltFormula.exists_circuit`. -/
private theorem exists_circuit_of_altFormula_leafSize {n d k : ℕ} (hk : 1 ≤ k) (hd : d ≤ k)
    (op : AltOp) (f : AltFormula n d) :
    ∃ C : Circuit Unbounded.signature n 1,
      (∀ x, C.eval Unbounded.interpretation x 0 = AltFormula.eval op f x) ∧
        C.depthWith Unbounded.andOrCost ≤ k ∧
        C.size ≤ k * (AltFormula.toFormula op f).leafSize + n + 1 := by
  rcases altFormula_const_or_pruned op f with ⟨b, hb⟩ | ⟨f', hev, hsz, _⟩
  · refine ⟨constCircuit (.id _) b, fun x => by simp [hb], ?_, by simp⟩
    cases b <;> (simp [constCircuit]; omega)
  · obtain ⟨C, hcomp, hdw, -, hcsz⟩ := AltFormula.exists_circuit op f'
    refine ⟨C, fun x => (congrFun (hcomp x) 0).trans (hev x), hdw.trans hd, ?_⟩
    have hdk : d * (AltFormula.toFormula op f).leafSize ≤
        k * (AltFormula.toFormula op f).leafSize := Nat.mul_le_mul_right _ hd
    omega

/-! ### Asymptotic parity error lower bounds -/

/-- Parametric asymptotic parity error lower bound for `Unbounded.signature` circuits of AND/OR
depth at most `k` (`k ≥ 2`) and total gate count at most
`M * Real.exp (n ^ (1 / (4 * (k + 1)))) + n + 1`, proved directly in `ℝ` from
`abs_parity_agree_sub_half_le`. -/
private theorem exists_parity_circuit_error_lower_bound_of_mul_add (k : ℕ) (hk : 2 ≤ k) (M : ℕ) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∀ (n : ℕ) (C : Circuit Unbounded.signature n 1),
        C.depthWith Unbounded.andOrCost ≤ k →
        (C.size : ℝ) ≤ (M : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))) + n + 1 →
        α n * (2 : ℝ) ^ n <
          (#{x : BitString n |
            C.eval Unbounded.interpretation x 0 ≠ parity n x} : ℝ) := by
  let m : ℕ := 4 * (k + 1)
  have hm_cast : (1 : ℝ) / (4 * (k + 1 : ℝ)) = ((m : ℕ) : ℝ)⁻¹ := by
    simp [m, one_div]
  let y : ℕ → ℝ := fun n => (n : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))
  have hy_tendsto : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  let s : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17⌋₊
  have hs_tendsto : Tendsto s atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    exact tendsto_nat_floor_atTop.comp (h1.atTop_div_const (by norm_num))
  have hratio : Tendsto (fun n : ℕ =>
      ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17 - 1) / y n) atTop atTop := by
    have hdiff_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ)) := by
      have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1 : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
      rw [sub_pos, div_lt_div_iff₀ hk1 hk0]
      linarith
    have hpow_top : Tendsto (fun n : ℕ =>
        (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ)))) atTop atTop :=
      (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
    have hdiv_top : Tendsto (fun n : ℕ =>
        (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ))) / 17 - 1)
        atTop atTop :=
      (hpow_top.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hdiv_top
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hNpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hden_ge1 : (1 : ℝ) ≤ y n := Real.one_le_rpow hN1 (by positivity)
    have hsplit : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / y n =
        (n : ℝ) ^ ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / (4 * (k + 1 : ℝ))) :=
      (Real.rpow_sub hNpos _ _).symm
    rw [sub_div, div_right_comm, hsplit]
    have hinv_le : (1 : ℝ) / y n ≤ 1 := div_le_one_of_le₀ hden_ge1 (by linarith)
    linarith
  have hev_s : ∀ᶠ n : ℕ in atTop, 2 ≤ s n := hs_tendsto.eventually (eventually_ge_atTop 2)
  have hev_dom : ∀ᶠ n : ℕ in atTop, 6 * y n ≤ (s n : ℝ) := by
    filter_upwards [hratio.eventually (eventually_ge_atTop 6),
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hNpos : (0 : ℝ) < y n := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
    have h1 := (le_div_iff₀ hNpos).mp hn
    have hfl : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17 - 1 < (s n : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17)
      linarith
    linarith
  have hev_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ Real.exp (y n) := by
    filter_upwards [hy_tendsto.eventually (eventually_ge_atTop (2 * ((m + 1).factorial : ℝ))),
      eventually_ge_atTop (1 : ℕ)] with n hy hn1
    have hy_nn : (0 : ℝ) ≤ y n := by positivity
    have hym : (y n) ^ m = (n : ℝ) := by
      dsimp only [y]
      rw [hm_cast]
      exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by positivity)
    have hfac : (y n) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (y n) :=
      Real.pow_div_factorial_le_exp (y n) hy_nn (m + 1)
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2n : 2 * (n : ℝ) ≤ (y n) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos, pow_succ, hym]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hev_M : ∀ᶠ n : ℕ in atTop, ((M + 1 : ℕ) : ℝ) ≤ y n :=
    hy_tendsto.eventually (eventually_ge_atTop ((M + 1 : ℕ) : ℝ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp ((hev_s.and hev_dom).and (hev_n.and hev_M))
  let α : ℕ → ℝ := fun n =>
    if n < n₀ then -1 else 1 / 2 - (2 : ℝ) ^ (-(s n : ℝ) / 2)
  refine ⟨α, ?_, ?_⟩
  · have hpow_zero : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(s n : ℝ) / 2)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ => -(s n : ℝ) / 2) atTop atBot := by
        have hcast : Tendsto (fun n : ℕ => (s n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hs_tendsto
        exact (tendsto_neg_atTop_atBot.comp hcast).atBot_div_const (by norm_num)
      have hexp : Tendsto (fun z : ℝ => (2 : ℝ) ^ z) atBot (𝓝 0) := by
        have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hmul : Tendsto (fun z : ℝ => Real.log 2 * z) atBot atBot :=
          Tendsto.const_mul_atBot hlog tendsto_id
        refine (Real.tendsto_exp_atBot.comp hmul).congr fun z => ?_
        simp only [Function.comp_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact hexp.comp hneg
    have hsub : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - (2 : ℝ) ^ (-(s n : ℝ) / 2))
        atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub hpow_zero
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [α, show ¬ n < n₀ by omega]
  · intro n C hdepth hsize
    by_cases hlt : n < n₀
    · simp only [α, hlt, ↓reduceIte]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hnn : (0 : ℝ) ≤ (#{x : BitString n |
          C.eval Unbounded.interpretation x 0 ≠ parity n x} : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [α, hlt, ↓reduceIte]
      obtain ⟨⟨hs2, hdom⟩, ⟨hn_exp, hM_le⟩⟩ := hn₀ n (by omega)
      have hpow_le : (17 * s n) ^ k ≤ n := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have hfl : (s n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / 17 :=
          Nat.floor_le (by positivity)
        have h17 : ((17 * s n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hpow_r : (((17 * s n : ℕ) : ℝ) ^ k) ≤ (n : ℝ) := by
          calc
            (((17 * s n : ℕ) : ℝ) ^ k)
                ≤ ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) h17 k
            _ = (n : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
                    one_div_mul_cancel hk0, Real.rpow_one]
        exact_mod_cast hpow_r
      have hcond : s n * (16 * s n + 1) ^ (k - 1) ≤ n / 17 := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hstep1 : 17 * s n * (16 * s n + 1) ^ (k - 1) ≤ (17 * s n) ^ k := by
          obtain ⟨e, he⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
          rw [he, Nat.add_sub_cancel, pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
        have hcomm : s n * (16 * s n + 1) ^ (k - 1) * 17 =
            17 * s n * (16 * s n + 1) ^ (k - 1) := by
          ring
        omega
      have habs := abs_parity_agree_sub_half_le C hs2 (e := k - 1) (by omega) hcond
      have hle :
          (#{x : BitString n | C.eval Unbounded.interpretation x 0 = parity n x} : ℝ) /
              (2 : ℝ) ^ n - 1 / 2 ≤
            (C.size : ℝ) / (2 : ℝ) ^ (s n + 1) :=
        (abs_le.mp habs).2
      have hpart :
          #{x : BitString n | C.eval Unbounded.interpretation x 0 = parity n x} +
            #{x : BitString n | C.eval Unbounded.interpretation x 0 ≠ parity n x} = 2 ^ n := by
        have hcard := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString n)))
          (p := fun x => C.eval Unbounded.interpretation x 0 = parity n x)
        simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          using hcard
      have hpartR :
          (#{x : BitString n | C.eval Unbounded.interpretation x 0 = parity n x} : ℝ) +
            (#{x : BitString n | C.eval Unbounded.interpretation x 0 ≠ parity n x} : ℝ) =
          (2 : ℝ) ^ n := by
        exact_mod_cast hpart
      have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdis_ge :
          (1 / 2 - (C.size : ℝ) / (2 : ℝ) ^ (s n + 1)) * (2 : ℝ) ^ n ≤
            (#{x : BitString n | C.eval Unbounded.interpretation x 0 ≠ parity n x} : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hle h2N_pos.le
        have hlhs :
            ((#{x : BitString n | C.eval Unbounded.interpretation x 0 = parity n x} : ℝ) /
              (2 : ℝ) ^ n - 1 / 2) * (2 : ℝ) ^ n =
            (#{x : BitString n | C.eval Unbounded.interpretation x 0 = parity n x} : ℝ) -
              (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
          field_simp [h2N_pos.ne']
        rw [hlhs] at hmul
        linarith
      have hexp_le : Real.exp (y n) ≤ (2 : ℝ) ^ (2 * y n) := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hy_nn : (0 : ℝ) ≤ y n := by positivity
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hM_two : ((M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      have hsize_s : (C.size : ℝ) ≤ (2 : ℝ) ^ ((s n : ℝ) / 2) := by
        calc
          (C.size : ℝ)
              ≤ ((M + 1 : ℕ) : ℝ) * Real.exp (y n) := by push_cast; linarith
          _ ≤ (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (2 * y n) :=
                mul_le_mul hM_two hexp_le (Real.exp_pos _).le (by positivity)
          _ = (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) + 2 * y n) := by
                rw [← Real.rpow_natCast (2 : ℝ) (M + 1),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (2 : ℝ) ^ ((s n : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hpow_half : (2 : ℝ) ^ ((s n : ℝ) / 2) / (2 : ℝ) ^ s n =
          (2 : ℝ) ^ (-(s n : ℝ) / 2) := by
        rw [← Real.rpow_natCast (2 : ℝ) (s n), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hsize_div : (C.size : ℝ) / (2 : ℝ) ^ (s n + 1) < (2 : ℝ) ^ (-(s n : ℝ) / 2) := by
        have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (-(s n : ℝ) / 2) := by positivity
        calc
          (C.size : ℝ) / (2 : ℝ) ^ (s n + 1)
              = ((C.size : ℝ) / (2 : ℝ) ^ s n) / 2 := by rw [pow_succ]; ring
          _ ≤ ((2 : ℝ) ^ ((s n : ℝ) / 2) / (2 : ℝ) ^ s n) / 2 := by
                gcongr
          _ = (2 : ℝ) ^ (-(s n : ℝ) / 2) / 2 := by rw [hpow_half]
          _ < (2 : ℝ) ^ (-(s n : ℝ) / 2) := half_lt_self hpos_r
      have hstrict :
          ((C.size : ℝ) / (2 : ℝ) ^ (s n + 1)) * (2 : ℝ) ^ n <
            (2 : ℝ) ^ (-(s n : ℝ) / 2) * (2 : ℝ) ^ n :=
        mul_lt_mul_of_pos_right hsize_div h2N_pos
      linarith

/-- **Asymptotic average-case parity error lower bound for unbounded fan-in DAG circuits**
(library derivation inspired by [Cai1989], Theorem 2.1, proved via the library's Håstad
switching-lemma correlation estimate `abs_parity_agree_sub_half_le` [Hastad1986]).

For every `k ≥ 2`, there exists `α : ℕ → ℝ` converging to `1 / 2` such that for every input width
`n : ℕ` and every `Circuit Unbounded.signature n 1` of AND/OR depth at most `k`
(`C.depthWith Unbounded.andOrCost ≤ k`, negations free in depth; hence in particular every circuit
with `C.depth ≤ k`) and total gate count `C.size ≤ Real.exp (n ^ (1 / (4 * (k + 1))))` (counting
`.not`, `.and`, `.or`, and nullary gates, excluding input wires), `C` disagrees with `parity n` on
strictly more than `α n * 2 ^ n` inputs.

See `cai_parity_altFormula_error_lower_bound` for the alternating-formula literal-occurrence
statement matching [Cai1989], §2 (pp. 69–72) and Theorem 2.1. -/
theorem cai_parity_circuit_error_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∀ (n : ℕ) (C : Circuit Unbounded.signature n 1),
        C.depthWith Unbounded.andOrCost ≤ k →
        (C.size : ℝ) ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))) →
        α n * (2 : ℝ) ^ n <
          (#{x : BitString n |
            C.eval Unbounded.interpretation x 0 ≠ parity n x} : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_parity_circuit_error_lower_bound_of_mul_add k hk 1
  refine ⟨α, hα, fun n C hd hsz => hbound n C hd ?_⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Cai's asymptotic parity error lower bound for alternating formulas** ([Cai1989], §2
pp. 69–72 and Theorem 2.1, derived here via Håstad's switching-lemma correlation estimate
`abs_parity_agree_sub_half_le` [Hastad1986] and `AltFormula.exists_circuit`).

For every `k ≥ 2`, there exists a sequence `α : ℕ → ℝ` converging to `1 / 2` such that for every
input width `n : ℕ`, depth `d ≤ k`, root operation `op : AltOp`, and alternating formula
`f : AltFormula n d` whose literal-occurrence count `(AltFormula.toFormula op f).leafSize` is at
most `Real.exp (n ^ (1 / (4 * (k + 1))))`, `f` disagrees with `parity n` on strictly more than
`α n * 2 ^ n` inputs.

Matches [Cai1989], §2 (pp. 69–72): literal occurrences at the bottom of an alternating formula
each count `1` and sum through the alternating gates (`Formula.leafSize` on
`AltFormula.toFormula op f`, with nullary constant gates contributing `0` leaves). Zero-leaf
constant subtrees are pruned before compiling via `AltFormula.exists_circuit`, and the resulting
`k * leafSize + n + 1` gate overhead is absorbed by the `1 / k > 1 / (4 * (k + 1))` exponent
margin. -/
theorem cai_parity_altFormula_error_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∀ (n d : ℕ), d ≤ k → ∀ (op : AltOp) (f : AltFormula n d),
        ((AltFormula.toFormula op f).leafSize : ℝ) ≤
          Real.exp ((n : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))) →
        α n * (2 : ℝ) ^ n <
          (#{x : BitString n | AltFormula.eval op f x ≠ parity n x} : ℝ) := by
  obtain ⟨α, hα, hbound⟩ := exists_parity_circuit_error_lower_bound_of_mul_add k hk k
  refine ⟨α, hα, fun n d hd op f hlf => ?_⟩
  obtain ⟨C, hev, hdw, hsz⟩ := exists_circuit_of_altFormula_leafSize (by omega) hd op f
  have hcsz : (C.size : ℝ) ≤
      (k : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / (4 * (k + 1 : ℝ)))) + n + 1 := by
    have hszR : (C.size : ℝ) ≤
        (k : ℝ) * ((AltFormula.toFormula op f).leafSize : ℝ) + n + 1 := by
      exact_mod_cast hsz
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have heq : #{x : BitString n | C.eval Unbounded.interpretation x 0 ≠ parity n x} =
      #{x : BitString n | AltFormula.eval op f x ≠ parity n x} := by
    congr 1
    ext x
    simp [hev]
  rw [← heq]
  exact hbound n C hdw hcsz

end Cslib.Circuits.Boolean.Hastad
