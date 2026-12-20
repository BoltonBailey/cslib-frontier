/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT.Expand
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# Faster-than-brute-force satisfiability for `ACC⁰[m] ∘ THR` circuits

This module formalizes the **decision (`SAT`) form** after Williams's faster-than-brute-force
algorithm for constant-depth `ACC⁰[m] ∘ THR` circuits ([Williams2014Thr], Theorem 1.2, p. 3 and
Section 2.1, pp. 10–11; conference version in STOC 2014). While [Williams2014Thr], Theorem 1.2
proves the stronger **counting (`#SAT`)** theorem in time `2 ^ (n - n ^ ε)` via `2ℓ` symmetric
`Bit_i` circuits (which remains open), `exists_accThrSAT_decider` proves the decision (`SAT`)
form via a single prefix OR-expansion: for every modulus `m : ℕ` and top-depth bound `d`, there
exist constants `0 < ε < δ < 1` and `c₀ > 0` and a native multi-tape Turing machine decider
`decideSAT` that decides satisfiability of single-output `AccThrCircuit` instances of top depth
at most `d` and weight-counting encoding length `(encAccThrCircuit 1 c).length ≤ 2 ^ (n ^ ε)` on
`n` inputs in time `O(2 ^ (n - c₀ * n ^ δ))`. This decision theorem serves as the SAT-algorithm
step toward [MurrayWilliams2018], Theorem 1.3 (the circuit lower bound itself remains open).

## Source mapping

* **Circuit size and weight convention**: [Williams2014Thr] (Section 1.1, p. 5; Section 2, p. 7
  and fn. 3) measures circuit size by wire count with `O(n log n)`-bit integer weights (reducing
  arbitrary real weights on `n` inputs to `O(n log n)`-bit integers). Here `encAccThrCircuit 1`
  is a weight-counting binary encoding whose length bounds input count, gate count, wire count,
  and all weight and threshold bit-widths; `RealAccThrCircuit.exists_length_encAccThrCircuit_le`
  (`ACC0.Threshold`) bridges arbitrary real-weight `ACC⁰ ∘ THR` circuits to `O(n log n)`-bit
  integer weights with polynomial encoding-length overhead.
* **Depth and modulus conventions**: `c.2.topDepth` counts the depth of the top `ACC⁰[m]` circuit
  over `Unbounded.extSignature` (`NOT`, unbounded `AND`/`OR`, `MOD_m`), excluding the single
  bottom `THR` layer. For `m = 0`, `MOD_0` is unbounded disjunction (`modGate_zero`), so
  `ThrSAT.modZeroToModOne` normalizes every `MOD_0` gate to an unbounded `OR` gate in polynomial
  time without increasing depth or encoding length and delegates to `m = 1`.
* **Asymptotic parameters**: `(ε, δ, c₀, M)` instantiate `ε = (4 * p_root)⁻¹`, `δ = p_root⁻¹`,
  `c₀ = 1 / 2` (with `p_root = 4 * (5 ^ ((d + 1) * (m + 2)) + 1)`), yielding
  `(T c : ℝ) ≤ M * 2 ^ (n - c₀ * n ^ δ) + M` on native multi-tape Turing machines
  (`ComputableInOWithOutput`).

## Proof outline

1. **Prefix OR-expansion (`ThrSAT.expandAccThr`)**: given `c : Σ n, AccThrCircuit n 1` and
   `ℓ = Nat.nthRoot p_root c.1`, fix the first `k = min ℓ c.1` inputs in all `N = 2 ^ k` ways.
   Bottom threshold gates absorb fixed prefix bits into their thresholds, and the top `ACC⁰[m]`
   circuit is replicated `N` times below a single top-level unbounded OR gate (depth `≤ d + 1`).
2. **Algorithmic `ACC⁰ → SYM ∘ AND` compilation (`compileSymAndFixed`)**: compile the expanded top
   circuit into an equivalent `SYM ∘ AND` circuit of fan-in `K ≤ (2 * B₀) ^ S₀` and at most
   `2 ^ ((2 * B₀) ^ S₀)` AND gates in quasi-polynomial time (`computableInO_compileSymAndFixed`).
3. **Threshold substitution (`ThrSAT.substBottomLTFs`)**: replace each positive bit-mask AND gate
   by the selected hardwired bottom threshold gates in polynomial time.
4. **Fast `SYM ∘ AND_K ∘ THR` evaluation (`ThrSAT.symAndThrSAT`)**: run
   `computableInO_symAndThrCountList` (`SymAnd.ACC0.ThrEval`) and stream `SymOutParam.eval`.
   For all sufficiently large `n`, the rectangular matrix-multiplication regime holds, and choosing
   `p_root = 4 * (S₀ + 1)` and `q_root = 4 * p_root` yields time `O(2 ^ (n - (1 / 2) * n ^ δ))`
   with `δ = 1 / p_root` and `ε = 1 / q_root`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider`: decision (`SAT`) form after
  [Williams2014Thr], Theorem 1.2 on native multi-tape Turing machines (the `#SAT` counting
  theorem of [Williams2014Thr], Theorem 1.2 remains open).

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Theorem 1.2, p. 3 and Section 2.1, pp. 10–11][Williams2014Thr]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Filter Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM
open Cslib.Circuits.Boolean.SymAnd.ThrSAT

/-! ### 1. Guard, pipeline, and decider -/

private def accThrGuard (d q_root : ℕ) (c : Σ n, AccThrCircuit n 1) : Bool :=
  decide (c.2.topDepth ≤ d) &&
    decide (((encAccThrCircuit 1 c).length - 1).size ≤ Nat.nthRoot q_root c.1 + 1)

private theorem accThrGuard_eq_true_iff (d q_root : ℕ) (c : Σ n, AccThrCircuit n 1) :
    accThrGuard d q_root c = true ↔
      c.2.topDepth ≤ d ∧ (encAccThrCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot q_root c.1 + 1) := by
  simp only [accThrGuard, Bool.and_eq_true, decide_eq_true_eq, Nat.size_sub_one_le_iff]

private theorem accThrGuard_of_rpow {d q_root : ℕ} (hq : q_root ≠ 0)
    (c : Σ n, AccThrCircuit n 1) (hd : c.2.topDepth ≤ d)
    (hsize : ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ((q_root : ℝ)⁻¹))) :
    accThrGuard d q_root c = true := by
  rw [accThrGuard_eq_true_iff]
  refine ⟨hd, ?_⟩
  have hlt := Real.rpow_lt_natCast_nthRoot_add_one q_root c.1 hq
  have hpow : (2 : ℝ) ^ ((c.1 : ℝ) ^ ((q_root : ℝ)⁻¹)) ≤
      ((2 ^ (Nat.nthRoot q_root c.1 + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hlt.le
  exact_mod_cast hsize.trans hpow

private theorem polyTime_accThrGuard (d q_root : ℕ) :
    ComputableInPolyTime (accThrGuard d q_root) (encAccThrCircuit 1) encBool :=
  ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_le'
      ((Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
        Unbounded.encExtOp 1).comp polyTime_accThr_topCircuit) (.const d))
    (ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.encoding_length (encAccThrCircuit 1)) (.const 1))))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_nthRoot' (.const q_root) polyTime_accThr_n) (.const 1)))

private def accThrDecider (d m p_root q_root : ℕ) (c : Σ n, AccThrCircuit n 1) : Bool :=
  if accThrGuard d q_root c then symAndThrSAT (accThrCompiled d m p_root c) else false

/-! ### 2. Structural bounds, regime threshold, and analytic complexity -/

private def thrS0 (d m : ℕ) : ℕ := 5 ^ ((d + 1) * (m + 2))
private def thrKComp (d m : ℕ) : ℕ := thrS0 d m + 1
private def thrRootP (d m : ℕ) : ℕ := 4 * thrKComp d m
private def thrRootQ (d m : ℕ) : ℕ := 4 * thrRootP d m

private theorem one_le_thrS0 (d m : ℕ) : 1 ≤ thrS0 d m :=
  Nat.one_le_pow _ _ (by decide)

private theorem two_le_thrKComp (d m : ℕ) : 2 ≤ thrKComp d m := by
  have := one_le_thrS0 d m
  unfold thrKComp
  omega

private theorem thrRootP_gt_one (d m : ℕ) : 1 < thrRootP d m := by
  have := two_le_thrKComp d m
  unfold thrRootP
  omega

private theorem thrRoot_chain (d m n : ℕ) :
    Nat.nthRoot (thrRootQ d m) n ≤ Nat.nthRoot (2 * thrRootP d m) n ∧
      Nat.nthRoot (2 * thrRootP d m) n ≤ Nat.nthRoot (thrRootP d m) n ∧
      Nat.nthRoot (thrRootP d m) n ≤ n := by
  have hp : 0 < thrRootP d m := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hq : Nat.nthRoot (thrRootQ d m) n ^ 2 ≤ Nat.nthRoot (2 * thrRootP d m) n := by
    rw [show thrRootQ d m = 2 * (2 * thrRootP d m) by unfold thrRootQ; omega]
    exact Nat.nthRoot_pow_le_nthRoot two_ne_zero (by omega) n
  have ha : Nat.nthRoot (2 * thrRootP d m) n ^ 2 ≤ Nat.nthRoot (thrRootP d m) n :=
    Nat.nthRoot_pow_le_nthRoot two_ne_zero hp.ne' n
  exact ⟨(Nat.le_self_pow two_ne_zero _).trans hq, (Nat.le_self_pow two_ne_zero _).trans ha,
    Nat.nthRoot_le_self hp n⟩

private theorem exists_bound_of_enc_length_le {α : Type*} (enc : α ↪ List Bool) (f : α → ℕ)
    (L : ℕ) : ∃ M : ℕ, ∀ a, (enc a).length ≤ L → f a ≤ M := by
  classical
  have hfin : {w : List Bool | w.length ≤ L}.Finite :=
    (Set.finite_iUnion fun k : Fin (L + 1) =>
      Set.finite_range (List.ofFn : (Fin k.val → Bool) → List Bool)).subset fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun i => w[i.val], List.ofFn_getElem⟩
  have ha : {a : α | (enc a).length ≤ L}.Finite := hfin.preimage enc.injective.injOn
  exact ⟨ha.toFinset.sup f, fun a h => Finset.le_sup (f := f) (ha.mem_toFinset.mpr h)⟩

private theorem thrB0_le (m ℓ k : ℕ) (hk : k ≤ 2 * ℓ + 2) :
    3 * ((m + 1) ^ 2 + k + 1) ≤ 3 * ((m + 1) ^ 2 + 4) * (ℓ + 1) := by
  have hm1 : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * (ℓ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hinner : (m + 1) ^ 2 + k + 1 ≤ ((m + 1) ^ 2 + 4) * (ℓ + 1) := by
    rw [Nat.add_mul]
    omega
  exact (Nat.mul_le_mul_left 3 hinner).trans_eq (Nat.mul_assoc 3 _ _).symm

private theorem compiled_core_bounds (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, AccThrCircuit n 1) (hguard : accThrGuard d (thrRootQ d m) c = true) :
    let ℓ := Nat.nthRoot (thrRootP d m) c.1
    let S₀ := thrS0 d m
    let B_c := 3 * ((m + 1) ^ 2 + 4)
    let F := (2 * B_c * (ℓ + 1)) ^ S₀
    let thr := accThrCompiled d m (thrRootP d m) c
    let exp := expandAccThr ℓ c
    Nat.log 2 (exp.top.1 + exp.top.2.size) + 1 ≤ 2 * ℓ + 2 ∧
      thr.1.n = c.1 - ℓ ∧
      (∀ gs ∈ thr.1.gates, ∀ L ∈ gs, L.weights.length ≤ thr.1.n) ∧
      thr.1.gates.length ≤ 2 ^ F ∧
      thr.1.maxFanIn ≤ F ∧
      thr.1.maxWeightBits ≤ 2 ^ (Nat.nthRoot (thrRootQ d m) c.1 + 1) + (c.1 + 1) := by
  intro ℓ S₀ B_c F thr exp
  obtain ⟨_, hL_bound⟩ := (accThrGuard_eq_true_iff d (thrRootQ d m) c).mp hguard
  obtain ⟨hb_a, ha_ℓ, hℓ_n⟩ := thrRoot_chain d m c.1
  have hmin : min ℓ c.1 = ℓ := Nat.min_eq_left hℓ_n
  have hL_le : (encAccThrCircuit 1 c).length ≤ 2 ^ (ℓ + 1) :=
    hL_bound.trans (Nat.pow_le_pow_right (by decide) (by omega))
  set sym := compileSymAndFixed (d + 1) m exp.top
  have hexp_sum : exp.top.1 + exp.top.2.size < 2 ^ (2 * ℓ + 2) := by
    have hsz : c.2.size ≤ 2 ^ (ℓ + 1) := (size_le_length_encAccThrCircuit c).trans hL_le
    rw [expandAccThr_top_sum, hmin]
    have hmul : 2 ^ ℓ * c.2.size ≤ 2 ^ (2 * ℓ + 1) :=
      (Nat.mul_le_mul_left _ hsz).trans_eq (by rw [← pow_add]; congr 1; omega)
    have hpos : 1 < 2 ^ (2 * ℓ + 1) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ']
    omega
  have hℓ'_le : Nat.log 2 (exp.top.1 + exp.top.2.size) + 1 ≤ 2 * ℓ + 2 := by
    have hpos : 0 < exp.top.1 + exp.top.2.size := by rw [expandAccThr_top_sum]; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').mpr hexp_sum
    omega
  set B₀ := 3 * ((m + 1) ^ 2 + (Nat.log 2 (exp.top.1 + exp.top.2.size) + 1) + 1)
  have hF_le : (2 * B₀) ^ S₀ ≤ F := Nat.pow_le_pow_left
    ((Nat.mul_le_mul_left 2 (thrB0_le m ℓ _ hℓ'_le)).trans_eq (Nat.mul_assoc 2 B_c _).symm) S₀
  have hbounds := compileSymAndFixed_bounds (d + 1) hm exp.top
  dsimp only at hbounds
  have hbot_len : exp.botHalf.bot.length = sym.1.n :=
    (expandAccThr_bot_length ℓ c).trans hbounds.1.symm
  have hmask_len : ∀ g ∈ sym.1.gates, g.length = sym.1.n := fun g hg =>
    (hbounds.2.1 g hg).trans hbounds.1.symm
  have hfan : thr.1.maxFanIn ≤ F :=
    maxFanIn_substBottomLTFs_le hbot_len hmask_len fun g hg =>
      (compileSymAndFixed_fanIn_le (d + 1) hm exp.top g hg).trans hF_le
  have hgates : thr.1.gates.length ≤ 2 ^ F := by
    rw [show thr.1.gates.length = sym.1.gates.length from
      substBottomLTFs_gates_length exp.botHalf sym]
    exact hbounds.2.2.1.trans (Nat.pow_le_pow_right (by decide) hF_le)
  have hW : thr.1.maxWeightBits ≤ 2 ^ (Nat.nthRoot (thrRootQ d m) c.1 + 1) + (c.1 + 1) := by
    have hmw : c.2.maxWeightBits ≤ 2 ^ (Nat.nthRoot (thrRootQ d m) c.1 + 1) :=
      (maxWeightBits_le_length_encAccThrCircuit c).trans hL_bound
    have hsz_k : (min ℓ c.1 + 1).size ≤ c.1 + 1 := (Nat.size_le_self _).trans (by omega)
    exact maxWeightBits_substBottomLTFs_le fun L hL => by
      obtain ⟨_, ht, hw⟩ := expandAccThr_bot_bounds ℓ c L hL
      exact ⟨by omega, fun w hmw' => (hw w hmw').trans (by omega)⟩
  have hwlen : ∀ gs ∈ thr.1.gates, ∀ L ∈ gs, L.weights.length ≤ thr.1.n :=
    weights_length_substBottomLTFs_le fun L hL => (expandAccThr_bot_bounds ℓ c L hL).1
  have htn : thr.1.n = c.1 - ℓ := by
    rw [show thr.1.n = exp.botHalf.n' from substBottomLTFs_n exp.botHalf sym, expandAccThr_n', hmin]
  exact ⟨hℓ'_le, htn, hwlen, hgates, hfan, hW⟩

private theorem compiled_poly_bound (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, AccThrCircuit n 1) (hguard : accThrGuard d (thrRootQ d m) c = true) :
    let B_c := 3 * ((m + 1) ^ 2 + 4)
    let K_comp := thrKComp d m
    let thr := accThrCompiled d m (thrRootP d m) c
    let P_const := 24 + (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1) +
      2 * (2 * B_c) ^ K_comp + 4
    thr.1.n + thr.1.maxFanIn + (encSymOutParam thr.2).length + thr.1.gates.length.size + 1 ≤
      P_const * (c.1 + 1) ^ K_comp := by
  intro B_c K_comp thr P_const
  set ℓ := Nat.nthRoot (thrRootP d m) c.1
  set S₀ := thrS0 d m
  set F := (2 * B_c * (ℓ + 1)) ^ S₀
  set exp := expandAccThr ℓ c
  obtain ⟨hℓ'_le, htn, _, hgates, hfan, _⟩ := compiled_core_bounds d hm c hguard
  obtain ⟨_, _, hℓ_n⟩ := thrRoot_chain d m c.1
  have hbounds := compileSymAndFixed_bounds (d + 1) hm exp.top
  dsimp only at hbounds
  set B₀ := 3 * ((m + 1) ^ 2 + (Nat.log 2 (exp.top.1 + exp.top.2.size) + 1) + 1)
  have hB₀_le : B₀ ≤ B_c * (ℓ + 1) := thrB0_le m ℓ _ hℓ'_le
  have hK2 : 2 ≤ K_comp := two_le_thrKComp d m
  have h1_nK : 1 ≤ (c.1 + 1) ^ K_comp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hn1_K : c.1 + 1 ≤ (c.1 + 1) ^ K_comp := Nat.le_self_pow (by omega) _
  have hBc_pos : 1 ≤ 2 * B_c := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have hF_s0 : F ≤ (2 * B_c) ^ K_comp * (c.1 + 1) ^ S₀ :=
    (Nat.mul_pow (2 * B_c) (ℓ + 1) S₀).le.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right hBc_pos (Nat.le_succ S₀)) (Nat.pow_le_pow_left (by omega) S₀))
  have hF_nK : F ≤ (2 * B_c) ^ K_comp * (c.1 + 1) ^ K_comp :=
    hF_s0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ S₀)))
  have hsize_pow2 : ∀ u v : ℕ, u ≤ 2 ^ v → u.size ≤ v + 1 := fun u v huv =>
    Nat.size_le.mpr (huv.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self v)))
  have hthr2 : thr.2 = (compileSymAndFixed (d + 1) m exp.top).2 := substBottomLTFs_snd _ _
  have hgates_sz : thr.1.gates.length.size ≤ ((2 * B_c) ^ K_comp + 1) * (c.1 + 1) ^ K_comp :=
    ((hsize_pow2 _ _ hgates).trans (Nat.add_le_add_right hF_nK 1)).trans
      ((Nat.add_le_add_left h1_nK _).trans_eq (by rw [Nat.add_mul, Nat.one_mul]))
  have hth_sz : thr.2.thresh.size ≤ 9 * (c.1 + 1) ^ K_comp := by
    have h1 := hthr2.symm ▸ hsize_pow2 _ _ hbounds.2.2.2.1.le
    dsimp only [exp, ℓ] at h1 ⊢
    omega
  have hmods_sz : ∀ M₀ ∈ thr.2.mods,
      M₀.size ≤ ((B_c + 2) * (2 * B_c) ^ K_comp + 1) * (c.1 + 1) ^ K_comp := fun M₀ hM₀ => by
    have h1 := hsize_pow2 _ _ (hbounds.2.2.2.2.2 M₀ (hthr2 ▸ hM₀))
    have hB2 : B₀ + 2 ≤ (B_c + 2) * (c.1 + 1) :=
      (Nat.add_le_add (hB₀_le.trans (Nat.mul_le_mul_left B_c (by omega)))
        (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _))).trans_eq (Nat.add_mul B_c 2 _).symm
    have hmul : (B₀ + 2) * (2 * B₀) ^ S₀ ≤ (B_c + 2) * (2 * B_c) ^ K_comp * (c.1 + 1) ^ K_comp :=
      (Nat.mul_le_mul hB2 ((Nat.pow_le_pow_left
        ((Nat.mul_le_mul_left 2 hB₀_le).trans_eq (Nat.mul_assoc 2 B_c _).symm) S₀).trans
          hF_s0)).trans_eq <| by
          change _ = (B_c + 2) * (2 * B_c) ^ K_comp * (c.1 + 1) ^ (S₀ + 1)
          rw [pow_succ', Nat.mul_assoc, Nat.mul_left_comm (c.1 + 1), ← Nat.mul_assoc]
    exact (h1.trans (Nat.add_le_add hmul h1_nK)).trans_eq
      (by rw [Nat.add_mul ((B_c + 2) * _) 1, Nat.one_mul])
  have hout_len : (encSymOutParam thr.2).length ≤
      (19 + (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1)) *
        (c.1 + 1) ^ K_comp := by
    have h1 := length_encSymOutParam_le thr.2 hmods_sz
    have h2 : thr.2.mods.length *
        (2 * (((B_c + 2) * (2 * B_c) ^ K_comp + 1) * (c.1 + 1) ^ K_comp) + 1) ≤
        (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1) * (c.1 + 1) ^ K_comp :=
      (Nat.mul_le_mul (hthr2.symm ▸ hbounds.2.2.2.2.1) ((Nat.add_le_add_left h1_nK _).trans_eq
        (by rw [Nat.add_mul (2 * _) 1, Nat.one_mul, Nat.mul_assoc 2]))).trans_eq
          (Nat.mul_assoc _ _ _).symm
    rw [Nat.add_mul]
    omega
  have htn_K : thr.1.n ≤ (c.1 + 1) ^ K_comp :=
    (htn.le.trans (Nat.sub_le _ _)).trans ((Nat.le_succ _).trans hn1_K)
  have hfan_K : thr.1.maxFanIn ≤ (2 * B_c) ^ K_comp * (c.1 + 1) ^ K_comp := hfan.trans hF_nK
  rw [Nat.add_mul, Nat.one_mul] at hgates_sz
  rw [Nat.add_mul] at hout_len
  dsimp only [P_const]
  rw [Nat.add_mul _ 4, Nat.add_mul _ (2 * (2 * B_c) ^ K_comp), Nat.add_mul 24,
    Nat.mul_assoc 2 ((2 * B_c) ^ K_comp)]
  omega

private theorem regime_of_large_n (d m : ℕ) :
    let S₀ := thrS0 d m
    let B_c := 3 * ((m + 1) ^ 2 + 4)
    ∃ N_reg : ℕ, ∀ (n M K : ℕ), N_reg ≤ n →
      let ℓ := Nat.nthRoot (thrRootP d m) n
      let F := (2 * B_c * (ℓ + 1)) ^ S₀
      M ≤ 2 ^ F → K ≤ F →
      (4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ ((n - ℓ + 1) / 2) := by
  intro S₀ B_c
  let C_reg := 45 * (2 * B_c) ^ (2 * S₀)
  let p_root := thrRootP d m
  let C₁ := 4 * C_reg * 2 ^ (2 * S₀) + 4
  refine ⟨C₁ ^ p_root, ?_⟩
  intro n M K hn ℓ F hM hK
  have hp_pos : 0 < p_root := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hC1_le : C₁ ≤ ℓ := (Nat.le_nthRoot_iff hp_pos.ne').mpr hn
  have hℓ_pow : ℓ ^ p_root ≤ n := Nat.pow_nthRoot_le (Or.inl hp_pos.ne')
  have hF1 : 1 ≤ F := Nat.one_le_pow _ _ (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _))) (Nat.succ_pos _))
  have hMK : max 1 (M * K) ≤ 2 ^ (2 * F) := max_le Nat.one_le_two_pow
    ((Nat.mul_le_mul hM (hK.trans Nat.lt_two_pow_self.le)).trans_eq (by rw [← pow_add, two_mul]))
  have hpow9 : (4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ (45 * F ^ 2) := by
    have h1 : (max 1 (M * K)) ^ K ≤ 2 ^ (2 * F ^ 2) :=
      ((Nat.pow_le_pow_left hMK K).trans (Nat.pow_le_pow_right Nat.one_le_two_pow hK)).trans_eq
        (by rw [← pow_mul, mul_assoc, sq])
    have hFF : F ≤ F ^ 2 := Nat.le_self_pow two_ne_zero F
    have h2 : 4 * M * (max 1 (M * K)) ^ K ≤ 2 ^ (5 * F ^ 2) :=
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 4 hM) h1).trans_eq (by
        change 2 ^ 2 * 2 ^ F * 2 ^ (2 * F ^ 2) = _
        rw [← pow_add, ← pow_add])).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.pow_le_pow_left h2 9).trans_eq
      (by rw [← pow_mul, show 5 * F ^ 2 * 9 = 45 * F ^ 2 by omega])
  have h45 : 45 * F ^ 2 = C_reg * (ℓ + 1) ^ (2 * S₀) := by
    dsimp only [F, C_reg]
    rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, mul_comm S₀ 2, Nat.mul_assoc]
  have hℓ4 : 4 ≤ ℓ := (Nat.le_add_left 4 _).trans hC1_le
  have h4A : 4 * (C_reg * (ℓ + 1) ^ (2 * S₀)) ≤ n := by
    have h1 : 4 * (C_reg * (ℓ + 1) ^ (2 * S₀)) ≤ 4 * C_reg * 2 ^ (2 * S₀) * ℓ ^ (2 * S₀) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega : ℓ + 1 ≤ 2 * ℓ) (2 * S₀)))).trans_eq
          (by rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc])
    have h2 : 4 * C_reg * 2 ^ (2 * S₀) ≤ ℓ ^ (2 * S₀ + 4) :=
      ((Nat.le_add_right _ 4).trans hC1_le).trans (Nat.le_self_pow (Nat.succ_ne_zero _) ℓ)
    have h3 : ℓ ^ (2 * S₀ + 4) * ℓ ^ (2 * S₀) = ℓ ^ p_root := by
      rw [← pow_add]
      congr 1
      dsimp only [p_root, S₀]
      unfold thrRootP thrKComp
      omega
    exact h1.trans ((Nat.mul_le_mul_right _ h2).trans (h3.le.trans hℓ_pow))
  have h2ℓ : 2 * ℓ ≤ n :=
    (((Nat.mul_le_mul_right ℓ (by omega : 2 ≤ ℓ)).trans_eq (sq ℓ).symm).trans
      (Nat.pow_le_pow_right (by omega) (thrRootP_gt_one d m))).trans hℓ_pow
  exact hpow9.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem pre_stage_exp_bound (K_comp dg dr C_exp C_comp d_pre c_expLen : ℕ)
    (hK2 : 2 ≤ K_comp) :
    ∃ E_pre : ℕ, ∀ (ℓ L s top_len : ℕ),
      L ≤ 2 ^ (ℓ + 1) → s ≤ L →
      let T_exp := L + (L + 1) ^ dr + (L + 2 ^ ℓ + ℓ + 1) ^ C_exp
      top_len ≤ c_expLen * (T_exp + 1) →
      let T_comp := (top_len + 1) ^ C_comp *
        2 ^ (C_comp * (Nat.log 2 (2 ^ ℓ * s + 1) + 2) ^ K_comp)
      (L + 1) ^ dg + (T_exp + T_comp + 1) ^ d_pre ≤ 2 ^ (E_pre * (ℓ + 1) ^ K_comp) := by
  let E₁ := 2 * (dr + C_exp + 2)
  let E_top := c_expLen.size + E₁ + 1
  let E₂ := C_comp * E_top + C_comp * 4 ^ K_comp + E₁ + 1
  let E_pre := 2 * dg + d_pre * E₂ + 1
  refine ⟨E_pre, ?_⟩
  intro ℓ L s top_len hL hs T_exp htop T_comp
  have hmono : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide)
  have hadd2 : ∀ {a b e : ℕ}, a ≤ 2 ^ e → b ≤ 2 ^ e → a + b ≤ 2 ^ (e + 1) :=
    fun ha hb => (Nat.add_le_add ha hb).trans_eq (by rw [← two_mul, ← pow_succ'])
  have hpow2 : ∀ {x k e : ℕ}, x ≤ 2 ^ e → x ^ k ≤ 2 ^ (k * e) :=
    fun hx => (Nat.pow_le_pow_left hx _).trans_eq (by rw [← pow_mul, mul_comm])
  have hL2 : L + 2 ^ ℓ + ℓ + 1 ≤ 2 ^ (ℓ + 2) := by
    simpa only [Nat.add_assoc] using hadd2 hL (hadd2 le_rfl Nat.lt_two_pow_self)
  have hL1 : L + 1 ≤ 2 ^ (ℓ + 2) := hadd2 hL Nat.one_le_two_pow
  have hℓ2 : ℓ + 2 ≤ 2 * (ℓ + 1) := by omega
  have hT_exp1 : T_exp + 1 ≤ 2 ^ (E₁ * (ℓ + 1)) := by
    let A := 2 * (dr + C_exp + 1) * (ℓ + 1)
    have hpowA : ∀ {x k : ℕ}, x ≤ 2 ^ (ℓ + 2) → k ≤ dr + C_exp + 1 → x ^ k ≤ 2 ^ A :=
      fun hx hk => (hpow2 hx).trans (hmono (((Nat.mul_le_mul_left _ hℓ2).trans_eq
        (by rw [Nat.mul_left_comm, ← Nat.mul_assoc])).trans (Nat.mul_le_mul_right _ (by omega))))
    have h4 := hadd2 (hadd2 (hL.trans (hmono (Nat.le_mul_of_pos_left (ℓ + 1) (by omega))))
      (hpowA (k := dr) hL1 (by omega)))
      (hadd2 (hpowA (k := C_exp) hL2 (by omega)) Nat.one_le_two_pow)
    have hsum : T_exp + 1 ≤ 2 ^ (A + 2) := by
      dsimp only [T_exp]
      omega
    exact hsum.trans (hmono <| by
      simp only [A, E₁, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega)
  have htop1 : top_len + 1 ≤ 2 ^ (E_top * (ℓ + 1)) := by
    have hs1 := Nat.le_mul_of_pos_right c_expLen.size (by omega : 0 < ℓ + 1)
    have hsum : c_expLen.size + E₁ * (ℓ + 1) + 1 ≤ E_top * (ℓ + 1) := by
      dsimp only [E_top]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    exact (hadd2 ((htop.trans (Nat.mul_le_mul (Nat.lt_size_self c_expLen).le hT_exp1)).trans_eq
      (pow_add 2 _ _).symm) Nat.one_le_two_pow).trans (hmono hsum)
  have hℓK : ℓ + 1 ≤ (ℓ + 1) ^ K_comp := Nat.le_self_pow (by omega) _
  have h1K : 1 ≤ (ℓ + 1) ^ K_comp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlog : Nat.log 2 (2 ^ ℓ * s + 1) + 2 ≤ 4 * (ℓ + 1) := by
    have hlt : 2 ^ ℓ * s + 1 < 2 ^ (2 * ℓ + 2) :=
      (Nat.add_lt_add_of_le_of_lt ((Nat.mul_le_mul_left _ (hs.trans hL)).trans_eq
        (by rw [← pow_add, show ℓ + (ℓ + 1) = 2 * ℓ + 1 by omega]))
        (Nat.one_lt_two_pow (n := 2 * ℓ + 1) (Nat.succ_ne_zero _))).trans_eq
        (by rw [← two_mul, ← pow_succ'])
    have hlog_lt : Nat.log 2 (2 ^ ℓ * s + 1) < 2 * ℓ + 2 :=
      (Nat.log_lt_iff_lt_pow (by decide) (Nat.succ_ne_zero _)).mpr hlt
    omega
  have hT_comp : T_comp ≤ 2 ^ ((C_comp * E_top + C_comp * 4 ^ K_comp) * (ℓ + 1) ^ K_comp) :=
    (Nat.mul_le_mul
      ((hpow2 htop1).trans (hmono ((Nat.mul_assoc C_comp E_top _).symm.le.trans
        (Nat.mul_le_mul_left _ hℓK))))
      (hmono ((Nat.mul_le_mul_left C_comp
        ((Nat.pow_le_pow_left hlog K_comp).trans_eq (Nat.mul_pow _ _ _))).trans_eq
          (Nat.mul_assoc C_comp _ _).symm))).trans_eq (by rw [← pow_add, ← Nat.add_mul])
  have hsum : T_exp + T_comp + 1 ≤ 2 ^ (E₂ * (ℓ + 1) ^ K_comp) :=
    (by omega : T_exp + T_comp + 1 ≤ (T_exp + 1) + T_comp).trans
      ((hadd2 (hT_exp1.trans (hmono (Nat.mul_le_mul (Nat.le_add_left _ _) hℓK)))
        (hT_comp.trans (hmono (Nat.mul_le_mul_right _ (Nat.le_add_right _ E₁))))).trans
        (hmono ((Nat.add_le_add_left h1K _).trans_eq (by rw [Nat.add_mul _ 1, Nat.one_mul]))))
  exact (hadd2
    ((hpow2 (hL1.trans (hmono hℓ2))).trans (hmono ((by rw [← Nat.mul_assoc, mul_comm dg 2] :
        dg * (2 * (ℓ + 1)) = 2 * dg * (ℓ + 1)).le.trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) hℓK))))
    ((hpow2 hsum).trans (hmono ((Nat.mul_assoc d_pre E₂ _).symm.le.trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))))).trans (hmono <| by
        simp only [E_pre, Nat.add_mul, Nat.one_mul]
        omega)

private theorem two_pow_sub_half_nthRoot_le_real {p_root : ℕ} (hp : 0 < p_root) (n : ℕ) :
    ((2 ^ (n - Nat.nthRoot p_root n / 2) : ℕ) : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹)) := by
  set ℓ := Nat.nthRoot p_root n
  have hℓ_n : ℓ / 2 ≤ n := (Nat.div_le_self ℓ 2).trans (Nat.nthRoot_le_self hp n)
  have hexp : ((n - ℓ / 2 : ℕ) : ℝ) ≤
      (n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹) + 1 := by
    have hdiv : (ℓ : ℝ) ≤ 2 * ((ℓ / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ / 2) + 1)
    have hhalf : (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹) ≤ ((ℓ / 2 : ℕ) : ℝ) + 1 := by
      have h1 : (n : ℝ) ^ ((p_root : ℝ)⁻¹) ≤ 2 * (((ℓ / 2 : ℕ) : ℝ) + 1) :=
        ((Real.rpow_lt_natCast_nthRoot_add_one p_root n hp.ne').le.trans
          (add_le_add hdiv le_rfl)).trans_eq
            (by rw [mul_add, mul_one, add_assoc, one_add_one_eq_two])
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at h2
    rw [Nat.cast_sub hℓ_n, sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub,
      sub_le_iff_le_add, add_assoc (n : ℝ), add_comm (1 : ℝ)]
    exact add_le_add le_rfl hhalf
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
    (by rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm])

private theorem pre_exp_eventually_le_two_pow_sub (d m E_pre : ℕ) :
    ∃ N_pre : ℕ, ∀ n : ℕ, N_pre ≤ n →
      let ℓ := Nat.nthRoot (thrRootP d m) n
      2 ^ (E_pre * (ℓ + 1) ^ thrKComp d m) ≤ 2 ^ (n - ℓ / 2) := by
  let K_comp := thrKComp d m
  let p_root := thrRootP d m
  let C₁ := E_pre * 2 ^ K_comp + 4
  refine ⟨C₁ ^ p_root, ?_⟩
  intro n hn ℓ
  have hp_pos : 0 < p_root := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hK2 : 2 ≤ K_comp := two_le_thrKComp d m
  have hC1_le : C₁ ≤ ℓ := (Nat.le_nthRoot_iff hp_pos.ne').mpr hn
  have hℓ4 : 4 ≤ ℓ := (Nat.le_add_left 4 _).trans hC1_le
  have hℓ_pow : ℓ ^ p_root ≤ n := Nat.pow_nthRoot_le (Or.inl hp_pos.ne')
  have h1 : E_pre * (ℓ + 1) ^ K_comp ≤ (E_pre * 2 ^ K_comp) * ℓ ^ K_comp :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : ℓ + 1 ≤ 2 * ℓ) _)).trans_eq
      (by rw [Nat.mul_pow, Nat.mul_assoc])
  have h2 : ℓ ≤ ℓ ^ K_comp := Nat.le_self_pow (by omega) ℓ
  have hK_lt : K_comp + 1 ≤ p_root := by
    dsimp only [p_root, K_comp]
    unfold thrRootP
    omega
  have h3 : (1 + E_pre * 2 ^ K_comp) * ℓ ^ K_comp ≤ ℓ ^ p_root :=
    ((Nat.mul_le_mul_right _ ((by omega : 1 + E_pre * 2 ^ K_comp ≤ C₁).trans hC1_le)).trans_eq
      (pow_succ' ℓ K_comp).symm).trans (Nat.pow_le_pow_right (by omega) hK_lt)
  rw [Nat.add_mul, Nat.one_mul] at h3
  exact Nat.pow_le_pow_right (by decide) (by dsimp only [K_comp, ℓ] at *; omega)

private theorem sat_stage_eventually_le (d : ℕ) {m : ℕ} (hm : 0 < m) (C_sat : ℕ) :
    ∃ N_sat : ℕ, ∀ c : Σ n, AccThrCircuit n 1,
      accThrGuard d (thrRootQ d m) c = true → N_sat ≤ c.1 →
      let thr := accThrCompiled d m (thrRootP d m) c
      symAndThrEvalTime C_sat thr.1 +
        (2 ^ thr.1.n + 1) * ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat ≤
        2 ^ (c.1 - Nat.nthRoot (thrRootP d m) c.1 / 2) := by
  let K_comp := thrKComp d m
  let p_root := thrRootP d m
  let q_root := thrRootQ d m
  let B_c := 3 * ((m + 1) ^ 2 + 4)
  let P_const := 24 + (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1) +
    2 * (2 * B_c) ^ K_comp + 4
  let C_fac := 94 * 11 ^ C_sat * (P_const + 3) ^ (C_sat + 1)
  obtain ⟨N_reg, hN_reg⟩ := regime_of_large_n d m
  have hp_pos : 0 < p_root := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hr_lt : 2 * p_root < q_root := by
    dsimp only [p_root, q_root, thrRootQ]
    omega
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp (Nat.eventually_mul_pow_mul_two_pow_nthRoot_le
    (by omega : 0 < 2 * p_root) hr_lt C_fac (K_comp * (C_sat + 1)) (C_sat + 1))
  refine ⟨max N_reg (max N_ev (2 ^ (2 * p_root))), ?_⟩
  intro c hguard hn thr
  obtain ⟨_, htn, hwlen, hgates, hfan, hW⟩ := compiled_core_bounds d hm c hguard
  have hP := compiled_poly_bound d hm c hguard
  obtain ⟨_, _, hℓ_n⟩ := thrRoot_chain d m c.1
  set ℓ := Nat.nthRoot p_root c.1
  set a := Nat.nthRoot (2 * p_root) c.1
  set b := Nat.nthRoot q_root c.1
  have htime := symAndThrEvalTime_le_of_regime C_sat
    (htn.symm ▸ hN_reg c.1 thr.1.gates.length thr.1.maxFanIn ((le_max_left _ _).trans hn)
      hgates hfan) hwlen
  set Q := thr.1.n + thr.1.maxFanIn + thr.1.maxWeightBits +
    (encSymOutParam thr.2).length + thr.1.gates.length.size + 1
  have hcomb : symAndThrEvalTime C_sat thr.1 +
      (2 ^ thr.1.n + 1) * ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat ≤
      47 * 11 ^ C_sat * ((2 ^ thr.1.n + 1) * Q ^ (C_sat + 1)) := by
    have h4 := htime.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : thr.1.n + thr.1.maxFanIn + thr.1.maxWeightBits + 1 ≤ Q) _)))
    have h3 := (Nat.mul_le_mul_left (2 ^ thr.1.n + 1)
      ((Nat.pow_le_pow_left
        (by omega : (encSymOutParam thr.2).length + thr.1.gates.length.size + 1 ≤ Q)
        C_sat).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))).trans
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow C_sat 11 (by decide)))
    exact (Nat.add_le_add h4 h3).trans_eq (by rw [← Nat.add_mul, ← Nat.succ_mul])
  have hQ_le : Q ≤ (P_const + 3) * (c.1 + 1) ^ K_comp * 2 ^ b := by
    have hK2 := two_le_thrKComp d m
    have h1n : 1 ≤ (c.1 + 1) ^ K_comp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hn1 : c.1 + 1 ≤ (c.1 + 1) ^ K_comp := Nat.le_self_pow (by omega) _
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hW' : thr.1.maxWeightBits ≤ 2 * 2 ^ b + (c.1 + 1) := by simpa only [pow_succ'] using hW
    have hP' : thr.1.n + thr.1.maxFanIn + (encSymOutParam thr.2).length +
        thr.1.gates.length.size + 1 ≤ P_const * (c.1 + 1) ^ K_comp := hP
    have h1 := Nat.le_mul_of_pos_right (P_const * (c.1 + 1) ^ K_comp) h2b
    have h2 := Nat.le_mul_of_pos_left (2 ^ b) h1n
    have h3 := Nat.le_mul_of_pos_right ((c.1 + 1) ^ K_comp) h2b
    dsimp only [Q]
    rw [Nat.add_mul P_const 3, Nat.add_mul, Nat.mul_assoc 3]
    omega
  have hQpow : Q ^ (C_sat + 1) ≤
      (P_const + 3) ^ (C_sat + 1) * (c.1 + 1) ^ (K_comp * (C_sat + 1)) * 2 ^ ((C_sat + 1) * b) :=
    (Nat.pow_le_pow_left hQ_le _).trans_eq
      (by rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, mul_comm b])
  have h2n1 : 2 ^ thr.1.n + 1 ≤ 2 * 2 ^ (c.1 - ℓ) := by
    have := Nat.one_le_two_pow (n := c.1 - ℓ)
    rw [htn]
    omega
  have ha_le : a ≤ ℓ / 2 := by
    have ha2 : 2 ≤ a := (Nat.le_nthRoot_iff (by omega : 2 * p_root ≠ 0)).mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have hsq : a ^ 2 ≤ ℓ := Nat.nthRoot_pow_le_nthRoot two_ne_zero hp_pos.ne' c.1
    have : 2 * a ≤ a ^ 2 := (Nat.mul_le_mul_right a ha2).trans_eq (sq a).symm
    omega
  have hstep1 : 47 * 11 ^ C_sat * (2 * 2 ^ (c.1 - ℓ) *
      ((P_const + 3) ^ (C_sat + 1) * (c.1 + 1) ^ (K_comp * (C_sat + 1)) *
        2 ^ ((C_sat + 1) * b))) =
      2 ^ (c.1 - ℓ) * (C_fac * (c.1 + 1) ^ (K_comp * (C_sat + 1)) * 2 ^ ((C_sat + 1) * b)) := by
    dsimp only [C_fac]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm 2 (2 ^ (c.1 - ℓ)), Nat.mul_left_comm (11 ^ C_sat) (2 ^ (c.1 - ℓ)),
      Nat.mul_left_comm 47 (2 ^ (c.1 - ℓ)), Nat.mul_left_comm (11 ^ C_sat) 2,
      ← Nat.mul_assoc 47 2]
  have hstep2 : 2 ^ (c.1 - ℓ) * (C_fac * (c.1 + 1) ^ (K_comp * (C_sat + 1)) *
      2 ^ ((C_sat + 1) * b)) ≤ 2 ^ (c.1 - ℓ) * 2 ^ a :=
    Nat.mul_le_mul_left _ (hN_ev c.1 (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
  exact ((hcomb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2n1 hQpow))).trans_eq hstep1).trans
    ((hstep2.trans_eq (pow_add 2 _ _).symm).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [ℓ, a, p_root] at *; omega)))

/-! ### 3. Main theorem (`exists_accThrSAT_decider`) -/

private theorem computableInO_accThrDecider (d : ℕ) {m : ℕ} (hm : 0 < m) :
    let p_root := thrRootP d m
    let q_root := thrRootQ d m
    ∃ (T : (Σ n, AccThrCircuit n 1) → ℕ) (M : ℕ),
      ComputableInOWithOutput (accThrDecider d m p_root q_root) (encAccThrCircuit 1) encBool T T ∧
      ∀ c, accThrGuard d q_root c = true →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - (1 / 2 : ℝ) * (c.1 : ℝ) ^ ((p_root : ℝ)⁻¹)) + M := by
  let p_root := thrRootP d m
  let q_root := thrRootQ d m
  obtain ⟨dg, _, hguardDeg⟩ := (polyTime_accThrGuard d q_root).exists_degree
  obtain ⟨dr, C_exp, C_comp, d_pre, c_expLen, _, hstage3, hexpLen_top⟩ :=
    computableInO_accThrCompiled d m p_root
  let T_exp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    (encAccThrCircuit 1 c).length + ((encAccThrCircuit 1 c).length + 1) ^ dr +
      ((encAccThrCircuit 1 c).length + 2 ^ min (Nat.nthRoot p_root c.1) c.1 +
        Nat.nthRoot p_root c.1 + 1) ^ C_exp
  let T_comp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    let exp := expandAccThr (Nat.nthRoot p_root c.1) c
    ((Unbounded.encExtCircuit 1 exp.top).length + 1) ^ C_comp *
      2 ^ (C_comp * (Nat.log 2 (exp.top.1 + exp.top.2.size) + 2) ^ thrKComp d m)
  obtain ⟨C_sat, _, hsat⟩ := computableInO_symAndThrSAT
  let T_sat : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    let thr := accThrCompiled d m p_root c
    symAndThrEvalTime C_sat thr.1 +
      (2 ^ thr.1.n + 1) * ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat
  let T : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    ((encAccThrCircuit 1 c).length + 1) ^ dg +
      if accThrGuard d q_root c then (T_exp c + T_comp c + 1) ^ d_pre + T_sat c
      else (encAccThrCircuit 1 c).length
  have hT_machine : ComputableInOWithOutput (accThrDecider d m p_root q_root)
      (encAccThrCircuit 1) encBool T T :=
    (hguardDeg.inO.ite ((hsat.comp hstage3).of_enc_eq fun _ => rfl)
      (ComputableInOWithOutput.const false)).of_enc_eq fun _ => rfl
  obtain ⟨E_pre, hpre_exp⟩ :=
    pre_stage_exp_bound (thrKComp d m) dg dr C_exp C_comp d_pre c_expLen (two_le_thrKComp d m)
  obtain ⟨N_pre, hN_pre⟩ := pre_exp_eventually_le_two_pow_sub d m E_pre
  obtain ⟨N_sat, hN_sat⟩ := sat_stage_eventually_le d hm C_sat
  let N_all := max N_pre N_sat
  obtain ⟨M_small, hM_small⟩ :=
    exists_bound_of_enc_length_le (encAccThrCircuit 1) T (2 ^ (N_all + 1))
  refine ⟨T, max 4 M_small, hT_machine, fun c hguard => ?_⟩
  obtain ⟨_, hL_bound⟩ := (accThrGuard_eq_true_iff d q_root c).mp hguard
  obtain ⟨hb_a, ha_ℓ, hℓ_n⟩ := thrRoot_chain d m c.1
  by_cases hlt : c.1 < N_all
  · exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _))
      (Nat.cast_le.2 ((hM_small c (hL_bound.trans (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right ((hb_a.trans (ha_ℓ.trans hℓ_n)).trans hlt.le) 1)))).trans
        (le_max_right 4 M_small)))
  · push Not at hlt
    have hmin : min (Nat.nthRoot p_root c.1) c.1 = Nat.nthRoot p_root c.1 := Nat.min_eq_left hℓ_n
    have hL_le : (encAccThrCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot p_root c.1 + 1) :=
      hL_bound.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hb_a.trans ha_ℓ) 1))
    have hpre_c : ((encAccThrCircuit 1 c).length + 1) ^ dg + (T_exp c + T_comp c + 1) ^ d_pre ≤
        2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) := by
      have h1 := hpre_exp (Nat.nthRoot p_root c.1) (encAccThrCircuit 1 c).length c.2.size
        (Unbounded.encExtCircuit 1 (expandAccThr (Nat.nthRoot p_root c.1) c).top).length
        hL_le (size_le_length_encAccThrCircuit c) (by simpa only [T_exp, hmin] using hexpLen_top c)
      dsimp only [T_exp, T_comp]
      rw [expandAccThr_top_sum, hmin]
      exact h1.trans (hN_pre c.1 ((le_max_left _ _).trans hlt))
    have hsat_c : T_sat c ≤ 2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) :=
      hN_sat c hguard ((le_max_right _ _).trans hlt)
    have hnat : (T c : ℝ) ≤ 2 * ((2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) : ℕ) : ℝ) := by
      exact_mod_cast (show T c ≤ 2 * 2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) by
        simp only [T, q_root, hguard, ↓reduceIte]
        omega)
    exact ((hnat.trans ((mul_le_mul_of_nonneg_left
      (two_pow_sub_half_nthRoot_le_real (lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)) c.1)
      zero_le_two).trans_eq
        (by rw [← mul_assoc, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num]))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left 4 M_small))
        (Real.rpow_nonneg zero_le_two _))).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

private theorem exists_accThrSAT_decider_pos {m : ℕ} (hm : 0 < m) (d : ℕ) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : (Σ n, AccThrCircuit n 1) → Bool)
        (T S : (Σ n, AccThrCircuit n 1) → ℕ),
        ComputableInOWithOutput decideSAT (encAccThrCircuit 1) encBool T S ∧
        (∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (decideSAT c = true ↔ ∃ x : BitString c.1, c.2.eval m x 0 = true)) ∧
        ∃ M : ℕ, ∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  have hp_gt1 := thrRootP_gt_one d m
  have hp_lt_q : thrRootP d m < thrRootQ d m := by
    unfold thrRootQ
    omega
  obtain ⟨T, M, hcomp, hT_guard⟩ := computableInO_accThrDecider d hm
  refine ⟨(thrRootQ d m : ℝ)⁻¹, (thrRootP d m : ℝ)⁻¹, 1 / 2,
    inv_pos.2 (Nat.cast_pos.2 (by omega)),
    inv_strictAnti₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_lt.2 hp_lt_q),
    inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp_gt1), by norm_num,
    accThrDecider d m (thrRootP d m) (thrRootQ d m), T, T, hcomp, fun c hd hsize => ?_, M,
    fun c hd hsize => hT_guard c (accThrGuard_of_rpow (by omega) c hd hsize)⟩
  simp only [accThrDecider, accThrGuard_of_rpow (by omega) c hd hsize, ↓reduceIte]
  exact symAndThrSAT_accThrCompiled_iff d hm (thrRootP d m) c hd

private theorem exists_poly_le_two_pow_sub {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ : δ < 1)
    (c₀ : ℝ) (dp : ℕ) :
    ∃ M : ℕ, ∀ n L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) →
      (((L + 1) ^ dp : ℕ) : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M := by
  let B : ℝ := max 1 ((dp : ℝ) + c₀)
  let N₀ : ℕ := max 1 ⌈B ^ ((1 - δ)⁻¹)⌉₊
  let M : ℕ := max (2 ^ dp) ⌈((2 : ℝ) ^ ((N₀ : ℝ) ^ ε) + 1) ^ dp⌉₊
  refine ⟨M, fun n L hL => ?_⟩
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) := Real.rpow_nonneg zero_le_two _
  by_cases hlt : n < N₀
  · have h1 : (((L + 1) ^ dp : ℕ) : ℝ) ≤ ((2 : ℝ) ^ ((N₀ : ℝ) ^ ε) + 1) ^ dp := by
      push_cast
      exact pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg L) zero_le_one)
        (add_le_add (hL.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
          (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.2 hlt.le) hε.le))) le_rfl) dp
    exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg M) h2nn)
      (h1.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
  · push Not at hlt
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ N₀).trans hlt
    have h1δ : (0 : ℝ) < 1 - δ := sub_pos.2 hδ
    have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans (le_max_left 1 _)
    have hB_le : (dp : ℝ) + c₀ ≤ (n : ℝ) ^ (1 - δ) :=
      ((le_max_right 1 _ : (dp : ℝ) + c₀ ≤ B).trans_eq (by
        rw [← Real.rpow_mul hB0, inv_mul_cancel₀ h1δ.ne', Real.rpow_one])).trans
        (Real.rpow_le_rpow (Real.rpow_nonneg hB0 _)
          ((Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right 1 _).trans hlt))) h1δ.le)
    have hexp : (dp : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) - c₀ * (n : ℝ) ^ δ :=
      le_sub_iff_add_le.2 ((add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 hεδ.le) (Nat.cast_nonneg dp)) le_rfl).trans
        (((add_mul (dp : ℝ) c₀ _).symm.trans_le (mul_le_mul_of_nonneg_right hB_le
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))).trans_eq (by
            rw [← Real.rpow_add (zero_lt_one.trans_le hn1), sub_add_cancel, Real.rpow_one])))
    have hpow : (((L + 1) ^ dp : ℕ) : ℝ) ≤
        (2 ^ dp : ℕ) * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) := by
      have hL1 := (add_le_add hL (Real.one_le_rpow one_le_two
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))).trans_eq (two_mul _).symm
      have hcast : (((L + 1) ^ dp : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dp := by
        push_cast
        rfl
      exact ((hcast.trans_le
        (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg L) zero_le_one) hL1 dp)).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
            mul_comm ((n : ℝ) ^ ε), Nat.cast_pow, Nat.cast_ofNat])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
          (Nat.cast_nonneg _))
    exact (hpow.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left _ _)) h2nn)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg M))

/-- **Decision (`SAT`) form after Williams's faster-than-brute-force algorithm for `ACC⁰[m] ∘ THR`
circuits** ([Williams2014Thr], Theorem 1.2, p. 3 and Section 2.1, pp. 10–11; conference version in
STOC 2014): for every modulus `m : ℕ` and top-depth bound `d` (`AccThrCircuit.topDepth`, excluding
the bottom `THR` layer), there exist constants `0 < ε < δ < 1` and `c₀ > 0` and a native
multi-tape Turing machine decider `decideSAT` (running in time `O(T)` and space `O(S)`) that
decides satisfiability of single-output `ACC⁰[m] ∘ THR` circuits of top depth at most `d` and
weight-counting encoding length `(encAccThrCircuit 1 c).length ≤ 2 ^ (n ^ ε)` on `n` inputs in
time `(T c : ℝ) ≤ M * 2 ^ (n - c₀ * n ^ δ) + M`.

Note: [Williams2014Thr], Theorem 1.2 proves the stronger **counting (`#SAT`)** theorem via `2ℓ`
symmetric `Bit_i` circuits, which remains open; this theorem proves the decision (`SAT`) form via
a single prefix OR-expansion, serving as the SAT-algorithm step toward [MurrayWilliams2018],
Theorem 1.3 (the circuit lower bound itself remains open). Arbitrary real-weight `ACC⁰ ∘ THR`
circuits reduce to `O(n log n)`-bit integer weights with polynomial encoding-length overhead via
`RealAccThrCircuit.exists_length_encAccThrCircuit_le`. -/
theorem exists_accThrSAT_decider (m d : ℕ) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : (Σ n, AccThrCircuit n 1) → Bool)
        (T S : (Σ n, AccThrCircuit n 1) → ℕ),
        ComputableInOWithOutput decideSAT (encAccThrCircuit 1) encBool T S ∧
        (∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (decideSAT c = true ↔ ∃ x : BitString c.1, c.2.eval m x 0 = true)) ∧
        ∃ M : ℕ, ∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  cases m with
  | succ m' => exact exists_accThrSAT_decider_pos (Nat.succ_pos m') d
  | zero =>
    obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, dec₁, T₁, S₁, hcomp₁, hcorr₁, M₁, hT₁⟩ :=
      exists_accThrSAT_decider_pos Nat.one_pos d
    obtain ⟨dp, _, hdp⟩ := polyTime_modZeroToModOne.exists_degree
    obtain ⟨M₂, hM₂⟩ := exists_poly_le_two_pow_sub hε hεδ hδ c₀ dp
    let norm : (Σ n, AccThrCircuit n 1) → Σ n, AccThrCircuit n 1 :=
      fun c => ⟨c.1, modZeroToModOne c.2⟩
    refine ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, dec₁ ∘ norm,
      fun c => ((encAccThrCircuit 1 c).length + 1) ^ dp + T₁ (norm c),
      fun c => ((encAccThrCircuit 1 c).length + 1) ^ dp + S₁ (norm c),
      hcomp₁.comp hdp.inO, fun c hd hsize => ?_, M₁ + M₂, fun c hd hsize => ?_⟩
    · have hd' : (norm c).2.topDepth ≤ d := by rwa [modZeroToModOne_topDepth]
      have hsize' : ((encAccThrCircuit 1 (norm c)).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) :=
        (Nat.cast_le.mpr (length_encAccThrCircuit_modZeroToModOne_le c)).trans hsize
      simpa only [Function.comp_apply, norm, modZeroToModOne_eval] using hcorr₁ (norm c) hd' hsize'
    · have hd' : (norm c).2.topDepth ≤ d := by rwa [modZeroToModOne_topDepth]
      have hsize' : ((encAccThrCircuit 1 (norm c)).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) :=
        (Nat.cast_le.mpr (length_encAccThrCircuit_modZeroToModOne_le c)).trans hsize
      have h1 := hT₁ (norm c) hd' hsize'
      have h2 := hM₂ c.1 (encAccThrCircuit 1 c).length hsize
      rw [Nat.cast_add, Nat.cast_add, add_mul]
      exact (add_le_add h2 h1).trans_eq ((add_add_add_comm _ _ _ _).trans
        (by rw [add_comm ((M₂ : ℝ) * _), add_comm (M₂ : ℝ)]))

/-! ### Checked boundary and semantics witnesses -/

/-- Concrete satisfiable and unsatisfiable `ACC⁰[2] ∘ THR` circuits exercising negative weights
and `MOD_0 → OR` normalization. -/
private example :
    let gSat : IntLTF 2 := ⟨![2, -1], 1⟩
    let gUnsat : IntLTF 2 := ⟨![-1, -1], 1⟩
    let cSat : Σ n, AccThrCircuit n 1 := ⟨2, ⟨1, ![gSat], Circuit.oneGate (.ac (.and 1)) id⟩⟩
    let cUnsat : Σ n, AccThrCircuit n 1 := ⟨2, ⟨1, ![gUnsat], Circuit.oneGate (.ac (.and 1)) id⟩⟩
    let cMod0 : AccThrCircuit 2 1 := ⟨1, ![gSat], Circuit.oneGate (.gate 1) id⟩
    cSat.2.topDepth ≤ 1 ∧
      cUnsat.2.topDepth ≤ 1 ∧
      (∃ x : BitString 2, cSat.2.eval 2 x 0 = true) ∧
      (¬ ∃ x : BitString 2, cUnsat.2.eval 2 x 0 = true) ∧
      cMod0.eval 0 ![true, false] 0 = true ∧
      (modZeroToModOne cMod0).eval 1 ![true, false] 0 = true ∧
      cMod0.eval 0 ![false, true] 0 = false := by
  refine ⟨by decide, by decide, ⟨![true, false], by decide⟩, ?_, by decide, ?_, by decide⟩
  · rintro ⟨x, hx⟩
    cases h0 : x 0 <;> cases h1 : x 1
    all_goals
      have hx' : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
      rw [hx', h0, h1] at hx
      exact Bool.noConfusion (hx.symm.trans (by decide : _ = false))
  · rw [modZeroToModOne_eval]
    decide

end Cslib.Circuits.Boolean.SymAnd
