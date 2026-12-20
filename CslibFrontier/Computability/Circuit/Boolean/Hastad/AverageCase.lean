/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Foundations.Data.BitString.Parity

import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Average-Case Håstad Parity Bound and AC⁰ Nisan–Wigderson Reconstruction

This module establishes two quantitative library derivations over `Circuit Unbounded.signature`
(DAG circuits of `.not` and unbounded fan-in `.and` / `.or` gates, with nullary `.and 0` and
`.or 0` as Boolean constants), where depth is measured as AND/OR depth with free negations
(`Circuit.depthWith Unbounded.andOrCost`, bounded above by `Circuit.depth`) and size is the total
gate count `Circuit.size` (counting `.not`, `.and`, `.or`, and nullary gates, excluding input
wires):

1. **Finite average-case parity correlation bound** (`abs_parity_agree_sub_half_le`): a library
   derivation with explicit constants adapting the random-restriction parity correlation argument
   ([Hastad1986]; [Jukna2012], Chapter 12; [AroraBarak09], Section 14.1) on top of
   `Unbounded.two_pow_mul_card_filter_exists_not_shallow_le_depthWith`. Any `Unbounded.signature`
   circuit `C` on `n` bits of AND/OR depth at most `e + 1` (negations free) satisfies
   `|#{x | C x = parity n x} / 2^n - 1/2| ≤ C.size / 2^(s + 1)` whenever `s ≥ 2` and
   `s * (16 * s + 1) ^ e ≤ n / 17`.
2. **Nisan–Wigderson distinguishing bound for unbounded fan-in circuits**
   (`nw_unbounded_advantage_le`): a library derivation with explicit constants combining the
   deterministic-test reconstruction
   `Cslib.Crypto.PRG.NisanWigderson.exists_dependsOn_half_add_div_le_card_nextBitGuess_eq`
   (adapting [NisanWigderson1994]; [AroraBarak09], Chapter 20) with depth-2 DNF circuits for
   `a`-junta functions (AND/OR depth at most `2`, total gate count at most `2^a * (a + 1) + 1`)
   and `abs_parity_agree_sub_half_le` (adapting [Hastad1986]). A deterministic distinguisher `G`
   of AND/OR depth at most `d` (negations free) lifts to a parity predictor of AND/OR depth at
   most `d + 2 = (d + 1) + 1` (with negations free in depth, adding at most `1` gate one-sided and
   `2` gates two-sided).

## Main results

* `Cslib.Circuits.Boolean.Hastad.abs_parity_agree_sub_half_le`:
  finite average-case correlation bound for parity against unbounded fan-in circuits of bounded
  AND/OR depth (free negations).
* `Cslib.Circuits.Boolean.Hastad.nw_unbounded_advantage_le`:
  two-sided Nisan–Wigderson distinguishing advantage bound for unbounded fan-in circuits of
  bounded AND/OR depth (free negations) using `parity q` as the hard function.

## References

* [J. Håstad, *Almost Optimal Lower Bounds for Small Depth Circuits*][Hastad1986]
* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 14.1
  and Chapter 20
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012], Chapter 12
-/

public section

namespace Cslib.Circuits.Boolean.Hastad

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson Cslib.Probability.PMF
open Finset

/-! ### Part 1: Average-Case Håstad Parity Bound -/

/-- **Finite average-case parity correlation bound** (library derivation with explicit constants,
adapting the switching-lemma random-restriction argument of [Hastad1986], [Jukna2012] Chapter 12,
and [AroraBarak09] Section 14.1 on top of
`Unbounded.two_pow_mul_card_filter_exists_not_shallow_le_depthWith`).

For any `Circuit Unbounded.signature n 1` of AND/OR depth at most `e + 1` (negations free:
`C.depthWith Unbounded.andOrCost ≤ e + 1`) and total gate count `C.size` (including `.not` and
nullary gates, excluding input wires), whenever `s ≥ 2` and `s * (16 * s + 1) ^ e ≤ n / 17`, `C`
agrees with `parity n` on a fraction of inputs within `C.size / 2 ^ (s + 1)` of `1 / 2`. -/
theorem abs_parity_agree_sub_half_le {n s e : ℕ} (C : Circuit Unbounded.signature n 1)
    (hs : 2 ≤ s) (hd : C.depthWith Unbounded.andOrCost ≤ e + 1)
    (hn : s * (16 * s + 1) ^ e ≤ n / 17) :
    |(#{x : BitString n | C.eval Unbounded.interpretation x 0 = parity n x} : ℝ) / (2 : ℝ) ^ n -
      1 / 2| ≤ (C.size : ℝ) / (2 : ℝ) ^ (s + 1) :=
  abs_dens_agree_parity_sub_half_le_of_depthWith_le hs (Nat.succ_pos e) hd <| by
    have hmul := (Nat.le_div_iff_mul_le (by omega)).mp hn
    rw [Nat.succ_sub_one]
    linarith

/-! ### Part 2: NW Reconstruction for Unbounded Fan-In Circuits -/

/-- Any Boolean function `g : BitString q → Bool` depending only on a subset `S ⊆ Fin q` has an
unbounded fan-in DNF circuit of AND/OR depth at most `2` and size at most
`2^|S| * (|S| + 1) + 1`. -/
private theorem exists_unbounded_circuit_of_dependsOn {q : ℕ} (g : BitString q → Bool)
    (S : Finset (Fin q)) (hg : DependsOn g S) :
    ∃ C : Circuit Unbounded.signature q 1,
      C.Computes Unbounded.interpretation (single g) ∧
      C.depthWith Unbounded.andOrCost ≤ 2 ∧
      C.size ≤ 2 ^ #S * (#S + 1) + 1 := by
  classical
  let eS : Fin #S ≃ {i : Fin q // i ∈ S} := S.equivFin.symm
  let ext (v : {i : Fin q // i ∈ S} → Bool) : BitString q :=
    fun i => if hi : i ∈ S then v ⟨i, hi⟩ else false
  let T : Finset ({i : Fin q // i ∈ S} → Bool) :=
    univ.filter fun v => g (ext v) = true
  let eT : Fin #T ≃ {v : {i : Fin q // i ∈ S} → Bool // v ∈ T} := T.equivFin.symm
  let lit (i : Fin q) (b : Bool) : Circuit Unbounded.signature q 1 :=
    if b then Circuit.wiring Unbounded.signature (fun _ => i)
    else Circuit.oneGate (σ := Unbounded.signature) .not (fun _ => i)
  have hlit_eval (i : Fin q) (b : Bool) (x : BitString q) :
      (lit i b).eval Unbounded.interpretation x 0 = decide (x i = b) := by
    cases b <;> simp [lit]
  have hlit_dw (i : Fin q) (b : Bool) : (lit i b).depthWith andOrCost = 0 := by
    cases b <;> simp [lit, Circuit.depthWith_wiring]
  have hlit_sz (i : Fin q) (b : Bool) : (lit i b).size ≤ 1 := by
    cases b <;> simp [lit]
  let term (v : {i : Fin q // i ∈ S} → Bool) : Circuit Unbounded.signature q 1 :=
    (Circuit.oneGate (σ := Unbounded.signature) (.and #S) id).comp
      (Circuit.pi fun idx : Fin #S => lit (eS idx).val (v (eS idx)))
  have hterm_eval (v : {i : Fin q // i ∈ S} → Bool) (x : BitString q) :
      (term v).eval Unbounded.interpretation x 0 =
        decide (∀ i : {i : Fin q // i ∈ S}, x i.val = v i) := by
    simp only [term, Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_oneGate,
      interpretation_and, id_eq, hlit_eval, decide_eq_true_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact Equiv.forall_congr eS fun _ => Iff.rfl
  have hterm_dw (v : {i : Fin q // i ∈ S} → Bool) : (term v).depthWith andOrCost ≤ 1 := by
    circuit_bound [term, andOrCost_and, hlit_dw]
  have hterm_sz (v : {i : Fin q // i ∈ S} → Bool) : (term v).size ≤ #S + 1 := by
    simpa [term] using Nat.add_le_add_right
      (sum_le_card_nsmul (univ : Finset (Fin #S)) _ 1 fun idx _ =>
        hlit_sz (eS idx).val (v (eS idx))) 1
  let C : Circuit Unbounded.signature q 1 :=
    (Circuit.oneGate (σ := Unbounded.signature) (.or #T) id).comp
      (Circuit.pi fun idx : Fin #T => term (eT idx).val)
  refine ⟨C, fun x => funext fun j => ?_, by circuit_bound [C, andOrCost_or], ?_⟩
  · fin_cases j
    simp only [C, Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_oneGate,
      interpretation_or, id_eq, hterm_eval, decide_eq_true_eq, single_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨idx, hidx⟩
      rw [hg (y := ext (eT idx).val) fun i hi => by simpa [ext, mem_coe.mp hi] using hidx ⟨i, hi⟩]
      exact (mem_filter.mp (eT idx).property).2
    · intro hgx
      have hv : (fun i : {i : Fin q // i ∈ S} => x i.val) ∈ T := mem_filter.mpr ⟨mem_univ _, by
        rw [hg (y := x) fun i hi => by simp [ext, mem_coe.mp hi]]
        exact hgx⟩
      exact ⟨eT.symm ⟨_, hv⟩, fun i => by simp⟩
  · have hT_le : #T ≤ 2 ^ #S := (card_le_univ T).trans_eq (by simp)
    have hsum : ∑ idx : Fin #T, (term (eT idx).val).size ≤ #T * (#S + 1) := by
      simpa using sum_le_card_nsmul (univ : Finset (Fin #T)) _ (#S + 1) fun idx _ =>
        hterm_sz (eT idx).val
    simpa [C] using Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_right _ hT_le)) 1

/-- One-sided Nisan–Wigderson distinguishing bound for unbounded fan-in circuits. -/
private theorem nw_unbounded_one_sided_le {L q a M s d : ℕ} (D : Design L q a M) (hM : 0 < M)
    (G : Circuit Unbounded.signature M 1) (hs : 2 ≤ s)
    (hd : G.depthWith Unbounded.andOrCost ≤ d)
    (hq : s * (16 * s + 1) ^ (d + 1) ≤ q / 17) :
    ((generator D (parity q)).realExperiment
      (fun y => _root_.PMF.pure (G.eval Unbounded.interpretation y 0)) true).toReal -
    (Generator.idealExperiment
      (fun y => _root_.PMF.pure (G.eval Unbounded.interpretation y 0)) true).toReal ≤
      (M : ℝ) * ((G.size + M * (2 ^ a * (a + 1) + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s + 1) := by
  let test : BitString M → Bool := fun y => G.eval Unbounded.interpretation y 0
  set ε : ℝ :=
    ((generator D (parity q)).realExperiment (fun y => _root_.PMF.pure (test y)) true).toReal -
    (Generator.idealExperiment (fun y => _root_.PMF.pure (test y)) true).toReal
  by_cases hε : ε ≤ 0
  · exact hε.trans (by positivity)
  obtain ⟨i, S, bit, r, u, hS_card, hbit_dep, hagree⟩ :=
    exists_dependsOn_half_add_div_le_card_nextBitGuess_eq D (parity q) test hM le_rfl
  have hQ_ex (j : Fin M) : ∃ Q : Circuit Unbounded.signature q 1,
      (∀ x, Q.eval Unbounded.interpretation x 0 =
        if h : (j : ℕ) < i then bit ⟨j, h⟩ x else if j = i then r else u j) ∧
      Q.depthWith Unbounded.andOrCost ≤ 2 ∧
      Q.size ≤ 2 ^ a * (a + 1) + 1 := by
    by_cases hji : (j : ℕ) < i
    · obtain ⟨Q, hQcomp, hQdw, hQsz⟩ :=
        exists_unbounded_circuit_of_dependsOn (bit ⟨j, hji⟩) (S ⟨j, hji⟩) (hbit_dep ⟨j, hji⟩)
      have hsc := hS_card ⟨j, hji⟩
      refine ⟨Q, fun x => ?_, hQdw,
        hQsz.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hsc)
          (by omega)) 1)⟩
      simp only [hji, ↓reduceDIte]
      exact congrFun (hQcomp x) 0
    · refine ⟨constCircuit (.id _) (if j = i then r else u j), fun _ => by simp [hji],
        by cases (if j = i then r else u j) <;> simp [constCircuit], by simp⟩
  choose Q hQ_eval hQ_dw hQ_sz using hQ_ex
  let base : Circuit Unbounded.signature q 1 := G.comp (Circuit.pi Q)
  let H : Circuit Unbounded.signature q 1 := if r then base else notCircuit (.id _) base
  have hH_eval (x : BitString q) :
      H.eval Unbounded.interpretation x 0 =
        nextBitGuess test i r u (fun j => bit j x) := by
    cases r <;> simp only [H, base, test, Circuit.eval_comp, Circuit.eval_pi, hQ_eval,
      eval_notCircuit, Bool.false_eq_true, ↓reduceIte, nextBitGuess] <;>
      cases G.eval Unbounded.interpretation _ 0 <;> rfl
  have hH_dw : H.depthWith Unbounded.andOrCost ≤ d + 2 := by
    cases r <;> circuit_bound [H, base, notCircuit, Circuit.mapOp_id, andOrCost_not]
  have hH_sz : H.size ≤ G.size + M * (2 ^ a * (a + 1) + 1) + 1 := by
    have hsum := sum_le_card_nsmul (univ : Finset (Fin M)) (fun j => (Q j).size)
      (2 ^ a * (a + 1) + 1) fun j _ => hQ_sz j
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    cases r <;> simp only [H, base, Circuit.size_comp, Circuit.size_pi, size_notCircuit,
      Bool.false_eq_true, ↓reduceIte] <;> omega
  have hhast := (abs_le.mp (abs_parity_agree_sub_half_le H hs hH_dw hq)).2
  have heq_set : #{x : BitString q | H.eval Unbounded.interpretation x 0 = parity q x} =
      #{x : BitString q | nextBitGuess test i r u (fun j => bit j x) = parity q x} :=
    congrArg card (filter_congr fun x _ => by simp only [hH_eval])
  rw [heq_set] at hhast
  have hε_le : ε ≤ (M : ℝ) * (H.size : ℝ) / (2 : ℝ) ^ (s + 1) := by
    rw [mul_div_assoc, ← div_le_iff₀' (show (0 : ℝ) < (M : ℝ) by positivity)]
    linarith
  exact hε_le.trans (by gcongr)

/-- **Two-sided Nisan–Wigderson distinguishing bound for unbounded fan-in circuits** (library
derivation with explicit constants, combining
`Cslib.Crypto.PRG.NisanWigderson.exists_dependsOn_half_add_div_le_card_nextBitGuess_eq` — adapting
[NisanWigderson1994] and [AroraBarak09] Chapter 20 — with a depth-2 DNF implementation of
`a`-junta bits and `abs_parity_agree_sub_half_le`, adapting [Hastad1986]).

Here `G : Circuit Unbounded.signature M 1` is a deterministic distinguisher of AND/OR depth at
most `d` (negations free: `G.depthWith Unbounded.andOrCost ≤ d`) and total gate count `G.size`
(counting `.not`, `.and`, `.or`, and nullary gates, excluding input wires). Composing `G` with `M`
depth-2 DNF circuits (`≤ 2 ^ a * (a + 1) + 1` gates each) and free output negations produces a
parity predictor of AND/OR depth at most `d + 2 = (d + 1) + 1`, so `s ≥ 2` and
`s * (16 * s + 1) ^ (d + 1) ≤ q / 17` bound the two-sided distinguishing advantage of `G` against
`generator D (parity q)`. -/
theorem nw_unbounded_advantage_le {L q a M s d : ℕ} (D : Design L q a M) (hM : 0 < M)
    (G : Circuit Unbounded.signature M 1) (hs : 2 ≤ s)
    (hd : G.depthWith Unbounded.andOrCost ≤ d)
    (hq : s * (16 * s + 1) ^ (d + 1) ≤ q / 17) :
    |((generator D (parity q)).realExperiment
        (fun y => _root_.PMF.pure (G.eval Unbounded.interpretation y 0)) true).toReal -
      (Generator.idealExperiment
        (fun y => _root_.PMF.pure (G.eval Unbounded.interpretation y 0)) true).toReal| ≤
      (M : ℝ) * ((G.size + M * (2 ^ a * (a + 1) + 1) + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (s + 1) := by
  rw [abs_le]
  refine ⟨?_, (nw_unbounded_one_sided_le D hM G hs hd hq).trans (by gcongr; omega)⟩
  let G' : Circuit Unbounded.signature M 1 := notCircuit (.id _) G
  have h1 := nw_unbounded_one_sided_le D hM G' hs
    (by circuit_bound [G', notCircuit, Circuit.mapOp_id, andOrCost_not]) hq
  have hneg (μ : _root_.PMF (BitString M)) :
      (μ.bind (fun y => _root_.PMF.pure (G'.eval Unbounded.interpretation y 0)) true).toReal =
      1 - (μ.bind (fun y => _root_.PMF.pure
        (G.eval Unbounded.interpretation y 0)) true).toReal := by
    rw [← toReal_false_eq_one_sub]
    congr 1
    simp only [_root_.PMF.bind_apply, _root_.PMF.pure_apply, G', eval_notCircuit]
    exact tsum_congr fun y => by cases G.eval Unbounded.interpretation y 0 <;> simp
  simp only [Generator.realExperiment, Generator.idealExperiment, hneg, G', size_notCircuit] at h1 ⊢
  rw [congrArg (Nat.cast (R := ℝ)) (by omega :
    G.size + 1 + M * (2 ^ a * (a + 1) + 1) + 1 = G.size + M * (2 ^ a * (a + 1) + 1) + 2)] at h1
  linarith

end Cslib.Circuits.Boolean.Hastad
