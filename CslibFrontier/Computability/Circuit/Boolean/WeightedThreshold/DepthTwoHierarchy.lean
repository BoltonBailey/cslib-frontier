/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.ApproxSum.Discriminators
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ForsterDepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.GoldmannHastadRazborov
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.Communication.WeaklyUnbounded
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Communication.XorSignRank
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Depth-2 Threshold Weight Hierarchy and `PP^{cc} ⊂ UPP^{cc}`

This module establishes the complete unconditional depth-two threshold weight hierarchy and the
exponential separation between weakly-unbounded-error (`PP^{cc}`) and unbounded-error (`UPP^{cc}`)
two-party communication complexity, reusing the canonical `CslibFrontier` circuit and communication
models (`MajDepth 2`, `MajOfMajClass`, `MajOfThrClass`, `ThrOfPolyThrClass`, `ThrOfSymClass`,
`ConstDepthAt WeightedThreshold.interpretation 2`, `PatternMatrix`, `PPCC`, `UPPCC`). The cited
papers credit the underlying results and proof techniques; primary texts were not consulted for
theorem/page locators here, so the statements below are presented as self-contained formalizations
in this library's exact models (and `CslibFrontierResults/` registration is deferred to a dedicated
primary-source verification pass):

1. **Canonical depth-2 collapse and exact-threshold collapse:**
   * `MajDepth 2 = MajOfMajClass = MajOfThrClass` (bridging canonical `Circuit Threshold.signature`
     depth-2 circuits to `GoldmannHastadRazborov.majOfThrClass_eq_majOfMajClass`
     [GoldmannHastadRazborov1992], [Hofmeister1996]).
   * `OrOfEmajClass ⊆ MajOfMajClass` and `MajOfEthrClass = MajOfMajClass`: since every exact
     threshold gate `1[S(x) = θ]` decomposes as `1[S(x) ≥ θ] + 1[-S(x) ≥ -θ] - 1`, unweighted
     `OR ∘ EMAJ` and `MAJ ∘ ETHR_∞` collapse into `MAJ ∘ MAJ = MAJ ∘ THR_∞` [HansenPodolskii2010].
   * `MajOfThrClass ⊆ ThrOfPolyThrClass ⊆ ConstDepthAt WeightedThreshold.interpretation 2`.
2. **Beigel's PTF weight bound on `ODD-MAX-BIT` (`OMB_m`)** ([Beigel1994]):
   * Using an explicit discrete Lagrange jump lemma on quadratic nodes `t_k = 12 k² + 1` paired
     with multi-block Minsky–Papert symmetrization (`MinskyPapert.lean`), every degree-`d` real
     polynomial sign-representing `omb m` (even with additive noise `ε`) has dynamic range at least
     `2 ^ (m / (24 * d ^ 2 + 2))` (`beigel_omb_noisy_bound`, `beigel_omb_ptf_range_ge`,
     `beigel_omb_ptf_weight_ge`), and `omb m` cannot be `(1 - δ)`-approximated in degree `d` when
     `2 / δ < 2 ^ (m / (24 * d ^ 2 + 2))` (`not_isApproxByDegree_omb`).
3. **Pattern-matrix `MAJ ∘ THR_∞` lower bounds, `MajOfThrClass ⊂ ThrOfPolyThrClass`,
   `PP^{cc} ⊂ UPP^{cc}`, and `2^{Ω(n^{1/3})}` bounds on `tribes ∘ PM`:**
   * Combining `PatternMatrix.abs_sum_rect_patternMatrix_le` with `MajorityInnerProduct`'s
     dyadic-prefix Lindsey lemma (`abs_sum_mul_halfspace_le`) yields a universal generalized
     discrepancy lower bound for `MajOfGtGate` and `MajOfThrGate` computing any `patternFun n k f`.
   * Instantiating on `omb (26 * r ^ 3)` gives an explicit function in linear-size `THR_∞ ∘ MAJ_4`
     (`ThrOfPolyThrClass`) and `O(log n)` `UPP^{cc}` requiring `2^{Ω(n^{1/3})}` top `ℓ₁`-weight
     in `MAJ ∘ THR_∞` and `Ω(n^{1/3})` cost in `PP^{cc}` [BuhrmanVereshchaginDeWolf2007],
     [Sherstov2011PatternMatrix], [BabaiFranklSimon1986].
   * Instantiating on `BitString.tribes (4 * m ^ 2) m` gives Sherstov's `2^{Ω(n^{1/3})}`
     `MAJ ∘ THR_∞` and `Ω(n^{1/3})` `PP^{cc}` lower bounds on `tribes ∘ PM`
     [Sherstov2011PatternMatrix] (sharpening the original `2^{Ω(n^{1/5})}` bound
     [Sherstov2007]).
4. **Chattopadhyay–Mande `DL-EQ` exponential sign-rank and `THR_∞ ∘ MAJ ⊂ THR_∞ ∘ THR_∞`**
   ([ChattopadhyayMande2018]):
   * Exact primal–dual characterization of robust Forster sign-rank for XOR functions
     (`XorSignRank.exists_fourierL1_primal_of_signRank`), paired with Krause–Pudlák `NOR_k` block
     averaging, conjunction-basis approximation, deterministic-`OMB` pair restriction, and our
     noisy Beigel jump lemma, proves `2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t))`
     (`2^{Ω(n^{1/4})}`) for the explicit decision list of Equalities computable by `2 m + 1` gates
     in `ConstDepthAt WeightedThreshold.interpretation 2`, yielding
     `ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2` and
     `¬ ConstDepthAt WeightedThreshold.interpretation 2 ⊆ ThrOfSymClass`.

## References

* [L. Babai, P. Frankl, J. Simon, *Complexity classes in communication complexity
  theory*][BabaiFranklSimon1986]
* [R. Beigel, *Perceptrons, PP, and the polynomial hierarchy*][Beigel1994]
* [H. Buhrman, N. Vereshchagin, R. de Wolf, *On computation and communication with small
  bias*][BuhrmanVereshchaginDeWolf2007]
* [A. Chattopadhyay, N. S. Mande, *A short list of equalities induces large
  sign-rank*][ChattopadhyayMande2018]
* [M. Goldmann, J. Håstad, A. Razborov, *Majority gates vs. general weighted threshold
  gates*][GoldmannHastadRazborov1992]
* [K. A. Hansen, V. V. Podolskii, *Exact threshold circuits*][HansenPodolskii2010]
* [T. Hofmeister, *A note on the simulation of exponential threshold weights*][Hofmeister1996]
* [A. A. Sherstov, *Separating AC⁰ from depth-2 majority circuits*][Sherstov2007]
* [A. A. Sherstov, *The pattern matrix method*][Sherstov2011PatternMatrix]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Polynomial Cslib.Communication
open scoped BigOperators

/-! ### 1. Canonical Depth-2 Threshold Bridges and Exact-Threshold Collapse -/

/-- **`THR_∞ ∘ THR_{poly} ⊆ THR_∞ ∘ THR_∞` (`ConstDepthAt WeightedThreshold.interpretation 2`)**:
every `ThrOfPolyThrGate n` is realized gate-for-gate by `WeightedThreshold.depthTwo` of depth at
most `2` and size `C.gateCount + 1`. -/
private theorem thrOfPolyThrClass_subset_realThrDepth_two :
    ThrOfPolyThrClass ⊆
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨fun n => s n + 1, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hg, -, heval⟩ := hL n
  let top : Op := ⟨C.gateCount, C.topWeight, C.topThreshold⟩
  let bot : Fin C.gateCount → Op := fun j =>
    ⟨n, fun a => (C.bottomWeight j a : ℝ), (C.bottomThreshold j : ℝ)⟩
  let D : Circuit WeightedThreshold.signature n 1 := depthTwo top bot (fun _ => id)
  refine ⟨D, fun x => funext fun o => ?_, depth_depthTwo_le _ _ _, ?_⟩
  · classical
    rw [Subsingleton.elim o 0, single_apply]
    change (depthTwo top bot (fun _ => id)).eval interpretation x 0 =
      decide (List.ofFn x ∈ L)
    rw [eval_depthTwo, interpretation_eq_ltfEval]
    simp only [id_eq]
    have hbot : (fun j : Fin C.gateCount => interpretation (bot j) (fun a => x a)) =
        fun j => intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x := by
      funext j
      rw [interpretation_eq_ltfEval, ltfEval_intCast]
    rw [hbot]
    change C.eval x = decide (List.ofFn x ∈ L)
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (heval x).symm
  · dsimp only [D]
    rw [size_depthTwo]
    exact Nat.add_le_add_right hg 1

/-! #### Bridge between canonical `MajDepth 2` (`Threshold.signature`) and `MajOfMajClass` -/

/-- Negation of an integer LTF is an integer LTF with negated weights and threshold `1 - θ`. -/
private theorem not_intLtfEval {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) (x : BitString m) :
    (!intLtfEval w θ x) = intLtfEval (fun i => -w i) (1 - θ) x := by
  rw [intLtfEval, intLtfEval, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_iff]
  have hneg : (∑ i : Fin m, -w i * ((x i).toNat : ℤ)) =
      -(∑ i : Fin m, w i * ((x i).toNat : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hneg]
  omega

/-- Every `MajOfMajGate n` evaluates identically to a `Circuit Threshold.signature n 1` of
threshold depth `≤ 2`, raw depth `≤ 3`, size `≤ topWeightL1 * (n + 1) + 1`, and total wire count
`≤ topWeightL1 + topWeightL1 * (n + maxBottomWeightL1)`. -/
private theorem exists_thresholdCircuit_of_majOfMajGate {n : ℕ} (C : MajOfMajGate n) :
    ∃ D : Circuit Threshold.signature n 1,
      (∀ x : BitString n, D.eval Threshold.interpretation x 0 = C.eval x) ∧
      D.depthWith Threshold.thresholdCost ≤ 2 ∧
      D.depth ≤ 3 ∧
      D.size ≤ C.topWeightL1 * (n + 1) + 1 ∧
      D.totalFanIn ≤ C.topWeightL1 + C.topWeightL1 * (n + C.maxBottomWeightL1) := by
  classical
  let supp : Finset (Fin C.gateCount) := univ.filter fun j => C.topWeight j ≠ 0
  have hsupp_card : supp.card ≤ C.topWeightL1 :=
    (by simp only [sum_const, smul_eq_mul, mul_one] : supp.card = ∑ _j ∈ supp, 1).trans_le
      ((sum_le_sum fun j hj => Int.natAbs_pos.mpr (mem_filter.mp hj).2).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
  let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let topW (k : Fin supp.card) : ℕ := (C.topWeight (e k).val).natAbs
  have hsum_supp {M : Type} [AddCommMonoid M] (f : Fin C.gateCount → M)
      (h0 : ∀ j, C.topWeight j = 0 → f j = 0) :
      (∑ k : Fin supp.card, f (e k).val) = ∑ j : Fin C.gateCount, f j := by
    rw [e.sum_comp (fun p : supp => f p.val), Finset.sum_coe_sort supp f]
    exact Finset.sum_subset (subset_univ supp) fun j _ hj =>
      h0 j (by simpa only [supp, mem_filter, mem_univ, true_and, not_not] using hj)
  have htopW_sum : (∑ k : Fin supp.card, topW k) = C.topWeightL1 := by
    unfold MajOfMajGate.topWeightL1
    exact hsum_supp (fun j => (C.topWeight j).natAbs) fun _ h0 => by rw [h0, Int.natAbs_zero]
  let bw (k : Fin supp.card) (a : Fin n) : ℤ :=
    if C.topWeight (e k).val < 0 then -C.bottomWeight (e k).val a else C.bottomWeight (e k).val a
  let bθ (k : Fin supp.card) : ℤ :=
    if C.topWeight (e k).val < 0 then
      1 - C.bottomThreshold (e k).val else C.bottomThreshold (e k).val
  let shift : ℤ :=
    ∑ j : Fin C.gateCount, if C.topWeight j < 0 then ((C.topWeight j).natAbs : ℤ) else 0
  let bot := Circuit.pi fun k => signedIntLtfCircuit (bw k) (bθ k)
  let top := nonnegIntLtfGate topW (C.topThreshold + shift)
  have hbot_wire (k : Fin supp.card) :
      (signedIntLtfCircuit (bw k) (bθ k)).totalFanIn ≤ n + C.maxBottomWeightL1 := by
    refine (totalFanIn_signedIntLtfCircuit_le (bw k) (bθ k)).trans (Nat.add_le_add_left ?_ n)
    have heq : (∑ i : Fin n, (bw k i).natAbs) =
        ∑ i : Fin n, (C.bottomWeight (e k).val i).natAbs :=
      sum_congr rfl fun i _ => by dsimp only [bw]; split_ifs <;> [exact Int.natAbs_neg _; rfl]
    exact heq ▸ Finset.le_sup
      (f := fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs)
      (mem_univ (e k).val)
  refine ⟨top.comp bot, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [top, bot]
    rw [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi]
    let b (j : Fin C.gateCount) : Bool := intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x
    let b' (j : Fin C.gateCount) : Bool := if C.topWeight j < 0 then !b j else b j
    have hev (k : Fin supp.card) :
        (signedIntLtfCircuit (bw k) (bθ k)).eval Threshold.interpretation x 0 = b' (e k).val := by
      rw [eval_signedIntLtfCircuit]
      dsimp only [bw, bθ, b', b]
      split_ifs
      · exact (not_intLtfEval _ _ x).symm
      · rfl
    simp only [hev, MajOfMajGate.eval]
    change intLtfEval (fun k => (topW k : ℤ)) (C.topThreshold + shift) (fun k => b' (e k).val) =
      intLtfEval C.topWeight C.topThreshold b
    simp only [intLtfEval]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hsum_eq :
        (∑ k : Fin supp.card, (topW k : ℤ) * ((b' (e k).val).toNat : ℤ)) =
          (∑ j : Fin C.gateCount, C.topWeight j * ((b j).toNat : ℤ)) + shift := by
      have h1 := hsum_supp (fun j => ((C.topWeight j).natAbs : ℤ) * ((b' j).toNat : ℤ))
        fun _ h0 => by simp only [h0, Int.natAbs_zero, Nat.cast_zero, zero_mul]
      have h2 := sum_int_mul_toNat_add_negWeightShift C.topWeight b
      simp only [Nat.cast_sum, Nat.cast_mul] at h2
      exact h1.trans h2.symm
    omega
  · have h1 : top.depthWith Threshold.thresholdCost = 1 := depthWith_nonnegIntLtfGate _ _
    have h2 : ∀ k, (signedIntLtfCircuit (bw k) (bθ k)).depthWith Threshold.thresholdCost ≤ 1 :=
      fun k => depthWith_signedIntLtfCircuit_le (bw k) (bθ k)
    circuit_bound [top, bot]
  · have h1 : top.depth = 1 := depth_nonnegIntLtfGate _ _
    have h2 : ∀ k, (signedIntLtfCircuit (bw k) (bθ k)).depth ≤ 2 :=
      fun k => depth_signedIntLtfCircuit_le (bw k) (bθ k)
    circuit_bound [top, bot]
  · dsimp only [top, bot]
    rw [Circuit.size_comp, Circuit.size_pi, size_nonnegIntLtfGate]
    have hsum : (∑ k : Fin supp.card, (signedIntLtfCircuit (bw k) (bθ k)).size) ≤
        supp.card * (n + 1) :=
      (sum_le_sum fun k _ => size_signedIntLtfCircuit_le (bw k) (bθ k)).trans_eq (by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    have hmul : supp.card * (n + 1) ≤ C.topWeightL1 * (n + 1) := Nat.mul_le_mul_right _ hsupp_card
    omega
  · dsimp only [top, bot]
    unfold Circuit.totalFanIn
    rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
    have htop_w := (totalFanIn_nonnegIntLtfGate topW (C.topThreshold + shift)).trans htopW_sum
    unfold Circuit.totalFanIn at htop_w
    have hbot_w :
        (∑ k : Fin supp.card, (signedIntLtfCircuit (bw k) (bθ k)).program.cost
            Threshold.signature.Arity) ≤
          C.topWeightL1 * (n + C.maxBottomWeightL1) :=
      (sum_le_sum fun k _ => hbot_wire k).trans <|
        (by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] :
          (∑ _k : Fin supp.card, (n + C.maxBottomWeightL1)) =
            supp.card * (n + C.maxBottomWeightL1)).trans_le (Nat.mul_le_mul_right _ hsupp_card)
    omega

private theorem interpret_line_not {n g : ℕ} (l : Line Threshold.signature n g)
    (hop : l.op = .not) (val : Wire n g → Bool) :
    Threshold.interpretation l.op (fun a => val (l.wires a)) =
      !val (l.wires (Fin.cast (by rw [hop]) 0)) := by
  rcases l with ⟨op, wires⟩
  dsimp only at hop ⊢
  subst hop
  rfl

private theorem trace_gate_not {n g : ℕ} (p : Program Threshold.signature n g) (k : Fin g)
    (hop : (p.lines k).op = .not) (x : BitString n) :
    p.trace Threshold.interpretation x (.gate k) =
      !p.trace Threshold.interpretation x ((p.lines k).wires (Fin.cast (by rw [hop]) 0)) := by
  rw [p.trace_gate]
  exact interpret_line_not (p.lines k) hop (p.trace Threshold.interpretation x)

private theorem trace_gate_threshold {n g m j : ℕ} (p : Program Threshold.signature n g) (k : Fin g)
    (hop : (p.lines k).op = .threshold m j) (x : BitString n) :
    p.trace Threshold.interpretation x (.gate k) =
      decide ((j : ℤ) ≤ ∑ a : Fin ((p.lines k).op).arity,
        ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ)) := by
  rw [p.trace_gate]
  rcases hline : p.lines k with ⟨op, wires⟩
  simp only [hline] at hop
  subst hop
  simp only [Threshold.interpretation_threshold, threshold_apply, weight_eq_sum_toNat]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact_mod_cast Iff.rfl

private theorem wireDepth_not_arg_le {n g d : ℕ} (p : Program Threshold.signature n g)
    (k : Fin g) (hop : (p.lines k).op = .not)
    (hle : p.wireDepthsWith Threshold.thresholdCost (.gate k) ≤ d) :
    p.wireDepthsWith Threshold.thresholdCost
      ((p.lines k).wires (Fin.cast (by rw [hop]) 0)) ≤ d := by
  have h1 := p.wireDepthsWith_lines_add_le Threshold.thresholdCost k (Fin.cast (by rw [hop]) 0)
  change p.depthsWith Threshold.thresholdCost k ≤ d at hle
  omega

private theorem wireDepth_threshold_arg_le {n g m j d : ℕ} (p : Program Threshold.signature n g)
    (k : Fin g) (hop : (p.lines k).op = .threshold m j)
    (hle : p.wireDepthsWith Threshold.thresholdCost (.gate k) ≤ d + 1)
    (a : Fin ((p.lines k).op).arity) :
    p.wireDepthsWith Threshold.thresholdCost ((p.lines k).wires a) ≤ d := by
  have h1 := p.wireDepthsWith_lines_add_le Threshold.thresholdCost k a
  have hc : Threshold.thresholdCost (p.lines k).op = 1 := by rw [hop]; rfl
  change p.depthsWith Threshold.thresholdCost k ≤ d + 1 at hle
  omega

private theorem arity_le_cost_arity {n g : ℕ} (p : Program Threshold.signature n g) (k : Fin g) :
    ((p.lines k).op).arity ≤ p.cost Threshold.signature.Arity := by
  rw [Program.cost_eq_sum]
  exact Finset.single_le_sum (f := fun r : Fin g => Threshold.signature.Arity (p.lines r).op)
    (fun _ _ => Nat.zero_le _) (mem_univ k)

/-- Any wire of `thresholdCost`-depth `0` in a `Threshold.signature` program computes a signed input
literal `if neg then !x i else x i`. -/
private theorem exists_signedLiteral_of_wireDepth_zero {n g : ℕ}
    (p : Program Threshold.signature n g) :
    ∀ (w : Wire n g), p.wireDepthsWith Threshold.thresholdCost w = 0 →
      ∃ (i : Fin n) (neg : Bool),
        ∀ x : BitString n, p.trace Threshold.interpretation x w = if neg then !x i else x i := by
  refine fun w => p.wire_induction
    (P := fun w => p.wireDepthsWith Threshold.thresholdCost w = 0 →
      ∃ (i : Fin n) (neg : Bool),
        ∀ x : BitString n, p.trace Threshold.interpretation x w = if neg then !x i else x i)
    (fun i _ => ⟨i, false, fun _ => rfl⟩) (fun k ih h0 => ?_) w
  cases hop : (p.lines k).op with
  | threshold m j =>
    have hge := (p.lines k).cost_le_depthWith Threshold.thresholdCost
      (p.wireDepthsWith Threshold.thresholdCost)
    have hc : Threshold.thresholdCost (p.lines k).op = 1 := by rw [hop]; rfl
    have hd_eq := p.depthsWith_eq_depthWith_lines Threshold.thresholdCost k
    change p.depthsWith Threshold.thresholdCost k = 0 at h0
    omega
  | not =>
    obtain ⟨i, neg, heval⟩ :=
      ih _ (Nat.eq_zero_of_le_zero (wireDepth_not_arg_le p k hop h0.le))
    refine ⟨i, !neg, fun x => ?_⟩
    rw [trace_gate_not p k hop x, heval x]
    cases neg <;> simp

/-- Any wire of `thresholdCost`-depth `≤ 1` in a `Threshold.signature` program computes an integer
LTF whose `ℓ₁`-weight is at most `p.cost Threshold.signature.Arity + 1`. -/
private theorem exists_intLtf_of_wireDepth_le_one {n g : ℕ}
    (p : Program Threshold.signature n g) :
    ∀ (w : Wire n g), p.wireDepthsWith Threshold.thresholdCost w ≤ 1 →
      ∃ (wt : Fin n → ℤ) (θ : ℤ),
        (∑ a : Fin n, (wt a).natAbs) ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = intLtfEval wt θ x := by
  refine fun w => p.wire_induction
    (P := fun w => p.wireDepthsWith Threshold.thresholdCost w ≤ 1 →
      ∃ (wt : Fin n → ℤ) (θ : ℤ),
        (∑ a : Fin n, (wt a).natAbs) ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = intLtfEval wt θ x)
    (fun i _ => ?_) (fun k ih hle => ?_) w
  · refine ⟨fun a => if a = i then 1 else 0, 1, ?_, fun x => ?_⟩
    · simp only [apply_ite Int.natAbs, Int.natAbs_one, Int.natAbs_zero, sum_ite_eq', mem_univ,
        ↓reduceIte]
      omega
    · simp only [Program.trace_input, intLtfEval, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, ↓reduceIte]
      cases x i <;> decide
  · cases hop : (p.lines k).op with
    | not =>
      obtain ⟨wt, θ, hwt, heval⟩ := ih _ (wireDepth_not_arg_le p k hop hle)
      refine ⟨fun a => -wt a, 1 - θ, by simpa only [Int.natAbs_neg] using hwt, fun x => ?_⟩
      rw [trace_gate_not p k hop x, heval x, not_intLtfEval]
    | threshold m j =>
      choose idx neg haeval using fun a =>
        exists_signedLiteral_of_wireDepth_zero p _
          (Nat.eq_zero_of_le_zero (wireDepth_threshold_arg_le p k hop hle a))
      let ac (a : Fin ((p.lines k).op).arity) (i : Fin n) : ℤ :=
        if i = idx a then (if neg a then -1 else 1) else 0
      let ab (a : Fin ((p.lines k).op).arity) : ℤ := if neg a then 1 else 0
      have hac (a : Fin ((p.lines k).op).arity) : (∑ i : Fin n, (ac a i).natAbs) ≤ 1 := by
        simp only [ac, apply_ite Int.natAbs, Int.natAbs_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        cases neg a <;> decide
      have hab (a : Fin ((p.lines k).op).arity) (x : BitString n) :
          ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ) =
            ab a + ∑ i : Fin n, ac a i * ((x i).toNat : ℤ) := by
        rw [haeval a x]
        simp only [ac, ab, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
        cases neg a <;> cases x (idx a) <;> decide
      let wt (i : Fin n) : ℤ := ∑ a : Fin ((p.lines k).op).arity, ac a i
      let θ : ℤ := (j : ℤ) - ∑ a : Fin ((p.lines k).op).arity, ab a
      have harity_le := arity_le_cost_arity p k
      refine ⟨wt, θ, ?_, fun x => ?_⟩
      · calc (∑ i : Fin n, (wt i).natAbs)
            ≤ ∑ i : Fin n, ∑ a : Fin ((p.lines k).op).arity, (ac a i).natAbs :=
              sum_le_sum fun i _ => Int.natAbs_sum_le _ _
          _ = ∑ a : Fin ((p.lines k).op).arity, ∑ i : Fin n, (ac a i).natAbs := sum_comm
          _ ≤ ∑ _a : Fin ((p.lines k).op).arity, 1 := sum_le_sum fun a _ => hac a
          _ = ((p.lines k).op).arity := by
              simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ p.cost Threshold.signature.Arity + 1 := by omega
      · rw [trace_gate_threshold p k hop x, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff,
          decide_eq_true_iff]
        have hsum_eq :
            (∑ a : Fin ((p.lines k).op).arity,
                ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ)) =
              (∑ a : Fin ((p.lines k).op).arity, ab a) + ∑ i : Fin n, wt i * ((x i).toNat : ℤ) := by
          simp_rw [hab, sum_add_distrib]
          congr 1
          rw [sum_comm]
          exact sum_congr rfl fun i _ => by
            dsimp only [wt]
            rw [Finset.sum_mul]
        rw [hsum_eq]
        dsimp only [θ]
        omega

/-- Any wire of `thresholdCost`-depth `≤ 2` in a `Threshold.signature` program evaluates identically
to a `MajOfMajGate n` with `topWeightL1 ≤ p.cost Threshold.signature.Arity + 1` and
`maxBottomWeightL1 ≤ p.cost Threshold.signature.Arity + 1`. -/
private theorem exists_majOfMajGate_of_wireDepth_le_two {n g : ℕ}
    (p : Program Threshold.signature n g) :
    ∀ (w : Wire n g), p.wireDepthsWith Threshold.thresholdCost w ≤ 2 →
      ∃ C : MajOfMajGate n,
        C.topWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        C.maxBottomWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = C.eval x := by
  refine fun w => p.wire_induction
    (P := fun w => p.wireDepthsWith Threshold.thresholdCost w ≤ 2 →
      ∃ C : MajOfMajGate n,
        C.topWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        C.maxBottomWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = C.eval x)
    (fun i _ => ?_) (fun k ih hle => ?_) w
  · obtain ⟨wt, θ, hwt, heval⟩ :=
      exists_intLtf_of_wireDepth_le_one p (.input i) (Nat.zero_le 1)
    refine ⟨⟨1, fun _ => 1, 1, fun _ => wt, fun _ => θ⟩, ?_, ?_, fun x => ?_⟩
    · simp only [MajOfMajGate.topWeightL1, Fin.sum_univ_one, Int.natAbs_one]
      omega
    · simpa only [MajOfMajGate.maxBottomWeightL1, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sup_singleton] using hwt
    · rw [heval x]
      dsimp only [MajOfMajGate.eval]
      change intLtfEval wt θ x = decide (1 ≤ ∑ _ : Fin 1, (1 : ℤ) * ((intLtfEval wt θ x).toNat : ℤ))
      simp only [Fin.sum_univ_one, one_mul]
      cases intLtfEval wt θ x <;> decide
  · cases hop : (p.lines k).op with
    | not =>
      obtain ⟨C, htop, hbot, heval⟩ := ih _ (wireDepth_not_arg_le p k hop hle)
      refine ⟨⟨C.gateCount, fun j => -C.topWeight j, 1 - C.topThreshold,
        C.bottomWeight, C.bottomThreshold⟩,
        by simpa only [MajOfMajGate.topWeightL1, Int.natAbs_neg] using htop, hbot, fun x => ?_⟩
      rw [trace_gate_not p k hop x, heval x, MajOfMajGate.eval, not_intLtfEval]; rfl
    | threshold m j =>
      choose bw bθ hbw hbeval using fun a =>
        exists_intLtf_of_wireDepth_le_one p _ (wireDepth_threshold_arg_le p k hop hle a)
      refine ⟨{
        gateCount := ((p.lines k).op).arity
        topWeight := fun _ => 1
        topThreshold := (j : ℤ)
        bottomWeight := bw
        bottomThreshold := bθ
      }, ?_, Finset.sup_le fun a _ => hbw a, fun x => ?_⟩
      · simp only [MajOfMajGate.topWeightL1, Int.natAbs_one, sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
        exact (arity_le_cost_arity p k).trans (Nat.le_succ _)
      · rw [trace_gate_threshold p k hop x, MajOfMajGate.eval, intLtfEval]
        congr 2
        refine sum_congr rfl fun a _ => by rw [one_mul, hbeval a x]

/-- **Canonical `Circuit Threshold.signature` depth-2 equality (`MajDepth 2 = MajOfMajClass`)**:
polynomial-wire threshold-depth-2 unweighted threshold circuits (`MajDepth 2`) decide the exact
same language class as `MajOfMajClass`. -/
theorem majDepth_two_eq_majOfMajClass :
    (MajDepth 2 : Set (Set (List Bool))) = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => s n + 1, by fun_prop, fun n => ?_⟩
    obtain ⟨C, hcomp, hdw, -, -, hwire⟩ := hL n
    have hout : C.program.wireDepthsWith Threshold.thresholdCost (C.outputs 0) ≤ 2 :=
      (C.wireDepthsWith_outputs_le_depthWith Threshold.thresholdCost 0).trans hdw
    obtain ⟨M, htop, hbot, heval⟩ := exists_majOfMajGate_of_wireDepth_le_two C.program _ hout
    refine ⟨M, htop.trans (Nat.add_le_add_right hwire 1),
      hbot.trans (Nat.add_le_add_right hwire 1), fun x => ?_⟩
    classical
    have hx := congrFun (hcomp x) 0
    rw [single_apply, Circuit.eval, Function.comp_apply, heval x] at hx
    change List.ofFn x ∈ L ↔ M.eval x = true
    have hsl : L.slice n x = decide (List.ofFn x ∈ L) := by
      simp [Language.slice]
    rw [hsl] at hx
    rw [hx, decide_eq_true_iff]
  · rintro L ⟨s, hs, hL⟩
    let s' (n : ℕ) : ℕ :=
      max (s n * (n + 1) + 1) (s n + s n * (n + s n))
    have hs' : PolynomiallyBounded s' := by
      dsimp only [s']
      have h1 : PolynomiallyBounded (fun n => s n * (n + 1) + 1) := by fun_prop
      have h2 : PolynomiallyBounded (fun n => s n + s n * (n + s n)) := by fun_prop
      exact h1.max h2
    refine ⟨s', hs', fun n => ?_⟩
    obtain ⟨C, htop, hbot, heval⟩ := hL n
    obtain ⟨D, hDeval, hdw, hd, hsz, hwire⟩ := exists_thresholdCircuit_of_majOfMajGate C
    refine ⟨D, fun x => funext fun o => ?_, hdw, hd, ?_, ?_⟩
    · classical
      rw [Subsingleton.elim o 0, single_apply, hDeval x]
      have hsl : L.slice n x = decide (List.ofFn x ∈ L) := by
        simp [Language.slice]
      rw [hsl, Bool.eq_iff_iff, decide_eq_true_iff]
      exact (heval x).symm
    · exact (hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ htop) 1)).trans
        (le_max_left _ _)
    · have h1 : C.topWeightL1 * (n + C.maxBottomWeightL1) ≤ s n * (n + s n) :=
        Nat.mul_le_mul htop (Nat.add_le_add_left hbot n)
      exact (hwire.trans (Nat.add_le_add htop h1)).trans (le_max_right _ _)

/-! #### Exact-threshold depth-2 collapse (`OR ∘ EMAJ ⊆ MAJ ∘ MAJ`, `MAJ ∘ ETHR_∞ = MAJ ∘ MAJ`) -/

/-- Exact real-weight threshold evaluation `decide (∑ i, w i * x_i = θ)` on `BitString n`. -/
@[expose]
noncomputable def exactLtfEval {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (x : BitString n) : Bool :=
  decide ((∑ i : Fin n, w i * ((x i).toNat : ℝ)) = θ)

/-- Exact-threshold evaluation on cast integer weights equals `exactIntLtfEval`. -/
private theorem exactLtfEval_intCast {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : BitString n) :
    exactLtfEval (fun a => (w a : ℝ)) (θ : ℝ) x = exactIntLtfEval w θ x := by
  rw [exactLtfEval, exactIntLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hs : (∑ a : Fin n, (w a : ℝ) * ((x a).toNat : ℝ)) =
      ((∑ a : Fin n, w a * ((x a).toNat : ℤ) : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [hs, Int.cast_inj]

/-- Exact-threshold identity: `1[S = θ] + 1 = 1[θ ≤ S] + 1[-θ ≤ -S]`. -/
private theorem exactLtfEval_add_one {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (x : BitString n) :
    ((exactLtfEval w θ x).toNat : ℤ) + 1 =
      ((ltfEval w θ x).toNat : ℤ) + ((ltfEval (fun i => -w i) (-θ) x).toNat : ℤ) := by
  have hneg : (∑ i : Fin n, -w i * ((x i).toNat : ℝ)) =
      -(∑ i : Fin n, w i * ((x i).toNat : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [exactLtfEval, ltfEval, hneg]
  set S : ℝ := ∑ i : Fin n, w i * ((x i).toNat : ℝ)
  rcases lt_trichotomy S θ with hlt | heq | hgt
  · have h1 : ¬ (S = θ) := hlt.ne
    have h2 : ¬ (θ ≤ S) := not_le.mpr hlt
    have h3 : -θ ≤ -S := by linarith
    simp only [h1, h2, h3, decide_false, decide_true, Bool.toNat_false, Bool.toNat_true,
      Nat.cast_zero, Nat.cast_one]
  · rw [heq]
    simp only [le_refl, decide_true, Bool.toNat_true, Nat.cast_one]
  · have h1 : ¬ (S = θ) := hgt.ne'
    have h2 : θ ≤ S := hgt.le
    have h3 : ¬ (-θ ≤ -S) := by linarith
    simp only [h1, h2, h3, decide_false, decide_true, Bool.toNat_false, Bool.toNat_true,
      Nat.cast_zero, Nat.cast_one]
    norm_num

/-- A depth-two `OR ∘ EMAJ` circuit: monotone unweighted `OR` over `gateCount` polynomial-weight
exact-threshold (`EMAJ`) bottom gates. -/
structure OrOfEmajGate (n : ℕ) where
  /-- Number of bottom exact-threshold gates. -/
  gateCount : ℕ
  /-- Integer weights of each bottom exact-threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℤ
  /-- Integer target value of each bottom exact-threshold gate. -/
  bottomTarget : Fin gateCount → ℤ

/-- Evaluate an `OrOfEmajGate` on `BitString n`. -/
@[expose]
def OrOfEmajGate.eval {n : ℕ} (C : OrOfEmajGate n) (z : BitString n) : Bool :=
  decide (∃ j : Fin C.gateCount, exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) z = true)

/-- Maximum `ℓ₁`-weight across bottom exact-threshold gates. -/
@[expose]
def OrOfEmajGate.maxBottomWeightL1 {n : ℕ} (C : OrOfEmajGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs

/-- Non-uniform polynomial-size `OR ∘ EMAJ` language class. -/
@[expose]
def OrOfEmajClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : OrOfEmajGate n, C.gateCount ≤ s n ∧ C.maxBottomWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

-- Checked non-vacuity witness for `OrOfEmajClass`.
private example : firstBitLang ∈ OrOfEmajClass := by
  refine ⟨fun _ => 1, by fun_prop, fun n => ?_⟩
  cases n with
  | zero =>
    refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, Nat.zero_le 1,
      by simp [OrOfEmajGate.maxBottomWeightL1], fun x => by simp [firstBitLang, OrOfEmajGate.eval]⟩
  | succ m =>
    refine ⟨⟨1, fun _ i => if i = 0 then 1 else 0, fun _ => 1⟩, le_rfl, ?_, fun x => ?_⟩
    · simp only [OrOfEmajGate.maxBottomWeightL1, Finset.sup_const univ_nonempty,
        apply_ite Int.natAbs, Int.natAbs_one, Int.natAbs_zero, sum_ite_eq', mem_univ, ↓reduceIte,
        le_refl]
    · simp only [firstBitLang, Set.mem_ofPred_eq, List.ofFn_succ, List.headD_cons,
        OrOfEmajGate.eval, Fin.exists_fin_one, exactIntLtfEval, decide_eq_true_eq, ite_mul,
        one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      cases x 0 <;> decide

/-- A depth-two `MAJ ∘ ETHR_∞` circuit: signed integer-weight top threshold gate over arbitrary
real-weight exact-threshold bottom gates. -/
structure MajOfEthrGate (n : ℕ) where
  /-- Number of bottom exact-threshold gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Arbitrary real weights of each bottom exact-threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℝ
  /-- Arbitrary real target of each bottom exact-threshold gate. -/
  bottomTarget : Fin gateCount → ℝ

/-- Evaluate a `MajOfEthrGate` on `BitString n`. -/
@[expose]
noncomputable def MajOfEthrGate.eval {n : ℕ} (C : MajOfEthrGate n) (z : BitString n) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j =>
    exactLtfEval (C.bottomWeight j) (C.bottomTarget j) z

/-- Top signed `ℓ₁`-weight `∑ j, |c_j|`. -/
@[expose]
def MajOfEthrGate.topWeightL1 {n : ℕ} (C : MajOfEthrGate n) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- Non-uniform polynomial-top-weight `MAJ ∘ ETHR_∞` language class. -/
@[expose]
def MajOfEthrClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : MajOfEthrGate n, C.topWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

private theorem sum_two_mul_finProd {m : ℕ} (f : Fin 2 → Fin m → ℤ) :
    (∑ idx : Fin (2 * m), f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
      ∑ j : Fin m, (f 0 j + f 1 j) := by
  rw [finProdFinEquiv.symm.sum_comp (fun p : Fin 2 × Fin m => f p.1 p.2),
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

/-- Every `MajOfEthrGate` compiles directly to a `MajOfThrGate` with `2 * gateCount` bottom gates
and `topWeightL1 = 2 * C.topWeightL1`, via `1[S = θ] = 1[θ ≤ S] + 1[-θ ≤ -S] - 1`
[HansenPodolskii2010]. -/
theorem exists_majOfThrGate_of_majOfEthrGate {n : ℕ} (C : MajOfEthrGate n) :
    ∃ D : MajOfThrGate n,
      D.gateCount = 2 * C.gateCount ∧
      D.topWeightL1 = 2 * C.topWeightL1 ∧
      ∀ z : BitString n, D.eval z = C.eval z := by
  let e : Fin (2 * C.gateCount) ≃ Fin 2 × Fin C.gateCount := finProdFinEquiv.symm
  let D : MajOfThrGate n := {
    gateCount := 2 * C.gateCount
    topWeight := fun idx => C.topWeight (e idx).2
    topThreshold := C.topThreshold + ∑ j : Fin C.gateCount, C.topWeight j
    bottomWeight := fun idx a =>
      if (e idx).1 = 0 then C.bottomWeight (e idx).2 a else -C.bottomWeight (e idx).2 a
    bottomThreshold := fun idx =>
      if (e idx).1 = 0 then C.bottomTarget (e idx).2 else -C.bottomTarget (e idx).2
  }
  refine ⟨D, rfl, ?_, fun z => ?_⟩
  · unfold MajOfThrGate.topWeightL1 MajOfEthrGate.topWeightL1
    dsimp only [D]
    rw [e.sum_comp (fun p : Fin 2 × Fin C.gateCount => (C.topWeight p.2).natAbs),
      Fintype.sum_prod_type, Fin.sum_univ_two, two_mul]
  · unfold MajOfThrGate.eval MajOfEthrGate.eval intLtfEval
    dsimp only [D]
    rw [sum_two_mul_finProd (fun b j => C.topWeight j *
      ((ltfEval (fun a => if b = 0 then C.bottomWeight j a else -C.bottomWeight j a)
        (if b = 0 then C.bottomTarget j else -C.bottomTarget j) z).toNat : ℤ))]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
    have hsum :
        (∑ j : Fin C.gateCount,
          (C.topWeight j * ((ltfEval (C.bottomWeight j) (C.bottomTarget j) z).toNat : ℤ) +
           C.topWeight j *
            ((ltfEval (fun a => -C.bottomWeight j a) (-C.bottomTarget j) z).toNat : ℤ))) =
        (∑ j : Fin C.gateCount, C.topWeight j *
          ((exactLtfEval (C.bottomWeight j) (C.bottomTarget j) z).toNat : ℤ)) +
        ∑ j : Fin C.gateCount, C.topWeight j := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h := exactLtfEval_add_one (C.bottomWeight j) (C.bottomTarget j) z
      linear_combination -(C.topWeight j) * h
    rw [hsum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega

/-- **`MAJ ∘ ETHR_∞ = MAJ ∘ MAJ = MAJ ∘ THR_∞`** [HansenPodolskii2010]: combining
`exists_majOfThrGate_of_majOfEthrGate` with `majOfThrClass_eq_majOfMajClass` and the fact that
any signed integer-weight threshold with `-W ≤ S ≤ W` equals the disjoint sum of `2 * W + 1`
exact-threshold checks `S = v` for `v ∈ [-W, W]` satisfying `θ ≤ v`. -/
theorem majOfEthrClass_eq_majOfMajClass : MajOfEthrClass = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← majOfThrClass_eq_majOfMajClass]
    rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => 2 * s n, by fun_prop, fun n => ?_⟩
    obtain ⟨C, hW, heval⟩ := hL n
    obtain ⟨D, -, hDW, hDeval⟩ := exists_majOfThrGate_of_majOfEthrGate C
    exact ⟨D, hDW.le.trans (Nat.mul_le_mul_left 2 hW), fun x => (heval x).trans (by rw [hDeval x])⟩
  · rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => s n * (2 * s n + 1), by fun_prop, fun n => ?_⟩
    obtain ⟨C, htop, hbot, heval⟩ := hL n
    -- Expand each bottom integer LTF `intLtfEval w θ` with `ℓ₁`-weight `≤ s n` as the sum over
    -- `v ∈ [-s n, s n]` with `θ ≤ v` of `exactLtfEval w v`.
    let K := 2 * s n + 1
    let e : Fin (C.gateCount * K) ≃ Fin C.gateCount × Fin K := finProdFinEquiv.symm
    let targetVal (r : Fin K) : ℤ := (r.val : ℤ) - (s n : ℤ)
    let D : MajOfEthrGate n := {
      gateCount := C.gateCount * K
      topWeight := fun idx =>
        if C.bottomThreshold (e idx).1 ≤ targetVal (e idx).2 then C.topWeight (e idx).1 else 0
      topThreshold := C.topThreshold
      bottomWeight := fun idx a => (C.bottomWeight (e idx).1 a : ℝ)
      bottomTarget := fun idx => (targetVal (e idx).2 : ℝ)
    }
    refine ⟨D, ?_, fun x => (heval x).trans ?_⟩
    · unfold MajOfEthrGate.topWeightL1
      dsimp only [D]
      rw [e.sum_comp (fun p : Fin C.gateCount × Fin K =>
        (if C.bottomThreshold p.1 ≤ targetVal p.2 then C.topWeight p.1 else 0).natAbs),
        Fintype.sum_prod_type]
      calc (∑ j : Fin C.gateCount, ∑ r : Fin K,
            (if C.bottomThreshold j ≤ targetVal r then C.topWeight j else 0).natAbs)
          ≤ ∑ j : Fin C.gateCount, ∑ _r : Fin K, (C.topWeight j).natAbs :=
            sum_le_sum fun j _ => sum_le_sum fun r _ => by
              split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
        _ = C.topWeightL1 * K := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul,
              MajOfMajGate.topWeightL1, mul_comm K]
        _ ≤ s n * K := Nat.mul_le_mul_right K htop
    · rw [MajOfMajGate.eval, MajOfEthrGate.eval, intLtfEval, intLtfEval, decide_eq_true_iff,
        decide_eq_true_iff]
      suffices hsum :
          (∑ j : Fin C.gateCount, C.topWeight j *
            ((intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x).toNat : ℤ)) =
          ∑ idx : Fin D.gateCount, D.topWeight idx *
            ((exactLtfEval (D.bottomWeight idx) (D.bottomTarget idx) x).toNat : ℤ) by
        rw [hsum]
      dsimp only [D]
      rw [e.sum_comp (fun p : Fin C.gateCount × Fin K =>
        (if C.bottomThreshold p.1 ≤ targetVal p.2 then C.topWeight p.1 else 0) *
          ((exactLtfEval (fun a => (C.bottomWeight p.1 a : ℝ)) (targetVal p.2 : ℝ) x).toNat : ℤ)),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      set S : ℤ := ∑ a : Fin n, C.bottomWeight j a * ((x a).toNat : ℤ)
      have hSabs : S.natAbs ≤ s n := by
        have h1 : S.natAbs ≤ ∑ a : Fin n, (C.bottomWeight j a).natAbs := by
          calc S.natAbs ≤ ∑ a : Fin n, (C.bottomWeight j a * ((x a).toNat : ℤ)).natAbs :=
                Int.natAbs_sum_le _ _
            _ ≤ ∑ a : Fin n, (C.bottomWeight j a).natAbs := sum_le_sum fun a _ => by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                cases x a <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one,
                  Nat.zero_le, le_refl]
        exact h1.trans ((Finset.le_sup (f := fun j' : Fin C.gateCount =>
          ∑ a : Fin n, (C.bottomWeight j' a).natAbs) (mem_univ j)).trans hbot)
      let r₀ : Fin K := ⟨(S + (s n : ℤ)).toNat, by dsimp only [K]; omega⟩
      have hr₀ : targetVal r₀ = S := by dsimp only [targetVal, r₀]; omega
      have hex_eq (r : Fin K) :
          exactLtfEval (fun a => (C.bottomWeight j a : ℝ)) (targetVal r : ℝ) x =
            decide (S = targetVal r) := by
        rw [exactLtfEval_intCast, exactIntLtfEval]
      simp_rw [hex_eq]
      rw [Finset.sum_eq_single r₀]
      · simp only [hr₀, decide_true, Bool.toNat_true, Nat.cast_one, mul_one]
        unfold intLtfEval
        change C.topWeight j * ((decide (C.bottomThreshold j ≤ S)).toNat : ℤ) = _
        split_ifs with hle <;> simp [hle]
      · intro r _ hne
        have hne_val : S ≠ targetVal r := by
          intro h
          apply hne
          apply Fin.ext
          dsimp only [targetVal, r₀] at h ⊢
          omega
        simp [hne_val]
      · intro h; exact (h (mem_univ r₀)).elim

/-- **`OR ∘ EMAJ ⊆ MAJ ∘ MAJ`** [HansenPodolskii2010]: every `OrOfEmajGate` is a `MajOfEthrGate`
with unit top weights, top threshold `1`, and `topWeightL1 = gateCount`, so
`OrOfEmajClass ⊆ MajOfEthrClass = MajOfMajClass` via `majOfEthrClass_eq_majOfMajClass`. -/
theorem orOfEmajClass_subset_majOfMajClass : OrOfEmajClass ⊆ MajOfMajClass := by
  rw [← majOfEthrClass_eq_majOfMajClass]
  rintro L ⟨s, hs, hL⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨C, hm, -, heval⟩ := hL n
  let D : MajOfEthrGate n := {
    gateCount := C.gateCount
    topWeight := fun _ => 1
    topThreshold := 1
    bottomWeight := fun j a => (C.bottomWeight j a : ℝ)
    bottomTarget := fun j => (C.bottomTarget j : ℝ)
  }
  refine ⟨D, by simpa [D, MajOfEthrGate.topWeightL1] using hm, fun x => (heval x).trans ?_⟩
  rw [OrOfEmajGate.eval, MajOfEthrGate.eval, intLtfEval, decide_eq_true_iff, decide_eq_true_iff]
  simp only [D, one_mul, exactLtfEval_intCast]
  have hcast : (1 : ℤ) ≤ ∑ j : Fin C.gateCount,
      ((exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat : ℤ) ↔
      0 < ∑ j : Fin C.gateCount,
        (exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat := by
    norm_cast
  rw [hcast, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ, true_and]
  exact exists_congr fun j => by
    cases exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x <;> decide

/-! ### 2. `ODD-MAX-BIT`, Discrete Lagrange Jump Lemma, and Beigel's PTF Weight Bound -/

/-- `ODD-MAX-BIT_m` (`OMB_m`): `true` iff the highest set bit of `z : BitString m` has even
0-based index (equivalently odd 1-based index), and `false` on the all-zero string [Beigel1994]. -/
@[expose]
def omb (m : ℕ) (z : BitString m) : Bool :=
  intLtfEval (fun i : Fin m => (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val) 1 z

private theorem sum_fin_eq_add_lt {m : ℕ} (h : Fin m) (g : Fin m → ℤ)
    (habove : ∀ i : Fin m, h < i → g i = 0) :
    (∑ i : Fin m, g i) = g h + ∑ i : Fin m with i < h, g i := by
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun i => i < h), add_comm]
  congr 1
  rw [Finset.sum_eq_single h]
  · intro i hi hne
    exact habove i (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2) hne.symm)
  · intro hnot
    exact (hnot (mem_filter.mpr ⟨mem_univ h, lt_irrefl h⟩)).elim

private theorem abs_sum_fin_lt_two_pow_mul_le {m : ℕ} (h : Fin m) (c : Fin m → ℤ)
    (hc : ∀ i : Fin m, i < h → |c i| ≤ 1) :
    |∑ i : Fin m with i < h, (2 : ℤ) ^ i.val * c i| ≤ (2 : ℤ) ^ h.val - 1 := by
  calc _ ≤ ∑ i : Fin m with i < h, |(2 : ℤ) ^ i.val * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m with i < h, (2 : ℤ) ^ i.val := sum_le_sum fun i hi => by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ i.val)]
        nlinarith [hc i (mem_filter.mp hi).2, show (0 : ℤ) < (2 : ℤ) ^ i.val by positivity]
    _ = ∑ k ∈ Finset.range h.val, (2 : ℤ) ^ k :=
        Finset.sum_bij (fun i _ => i.val)
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ heq => Fin.ext heq)
          (fun k hk => ⟨⟨k, lt_trans (mem_range.mp hk) h.isLt⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
          (fun _ _ => rfl)
    _ = (2 : ℤ) ^ h.val - 1 := by simpa using geom_sum_mul (2 : ℤ) h.val

/-- Explicit characterization of `omb m z`: `omb m z = true` iff there exists an even-indexed set
bit `h` such that all bits strictly above `h` are `false`. -/
theorem omb_eq_true_iff {m : ℕ} (z : BitString m) :
    omb m z = true ↔ ∃ h : Fin m, z h = true ∧ h.val % 2 = 0 ∧ ∀ i : Fin m,
        h < i → z i = false := by
  unfold omb intLtfEval
  rw [decide_eq_true_iff]
  set S : ℤ := ∑ i : Fin m, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ)
  have hprefix_abs (h : Fin m) :
      |(∑ i : Fin m with i < h, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ))| ≤
        (2 : ℤ) ^ h.val - 1 := by
    have hrew : (∑ i : Fin m with i < h, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ)) =
        ∑ i : Fin m with i < h, (2 : ℤ) ^ i.val * ((-1 : ℤ) ^ i.val * ((z i).toNat : ℤ)) :=
      sum_congr rfl fun i _ => by ring
    rw [hrew]
    refine abs_sum_fin_lt_two_pow_mul_le h _ fun i _ => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    cases z i <;> norm_num
  have hsplit (h : Fin m) (habove : ∀ i : Fin m, h < i → z i = false) :
      S = (-1 : ℤ) ^ h.val * (2 : ℤ) ^ h.val * ((z h).toNat : ℤ) +
          ∑ i : Fin m with i < h, (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ) :=
    sum_fin_eq_add_lt h _ fun i hi => by rw [habove i hi, Bool.toNat_false, Nat.cast_zero, mul_zero]
  constructor
  · intro hS
    set ones : Finset (Fin m) := univ.filter fun i => z i = true
    have hne : ones.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : S = 0 := Finset.sum_eq_zero fun i _ => by
        have hfalse : z i = false := by
          cases hzi : z i
          · rfl
          · exact absurd (hemp ▸ mem_filter.mpr ⟨mem_univ i, hzi⟩) (notMem_empty i)
        rw [hfalse, Bool.toNat_false, Nat.cast_zero, mul_zero]
      omega
    let h : Fin m := ones.max' hne
    have hh_true : z h = true := (mem_filter.mp (Finset.max'_mem ones hne)).2
    have habove : ∀ i : Fin m, h < i → z i = false := fun i hi => by
      cases hzi : z i
      · rfl
      · exact absurd (Finset.le_max' ones i (mem_filter.mpr ⟨mem_univ i, hzi⟩)) (not_le.mpr hi)
    refine ⟨h, hh_true, ?_, habove⟩
    by_contra hodd
    have hneg1 : (-1 : ℤ) ^ h.val = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    have hsp := hsplit h habove
    rw [hh_true, Bool.toNat_true, Nat.cast_one, mul_one, hneg1, neg_one_mul] at hsp
    have habs := abs_le.mp (hprefix_abs h)
    omega
  · rintro ⟨h, hh_true, heven, habove⟩
    have hpos1 : (-1 : ℤ) ^ h.val = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
    have hsp := hsplit h habove
    rw [hh_true, Bool.toNat_true, Nat.cast_one, mul_one, hpos1, one_mul] at hsp
    have habs := abs_le.mp (hprefix_abs h)
    omega

/-- `omb m 0 = false` (all-zero input). -/
@[simp]
theorem omb_zero (m : ℕ) : omb m (0 : BitString m) = false := by
  unfold omb intLtfEval
  have h0 : ∀ i : Fin m, (0 : BitString m) i = false := fun _ => rfl
  simp only [h0, Bool.toNat_false, Nat.cast_zero, mul_zero, sum_const_zero]
  decide

/-! #### Discrete Lagrange Jump Lemma on Quadratic Nodes `t_k = 12 * k^2 + 1` -/

/-- Exact telescoping identity for quadratic denominators:
`∏_{j=1, j≠k}^d (j² / |j² - k²|) ≤ 2` for every `1 ≤ k ≤ d`. -/
private theorem prod_sq_div_abs_sub_sq_le_two {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∏ j ∈ (Finset.Icc 1 d).erase k,
      ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤ 2 := by
  have hk_mem : k ∈ Finset.Icc 1 d := mem_Icc.mpr ⟨hk1, hkd⟩
  have hprod_fac (n : ℕ) : (∏ j ∈ Finset.Icc 1 n, (j : ℝ)) = (n.factorial : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hden_pos : (0 : ℝ) < ∏ j ∈ (Finset.Icc 1 d).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| :=
    Finset.prod_pos fun j hj => abs_pos.mpr <| sub_ne_zero.mpr fun heq =>
      (mem_erase.mp hj).1 <| Nat.cast_injective (R := ℝ)
        ((sq_eq_sq₀ (Nat.cast_nonneg k) (Nat.cast_nonneg j)).mp heq).symm
  have hnum : (∏ j ∈ (Finset.Icc 1 d).erase k, (j : ℝ) ^ 2) * (k : ℝ) ^ 2 =
      ((d.factorial : ℝ)) ^ 2 := by
    rw [mul_comm, Finset.mul_prod_erase _ (fun j : ℕ => (j : ℝ) ^ 2) hk_mem,
      Finset.prod_pow, hprod_fac d]
  have hdiff_prod :
      ∏ j ∈ (Finset.Icc 1 d).erase k, |(k : ℝ) - (j : ℝ)| =
        ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) := by
    have hlo : ((Finset.Icc 1 d).erase k).filter (· < k) = Finset.Icc 1 (k - 1) := by
      ext j; simp only [mem_filter, mem_erase, mem_Icc]; omega
    have hhi : ((Finset.Icc 1 d).erase k).filter (¬ · < k) = Finset.Icc (k + 1) d := by
      ext j; simp only [mem_filter, mem_erase, mem_Icc]; omega
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.Icc 1 d).erase k) (· < k),
      hlo, hhi, ← hprod_fac (k - 1), ← hprod_fac (d - k)]
    congr 1
    · refine Finset.prod_bij (fun j _ => k - j) (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h => by simp only [mem_Icc] at hj₁ hj₂; omega)
        (fun t ht => ⟨k - t, by simp only [mem_Icc] at ht ⊢; omega,
          by simp only [mem_Icc] at ht; omega⟩)
        fun j hj => ?_
      have hlt : j < k := by simp only [mem_Icc] at hj; omega
      rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt)), Nat.cast_sub hlt.le]
    · refine Finset.prod_bij (fun j _ => j - k) (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h => by simp only [mem_Icc] at hj₁ hj₂; omega)
        (fun t ht => ⟨k + t, by simp only [mem_Icc] at ht ⊢; omega, by omega⟩)
        fun j hj => ?_
      have hgt : k < j := by simp only [mem_Icc] at hj; omega
      rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hgt)), neg_sub, Nat.cast_sub hgt.le]
  have hsum_prod :
      (∏ j ∈ (Finset.Icc 1 d).erase k, ((k : ℝ) + (j : ℝ))) * (2 * (k : ℝ)) * (k.factorial : ℝ) =
        ((d + k).factorial : ℝ) := by
    have hmul : (∏ j ∈ (Finset.Icc 1 d).erase k, ((k : ℝ) + (j : ℝ))) * (2 * (k : ℝ)) =
        ∏ j ∈ Finset.Icc 1 d, ((k : ℝ) + (j : ℝ)) := by
      rw [show (2 : ℝ) * (k : ℝ) = (k : ℝ) + (k : ℝ) by ring, mul_comm]
      exact Finset.mul_prod_erase (Finset.Icc 1 d) (fun j : ℕ => (k : ℝ) + (j : ℝ)) hk_mem
    have hnat : (∏ j ∈ Finset.Icc 1 d, (k + j)) * k.factorial = (d + k).factorial := by
      rw [mul_comm, ← Finset.prod_Ico_id_eq_factorial k, ← Finset.prod_Ico_id_eq_factorial (d + k)]
      have hshift : ∏ j ∈ Finset.Icc 1 d, (k + j) = ∏ t ∈ Finset.Ico (k + 1) (d + k + 1), t :=
        Finset.prod_bij (fun j _ => k + j)
          (fun j hj => by simp only [mem_Icc, mem_Ico] at hj ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun t ht => ⟨t - k, by simp only [mem_Icc, mem_Ico] at ht ⊢; omega,
            by simp only [mem_Ico] at ht; omega⟩)
          fun _ _ => rfl
      rw [hshift,
        Finset.prod_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ d + k + 1)]
    rw [hmul]
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] using congrArg (Nat.cast (R := ℝ)) hnat
  have hden :
      (∏ j ∈ (Finset.Icc 1 d).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
        (2 * (k : ℝ) ^ 2 * ((k - 1).factorial : ℝ)) =
      ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) * ((d + k).factorial : ℝ) := by
    have hfac_split (j : ℕ) :
        |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| = |(k : ℝ) - (j : ℝ)| * ((k : ℝ) + (j : ℝ)) := by
      rw [show (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (j : ℝ))]
    have hk_fac : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
    simp_rw [hfac_split, Finset.prod_mul_distrib]
    rw [hdiff_prod]
    linear_combination ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) * hsum_prod +
      ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) *
        (∏ j ∈ (Finset.Icc 1 d).erase k, ((k : ℝ) + (j : ℝ))) * (2 * (k : ℝ)) * hk_fac
  have hfac_ineq : d.factorial * d.factorial ≤ (d - k).factorial * (d + k).factorial := by
    have hcm := Nat.choose_le_middle (d - k) (2 * d)
    rw [show 2 * d / 2 = d by omega] at hcm
    have h1 := Nat.choose_mul_factorial_mul_factorial (show d - k ≤ 2 * d by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
    rw [show 2 * d - (d - k) = d + k by omega] at h1
    rw [show 2 * d - d = d by omega] at h2
    have hpos : 0 < (2 * d).choose (d - k) := Nat.choose_pos (by omega)
    nlinarith
  have hfac_r : ((d.factorial : ℝ)) ^ 2 ≤ ((d - k).factorial : ℝ) * ((d + k).factorial : ℝ) := by
    rw [sq]; exact_mod_cast hfac_ineq
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Finset.prod_div_distrib, div_le_iff₀ hden_pos]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2 * ((k - 1).factorial : ℝ))
  nlinarith [mul_le_mul_of_nonneg_right hfac_r hfac_pos.le]

/-- Exponential bound `∏_{j=1}^d (1 + 1 / (12 j²)) ≤ 3 / 2`. -/
private theorem prod_one_add_inv_twelve_sq_le (d : ℕ) :
    ∏ j ∈ Finset.Icc 1 d, (1 + 1 / (12 * (j : ℝ) ^ 2)) ≤ 3 / 2 := by
  have hI : Finset.Icc 1 d = Finset.Ioo 0 (d + 1) := by ext x; simp only [mem_Icc, mem_Ioo]; omega
  have hsum : ∑ j ∈ Finset.Icc 1 d, 1 / (12 * (j : ℝ) ^ 2) ≤ 1 / 6 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (d + 1)
    rw [← hI] at h
    have heq : (∑ j ∈ Finset.Icc 1 d, 1 / (12 * (j : ℝ) ^ 2)) =
        (1 / 12 : ℝ) * ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    linarith
  exact (Real.prod_one_add_le_exp_sum _ fun _ => by positivity).trans <|
    (Real.exp_le_exp.mpr hsum).trans <|
      (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)

/-- **Noisy Discrete Lagrange Jump Lemma**: if a real polynomial `q` of degree `≤ d` satisfies
`q(0) ≤ -A` and `q(t) ≥ -ε` at all integers `t ∈ {1, ..., 12 d² + 1}`, then some integer
`t ∈ {1, ..., 12 d² + 1}` satisfies `q(t) ≥ 2 A - 3 ε`. -/
private theorem discrete_lagrange_jump_noisy {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {A ε : ℝ} (h0 : q.eval 0 ≤ -A)
    (hpos : ∀ t : ℕ, 1 ≤ t → t ≤ 12 * d ^ 2 + 1 → -ε ≤ q.eval (t : ℝ)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 12 * d ^ 2 + 1 ∧ 2 * A - 3 * ε ≤ q.eval (t : ℝ) := by
  by_cases hA : A ≤ ε
  · exact ⟨1, le_rfl, by omega, by linarith [hpos 1 le_rfl (by omega)]⟩
  push Not at hA
  have hd_pos : 1 ≤ d := by
    by_contra h0d
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
    have h1 := hpos 1 le_rfl (by omega)
    rw [hconst, Polynomial.eval_C] at h0 h1
    linarith
  let q' : ℝ[X] := q + Polynomial.C ε
  let s : Finset ℕ := Finset.range (d + 1)
  let v : ℕ → ℝ := fun k => 12 * (k : ℝ) ^ 2 + 1
  have hq'_deg : q'.degree < #s := by
    rw [card_range]
    have hnd : q'.natDegree ≤ d := (Polynomial.natDegree_add_le _ _).trans (max_le hq (by simp))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hnd)
  have hv_inj : Set.InjOn v s := fun a _ b _ hab =>
    Nat.cast_injective (R := ℝ) ((sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp
      (by
        dsimp only [v] at hab
        linarith))
  have hinterp := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv_inj hq'_deg)
  rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum] at hinterp
  simp only [Polynomial.coe_evalRingHom] at hinterp
  have hq'_nn (k : ℕ) (hk : k ∈ s) : 0 ≤ q'.eval (v k) := by
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h := hpos (12 * k ^ 2 + 1) (by omega) (by nlinarith)
    rw [show ((12 * k ^ 2 + 1 : ℕ) : ℝ) = v k by push_cast [v]; rfl] at h
    simp only [q', Polynomial.eval_add, Polynomial.eval_C]
    linarith
  have hbasis0 (k : ℕ) : (Lagrange.basis s v k).eval 0 = ∏ j ∈ s.erase k, (-v j) / (v k - v j) := by
    rw [Lagrange.basis, Polynomial.eval_prod]
    exact prod_congr rfl fun _ _ => by
      simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, zero_sub, div_eq_mul_inv, mul_comm]
  have h0_erase : s.erase 0 = Finset.Icc 1 d := by
    ext k
    simp only [s, mem_erase, mem_range, mem_Icc]
    omega
  have hL0_nn : 0 ≤ (Lagrange.basis s v 0).eval 0 := by
    rw [hbasis0 0, h0_erase]
    refine Finset.prod_nonneg fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hj).1
    exact div_nonneg_of_nonpos (by dsimp only [v]; nlinarith) (by dsimp only [v]; norm_num)
  have hLk_le (k : ℕ) (hk : k ∈ Finset.Icc 1 d) :
      |(Lagrange.basis s v k).eval 0| ≤ 1 / (4 * (k : ℝ) ^ 2) := by
    have ⟨hk1, hkd⟩ := mem_Icc.mp hk
    rw [hbasis0 k, Finset.abs_prod, ← Finset.mul_prod_erase _ _
      (mem_erase.mpr ⟨(by omega : (0 : ℕ) ≠ k), mem_range.mpr (by omega)⟩),
      Finset.erase_right_comm, h0_erase]
    have hfirst : |(-v 0) / (v k - v 0)| = 1 / (12 * (k : ℝ) ^ 2) := by
      simp only [v, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_add, add_sub_cancel_right,
        abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 12 * (k : ℝ) ^ 2)]
    have hrest : ∏ j ∈ (Finset.Icc 1 d).erase k, |(-v j) / (v k - v j)| =
        (∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2))) *
          ∏ j ∈ (Finset.Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_erase.mp hj).2).1
      simp only [v, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 12 * (j : ℝ) ^ 2 + 1)]
      rw [show (12 * (k : ℝ) ^ 2 + 1) - (12 * (j : ℝ) ^ 2 + 1) =
          12 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      field_simp
    have h1 : ∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2)) ≤ 3 / 2 :=
      (Finset.prod_le_prod_of_subset_of_one_le₀ (erase_subset k _) (fun _ _ => by positivity)
        fun j _ _ => by linarith [show (0 : ℝ) ≤ 1 / (12 * (j : ℝ) ^ 2) by positivity]).trans
        (prod_one_add_inv_twelve_sq_le d)
    rw [hfirst, hrest]
    refine (mul_le_mul_of_nonneg_left (show
        (∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2))) *
          (∏ j ∈ (Finset.Icc 1 d).erase k,
            ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) ≤ 3 from
      (mul_le_mul h1 (prod_sq_div_abs_sub_sq_le_two hk1 hkd)
        (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)).trans_eq (by norm_num))
      (by positivity)).trans_eq (by ring)
  have hsum_L : ∑ k ∈ Finset.Icc 1 d, |(Lagrange.basis s v k).eval 0| ≤ 1 / 2 := by
    have hinv : ∑ k ∈ Finset.Icc 1 d, ((k : ℝ) ^ 2)⁻¹ ≤ 2 :=
      (show Finset.Icc 1 d = Finset.Ioo 0 (d + 1) by ext x; simp only [mem_Icc, mem_Ioo]; omega) ▸
        (sum_Ioo_inv_sq_le 0 (d + 1)).trans_eq (by norm_num)
    calc ∑ k ∈ Finset.Icc 1 d, |(Lagrange.basis s v k).eval 0|
        ≤ ∑ k ∈ Finset.Icc 1 d, 1 / (4 * (k : ℝ) ^ 2) := sum_le_sum hLk_le
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 d, ((k : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ 1 / 2 := by linarith
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ := Finset.exists_max_image
    (Finset.Icc 1 d) (fun k => q'.eval (v k)) ⟨1, mem_Icc.mpr ⟨le_rfl, hd_pos⟩⟩
  have ⟨hk1, hkd⟩ := mem_Icc.mp hkstar_mem
  have hB_nn : 0 ≤ q'.eval (v kstar) := hq'_nn kstar (mem_range.mpr (by omega))
  have hsplit : q'.eval 0 = q'.eval (v 0) * (Lagrange.basis s v 0).eval 0 +
      ∑ k ∈ Finset.Icc 1 d, q'.eval (v k) * (Lagrange.basis s v k).eval 0 := by
    rw [hinterp, ← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < d + 1)), h0_erase]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have habs : |∑ k ∈ Finset.Icc 1 d, q'.eval (v k) * (Lagrange.basis s v k).eval 0| ≤
      (1 / 2 : ℝ) * q'.eval (v kstar) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum (g := fun k => q'.eval (v kstar) * |(Lagrange.basis s v k).eval 0|) fun k hk => by
        have hk_le : k ≤ d := (mem_Icc.mp hk).2
        rw [abs_mul, abs_of_nonneg (hq'_nn k (mem_range.mpr (by omega)))]
        exact mul_le_mul_of_nonneg_right (hkstar_max k hk) (abs_nonneg _)).trans <| by
        rw [← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left hsum_L hB_nn]
  refine ⟨12 * kstar ^ 2 + 1, by omega, by nlinarith, ?_⟩
  rw [show ((12 * kstar ^ 2 + 1 : ℕ) : ℝ) = v kstar by push_cast [v]; rfl]
  have hq'_star : 2 * (A - ε) ≤ q'.eval (v kstar) := by
    have h0_nn : 0 ≤ q'.eval (v 0) * (Lagrange.basis s v 0).eval 0 :=
      mul_nonneg (hq'_nn 0 (mem_range.mpr (by omega : 0 < d + 1))) hL0_nn
    have hq'0 : q'.eval 0 ≤ -(A - ε) := by
      simp only [q', Polynomial.eval_add, Polynomial.eval_C]
      linarith
    linarith [(abs_le.mp habs).1]
  simp only [q', Polynomial.eval_add, Polynomial.eval_C] at hq'_star
  linarith

/-- **Noisy Beigel polynomial bound on `OMB_m`** (generalizing [Beigel1994]): if `p` has degree
`≤ d` on `BitString m`, `|p z| ≤ M` everywhere, `-ε ≤ signVal (omb m z) * p z` everywhere
(`0 ≤ ε`), and `A₀ ≤ p 0`, then for every `r` with `2 * r * (12 * d ^ 2 + 1) ≤ m`,
`(2 : ℝ) ^ r * (A₀ - 3 * ε) ≤ M`. -/
theorem beigel_omb_noisy_bound {m d r : ℕ} {p : BitString m → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin m) d) {M A₀ ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ z : BitString m, |p z| ≤ M)
    (hsign : ∀ z : BitString m, -ε ≤ signVal (omb m z) * p z)
    (h0 : A₀ ≤ p 0)
    (hm : 2 * r * (12 * d ^ 2 + 1) ≤ m) :
    (2 : ℝ) ^ r * (A₀ - 3 * ε) ≤ M := by
  set s : ℕ := 12 * d ^ 2 + 1
  have hs_pos : 0 < s := by positivity
  let blockIdx (j : Fin r) (t : Fin s) : Fin m :=
    ⟨2 * (j.val * s + t.val) + j.val % 2, by
      have : j.val * s + t.val + 1 ≤ r * s := by nlinarith [j.isLt, t.isLt]
      have : 2 * (r * s) = 2 * r * s := by ring
      omega⟩
  let emb (x : BitString (r * s)) : BitString m := fun i =>
    let j := i.val / 2 / s
    let t := i.val / 2 % s
    if h : j < r ∧ i.val % 2 = j % 2 then
      x (finProdFinEquiv (⟨j, h.1⟩, ⟨t, Nat.mod_lt _ hs_pos⟩))
    else false
  have hemb_apply (x : BitString (r * s)) (j : Fin r) (t : Fin s) :
      emb x (blockIdx j t) = x (finProdFinEquiv (j, t)) := by
    have hdiv2 : (blockIdx j t).val / 2 = j.val * s + t.val := by
      dsimp only [blockIdx]
      omega
    have hj : (blockIdx j t).val / 2 / s = j.val := by
      rw [hdiv2, mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt t.isLt, add_zero]
    have ht : (blockIdx j t).val / 2 % s = t.val := by
      rw [hdiv2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hpar : (blockIdx j t).val % 2 = j.val % 2 := by
      dsimp only [blockIdx]
      omega
    have hcond : (blockIdx j t).val / 2 / s < r ∧
        (blockIdx j t).val % 2 = (blockIdx j t).val / 2 / s % 2 := ⟨hj ▸ j.isLt, hj ▸ hpar⟩
    simp only [emb, hcond]
    exact congrArg (fun u => x (finProdFinEquiv u)) (Prod.ext (Fin.ext hj) (Fin.ext ht))
  have hemb_true {x : BitString (r * s)} {i : Fin m} (hi : emb x i = true) :
      ∃ (u1 : Fin r) (u2 : Fin s), i = blockIdx u1 u2 ∧ x (finProdFinEquiv (u1, u2)) = true := by
    dsimp only [emb] at hi
    split_ifs at hi with hcond
    refine ⟨⟨i.val / 2 / s, hcond.1⟩, ⟨i.val / 2 % s, Nat.mod_lt _ hs_pos⟩, Fin.ext ?_, hi⟩
    dsimp only [blockIdx]
    have hdm := Nat.div_add_mod (i.val / 2) s
    rw [mul_comm] at hdm
    omega
  have hp_emb_deg : (fun x : BitString (r * s) => p (emb x)) ∈ lowDegree ℝ (Fin (r * s)) d := by
    refine comp_mem_lowDegree (fun i => ?_) hp
    dsimp only [emb]
    split_ifs
    · exact bitVal_mem_lowDegree _
    · simpa only [bitVal_false] using const_mem_lowDegree 1 (0 : ℝ)
  obtain ⟨Q, hQdeg, hQeval⟩ :=
    exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage (w := s) (s := r) hp_emb_deg
  have homb_layer {k : Fin r → ℕ} {j : Fin r} (hj_pos : 1 ≤ k j)
      (habove : ∀ j' : Fin r, j < j' → k j' = 0)
      {x : BitString (r * s)} (hx : x ∈ blockLayer s r k) :
      omb m (emb x) = decide (j.val % 2 = 0) := by
    have hne_j : (univ.filter fun t : Fin s => x (finProdFinEquiv (j, t)) = true).Nonempty :=
      Finset.card_pos.mp
        ((Nat.lt_of_lt_of_le Nat.zero_lt_one hj_pos).trans_eq ((mem_filter.mp hx).2 j).symm)
    let t_max : Fin s := (univ.filter fun t : Fin s => x (finProdFinEquiv (j, t)) = true).max' hne_j
    have htop_true : emb x (blockIdx j t_max) = true := by
      rw [hemb_apply]
      exact (mem_filter.mp (Finset.max'_mem _ hne_j)).2
    have htop_above : ∀ i : Fin m, blockIdx j t_max < i → emb x i = false := by
      intro i hi
      by_contra hne
      obtain ⟨u1, u2, rfl, hxu⟩ := hemb_true (Bool.eq_true_of_not_eq_false hne)
      have hu1_le : u1 ≤ j := le_of_not_gt fun hgt =>
        Nat.ne_of_gt (Finset.card_pos.mpr ⟨u2, mem_filter.mpr ⟨mem_univ _, hxu⟩⟩)
          (((mem_filter.mp hx).2 u1).trans (habove u1 hgt))
      simp only [Fin.lt_def, blockIdx] at hi
      rcases eq_or_lt_of_le hu1_le with rfl | hlt
      · have : u2 ≤ t_max := Finset.le_max' _ u2 (mem_filter.mpr ⟨mem_univ _, hxu⟩)
        omega
      · have : u1.val * s + u2.val + 1 ≤ j.val * s := by
          nlinarith [show u1.val + 1 ≤ j.val from hlt, u2.isLt]
        omega
    have hpar : (blockIdx j t_max).val % 2 = j.val % 2 := by
      dsimp only [blockIdx]
      omega
    rw [Bool.eq_iff_iff, omb_eq_true_iff, decide_eq_true_iff]
    refine ⟨fun ⟨h', hh'_true, hh'_even, hh'_above⟩ => ?_,
      fun hj_even => ⟨blockIdx j t_max, htop_true, by omega, htop_above⟩⟩
    rcases lt_trichotomy h' (blockIdx j t_max) with hlt | rfl | hgt
    · exact absurd ((hh'_above _ hlt).symm.trans htop_true) Bool.false_ne_true
    · omega
    · exact absurd ((htop_above _ hgt).symm.trans hh'_true) Bool.false_ne_true
  have hQ_sign {k : Fin r → ℕ} {j : Fin r} (hk : ∀ a, k a ≤ s) (hj_pos : 1 ≤ k j)
      (habove : ∀ j' : Fin r, j < j' → k j' = 0) :
      -ε ≤ (-1 : ℝ) ^ (j.val + 1) * MvPolynomial.eval (fun a => (k a : ℝ)) Q := by
    rw [hQeval k hk, multiLayerAverage, Finset.mul_expect]
    have hsig : (-1 : ℝ) ^ (j.val + 1) = signVal (decide (j.val % 2 = 0)) := by
      rcases Nat.mod_two_eq_zero_or_one j.val with h | h
      · simpa only [h, decide_true, signVal_true] using Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      · simpa only [show j.val % 2 ≠ 0 by omega, decide_false, signVal_false] using
          Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    refine Finset.le_expect (blockLayer_nonempty hk) fun x hx => ?_
    rw [hsig, ← homb_layer hj_pos habove hx]
    exact hsign (emb x)
  have hQ_abs {k : Fin r → ℕ} (hk : ∀ a, k a ≤ s) :
      |MvPolynomial.eval (fun a => (k a : ℝ)) Q| ≤ M := by
    have hpos : (0 : ℝ) < (#(blockLayer s r k) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (blockLayer_nonempty hk))
    rw [hQeval k hk, multiLayerAverage, Finset.expect_eq_sum_div_card, abs_div, abs_of_pos hpos,
      div_le_iff₀ hpos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun x _ => hM (emb x)).trans_eq (by simp only [sum_const, nsmul_eq_mul, mul_comm])
  have hQ_zero : A₀ ≤ MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q := by
    have huniq : blockLayer s r (fun _ => 0) = {0} := by
      ext x
      simp only [blockLayer, mem_filter, mem_univ, true_and, mem_singleton, weight,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Bool.not_eq_true]
      refine ⟨fun hx => funext fun u => ?_, fun hx j _ _ => hx ▸ rfl⟩
      obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact hx j (x := t) trivial
    have hemb0 : emb 0 = 0 := funext fun i => by
      dsimp only [emb]
      split_ifs <;> rfl
    exact (by simpa only [Nat.cast_zero, multiLayerAverage, huniq, Finset.expect_singleton, hemb0]
      using hQeval (fun _ => 0) fun _ => Nat.zero_le s :
      MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q = p 0).symm ▸ h0
  have hind : ∀ t : ℕ, t ≤ r →
      ∃ k : Fin r → ℕ, (∀ j, k j ≤ s) ∧ (∀ j : Fin r, t ≤ j.val → k j = 0) ∧
        (2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε ≤
          (-1 : ℝ) ^ t * MvPolynomial.eval (fun a => (k a : ℝ)) Q := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ => 0, fun _ => Nat.zero_le s, fun _ _ => rfl,
        by simpa only [pow_zero, one_mul, sub_add_cancel, Nat.cast_zero] using hQ_zero⟩
    | succ t ih =>
      intro ht
      obtain ⟨k, hk_le, hk_hi, hk_val⟩ := ih (by omega)
      let jt : Fin r := ⟨t, by omega⟩
      let sub : Fin r → ℝ[X] := fun a => if a = jt then Polynomial.X else Polynomial.C (k a : ℝ)
      let q : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (t + 1)) * MvPolynomial.aeval sub Q
      have hq_deg : q.natDegree ≤ d := by
        dsimp only [q, sub]
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        nat_degree [Polynomial.algebraMap_eq]
        refine (sum_le_sum fun a _ => Nat.mul_le_mul_left _
          (show (if a = jt then Polynomial.X else Polynomial.C (k a : ℝ)).natDegree ≤ 1 by
            split_ifs <;> nat_degree)).trans ?_
        simp only [mul_one, ← Finsupp.sum_fintype _ (fun _ c => c) fun _ => rfl]
        exact (Finset.le_sup (f := fun e' : Fin r →₀ ℕ => e'.sum fun _ c => c) ‹_›).trans hQdeg
      have hq_eval (x : ℝ) :
          q.eval x = (-1 : ℝ) ^ (t + 1) *
            MvPolynomial.eval (Function.update (fun a => (k a : ℝ)) jt x) Q := by
        have hc : (Polynomial.evalRingHom x).comp (algebraMap ℝ ℝ[X]) = RingHom.id ℝ := by
          ext r
          simp
        dsimp only [q]
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        congr 1
        change Polynomial.evalRingHom x (MvPolynomial.eval₂ (algebraMap ℝ ℝ[X]) sub Q) = _
        rw [MvPolynomial.eval₂_comp_left, hc]
        refine congrArg (fun v => MvPolynomial.eval v Q) (funext fun a => ?_)
        by_cases h : a = jt
        · subst h
          simp only [Function.comp_apply, Polynomial.coe_evalRingHom, sub, ↓reduceIte,
            Polynomial.eval_X]
          update_simp
        · simp only [Function.comp_apply, Polynomial.coe_evalRingHom, sub, h, ↓reduceIte,
            Polynomial.eval_C]
          update_simp
      have hupd_cast (u : ℕ) :
          Function.update (fun a => (k a : ℝ)) jt (u : ℝ) =
            fun a => (Function.update k jt u a : ℝ) :=
        (Function.comp_update (Nat.cast (R := ℝ)) k jt u).symm
      have hupd_le (u : ℕ) (hus : u ≤ s) (a : Fin r) : Function.update k jt u a ≤ s := by
        by_cases h : a = jt
        · subst h
          update_simp
          exact hus
        · update_simp
          exact hk_le a
      have hq0 : q.eval 0 ≤ -((2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε) := by
        rw [hq_eval 0, show (0 : ℝ) = ((k jt : ℕ) : ℝ) by rw [hk_hi jt le_rfl, Nat.cast_zero],
          Function.update_eq_self, pow_succ, mul_neg_one, neg_mul]
        linarith
      have hq_pos (u : ℕ) (hu1 : 1 ≤ u) (hus : u ≤ s) : -ε ≤ q.eval (u : ℝ) := by
        rw [hq_eval (u : ℝ), hupd_cast u]
        refine hQ_sign (k := Function.update k jt u) (j := jt) (hupd_le u hus)
          (by update_simp; exact hu1) fun j' hj' => ?_
        have hne : j' ≠ jt := ne_of_gt hj'
        update_simp
        exact hk_hi j' (le_of_lt hj')
      obtain ⟨u, hu1, hus, hqu⟩ := discrete_lagrange_jump_noisy hq_deg hq0 hq_pos
      refine ⟨Function.update k jt u, hupd_le u hus, fun j' hj' => ?_, ?_⟩
      · have hne : j' ≠ jt := Fin.ne_of_val_ne (by dsimp only [jt]; omega)
        update_simp
        exact hk_hi j' (by omega)
      · rw [hq_eval (u : ℝ), hupd_cast u] at hqu
        rw [pow_succ']
        linarith
  obtain ⟨k, hk_le, -, hk_val⟩ := hind r le_rfl
  have hle : (-1 : ℝ) ^ r * MvPolynomial.eval (fun a => (k a : ℝ)) Q ≤ M :=
    (le_abs_self _).trans <| by
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hQ_abs hk_le
  linarith

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) PTF dynamic-range lower bound on
`OMB_m`** [Beigel1994]: every degree-`d` real polynomial `p` sign-representing `omb m` with unit
margin (`1 ≤ signVal (omb m z) * p z`) and range `|p z| ≤ M` satisfies
`2 ^ (m / (24 * d ^ 2 + 2)) ≤ M`. -/
theorem beigel_omb_ptf_range_ge {m d : ℕ} {p : BitString m → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin m) d) {M : ℝ}
    (hM : ∀ z : BitString m, |p z| ≤ M)
    (hsign : ∀ z : BitString m, 1 ≤ signVal (omb m z) * p z) :
    (2 : ℝ) ^ (m / (24 * d ^ 2 + 2)) ≤ M := by
  have h0 : (1 : ℝ) ≤ p 0 := by
    have := hsign 0
    rwa [omb_zero, signVal_false, one_mul] at this
  have hdiv : 2 * (m / (24 * d ^ 2 + 2)) * (12 * d ^ 2 + 1) ≤ m := by
    have h := Nat.mul_div_le m (24 * d ^ 2 + 2)
    have heq : 2 * (m / (24 * d ^ 2 + 2)) * (12 * d ^ 2 + 1) =
        (24 * d ^ 2 + 2) * (m / (24 * d ^ 2 + 2)) := by ring
    omega
  have h := beigel_omb_noisy_bound hp (le_rfl : (0 : ℝ) ≤ 0) hM
    (fun z => by linarith [hsign z]) h0 hdiv
  simpa only [mul_zero, sub_zero, mul_one] using h

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) integer PTF weight lower bound on
`OMB_m`** [Beigel1994]: any degree-`d` integer-coefficient polynomial threshold function
`∑_{|S| ≤ d} c S * monomial S` computing `omb m` with margin `≥ 1` has `ℓ₁` coefficient weight at
least `2 ^ (m / (24 * d ^ 2 + 2))`. -/
theorem beigel_omb_ptf_weight_ge {m d : ℕ} (c : Finset (Fin m) → ℤ)
    (hsign : ∀ z : BitString m,
      1 ≤ signVal (omb m z) * ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z) :
    2 ^ (m / (24 * d ^ 2 + 2)) ≤ ∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs := by
  let p : BitString m → ℝ :=
    fun z => ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z
  have hp_deg : p ∈ lowDegree ℝ (Fin m) d := by
    have hfun : p = ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) • monomial ℝ S := by
      funext z; simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact sum_mem_lowDegree _ fun S hS =>
      Submodule.smul_mem _ _ (monomial_mem_lowDegree (mem_filter.mp hS).2)
  have hM (z : BitString m) :
      |p z| ≤ ((∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs : ℕ) : ℝ) := by
    calc |p z| ≤ ∑ S : Finset (Fin m) with #S ≤ d, |(c S : ℝ) * monomial ℝ S z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Finset (Fin m) with #S ≤ d, ((c S).natAbs : ℝ) := by
          refine sum_le_sum fun S _ => ?_
          rw [abs_mul, monomial_apply, Nat.cast_natAbs, Int.cast_abs]
          split_ifs <;> simp [abs_nonneg]
      _ = _ := (Nat.cast_sum _ _).symm
  have hreal := beigel_omb_ptf_range_ge hp_deg hM hsign
  exact_mod_cast hreal

/-- **Inapproximability of `OMB_m` in degree `d`** [Beigel1994], [BuhrmanVereshchaginDeWolf2007],
[Sherstov2007]: if `0 < δ` and `2 / δ < 2 ^ (m / (24 * d ^ 2 + 2))`, then `omb m` cannot be
`(1 - δ)`-approximated in `ℓ^∞` by any degree-`d` real polynomial. -/
theorem not_isApproxByDegree_omb {m d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgt : 2 / δ < (2 : ℝ) ^ (m / (24 * d ^ 2 + 2))) :
    ¬ IsApproxByDegree d (1 - δ) (omb m) := by
  rintro ⟨q, hqdeg, hqerr⟩
  let p : BitString m → ℝ := fun z => (1 / δ) * q z
  have hp_deg : p ∈ lowDegree ℝ (Fin m) d := by
    have : p = (1 / δ) • q := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hqdeg
  have hsign (z : BitString m) : 1 ≤ signVal (omb m z) * p z := by
    have h1 := hqerr z
    have h2 : signVal (omb m z) * (signVal (omb m z) - q z) ≤ 1 - δ := by
      calc signVal (omb m z) * (signVal (omb m z) - q z)
          ≤ |signVal (omb m z) * (signVal (omb m z) - q z)| := le_abs_self _
        _ = |signVal (omb m z) - q z| := by rw [abs_mul, abs_signVal, one_mul]
        _ ≤ 1 - δ := h1
    have h3 : signVal (omb m z) * (signVal (omb m z) - q z) = 1 - signVal (omb m z) * q z := by
      rw [mul_sub, signVal_mul_self]
    have hδ_le : δ ≤ signVal (omb m z) * q z := by linarith
    dsimp only [p]
    rw [← mul_assoc, mul_comm (signVal (omb m z)), mul_assoc, one_div, inv_mul_eq_div,
      one_le_div hδ]
    exact hδ_le
  have hM (z : BitString m) : |p z| ≤ 2 / δ := by
    have h1 := hqerr z
    have hq_le : |q z| ≤ 2 := by
      have htri : |q z| - |signVal (omb m z)| ≤ |q z - signVal (omb m z)| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_signVal, abs_sub_comm] at htri
      linarith
    dsimp only [p]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hq_le hδ.le
  have hlb := beigel_omb_ptf_range_ge hp_deg hM hsign
  linarith

/-! ### 3. Pattern-Matrix `MAJ ∘ THR_∞` Lower Bounds, `PP^{cc} ⊂ UPP^{cc}`, & `tribes ∘ PM` -/

private theorem sum_patternMatrix_eq_zero_of_isDualPoly {n k d : ℕ} {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ) :
    ∑ x, ∑ y, patternMatrix n k ψ x y = 0 := by
  have hψ0 : ∑ z : Fin n → Bool, ψ z = 0 := by
    have horth := hdual.orth ∅ (Nat.zero_le d)
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card] at horth
    simp only [chi_empty, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at horth
    exact (div_eq_zero_iff.mp horth).resolve_right (by positivity)
  simpa only [patternMatrix, Matrix.of_apply, hψ0, mul_zero] using
    sum_patternProj (n := n) (k := k) ψ

/-- Dyadic-prefix Lindsey correlation bound for any two-party comparison gate against a dual
pattern matrix `patternMatrix n k ψ`. -/
private theorem abs_sum_patternMatrix_mul_signVal_gt_le {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (u : (Fin n → Fin k → Bool) → ℝ)
    (v : ((Fin n → Fin k) × (Fin n → Bool)) → ℝ) :
    |∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))| ≤
      (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum0 := sum_patternMatrix_eq_zero_of_isDualPoly (k := k) hdual
  have hrew :
      (∑ x, ∑ y, patternMatrix n k ψ x y * signVal (decide (0 ≤ u x + v y))) =
        -2 * ∑ x, ∑ y, patternMatrix n k ψ x y * ((decide (0 ≤ u x + v y)).toNat : ℝ) := by
    have hpt (b : Bool) : signVal b = 1 - 2 * (b.toNat : ℝ) := by cases b <;> norm_num
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, mul_one, hsum0, zero_sub,
      show ∀ a b : ℝ, a * (2 * b) = 2 * (a * b) from fun a b => by ring, ← Finset.mul_sum]
    ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  set lam : ℝ :=
    √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1)))
  have hhalf := abs_sum_mul_halfspace_le (patternMatrix n k ψ) (lam := lam)
    (abs_sum_rect_patternMatrix_le hk (fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS))
      hdual.l1_eq_one) u v
  have hcardX : Fintype.card (Fin n → Fin k → Bool) = 2 ^ (n * k) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm k n]
  have hcardY : (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ) = (2 * (k : ℝ)) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm, ← mul_pow]
  rw [show Nat.clog 2 (Fintype.card (Fin n → Fin k → Bool)) = n * k by
      rw [hcardX, Nat.clog_pow 2 (n * k) one_lt_two],
    show (Fintype.card (Fin n → Fin k → Bool) : ℝ) = (2 : ℝ) ^ (n * k) by
      rw [hcardX]; exact_mod_cast rfl, hcardY] at hhalf
  have hsimp :
      2 * ((((n * k : ℕ) : ℝ) + 1) * lam * √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n)) =
        (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n)
    have hmul : (2 * (k : ℝ)) ^ n = (2 : ℝ) ^ n * (k : ℝ) ^ n := mul_pow 2 (k : ℝ) n
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp only [lam]; push_cast
    calc _ = 2 * ((n : ℝ) * (k : ℝ) + 1) *
            (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n)) *
            ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ (d + 1))) := by ring
      _ = _ := by rw [hsq, hmul]; field_simp
  linarith

/-- Elementary pointwise signed-margin inequality for the weighted discriminator lemma. -/
private theorem pointwise_weighted_disc {m s σ W : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h1 : 1 ≤ σ * s) (hs : |s| ≤ 2 * W + 1) :
    |m| - (W + 1) * (|m| - σ * m) ≤ m * s := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  by_cases hpos : 0 ≤ σ * m
  · have heq : σ * m = |m| := by rw [← abs_of_nonneg hpos, abs_mul, hσabs, one_mul]
    rw [show m * s = (σ * m) * (σ * s) by linear_combination -(m * s) * hσ2, heq]
    nlinarith [abs_nonneg m]
  · have hneg : σ * m < 0 := not_le.mp hpos
    have heq : σ * m = -|m| := by
      have : -(σ * m) = |m| := by rw [← abs_of_neg hneg, abs_mul, hσabs, one_mul]
      linarith
    have habs : |m * s| ≤ |m| * (2 * W + 1) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg m)
    rw [heq]; linarith [(abs_le.mp habs).1]

/-- A two-party communication `MAJ ∘ GT` circuit on `X × Y`: a signed integer-weight top threshold
gate over arbitrary two-party comparison gates `decide (0 ≤ u_j x + v_j y)`. -/
structure MajOfGtGate (X Y : Type*) where
  /-- Number of bottom comparison gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Left player's real score for each comparison gate. -/
  leftScore : Fin gateCount → X → ℝ
  /-- Right player's real score for each comparison gate. -/
  rightScore : Fin gateCount → Y → ℝ

/-- Evaluate a `MajOfGtGate` on `(x, y)`. -/
@[expose]
noncomputable def MajOfGtGate.eval {X Y : Type*} (C : MajOfGtGate X Y) (x : X) (y : Y) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j => decide (0 ≤ C.leftScore j x + C.rightScore j y)

/-- Signed `ℓ₁`-weight `∑ j, |c_j|` of the top threshold gate. -/
@[expose]
def MajOfGtGate.topWeightL1 {X Y : Type*} (C : MajOfGtGate X Y) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- **Universal Pattern-Matrix Generalized Discrepancy Lower Bound for `MAJ ∘ GT` (and
`MAJ ∘ THR_∞`)**: if `f : (Fin n → Bool) → Bool` admits a dual polynomial `ψ` with
`IsDualPoly d γ f ψ` (`1 ≤ k`), then every `MajOfGtGate` computing `patternFun n k f`
satisfies
`1 ≤ (C.topWeightL1 + 1) * ((1 - γ) + 2 * (n * k + 1) / √(k ^ (d + 1)))`. -/
theorem majOfGt_patternFun_lower_bound {n k d : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ} (hdual : IsDualPoly d γ f ψ)
    (C : MajOfGtGate (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)))
    (hC : ∀ x y, C.eval x y = patternFun n k f x y) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - γ) + 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) := by
  classical
  by_cases hγ : γ ≤ 0
  · have hnn : 0 ≤ 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1]
  push Not at hγ
  let X := Fin n → Fin k → Bool
  let Y := (Fin n → Fin k) × (Fin n → Bool)
  let M := patternMatrix n k ψ
  set Z : ℝ := (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n
  have hZ_pos : 0 < Z := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  have hnorm : ∑ x : X, ∑ y : Y, |M x y| = Z := by
    simpa only [M, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one, Z] using
      sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
  have hcorr : γ * Z ≤ ∑ x : X, ∑ y : Y, M x y * signVal (patternFun n k f x y) := by
    rw [show ∑ x : X, ∑ y : Y, M x y * signVal (patternFun n k f x y) =
        Z * ∑ z : Fin n → Bool, ψ z * signVal (f z) by
      simpa only [M, patternMatrix, patternFun, Matrix.of_apply, Z] using
        sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))]
    nlinarith [hdual.corr_ge]
  have hsum0 : ∑ x : X, ∑ y : Y, M x y = 0 := sum_patternMatrix_eq_zero_of_isDualPoly hdual
  set W : ℕ := C.topWeightL1
  let g (j : Fin C.gateCount) (x : X) (y : Y) : Bool :=
    decide (0 ≤ C.leftScore j x + C.rightScore j y)
  let c : ℝ := 2 * (C.topThreshold : ℝ) - 1 - ∑ j : Fin C.gateCount, (C.topWeight j : ℝ)
  let S (x : X) (y : Y) : ℝ := c + ∑ j : Fin C.gateCount, (C.topWeight j : ℝ) * signVal (g j x y)
  have hS_margin (x : X) (y : Y) : 1 ≤ signVal (patternFun n k f x y) * S x y := by
    have hpt (j : Fin C.gateCount) :
        (C.topWeight j : ℝ) * signVal (g j x y) =
          (C.topWeight j : ℝ) - 2 * ((C.topWeight j : ℝ) * ((g j x y).toNat : ℝ)) := by
      cases g j x y <;> simp only [signVal_true, signVal_false, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero] <;> ring
    have hS_eq : S x y = 2 * ((C.topThreshold : ℝ) -
        ((∑ j : Fin C.gateCount, C.topWeight j * ((g j x y).toNat : ℤ) : ℤ) : ℝ)) - 1 := by
      simp only [S, c, hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast]
      ring
    rw [← hC x y, hS_eq, MajOfGtGate.eval, intLtfEval]
    set T : ℤ := ∑ j : Fin C.gateCount, C.topWeight j * ((g j x y).toNat : ℤ)
    by_cases hle : C.topThreshold ≤ T
    · simp only [hle, decide_true, signVal_true]
      linarith [show (C.topThreshold : ℝ) ≤ (T : ℝ) from Int.cast_le.mpr hle]
    · simp only [hle, decide_false, signVal_false]
      linarith [show (T : ℝ) + 1 ≤ (C.topThreshold : ℝ) by
        exact_mod_cast (by omega : T + 1 ≤ C.topThreshold)]
  have hW_sum : (∑ j : Fin C.gateCount, |(C.topWeight j : ℝ)|) = (W : ℝ) := by
    simp only [W, MajOfGtGate.topWeightL1, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
  have hsum_sign_abs (x : X) (y : Y) :
      |∑ j : Fin C.gateCount, (C.topWeight j : ℝ) * signVal (g j x y)| ≤ (W : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simp only [abs_mul, abs_signVal, mul_one, hW_sum, le_refl]
  have hc_abs : |c| ≤ (W : ℝ) + 1 := by
    by_contra hgt
    have hconst (b : Bool) (hS : ∀ x y, 0 < signVal b * S x y) : False := by
      have hEq (x : X) (y : Y) : patternFun n k f x y = b := by
        by_contra hne
        have hneg : signVal (patternFun n k f x y) = -signVal b := by
          rw [Bool.eq_not_iff.mpr hne]
          cases b <;>
            simp only [Bool.not_true, Bool.not_false, signVal_true, signVal_false, neg_neg]
        linarith [hS_margin x y, hS x y,
          show signVal (patternFun n k f x y) * S x y = -(signVal b * S x y) by
            rw [hneg, neg_mul]]
      have hzero : ∑ x : X, ∑ y : Y, M x y * signVal (patternFun n k f x y) = 0 := by
        simp only [hEq, ← Finset.sum_mul, hsum0, zero_mul]
      linarith [mul_pos hγ hZ_pos]
    rcases le_or_gt 0 c with hc0 | hc0
    · exact hconst false fun x y => by
        rw [signVal_false, one_mul]
        linarith [(abs_le.mp (hsum_sign_abs x y)).1, abs_of_nonneg hc0, not_le.mp hgt]
    · exact hconst true fun x y => by
        rw [signVal_true, neg_one_mul]
        linarith [(abs_le.mp (hsum_sign_abs x y)).2, abs_of_neg hc0, not_le.mp hgt]
  have hlo : (1 - ((W : ℝ) + 1) * (1 - γ)) * Z ≤ ∑ x : X, ∑ y : Y, M x y * S x y := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ univ) =>
        pointwise_weighted_disc (m := M x y)
          (by cases patternFun n k f x y <;> [exact Or.inl rfl; exact Or.inr rfl])
          (hS_margin x y) (show |S x y| ≤ 2 * (W : ℝ) + 1 by
            linarith [abs_add_le c (∑ j : Fin C.gateCount, (C.topWeight j : ℝ) * signVal (g j x y)),
              hsum_sign_abs x y])
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    simp_rw [mul_comm (signVal _) (M _ _)] at hsum
    rw [hnorm] at hsum
    nlinarith [show (0 : ℝ) ≤ (W : ℝ) + 1 by positivity]
  have hhi : ∑ x : X, ∑ y : Y, M x y * S x y ≤
      (W : ℝ) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by
    rw [show (∑ x : X, ∑ y : Y, M x y * S x y) = c * (∑ x : X, ∑ y : Y, M x y) +
        ∑ j : Fin C.gateCount, (C.topWeight j : ℝ) * ∑ x : X, ∑ y : Y, M x y * signVal (g j x y) by
      dsimp only [S]
      sum_ring, hsum0, mul_zero, zero_add]
    calc _ ≤ ∑ j : Fin C.gateCount, |(C.topWeight j : ℝ)| *
            ((2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z) :=
          sum_le_sum fun j _ => (le_abs_self _).trans <| by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_sum_patternMatrix_mul_signVal_gt_le hk hdual (C.leftScore j) (C.rightScore j))
              (abs_nonneg _)
      _ = (W : ℝ) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by
          rw [← Finset.sum_mul, hW_sum, mul_assoc]
  have hnn : 0 ≤ (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z := by positivity
  have hcancel := le_of_mul_le_mul_right (show (1 - ((W : ℝ) + 1) * (1 - γ)) * Z ≤
      ((W : ℝ) + 1) * (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) * Z by nlinarith) hZ_pos
  nlinarith [mul_add ((W : ℝ) + 1) (1 - γ) (2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)))]

/-- Corollary from approximate-degree inapproximability: if `f` cannot be `ε₀`-approximated in
degree `d`, then every `MajOfGtGate` computing `patternFun n k f` (`1 ≤ k`) satisfies
`1 ≤ (C.topWeightL1 + 1) * ((1 - ε₀) + 2 * (n * k + 1) / √(k ^ (d + 1)))`. -/
theorem majOfGt_patternFun_lower_bound_of_not_isApproxByDegree {n k d : ℕ} (hk : 1 ≤ k)
    {ε₀ : ℝ} {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfGtGate (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)))
    (hC : ∀ x y, C.eval x y = patternFun n k f x y) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1))) := by
  by_cases hε₀ : 0 ≤ ε₀
  · obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hε₀ hnot
    exact majOfGt_patternFun_lower_bound hk hdual C hC
  · have hnn : 0 ≤ 2 * ((n * k : ℝ) + 1) / √((k : ℝ) ^ (d + 1)) := by positivity
    nlinarith [not_le.mp hε₀, Nat.cast_nonneg (α := ℝ) C.topWeightL1]

/-! #### Bit encoding for `(m, 4)`-pattern matrices and `OMB ∘ PM` / `Tribes ∘ PM` -/

/-- Total bit length `7 * m` for an `(m, 4)`-pattern matrix. -/
@[expose] def pmTotalLen (m : ℕ) : ℕ := 7 * m

/-- Encode Alice's input `x : Fin m → Fin 4 → Bool` into `BitString (4 * m)`. -/
private def pmEncodeAlice (m : ℕ) (x : Fin m → Fin 4 → Bool) : BitString (4 * m) :=
  fun t => x ⟨t.val / 4, by omega⟩ ⟨t.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Decode `BitString (4 * m)` into Alice's input `Fin m → Fin 4 → Bool`. -/
private def pmDecodeAlice (m : ℕ) (u : BitString (4 * m)) : Fin m → Fin 4 → Bool :=
  fun i a => u ⟨4 * i.val + a.val, by omega⟩

private theorem pmDecodeAlice_encode (m : ℕ) (x : Fin m → Fin 4 → Bool) :
    pmDecodeAlice m (pmEncodeAlice m x) = x := by
  funext i a
  simp only [pmDecodeAlice, pmEncodeAlice]
  have h1 : (4 * i.val + a.val) / 4 = i.val := by
    rw [Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt a.isLt, add_zero]
  have h2 : (4 * i.val + a.val) % 4 = a.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

/-- Encode Bob's input `(V, w) : (Fin m → Fin 4) × (Fin m → Bool)` into `BitString (3 * m)`. -/
private def pmEncodeBob (m : ℕ) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    BitString (3 * m) :=
  fun t =>
    let i : Fin m := ⟨t.val / 3, by omega⟩
    if t.val % 3 = 0 then (y.1 i).val.testBit 0
    else if t.val % 3 = 1 then (y.1 i).val.testBit 1
    else y.2 i

/-- Decode `BitString (3 * m)` into Bob's input `(Fin m → Fin 4) × (Fin m → Bool)`. -/
private def pmDecodeBob (m : ℕ) (v : BitString (3 * m)) :
    (Fin m → Fin 4) × (Fin m → Bool) :=
  (fun i => ⟨(v ⟨3 * i.val, by omega⟩).toNat +
      2 * (v ⟨3 * i.val + 1, by omega⟩).toNat, by
      have h0 := Bool.toNat_le (v ⟨3 * i.val, by omega⟩)
      have h1 := Bool.toNat_le (v ⟨3 * i.val + 1, by omega⟩)
      omega⟩,
   fun i => v ⟨3 * i.val + 2, by omega⟩)

private theorem pmDecodeBob_encode (m : ℕ) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    pmDecodeBob m (pmEncodeBob m y) = y := by
  rcases y with ⟨V, w⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · apply Fin.ext
    simp only [pmDecodeBob, pmEncodeBob]
    have h0eq : (⟨(3 * i.val) / 3, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    have h1eq : (⟨(3 * i.val + 1) / 3, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    simp only [show (3 * i.val) % 3 = 0 by omega, show (3 * i.val + 1) % 3 = 1 by omega,
      ↓reduceIte, h0eq, h1eq]
    rcases V i with ⟨a, ha⟩
    dsimp only
    interval_cases a <;> decide
  · simp only [pmDecodeBob, pmEncodeBob]
    have h2eq : (⟨(3 * i.val + 2) / 3, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    simp only [show (3 * i.val + 2) % 3 = 2 by omega, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h2eq]

private theorem pmTotalLen_eq (m : ℕ) : pmTotalLen m = 4 * m + 3 * m := by
  unfold pmTotalLen; omega

private theorem sum_cast_append_eq {a b n : ℕ} (h : n = a + b)
    (w : Fin n → ℝ) (u : BitString a) (v : BitString b) :
    (∑ i : Fin n, w i * ((Fin.append u v (Fin.cast h i)).toNat : ℝ)) =
      (∑ i : Fin a, w (Fin.cast h.symm (Fin.castAdd b i)) * ((u i).toNat : ℝ)) +
      (∑ j : Fin b, w (Fin.cast h.symm (Fin.natAdd a j)) * ((v j).toNat : ℝ)) := by
  rw [← (finCongr h.symm).sum_comp, Fin.sum_univ_add]
  congr 1 <;> refine sum_congr rfl fun k _ => ?_
  · rw [show Fin.cast h (finCongr h.symm (Fin.castAdd b k)) = Fin.castAdd b k from Fin.ext rfl,
      Fin.append_left]; rfl
  · rw [show Fin.cast h (finCongr h.symm (Fin.natAdd a k)) = Fin.natAdd a k from Fin.ext rfl,
      Fin.append_right]; rfl

/-- Convert a `MajOfThrGate (pmTotalLen m)` into a `MajOfGtGate` on `(m, 4)`-pattern inputs. -/
private def majOfThrToPatternGt {m : ℕ} (C : MajOfThrGate (pmTotalLen m)) :
    MajOfGtGate (Fin m → Fin 4 → Bool) ((Fin m → Fin 4) × (Fin m → Bool)) where
  gateCount := C.gateCount
  topWeight := C.topWeight
  topThreshold := C.topThreshold
  leftScore j x :=
    ∑ a : Fin (4 * m),
      C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.castAdd (3 * m) a)) *
        ((pmEncodeAlice m x a).toNat : ℝ)
  rightScore j y :=
    (∑ b : Fin (3 * m),
      C.bottomWeight j (Fin.cast (pmTotalLen_eq m).symm (Fin.natAdd (4 * m) b)) *
        ((pmEncodeBob m y b).toNat : ℝ)) - C.bottomThreshold j

private theorem eval_majOfThrToPatternGt {m : ℕ} (C : MajOfThrGate (pmTotalLen m))
    (x : Fin m → Fin 4 → Bool) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    (majOfThrToPatternGt C).eval x y =
      C.eval (fun i =>
        Fin.append (pmEncodeAlice m x) (pmEncodeBob m y) (Fin.cast (pmTotalLen_eq m) i)) := by
  unfold MajOfGtGate.eval MajOfThrGate.eval majOfThrToPatternGt
  dsimp only
  congr 1; funext j
  rw [ltfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    sum_cast_append_eq (pmTotalLen_eq m) (C.bottomWeight j)]
  constructor <;> intro h <;> linarith

/-- Explicit `OMB` parameter length `26 * r ^ 3` balancing degree `r` and error `2 ^ (-(r - 2))`. -/
@[expose] def ombParamLen (r : ℕ) : ℕ := 26 * r ^ 3

/-- The explicit `(26 * r ^ 3, 4)`-pattern matrix of `ODD-MAX-BIT` separating `MAJ ∘ THR_∞` from
`THR_∞ ∘ MAJ` and `PP^{cc}` from `UPP^{cc}` [BuhrmanVereshchaginDeWolf2007],
[Sherstov2011PatternMatrix]. -/
@[expose] def ombPatternMatrix (r : ℕ) :
    (Fin (ombParamLen r) → Fin 4 → Bool) →
      ((Fin (ombParamLen r) → Fin 4) × (Fin (ombParamLen r) → Bool)) → Bool :=
  patternFun (ombParamLen r) 4 (omb (ombParamLen r))

/-- Evaluation of `patternFun m 4 f` on a flat `BitString (pmTotalLen m)`: the first `4 * m` bits
encode Alice's table `x : Fin m → Fin 4 → Bool` at `4 * i + a`, and the remaining `3 * m` bits
encode Bob's `(V, w)` at `4 * m + 3 * i + {0, 1, 2}` (with `V i` in little-endian 2-bit binary). -/
@[expose] def pmFlatEval (m : ℕ) (f : (Fin m → Bool) → Bool)
    (z : BitString (pmTotalLen m)) : Bool :=
  patternFun m 4 f
    (fun i a => z ⟨4 * i.val + a.val, show 4 * i.val + a.val < 7 * m by omega⟩)
    (fun i => ⟨(z ⟨4 * m + 3 * i.val, show 4 * m + 3 * i.val < 7 * m by omega⟩).toNat +
        2 * (z ⟨4 * m + (3 * i.val + 1), show 4 * m + (3 * i.val + 1) < 7 * m by omega⟩).toNat, by
        have h0 := Bool.toNat_le (z ⟨4 * m + 3 * i.val, show 4 * m + 3 * i.val < 7 * m by omega⟩)
        have h1 := Bool.toNat_le
          (z ⟨4 * m + (3 * i.val + 1), show 4 * m + (3 * i.val + 1) < 7 * m by omega⟩)
        omega⟩,
     fun i => z ⟨4 * m + (3 * i.val + 2), show 4 * m + (3 * i.val + 2) < 7 * m by omega⟩)

private theorem sqrt_four_pow_succ (d : ℕ) :
    √(((4 : ℕ) : ℝ) ^ (d + 1)) = (2 : ℝ) ^ (d + 1) := by
  rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (d + 1),
    pow_mul, Real.sqrt_sq (by positivity)]

private theorem omb_not_isApproxByDegree_pow {r k : ℕ} (hr : 2 ≤ r) (hk : k + 1 < r) :
    ¬ IsApproxByDegree r (1 - 1 / (2 : ℝ) ^ k) (omb (ombParamLen r)) := by
  have hdiv_ge : r ≤ ombParamLen r / (24 * r ^ 2 + 2) := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 24 * r ^ 2 + 2), ombParamLen]
    have hr2 : 2 ≤ 2 * r ^ 2 := by nlinarith
    nlinarith
  refine not_isApproxByDegree_omb (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ k) ?_
  have h2div : 2 / (1 / (2 : ℝ) ^ k) = (2 : ℝ) ^ (k + 1) := by
    rw [one_div, div_inv_eq_mul, mul_comm, ← pow_succ]
  rw [h2div]
  exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num) hk)
    (pow_le_pow_right₀ (by norm_num) hdiv_ge)

/-- Lifting a one-sided approximate-degree lower bound `¬ IsApproxByDegree d ε₀ f` on `f` through
the flat `(m, 4)`-pattern matrix `pmFlatEval m f` gives a top-weight lower bound on any
`MajOfThrGate (pmTotalLen m)` computing `pmFlatEval m f`. -/
theorem majOfThr_patternFlat_lower_bound {m d : ℕ} {ε₀ : ℝ}
    {f : (Fin m → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    (C : MajOfThrGate (pmTotalLen m))
    (hC : ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m f z) :
    1 ≤ ((C.topWeightL1 : ℝ) + 1) *
      ((1 - ε₀) + 2 * ((m * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (d + 1)) := by
  have hgt_eval (x : Fin m → Fin 4 → Bool) (y : (Fin m → Fin 4) × (Fin m → Bool)) :
      (majOfThrToPatternGt C).eval x y = patternFun m 4 f x y := by
    rw [eval_majOfThrToPatternGt, hC]
    change patternFun m 4 f
      (pmDecodeAlice m fun a =>
        Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
          (Fin.cast (pmTotalLen_eq m) ⟨a.val, by unfold pmTotalLen; omega⟩))
      (pmDecodeBob m fun b =>
        Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
          (Fin.cast (pmTotalLen_eq m) ⟨4 * m + b.val, by unfold pmTotalLen; omega⟩)) = _
    have hA : (fun a : Fin (4 * m) => Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
        (Fin.cast (pmTotalLen_eq m) ⟨a.val, by unfold pmTotalLen; omega⟩)) =
        pmEncodeAlice m x := funext fun a => by
      rw [show Fin.cast (pmTotalLen_eq m) ⟨a.val, by unfold pmTotalLen; omega⟩ =
        Fin.castAdd (3 * m) a from Fin.ext rfl, Fin.append_left]
    have hB : (fun b : Fin (3 * m) => Fin.append (pmEncodeAlice m x) (pmEncodeBob m y)
        (Fin.cast (pmTotalLen_eq m) ⟨4 * m + b.val, by unfold pmTotalLen; omega⟩)) =
        pmEncodeBob m y := funext fun b => by
      rw [show Fin.cast (pmTotalLen_eq m) ⟨4 * m + b.val, by unfold pmTotalLen; omega⟩ =
        Fin.natAdd (4 * m) b from Fin.ext rfl, Fin.append_right]
    rw [hA, hB, pmDecodeAlice_encode, pmDecodeBob_encode]
  have hlb := majOfGt_patternFun_lower_bound_of_not_isApproxByDegree (k := 4) (by omega)
    hnot (majOfThrToPatternGt C) hgt_eval
  rwa [sqrt_four_pow_succ] at hlb

/-- **Exponential `2^{Ω(n^{1/3})}` `MAJ ∘ THR_∞` lower bound on `OMB ∘ PM`**
[BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]: for every `r : ℕ`, any `MajOfThrGate`
computing `pmFlatEval (ombParamLen r) (omb (ombParamLen r))` on `182 * r ^ 3` bits satisfies
`2 ^ r ≤ (C.topWeightL1 + 1) * (104 * r ^ 3 + 5)`. -/
theorem two_pow_le_majOfThr_ombPattern {r : ℕ}
    (C : MajOfThrGate (pmTotalLen (ombParamLen r)))
    (hC : ∀ z : BitString (pmTotalLen (ombParamLen r)),
      C.eval z = pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z) :
    (2 : ℝ) ^ r ≤ ((C.topWeightL1 : ℝ) + 1) * (104 * (r : ℝ) ^ 3 + 5) := by
  by_cases hr : 3 ≤ r
  · have hlb := majOfThr_patternFlat_lower_bound
      (omb_not_isApproxByDegree_pow (by omega) (by omega : r - 2 + 1 < r)) C hC
    have hpow : (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (r - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (r - 2) = r by omega]
    have hsimp : 1 - (1 - 1 / (2 : ℝ) ^ (r - 2)) +
        2 * ((ombParamLen r * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (r + 1) =
        (104 * (r : ℝ) ^ 3 + 5) / (2 : ℝ) ^ r := by
      simp only [ombParamLen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ', hpow]
      have hpos : (2 : ℝ) ^ (r - 2) ≠ 0 := by positivity
      field_simp
      ring
    rwa [hsimp, ← mul_div_assoc, one_le_div (by positivity)] at hlb
  · have h2le : (2 : ℝ) ^ r ≤ 4 := by
      have : r ≤ 2 := by omega
      exact (pow_le_pow_right₀ (by norm_num) this).trans (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1, pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]

/-- Named wire index `(coord, sel, mask)` for the `8 * m` pattern-matrix product terms. -/
private structure PatternWireIdx (m : ℕ) where
  coord : Fin m
  sel : Fin 4
  mask : Bool

private def pmWireEquiv (m : ℕ) : Fin (8 * m) ≃ PatternWireIdx m :=
  ((finCongr (show 8 * m = m * (4 * 2) by omega)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv))))).trans
    ⟨fun ⟨i, a, b⟩ => ⟨i, a, b⟩, fun w => (w.coord, w.sel, w.mask), fun _ => rfl, fun _ => rfl⟩

private theorem ombPattern_eq_ltfEval (m : ℕ) (x : Fin m → Fin 4 → Bool)
    (y : (Fin m → Fin 4) × (Fin m → Bool)) :
    patternFun m 4 (omb m) x y =
      ltfEval (fun idx : Fin (8 * m) =>
        (-1 : ℝ) ^ (pmWireEquiv m idx).coord.val * (2 : ℝ) ^ (pmWireEquiv m idx).coord.val) 1
        (fun idx => decide (x (pmWireEquiv m idx).coord (pmWireEquiv m idx).sel =
          !(pmWireEquiv m idx).mask ∧
          y.1 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).sel ∧
          y.2 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).mask)) := by
  let e3 : Fin (8 * m) ≃ Fin m × Fin 4 × Bool :=
    (pmWireEquiv m).trans
      ⟨fun w => (w.coord, w.sel, w.mask), fun ⟨i, a, b⟩ => ⟨i, a, b⟩, fun _ => rfl, fun _ => rfl⟩
  rw [patternFun, omb, ← ltfEval_intCast, ltfEval, ltfEval, Int.cast_one]
  congr 2
  let f3 : Fin m × Fin 4 × Bool → ℝ := fun ⟨i, a, b⟩ =>
    ((-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val) *
      ((decide (x i a = !b ∧ y.1 i = a ∧ y.2 i = b)).toNat : ℝ)
  rw [show (∑ idx : Fin (8 * m),
      ((-1 : ℝ) ^ (pmWireEquiv m idx).coord.val * (2 : ℝ) ^ (pmWireEquiv m idx).coord.val) *
        ((decide (x (pmWireEquiv m idx).coord (pmWireEquiv m idx).sel =
          !(pmWireEquiv m idx).mask ∧
          y.1 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).sel ∧
          y.2 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).mask)).toNat : ℝ)) =
      ∑ idx : Fin (8 * m), f3 (e3 idx) from rfl,
    e3.sum_comp f3, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [f3]
  rw [← Finset.mul_sum, show (((-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val : ℤ) : ℝ) =
    (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val by push_cast; rfl]
  congr 1
  rw [Finset.sum_eq_single (y.1 i, y.2 i)]
  · simp only [and_true, patternProj]
    cases x i (y.1 i) <;> cases y.2 i <;> norm_num
  · rintro ⟨a, b⟩ _ hne
    have hf : ¬ (x i a = !b ∧ y.1 i = a ∧ y.2 i = b) := by
      rintro ⟨-, ha, hb⟩; exact hne (Prod.ext ha.symm hb.symm)
    simp only [hf, decide_false, Bool.toNat_false, Nat.cast_zero]
  · intro h; exact (h (mem_univ _)).elim

/-- **Linear-size `THR_∞ ∘ MAJ_4` upper bound on `OMB ∘ PM`**: for every `m`,
`pmFlatEval m (omb m)` is computed identically by an `8 * m`-gate `ThrOfPolyThrGate (pmTotalLen m)`
with `maxBottomWeightL1 ≤ 4`. -/
theorem exists_thrOfPolyThrGate_ombPattern (m : ℕ) :
    ∃ C : ThrOfPolyThrGate (pmTotalLen m),
      C.gateCount = 8 * m ∧
      C.maxBottomWeightL1 ≤ 4 ∧
      ∀ z : BitString (pmTotalLen m), C.eval z = pmFlatEval m (omb m) z := by
  let e := pmWireEquiv m
  let posA (i : Fin m) (a : Fin 4) : Fin (pmTotalLen m) :=
    ⟨4 * i.val + a.val, show 4 * i.val + a.val < 7 * m by omega⟩
  let posV0 (i : Fin m) : Fin (pmTotalLen m) :=
    ⟨4 * m + 3 * i.val, show 4 * m + 3 * i.val < 7 * m by omega⟩
  let posV1 (i : Fin m) : Fin (pmTotalLen m) :=
    ⟨4 * m + (3 * i.val + 1), show 4 * m + (3 * i.val + 1) < 7 * m by omega⟩
  let posW (i : Fin m) : Fin (pmTotalLen m) :=
    ⟨4 * m + (3 * i.val + 2), show 4 * m + (3 * i.val + 2) < 7 * m by omega⟩
  let lit (p : Fin (pmTotalLen m)) (req : Bool) : Finset (Fin (pmTotalLen m)) :=
    if req then {p} else ∅
  let P (i : Fin m) (a : Fin 4) (b : Bool) : Finset (Fin (pmTotalLen m)) :=
    lit (posA i a) (!b) ∪ lit (posV0 i) (a.val.testBit 0) ∪
      lit (posV1 i) (a.val.testBit 1) ∪ lit (posW i) b
  let N (i : Fin m) (a : Fin 4) (b : Bool) : Finset (Fin (pmTotalLen m)) :=
    lit (posA i a) b ∪ lit (posV0 i) (!a.val.testBit 0) ∪
      lit (posV1 i) (!a.val.testBit 1) ∪ lit (posW i) (!b)
  choose bw bθ hbw hbeval using fun idx : Fin (8 * m) =>
    exists_intLtfEval_eq_literalTermEval
      (P (e idx).coord (e idx).sel (e idx).mask) (N (e idx).coord (e idx).sel (e idx).mask)
  let C : ThrOfPolyThrGate (pmTotalLen m) := {
    gateCount := 8 * m
    topWeight := fun idx => (-1 : ℝ) ^ (e idx).coord.val * (2 : ℝ) ^ (e idx).coord.val
    topThreshold := 1
    bottomWeight := bw
    bottomThreshold := bθ
  }
  have hcard_le (i : Fin m) (a : Fin 4) (b : Bool) : (P i a b ∪ N i a b).card ≤ 4 := by
    have hsub : P i a b ∪ N i a b ⊆ {posA i a, posV0 i, posV1 i, posW i} := by
      intro t ht
      simp only [P, N, lit, mem_union, mem_insert, mem_singleton] at ht ⊢
      rcases ht with (((h | h) | h) | h) | (((h | h) | h) | h) <;>
        (split_ifs at h <;> simp_all)
    exact (Finset.card_le_card hsub).trans <|
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)) 1)
  have hlit_eval (i : Fin m) (a : Fin 4) (b : Bool) (z : BitString (pmTotalLen m)) :
      literalTermEval (P i a b) (N i a b) z =
        decide (z (posA i a) = !b ∧ z (posV0 i) = a.val.testBit 0 ∧
          z (posV1 i) = a.val.testBit 1 ∧ z (posW i) = b) := by
    rw [literalTermEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hpt (p : Fin (pmTotalLen m)) (req : Bool) :
        ((∀ t ∈ lit p req, z t = true) ∧ (∀ t ∈ lit p (!req), z t = false)) ↔ z p = req := by
      cases req <;> simp [lit]
    simp only [P, N, mem_union, or_imp, forall_and]
    rw [← hpt (posA i a) (!b), ← hpt (posV0 i) (a.val.testBit 0),
      ← hpt (posV1 i) (a.val.testBit 1), ← hpt (posW i) b, Bool.not_not]
    tauto
  refine ⟨C, rfl, Finset.sup_le fun idx _ => (hbw idx).trans (hcard_le _ _ _), fun z => ?_⟩
  rw [pmFlatEval, ombPattern_eq_ltfEval, ThrOfPolyThrGate.eval]
  dsimp only [C, e]
  congr 1
  funext idx
  rw [hbeval idx z, hlit_eval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  dsimp only [posA, posV0, posV1, posW]
  have hsel (b0 b1 : Bool) (a' : Fin 4) :
      (b0 = a'.val.testBit 0 ∧ b1 = a'.val.testBit 1) ↔
        (⟨b0.toNat + 2 * b1.toNat, by cases b0 <;> cases b1 <;> decide⟩ : Fin 4) = a' := by
    cases b0 <;> cases b1 <;> fin_cases a' <;> decide
  exact and_congr_right fun _ => by rw [← and_assoc, hsel]

/-- Padded `OMB ∘ PM` slice on every input length `n` (active at `n = pmTotalLen (ombParamLen r)`
when `r ≥ 2`, else `false`). -/
private noncomputable def ombPatternSlice (n : ℕ) (z : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ r : ℕ, 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n then
    pmFlatEval (ombParamLen (Nat.find h)) (omb (ombParamLen (Nat.find h)))
      (fun i => z (Fin.cast (Nat.find_spec h).2 i))
  else false

/-- The padded `OMB ∘ PM` language on `List Bool`. -/
noncomputable def ombPatternLang : Language Bool :=
  Language.ofSlices ombPatternSlice

private theorem ombParamLen_inj {r₁ r₂ : ℕ}
    (h : pmTotalLen (ombParamLen r₁) = pmTotalLen (ombParamLen r₂)) : r₁ = r₂ := by
  unfold pmTotalLen ombParamLen at h
  have hcube : r₁ ^ 3 = r₂ ^ 3 := by omega
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · exact absurd hcube (Nat.pow_lt_pow_left hlt (by decide)).ne
  · exact heq
  · exact absurd hcube (Nat.pow_lt_pow_left hgt (by decide)).ne'

private theorem ombPatternSlice_at {r : ℕ} (hr : 2 ≤ r)
    (z : BitString (pmTotalLen (ombParamLen r))) :
    ombPatternSlice (pmTotalLen (ombParamLen r)) z =
      pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z := by
  classical
  have hex : ∃ r' : ℕ, 2 ≤ r' ∧ pmTotalLen (ombParamLen r') = pmTotalLen (ombParamLen r) :=
    ⟨r, hr, rfl⟩
  simp only [ombPatternSlice, hex, ↓reduceDIte]
  have heq : Nat.find hex = r := ombParamLen_inj (Nat.find_spec hex).2
  generalize_proofs hspec
  revert hspec
  rw [heq]
  intro hspec
  rfl

/-- **`ombPatternLang ∈ ThrOfPolyThrClass`**: computed by linear-size `THR_∞ ∘ MAJ_4` circuits. -/
theorem ombPatternLang_mem_thrOfPolyThrClass :
    (ombPatternLang : Set (List Bool)) ∈ ThrOfPolyThrClass := by
  classical
  refine ⟨fun n => 2 * n + 4, by fun_prop, fun n => ?_⟩
  by_cases h : ∃ r : ℕ, 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n
  · set r := Nat.find h
    have hspec : 2 ≤ r ∧ pmTotalLen (ombParamLen r) = n := Nat.find_spec h
    obtain ⟨C, hcnt, hbot, heval⟩ := exists_thrOfPolyThrGate_ombPattern (ombParamLen r)
    let C' : ThrOfPolyThrGate n := {
      gateCount := C.gateCount
      topWeight := C.topWeight
      topThreshold := C.topThreshold
      bottomWeight := fun j a => C.bottomWeight j (Fin.cast hspec.2.symm a)
      bottomThreshold := C.bottomThreshold
    }
    refine ⟨C', ?_, ?_, fun x => ?_⟩
    · have hlen : 7 * ombParamLen r = n := hspec.2
      dsimp only [C']
      omega
    · have hbot_eq : C'.maxBottomWeightL1 = C.maxBottomWeightL1 := by
        unfold ThrOfPolyThrGate.maxBottomWeightL1
        refine Finset.sup_congr rfl fun j _ => ?_
        exact (finCongr hspec.2.symm).sum_comp (fun a => (C.bottomWeight j a).natAbs)
      rw [hbot_eq]
      exact hbot.trans (Nat.le_add_left 4 (2 * n))
    · change List.ofFn x ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
      rw [Language.ofFn_mem_ofSlices]
      simp only [ombPatternSlice, h, ↓reduceDIte]
      have hce : C'.eval x = C.eval (fun i => x (Fin.cast hspec.2 i)) := by
        simp only [ThrOfPolyThrGate.eval, C']
        congr 1; funext j
        simp only [intLtfEval]
        have hsum : (∑ i : Fin n, C.bottomWeight j (Fin.cast hspec.2.symm i) * ((x i).toNat : ℤ)) =
            ∑ i : Fin (pmTotalLen (ombParamLen r)),
              C.bottomWeight j i * ((x (Fin.cast hspec.2 i)).toNat : ℤ) := by
          rw [← (finCongr hspec.2).sum_comp]
          refine sum_congr rfl fun i _ => ?_
          rw [show (finCongr hspec.2) i = Fin.cast hspec.2 i from rfl,
            show Fin.cast hspec.2.symm (Fin.cast hspec.2 i) = i from Fin.ext rfl]
        rw [hsum]
      rw [hce, heval]
  · let C0 : ThrOfPolyThrGate n := {
      gateCount := 0
      topWeight := Fin.elim0
      topThreshold := 1
      bottomWeight := Fin.elim0
      bottomThreshold := Fin.elim0
    }
    refine ⟨C0, Nat.zero_le _, by simp [C0, ThrOfPolyThrGate.maxBottomWeightL1], fun x => ?_⟩
    change List.ofFn x ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
    rw [Language.ofFn_mem_ofSlices]
    simp only [ombPatternSlice, h, ↓reduceDIte, ThrOfPolyThrGate.eval, C0, ltfEval,
      univ_eq_empty, sum_empty]
    norm_num

/-- **`ombPatternLang ∉ MajOfThrClass`** [BuhrmanVereshchaginDeWolf2007],
[Sherstov2011PatternMatrix]. -/
theorem ombPatternLang_notMem_majOfThrClass :
    (ombPatternLang : Set (List Bool)) ∉ MajOfThrClass := by
  rintro ⟨s, hs, hL⟩
  have hlen_poly : PolynomiallyBounded (fun r : ℕ => pmTotalLen (ombParamLen r)) := by
    unfold pmTotalLen ombParamLen; fun_prop
  have hs_comp : PolynomiallyBounded (fun r : ℕ => s (pmTotalLen (ombParamLen r))) :=
    hs.comp hlen_poly
  have hpoly : PolynomiallyBounded
      (fun r : ℕ => (s (pmTotalLen (ombParamLen r)) + 1) * (104 * r ^ 3 + 5)) := by
    have h1 : PolynomiallyBounded (fun r : ℕ => s (pmTotalLen (ombParamLen r)) + 1) := by fun_prop
    have h2 : PolynomiallyBounded (fun r : ℕ => 104 * r ^ 3 + 5) := by fun_prop
    exact h1.mul h2
  obtain ⟨r, hlt, hr⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 3)).exists
  obtain ⟨C, hW, heval⟩ := hL (pmTotalLen (ombParamLen r))
  have hcomp : ∀ z : BitString (pmTotalLen (ombParamLen r)),
      C.eval z = pmFlatEval (ombParamLen r) (omb (ombParamLen r)) z := by
    intro z
    rw [Bool.eq_iff_iff, ← heval z]
    change List.ofFn z ∈ (Language.ofSlices ombPatternSlice : Language Bool) ↔ _
    rw [Language.ofFn_mem_ofSlices, ombPatternSlice_at (by omega) z]
  have hlb := two_pow_le_majOfThr_ombPattern C hcomp
  have hub : ((C.topWeightL1 : ℝ) + 1) * (104 * (r : ℝ) ^ 3 + 5) < (2 : ℝ) ^ r := by
    have hnat : (C.topWeightL1 + 1) * (104 * r ^ 3 + 5) < 2 ^ r :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hW 1)) hlt
    exact_mod_cast hnat
  linarith

/-- **Strict inclusion `MajOfThrClass ⊂ ThrOfPolyThrClass`** (`MAJ ∘ THR_∞ ⊊ THR_∞ ∘ MAJ`)
[Beigel1994], [BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem majOfThrClass_ssubset_thrOfPolyThrClass : MajOfThrClass ⊂ ThrOfPolyThrClass :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨by rw [majOfThrClass_eq_majOfMajClass]; exact majOfMajClass_subset_thrOfPolyThrClass,
     fun h => ombPatternLang_notMem_majOfThrClass (h ▸ ombPatternLang_mem_thrOfPolyThrClass)⟩

/-! #### Sherstov (STOC 2008 / SICOMP 2011): `2^{Ω(n^{1/3})}` bound on `tribes ∘ PM` -/

/-- **Sherstov's `2^{Ω(n^{1/3})}` `MAJ ∘ THR_∞` lower bound on `tribes ∘ PM`**
[Sherstov2011PatternMatrix] (sharpening [Sherstov2007]): for every `m : ℕ`, any `MajOfThrGate`
computing `pmFlatEval (m * (4 * m ^ 2)) (tribes (4 * m ^ 2) m)` on `28 * m ^ 3` bits satisfies
`2 ^ (m - 1) ≤ (C.topWeightL1 + 1) * (16 * m ^ 3 + 2)`. -/
theorem two_pow_le_majOfThr_tribesPattern {m : ℕ}
    (C : MajOfThrGate (pmTotalLen (m * (4 * m ^ 2))))
    (hC : ∀ z : BitString (pmTotalLen (m * (4 * m ^ 2))),
      C.eval z = pmFlatEval (m * (4 * m ^ 2)) (tribes (4 * m ^ 2) m) z) :
    (2 : ℝ) ^ (m - 1) ≤ ((C.topWeightL1 : ℝ) + 1) * (16 * (m : ℝ) ^ 3 + 2) := by
  by_cases hm : 2 ≤ m
  · have hnot : ¬ IsApproxByDegree (m - 1) (1 - 1 / (2 : ℝ) ^ (m - 1)) (tribes (4 * m ^ 2) m) :=
      not_isApproxByDegree_of_not_isPTF
        (by linarith [(by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (m - 1))])
        (not_isPTF_minskyPapert_of_lt (by omega))
    have hlb := majOfThr_patternFlat_lower_bound hnot C hC
    have hpow : (2 : ℝ) ^ (m - 1 + 1) = 2 * (2 : ℝ) ^ (m - 1) := by rw [pow_succ']
    have hsimp : 1 - (1 - 1 / (2 : ℝ) ^ (m - 1)) +
        2 * (((m * (4 * m ^ 2) : ℕ) * (4 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m - 1 + 1) =
        (16 * (m : ℝ) ^ 3 + 2) / (2 : ℝ) ^ (m - 1) := by
      rw [hpow]
      push_cast
      have hpos : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
      field_simp
      ring
    rwa [hsimp, ← mul_div_assoc, one_le_div (by positivity)] at hlb
  · have hm0 : m - 1 = 0 := by omega
    rw [hm0, pow_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) C.topWeightL1, pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]

end Cslib.Circuits.Boolean.WeightedThreshold

/-! ### 4. Exponential Separation `PP^{cc} ⊂ UPP^{cc}` via `OMB ∘ PM` and `tribes ∘ PM` -/

namespace Cslib.Communication

open Finset BitString Probability Cslib.Circuits.Boolean.WeightedThreshold
open scoped ENNReal

private theorem le_ppComplexityFun_patternFun_of_not_isApproxByDegree {m d b : ℕ}
    (hb : b ≤ d) {f : (Fin m → Bool) → Bool}
    (hnot : ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 2 → Real.logb 2 (1 / (2 * γ)) < b →
      ¬ IsApproxByDegree d (1 - γ) f) :
    (b : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (patternFun m 4 f) := by
  rw [PublicCoin.le_ppComplexityFun_iff]
  intro c γ μ hγ hγ1 hc hsol
  by_contra hlt
  have hlog_nn : 0 ≤ Real.logb 2 (1 / (2 * γ)) :=
    ViewProtocol.PublicCoin.logb_inv_two_mul_nonneg hγ hγ1
  have hsum_lt : (c : ℝ) + Real.logb 2 (1 / (2 * γ)) < b := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlt
    linarith
  have hlog_lt : Real.logb 2 (1 / (2 * γ)) < b := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hlb := PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree (k := 4)
    (by omega) (by linarith : (0 : ℝ) ≤ 1 - γ) (hnot γ hγ hγ1 hlog_lt) hsol hc
  rw [sqrt_four_pow_succ] at hlb
  have hpow_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ c * (1 / (2 * γ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlb (by positivity : (0 : ℝ) ≤ 1 / (2 * γ))
    have hlhs : (1 - γ - 2 * (1 / 2 - γ)) * (2 : ℝ) ^ (d + 1) * (1 / (2 * γ)) = (2 : ℝ) ^ d := by
      rw [pow_succ]
      field_simp
      ring
    linarith
  have hlog_ge := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_le
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one] at hlog_ge
  have hb_real : (b : ℝ) ≤ d := Nat.cast_le.mpr hb
  linarith

/-- **`PP` lower bound on `OMB ∘ PM`**: for every `r : ℕ`,
`r - 2 ≤ PublicCoin.ppComplexityFun (ombPatternMatrix r)` (`Ω(n^{1/3})`)
[BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem le_ppComplexityFun_ombPattern (r : ℕ) :
    ((r - 2 : ℕ) : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (ombPatternMatrix r) := by
  by_cases hr : 2 ≤ r
  · refine le_ppComplexityFun_patternFun_of_not_isApproxByDegree (d := r) (by omega)
      fun γ hγ _ hlog => ?_
    have hdiv_ge : r ≤ ombParamLen r / (24 * r ^ 2 + 2) := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < 24 * r ^ 2 + 2), ombParamLen]
      have hr2 : 2 ≤ 2 * r ^ 2 := by nlinarith
      nlinarith
    refine not_isApproxByDegree_omb hγ ?_
    have hinv_lt : 1 / (2 * γ) < (2 : ℝ) ^ (r - 2) := by
      have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
      rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at hpow
      exact hpow
    have h2div : 2 / γ < (2 : ℝ) ^ r := by
      have h4 : (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (r - 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (r - 2) = r by omega]
      have hdiv : (2 : ℝ) / γ = 4 * (1 / (2 * γ)) := by
        field_simp
        ring
      rw [h4, hdiv]
      linarith
    exact lt_of_lt_of_le h2div (pow_le_pow_right₀ (by norm_num) hdiv_ge)
  · simp [show r - 2 = 0 by omega]

/-- **Sign-rank linear upper bound on `OMB ∘ PM`**: for every `m`,
`signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1`. -/
theorem signRank_ombPattern_le (m : ℕ) :
    signRank (patternFun m 4 (omb m)) ≤ 8 * m + 1 := by
  let g (idx : Fin (8 * m)) (x : Fin m → Fin 4 → Bool)
      (y : (Fin m → Fin 4) × (Fin m → Bool)) : Bool :=
    let w := pmWireEquiv m idx
    decide (x w.coord w.sel = !w.mask ∧ y.1 w.coord = w.sel ∧ y.2 w.coord = w.mask)
  let wt (idx : Fin (8 * m)) : ℝ :=
    (-1 : ℝ) ^ (pmWireEquiv m idx).coord.val * (2 : ℝ) ^ (pmWireEquiv m idx).coord.val
  have hfun : patternFun m 4 (omb m) = fun x y => ltfEval wt 1 (fun idx => g idx x y) :=
    funext fun x => funext fun y => ombPattern_eq_ltfEval m x y
  rw [hfun]
  refine (signRank_le_of_realThreshold wt 1 g).trans ?_
  have hr1 (idx : Fin (8 * m)) : (communicationMatrix ℝ (g idx)).rank ≤ 1 := by
    let w := pmWireEquiv m idx
    let uA (x : Fin m → Fin 4 → Bool) : ℝ := if x w.coord w.sel = !w.mask then 1 else 0
    let uB (y : (Fin m → Fin 4) × (Fin m → Bool)) : ℝ :=
      if y.1 w.coord = w.sel ∧ y.2 w.coord = w.mask then 1 else 0
    have hmat : communicationMatrix ℝ (g idx) = Matrix.vecMulVec uA uB := by
      ext x y
      simp only [communicationMatrix_apply, Matrix.vecMulVec_apply, g, uA, uB, w, decide_eq_true_eq]
      by_cases hA : x (pmWireEquiv m idx).coord (pmWireEquiv m idx).sel =
          !(pmWireEquiv m idx).mask <;>
        by_cases hB : y.1 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).sel ∧
          y.2 (pmWireEquiv m idx).coord = (pmWireEquiv m idx).mask <;>
        simp [hA, hB]
    rw [hmat]
    exact Matrix.rank_vecMulVec_le uA uB
  have hsum : ∑ idx : Fin (8 * m), (communicationMatrix ℝ (g idx)).rank ≤ 8 * m := by
    calc _ ≤ ∑ _idx : Fin (8 * m), 1 := sum_le_sum fun idx _ => hr1 idx
      _ = 8 * m := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- **`UPP` logarithmic upper bound on `OMB ∘ PM`**:
`PrivateCoin.uppComplexityFun (patternFun m 4 (omb m)) ≤ Nat.log 2 (8 * m + 1) + 2`. -/
theorem uppComplexityFun_ombPattern_le (m : ℕ) :
    PrivateCoin.uppComplexityFun (patternFun m 4 (omb m)) ≤ (Nat.log 2 (8 * m + 1) + 2 : ℕ) := by
  refine (PrivateCoin.uppComplexityFun_le_log_signRank_add_two _).trans ?_
  exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (signRank_ombPattern_le m)) 2

/-- Padded two-party communication family separating `PP^{cc}` from `UPP^{cc}` on
`BitString n × BitString n`. -/
noncomputable def ombPatternCommFamily (n : ℕ) (x y : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ r : ℕ, 2 ≤ r ∧ 4 * ombParamLen r = n then
    let r := Nat.find h
    have hA : 4 * ombParamLen r = n := (Nat.find_spec h).2
    have hB : 3 * ombParamLen r ≤ n := by omega
    ombPatternMatrix r
      (pmDecodeAlice (ombParamLen r) fun a => x (Fin.cast hA a))
      (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, lt_of_lt_of_le b.isLt hB⟩)
  else false

/-- **`ombPatternCommFamily ∈ UPPCC`** (with `O(log n)` unbounded-error communication cost). -/
theorem ombPatternCommFamily_mem_UPPCC : ombPatternCommFamily ∈ UPPCC := by
  classical
  refine ⟨fun l => l + 5, by fun_prop, fun n => ?_⟩
  by_cases h : ∃ r : ℕ, 2 ≤ r ∧ 4 * ombParamLen r = n
  · set r := Nat.find h
    have hA : 4 * ombParamLen r = n := (Nat.find_spec h).2
    have hB : 3 * ombParamLen r ≤ n := by omega
    let fA (x : BitString n) := pmDecodeAlice (ombParamLen r) fun a => x (Fin.cast hA a)
    let fB (y : BitString n) :=
      pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, lt_of_lt_of_le b.isLt hB⟩
    have hfun : ombPatternCommFamily n = fun x y => ombPatternMatrix r (fA x) (fB y) :=
      funext fun x => funext fun y => by simp only [ombPatternCommFamily, h, ↓reduceDIte, r, fA, fB]
    rw [hfun]
    refine (PrivateCoin.uppComplexityFun_comap_le (ombPatternMatrix r) fA fB).trans ?_
    refine (uppComplexityFun_ombPattern_le (ombParamLen r)).trans ?_
    have hle : 8 * ombParamLen r + 1 ≤ 4 * n := by
      have hr2 : 2 ≤ r := (Nat.find_spec h).1
      have hpos : 1 ≤ ombParamLen r := by
        unfold ombParamLen; have : 1 ≤ r ^ 3 := one_le_pow₀ (by omega); omega
      omega
    have hlog : Nat.log 2 (8 * ombParamLen r + 1) ≤ Nat.clog 2 n + 2 := by
      have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
      have hpow : 8 * ombParamLen r + 1 < 2 ^ (Nat.clog 2 n + 3) := by
        have hpos2 : 0 < 2 ^ Nat.clog 2 n := Nat.two_pow_pos _
        calc 8 * ombParamLen r + 1 ≤ 4 * n := hle
          _ ≤ 4 * 2 ^ Nat.clog 2 n := Nat.mul_le_mul_left 4 hn
          _ < 8 * 2 ^ Nat.clog 2 n := by omega
          _ = 2 ^ (Nat.clog 2 n + 3) := by
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_comm]
      have := Nat.log_lt_of_lt_pow (by omega) hpow
      omega
    exact_mod_cast (by omega : Nat.log 2 (8 * ombParamLen r + 1) + 2 ≤ (Nat.clog 2 n + 1) + 5)
  · have hconst : ombPatternCommFamily n = fun _ _ => false :=
      funext fun x => funext fun y => by simp only [ombPatternCommFamily, h, ↓reduceDIte]
    rw [hconst]
    refine (PrivateCoin.uppComplexityFun_le_protocol).trans ?_
    have hdet : Protocol.ecomplexityFun (fun (_ _ : BitString n) => false) ≤ (0 : ℕ) :=
      Protocol.ecomplexity_le_depth (p := .output false) (fun _ _ _ _ => rfl)
    exact hdet.trans (by exact_mod_cast Nat.zero_le _)

private theorem ombPatternCommFamily_at {r : ℕ} (hr : 2 ≤ r)
    (x y : BitString (4 * ombParamLen r)) :
    ombPatternCommFamily (4 * ombParamLen r) x y =
      ombPatternMatrix r (pmDecodeAlice (ombParamLen r) x)
        (pmDecodeBob (ombParamLen r) fun b => y ⟨b.val, by omega⟩) := by
  classical
  have hex : ∃ r' : ℕ, 2 ≤ r' ∧ 4 * ombParamLen r' = 4 * ombParamLen r := ⟨r, hr, rfl⟩
  simp only [ombPatternCommFamily, hex, ↓reduceDIte]
  have hfind : Nat.find hex = r :=
    Nat.pow_left_injective (by decide : 3 ≠ 0) (by
      have h : 4 * (26 * (Nat.find hex) ^ 3) = 4 * (26 * r ^ 3) := (Nat.find_spec hex).2
      dsimp only
      omega)
  generalize_proofs hA hB
  revert hA hB; rw [hfind]; intro _ _; rfl

/-- **`ombPatternCommFamily ∉ PPCC`** (`PP` complexity is `Ω(n^{1/3})`). -/
theorem ombPatternCommFamily_notMem_PPCC : ombPatternCommFamily ∉ PPCC := by
  classical
  rintro ⟨p, ⟨d, hd⟩, hbound⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hd
  let M : ℕ := ((range N₀).sup p) + 1
  have hp_le (t : ℕ) : p t ≤ M + t ^ d := by
    by_cases ht : N₀ ≤ t
    · exact (hN₀ t ht).trans (Nat.le_add_left _ _)
    · exact (le_sup (mem_range.mpr (Nat.lt_of_not_le ht))).trans (by omega)
  have hpoly : PolynomiallyBounded (fun k : ℕ => M + (3 * k + 8) ^ d + 2) := by fun_prop
  obtain ⟨k, hk_lt, hk1⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 1)).exists
  set r := 2 ^ k
  have hr2 : 2 ≤ r := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk1
  set n := 4 * ombParamLen r
  have hn_le : n ≤ 2 ^ (3 * k + 7) := by
    have h1 : n = 104 * r ^ 3 := by unfold n ombParamLen; ring
    have h3 : r ^ 3 = 2 ^ (3 * k) := by dsimp only [r]; rw [← pow_mul, mul_comm]
    rw [h1, h3, pow_add, mul_comm (2 ^ (3 * k))]
    exact Nat.mul_le_mul_right _ (by decide : 104 ≤ 2 ^ 7)
  have hclog_le : Nat.clog 2 n + 1 ≤ 3 * k + 8 :=
    Nat.add_le_add_right (Nat.clog_le_of_le_pow hn_le) 1
  have hpp_lb : ((r - 2 : ℕ) : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (ombPatternCommFamily n) := by
    refine (le_ppComplexityFun_ombPattern r).trans ?_
    let embA := pmEncodeAlice (ombParamLen r)
    let embB (y : (Fin (ombParamLen r) → Fin 4) × (Fin (ombParamLen r) → Bool)) : BitString n :=
      fun j => if hj : j.val < 3 * ombParamLen r then
        pmEncodeBob (ombParamLen r) y ⟨j.val, hj⟩ else false
    have hcomap := PublicCoin.ppComplexityFun_comap_le (ombPatternCommFamily n) embA embB
    have heq : (fun x y => ombPatternCommFamily n (embA x) (embB y)) = ombPatternMatrix r := by
      funext x y
      rw [ombPatternCommFamily_at hr2 (embA x) (embB y)]
      have hB_eq : (fun b : Fin (3 * ombParamLen r) =>
          embB y ⟨b.val, by omega⟩) = pmEncodeBob (ombParamLen r) y := funext fun b => by
        simp only [embB, b.isLt, ↓reduceDIte, Fin.eta]
      rw [hB_eq, pmDecodeAlice_encode, pmDecodeBob_encode]
    rwa [heq] at hcomap
  have hpp_ub : PublicCoin.ppComplexityFun (ombPatternCommFamily n) ≤
      ((M + (3 * k + 8) ^ d : ℕ) : ℝ≥0∞) :=
    (hbound n).trans <| Nat.cast_le.mpr <|
      (hp_le (Nat.clog 2 n + 1)).trans (Nat.add_le_add_left (Nat.pow_le_pow_left hclog_le d) M)
  have hle_nat : r - 2 ≤ M + (3 * k + 8) ^ d := by exact_mod_cast hpp_lb.trans hpp_ub
  omega

/-- **Unconditional exponential communication separation `PP^{cc} ⊂ UPP^{cc}`**
[BabaiFranklSimon1986], [BuhrmanVereshchaginDeWolf2007], [Sherstov2011PatternMatrix]. -/
theorem PPCC_ssubset_UPPCC : PPCC ⊂ UPPCC :=
  Set.ssubset_iff_subset_ne.mpr ⟨PPCC_subset_UPPCC, fun h =>
    ombPatternCommFamily_notMem_PPCC (h ▸ ombPatternCommFamily_mem_UPPCC)⟩

/-- **`PP` lower bound on `tribes ∘ PM`** [Sherstov2011PatternMatrix] (sharpening
[Sherstov2007]): for every `m : ℕ`,
`m - 2 ≤ PublicCoin.ppComplexityFun (patternFun (m * (4 * m ^ 2)) 4 (tribes (4 * m ^ 2) m))`
(`Ω(n^{1/3})`). -/
theorem le_ppComplexityFun_tribesPattern (m : ℕ) :
    ((m - 2 : ℕ) : ℝ≥0∞) ≤
      PublicCoin.ppComplexityFun (patternFun (m * (4 * m ^ 2)) 4 (tribes (4 * m ^ 2) m)) := by
  by_cases hm : 2 ≤ m
  · exact le_ppComplexityFun_patternFun_of_not_isApproxByDegree (d := m - 1) (by omega)
      fun _ hγ _ _ =>
        not_isApproxByDegree_of_not_isPTF (by linarith) (not_isPTF_minskyPapert_of_lt (by omega))
  · simp [show m - 2 = 0 by omega]

end Cslib.Communication

/-! ### 5. Chattopadhyay–Mande `DL-EQ` Sign-Rank Lower Bound and `THR_∞ ∘ MAJ ⊂ THR_∞ ∘ THR_∞` -/

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Polynomial Cslib.Communication
open scoped BigOperators Pointwise

/-- **Decision list of Equalities (`DL-EQ_{m,k}`)** [ChattopadhyayMande2018]: Alice and Bob each
hold `m` bit-strings of width `k`, and the function outputs `omb m (fun i => decide (x i = y i))`.
Equivalently, `dlEq m k x y = omb m (fun i => decide (x i + y i = 0))`. -/
@[expose] def dlEq (m k : ℕ) (x y : Fin m → BitString k) : Bool :=
  omb m (fun i => decide (x i = y i))

/-- Flat `BitString (m * k + m * k)` encoding of `dlEq m k`: the first `m * k` bits encode Alice's
`m` blocks of width `k` via `finProdFinEquiv`, and the second `m * k` bits encode Bob's blocks. -/
@[expose] def dlEqFlat (m k : ℕ) (z : BitString (m * k + m * k)) : Bool :=
  dlEq m k
    (fun i j => z (Fin.castAdd (m * k) (finProdFinEquiv (i, j))))
    (fun i j => z (Fin.natAdd (m * k) (finProdFinEquiv (i, j))))

/-! #### Depth-2 threshold upper bound (`ConstDepthAt WeightedThreshold.interpretation 2`) -/

private theorem decide_eq_from_two_le (a b : ℕ) :
    ((decide ((0 : ℝ) ≤ (a : ℝ) - (b : ℝ))).toNat : ℝ) +
      ((decide ((0 : ℝ) ≤ (b : ℝ) - (a : ℝ))).toNat : ℝ) - 1 =
      ((decide (a = b)).toNat : ℝ) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hlt
    have h1 : ¬ ((0 : ℝ) ≤ (a : ℝ) - (b : ℝ)) := by linarith
    have h2 : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by linarith
    simp [h1, h2, hlt.ne]
  · simp
  · have : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hgt
    have h1 : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by linarith
    have h2 : ¬ ((0 : ℝ) ≤ (b : ℝ) - (a : ℝ)) := by linarith
    simp [h1, h2, hgt.ne']

/-- **`DL-EQ_{m,k}` in depth-2 `THR_∞ ∘ THR_∞` with `2 * m + 1` gates** [ChattopadhyayMande2018]:
each block equality `x_i = y_i` is realized as the sum of two binary-weighted linear thresholds
`1[B(x_i) ≥ B(y_i)] + 1[B(y_i) ≥ B(x_i)] - 1`, and `OMB_m` combines them with weights
`(-1)^i * 2^i`. -/
theorem exists_depthTwo_dlEq (m k : ℕ) :
    ∃ D : Circuit WeightedThreshold.signature (m * k + m * k) 1,
      (∀ z : BitString (m * k + m * k), D.eval interpretation z 0 = dlEqFlat m k z) ∧
      D.depth ≤ 2 ∧
      D.size = 2 * m + 1 := by
  let botW (s : ℝ) (i : Fin m) : Fin (m * k + m * k) → ℝ := Fin.addCases
    (fun a => if (finProdFinEquiv.symm a).1 = i then s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val
      else 0)
    (fun a => if (finProdFinEquiv.symm a).1 = i then -s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val
      else 0)
  let bot (j : Fin (m + m)) : Op := ⟨m * k + m * k, Fin.addCases (botW 1) (botW (-1)) j, 0⟩
  let top : Op :=
    ⟨m + m, Fin.addCases (fun i => (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val)
        (fun i => (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val),
      1 + ∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val⟩
  refine ⟨depthTwo top bot (fun _ => id), fun z => ?_, depth_depthTwo_le _ _ _,
    by rw [size_depthTwo]; dsimp only [top]; omega⟩
  let x : Fin m → BitString k := fun i j => z (Fin.castAdd (m * k) (finProdFinEquiv (i, j)))
  let y : Fin m → BitString k := fun i j => z (Fin.natAdd (m * k) (finProdFinEquiv (i, j)))
  have hsum_block (f : Fin m × Fin k → Bool) (i : Fin m) (s : ℝ) :
      (∑ a : Fin (m * k),
        (if (finProdFinEquiv.symm a).1 = i then
            s * (2 : ℝ) ^ (finProdFinEquiv.symm a).2.val else 0) *
          ((f (finProdFinEquiv.symm a)).toNat : ℝ)) =
        s * ((BitString.equivFin k (fun j => f (i, j)) : ℕ) : ℝ) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single_of_mem i (mem_univ i) fun i' _ hne => by
      simp only [hne, ite_false, zero_mul, sum_const_zero]]
    simp only [ite_true, BitString.val_equivFin_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hbot_eval (s : ℝ) (i : Fin m) :
      ltfEval (botW s i) 0 z =
        decide ((0 : ℝ) ≤ s * ((BitString.equivFin k (x i) : ℕ) : ℝ) +
          (-s) * ((BitString.equivFin k (y i) : ℕ) : ℝ)) := by
    rw [ltfEval, Fin.sum_univ_add]
    simp only [botW, Fin.addCases_left, Fin.addCases_right]
    have h1 := hsum_block (fun p => z (Fin.castAdd (m * k) (finProdFinEquiv p))) i s
    have h2 := hsum_block (fun p => z (Fin.natAdd (m * k) (finProdFinEquiv p))) i (-s)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2]
  have hpos_eval (i : Fin m) : interpretation (bot (Fin.castAdd m i)) z =
      decide ((0 : ℝ) ≤ ((BitString.equivFin k (x i) : ℕ) : ℝ) -
        ((BitString.equivFin k (y i) : ℕ) : ℝ)) := by
    rw [interpretation_eq_ltfEval]; dsimp only [bot]
    rw [Fin.addCases_left, hbot_eval]; simp only [one_mul, neg_mul, ← sub_eq_add_neg]
  have hneg_eval (i : Fin m) : interpretation (bot (Fin.natAdd m i)) z =
      decide ((0 : ℝ) ≤ ((BitString.equivFin k (y i) : ℕ) : ℝ) -
        ((BitString.equivFin k (x i) : ℕ) : ℝ)) := by
    rw [interpretation_eq_ltfEval]; dsimp only [bot]
    rw [Fin.addCases_right, hbot_eval]; simp only [neg_mul, one_mul, neg_neg, neg_add_eq_sub]
  rw [eval_depthTwo, interpretation_eq_ltfEval, ltfEval]
  simp only [id_eq, top, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    hpos_eval, hneg_eval]
  rw [dlEqFlat, dlEq, omb, ← ltfEval_intCast, ltfEval, Int.cast_one,
    Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsum_eq :
      (∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val *
          ((decide ((0 : ℝ) ≤ ((BitString.equivFin k (x i) : ℕ) : ℝ) -
            ((BitString.equivFin k (y i) : ℕ) : ℝ))).toNat : ℝ)) +
        (∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val *
          ((decide ((0 : ℝ) ≤ ((BitString.equivFin k (y i) : ℕ) : ℝ) -
            ((BitString.equivFin k (x i) : ℕ) : ℝ))).toNat : ℝ)) -
        (∑ i : Fin m, (-1 : ℝ) ^ i.val * (2 : ℝ) ^ i.val) =
      ∑ i : Fin m, (((-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val : ℤ) : ℝ) *
          ((decide (x i = y i)).toNat : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hdec : decide ((BitString.equivFin k (x i) : ℕ) = (BitString.equivFin k (y i) : ℕ)) =
        decide (x i = y i) :=
      decide_eq_decide.mpr (Fin.val_inj.trans (BitString.equivFin k).injective.eq_iff)
    push_cast
    rw [← hdec, ← decide_eq_from_two_le (BitString.equivFin k (x i)) (BitString.equivFin k (y i))]
    ring
  constructor <;> intro h <;> linarith

/-! #### Krause–Pudlák `NOR_k` fiber averaging and conjunction approximation -/

/-- Single-input `OMB ∘ NOR_k` on `Fin m × Fin k → Bool`. -/
private def ombNorProd (m k : ℕ) (z : Fin m × Fin k → Bool) : Bool :=
  omb m fun i => decide (∀ j : Fin k, z (i, j) = false)

/-- Single-block `NOR_k` fiber: `{0}` for `true`, `univ.erase 0` for `false`. -/
private def norFiber (k : ℕ) (b : Bool) : Finset (BitString k) :=
  if b then {0} else univ.erase 0

/-- Block-level basis function `φ_T(w) = ∏_{i ∈ T} (if w_i then 1 else -1/(2^k - 1))`. -/
private noncomputable def norPhi {m : ℕ} (k : ℕ) (T : Finset (Fin m)) (w : BitString m) : ℝ :=
  ∏ i ∈ T, if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))

/-- Set of blocks touched by a character `S : Finset (Fin m × Fin k)`. -/
private def blockSupp {m k : ℕ} (S : Finset (Fin m × Fin k)) : Finset (Fin m) :=
  univ.filter fun i : Fin m => (univ.filter fun j : Fin k => (i, j) ∈ S).Nonempty

private theorem card_norFiber (k : ℕ) (b : Bool) :
    #(norFiber k b) = if b then 1 else 2 ^ k - 1 := by
  cases b with
  | true => simp only [norFiber, ite_true, card_singleton]
  | false =>
    simp only [norFiber, Bool.false_eq_true, ite_false,
      card_erase_of_mem (mem_univ (0 : BitString k)), card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]

private theorem two_pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ≤ 2 ^ k := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk
    exact_mod_cast this
  linarith

private theorem sum_chi_norFiber {k : ℕ} (hk : 1 ≤ k) (A : Finset (Fin k)) (b : Bool) :
    (∑ u ∈ norFiber k b, chi ℝ A u) / (#(norFiber k b) : ℝ) =
      if A.Nonempty then (if b then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))) else 1 := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := two_pow_sub_one_pos hk
  have hcard_pos : (0 : ℝ) < (#(norFiber k b) : ℝ) := by
    rw [card_norFiber]
    cases b with
    | true => norm_num
    | false =>
      have h2 : 2 ≤ 2 ^ k := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk
      exact_mod_cast (by omega : 0 < 2 ^ k - 1)
  have hchi0 : chi ℝ A (0 : BitString k) = 1 := by
    simp only [chi]
    refine Finset.prod_eq_one fun i _ => ?_
    change (-1 : ℝ) ^ (false : Bool).toNat = 1
    norm_num
  by_cases hA : A.Nonempty
  · rw [ite_eq_left hA]
    cases b with
    | true =>
      simp only [norFiber, ite_true, sum_singleton, card_singleton, Nat.cast_one, div_one, hchi0]
    | false =>
      simp only [norFiber, Bool.false_eq_true, ite_false]
      have hzero : (∑ u : BitString k, chi ℝ A u) = 0 := by
        have hexp := expect_chi (ι := Fin k) A
        rw [ite_eq_right hA.ne_empty, Fintype.expect_eq_sum_div_card] at hexp
        have hpos : (Fintype.card (BitString k) : ℝ) ≠ 0 := by positivity
        exact (div_eq_zero_iff.mp hexp).resolve_right hpos
      have hsum : (∑ u ∈ univ.erase (0 : BitString k), chi ℝ A u) = -1 := by
        have hadd := Finset.add_sum_erase (univ : Finset (BitString k)) (chi ℝ A) (mem_univ 0)
        linarith
      have hcard_cast : (#(univ.erase (0 : BitString k)) : ℝ) = (2 : ℝ) ^ k - 1 := by
        have hc := card_norFiber k false
        simp only [norFiber, Bool.false_eq_true, ite_false] at hc
        rw [hc]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hsum, hcard_cast, neg_div]
  · rw [ite_eq_right hA]
    have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe
    simp only [chi_empty, sum_const, nsmul_eq_mul, mul_one]
    exact div_self hcard_pos.ne'

private theorem avg_chi_piFinset {m k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin m × Fin k))
    (w : BitString m) :
    (∑ z ∈ Fintype.piFinset (fun i : Fin m => norFiber k (w i)),
        chi ℝ S (Function.uncurry z)) /
      (∏ i : Fin m, (#(norFiber k (w i)) : ℝ)) =
      norPhi k (blockSupp S) w := by
  have hchi_factor (z : Fin m → BitString k) :
      chi ℝ S (Function.uncurry z) =
        ∏ i : Fin m, chi ℝ (univ.filter fun j : Fin k => (i, j) ∈ S) (z i) := by
    have h1 : chi ℝ S (Function.uncurry z) =
        ∏ p : Fin m × Fin k, if p ∈ S then (-1 : ℝ) ^ (z p.1 p.2).toNat else 1 := by
      simp only [chi, Function.uncurry, Finset.prod_ite_mem, Finset.univ_inter]
    rw [h1, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    simp only [chi, Finset.prod_filter]
  simp only [hchi_factor]
  rw [← Finset.prod_univ_sum, ← Finset.prod_div_distrib]
  simp only [sum_chi_norFiber hk, norPhi, blockSupp, Finset.prod_filter]

private theorem abs_norPhi_sub_monomial_le {m k : ℕ} (hk : 1 ≤ k)
    (T : Finset (Fin m)) (w : BitString m) :
    |norPhi k T w - monomial ℝ T w| ≤ 1 / ((2 : ℝ) ^ k - 1) := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := two_pow_sub_one_pos hk
  have hden_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hk
      exact_mod_cast this
    linarith
  have hinv_le1 : 1 / ((2 : ℝ) ^ k - 1) ≤ 1 := div_le_one_of_le₀ hden_ge1 hden_pos.le
  by_cases hall : ∀ i ∈ T, w i = true
  · have h1 : norPhi k T w = 1 :=
      Finset.prod_eq_one fun i hi => by simp only [hall i hi, ite_true]
    have h2 : monomial ℝ T w = 1 := by rw [monomial_apply, ite_eq_left hall]
    rw [h1, h2, sub_self, abs_zero]
    positivity
  · have h2 : monomial ℝ T w = 0 := by rw [monomial_apply, ite_eq_right hall]
    rw [h2, sub_zero]
    push Not at hall
    obtain ⟨i₀, hi₀T, hi₀ne⟩ := hall
    have hi₀f : w i₀ = false := Bool.eq_false_iff.mpr hi₀ne
    rw [norPhi, Finset.abs_prod, ← Finset.mul_prod_erase T _ hi₀T]
    simp only [hi₀f, Bool.false_eq_true, ite_false, abs_neg, abs_of_pos (div_pos one_pos hden_pos)]
    have hrest : (∏ i ∈ T.erase i₀, |if w i then (1 : ℝ) else -(1 / ((2 : ℝ) ^ k - 1))|) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
        cases w i <;> simp only [ite_true, Bool.false_eq_true, ite_false, abs_one, le_refl, abs_neg,
          abs_of_pos (div_pos one_pos hden_pos), hinv_le1]
    nlinarith [div_pos one_pos hden_pos]

private theorem signRank_ombNorProd_eq_dlEq (m k : ℕ) :
    signRank (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y)) = signRank (dlEq m k) := by
  have heq_curried (x y : Fin m × Fin k → Bool) :
      ombNorProd m k (x + y) = dlEq m k (Function.curry x) (Function.curry y) := by
    unfold ombNorProd dlEq
    congr 1; funext i
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h
      funext j
      have hj := h j
      rw [Pi.add_apply, Bool.add_eq_xor] at hj
      dsimp only [Function.curry]
      revert hj
      cases x (i, j) <;> cases y (i, j) <;> decide
    · intro h j
      have hj := congrFun h j
      rw [Pi.add_apply, Bool.add_eq_xor]
      change x (i, j) = y (i, j) at hj
      rw [hj, Bool.xor_self]
  apply le_antisymm
  · have h1 := signRank_comap_le (dlEq m k) (Function.curry : (Fin m × Fin k → Bool) → _)
      (Function.curry : (Fin m × Fin k → Bool) → _)
    have hfun : (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y)) =
        fun x y => dlEq m k (Function.curry x) (Function.curry y) :=
      funext fun x => funext fun y => heq_curried x y
    rwa [hfun]
  · have h2 := signRank_comap_le (fun x y : Fin m × Fin k → Bool => ombNorProd m k (x + y))
      (Function.uncurry : (Fin m → BitString k) → _)
      (Function.uncurry : (Fin m → BitString k) → _)
    have hfun : dlEq m k = fun x y => ombNorProd m k (Function.uncurry x + Function.uncurry y) :=
      funext fun x => funext fun y => (heq_curried (Function.uncurry x) (Function.uncurry y)).symm
    rwa [← hfun] at h2

/-- **Krause–Pudlák `NOR_k` fiber averaging**: averages the Hahn–Banach primal function `p` over
the `NOR_k` fibers to obtain `q w = ∑ T, c T * norPhi k T w` with `∑ |c T| ≤ 1`,
`0 ≤ signVal (omb m w) * q w ≤ 1`, and `1 / signRank (dlEq m k) - m / 2^k ≤ q 0`. -/
private theorem exists_nor_averaged_poly {m k : ℕ} (hk : 1 ≤ k) :
    ∃ (q : BitString m → ℝ) (c : Finset (Fin m) → ℝ),
      (∀ w, q w = ∑ T : Finset (Fin m), c T * norPhi k T w) ∧
      (∑ T : Finset (Fin m), |c T|) ≤ 1 ∧
      (∀ w, 0 ≤ signVal (omb m w) * q w ∧ signVal (omb m w) * q w ≤ 1) ∧
      1 / (signRank (dlEq m k) : ℝ) - (m : ℝ) / (2 : ℝ) ^ k ≤ q 0 := by
  classical
  obtain ⟨p, hpL1, hp_bounds, hp_corr⟩ := exists_fourierL1_primal_of_signRank (ombNorProd m k)
  rw [signRank_ombNorProd_eq_dlEq] at hp_corr
  let fib (w : BitString m) : Finset (Fin m → BitString k) :=
    Fintype.piFinset fun i : Fin m => norFiber k (w i)
  have hfib_card (w : BitString m) : (#(fib w) : ℝ) = ∏ i : Fin m, (#(norFiber k (w i)) : ℝ) := by
    simp only [fib, Fintype.card_piFinset, Nat.cast_prod]
  have hfib_pos (w : BitString m) : (0 : ℝ) < (#(fib w) : ℝ) := by
    rw [hfib_card]
    refine Finset.prod_pos fun i _ => ?_
    rw [card_norFiber]
    split_ifs
    · norm_num
    · exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : k ≠ 0))
  let q : BitString m → ℝ := fun w => (∑ z ∈ fib w, p (Function.uncurry z)) / (#(fib w) : ℝ)
  let c : Finset (Fin m) → ℝ := fun T =>
    ∑ S : Finset (Fin m × Fin k) with blockSupp S = T, fourierCoeff p S
  have hq_exp (w : BitString m) : q w = ∑ T : Finset (Fin m), c T * norPhi k T w := by
    dsimp only [q]
    rw [show (∑ z ∈ fib w, p (Function.uncurry z)) =
        ∑ S : Finset (Fin m × Fin k),
          fourierCoeff p S * ∑ z ∈ fib w, chi ℝ S (Function.uncurry z) by
        conv_lhs =>
          arg 2
          ext z
          rw [← sum_fourierCoeff_mul_chi p]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm,
      Finset.sum_div]
    simp_rw [mul_div_assoc, hfib_card w]
    dsimp only [fib]
    simp_rw [avg_chi_piFinset hk _ w]
    rw [← Finset.sum_fiberwise_of_maps_to (g := blockSupp)
      (fun _ _ => mem_univ _) (fun S => fourierCoeff p S * norPhi k (blockSupp S) w)]
    exact sum_congr rfl fun T _ => by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
  have hc_L1 : (∑ T : Finset (Fin m), |c T|) ≤ 1 :=
    (sum_le_sum fun T _ => Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).trans_le hpL1
  have hfib_eval (w : BitString m) {z : Fin m → BitString k} (hz : z ∈ fib w) :
      ombNorProd m k (Function.uncurry z) = omb m w := by
    unfold ombNorProd
    congr 1
    funext i
    have hzi : z i ∈ norFiber k (w i) := Fintype.mem_piFinset.mp hz i
    cases hw : w i with
    | true =>
      simp only [hw, norFiber, ite_true, mem_singleton] at hzi
      exact decide_eq_true fun j => by
        change z i j = false
        rw [hzi]
        rfl
    | false =>
      simp only [hw, norFiber, Bool.false_eq_true, ite_false, mem_erase] at hzi
      exact decide_eq_false fun hall => hzi.1 (funext hall)
  have hq_bounds (w : BitString m) : 0 ≤ signVal (omb m w) * q w ∧ signVal (omb m w) * q w ≤ 1 := by
    rw [show signVal (omb m w) * q w =
        (∑ z ∈ fib w, signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) /
          (#(fib w) : ℝ) by
      dsimp only [q]
      rw [mul_div_assoc', Finset.mul_sum]
      exact congrArg (· / _) (sum_congr rfl fun z hz => by rw [hfib_eval w hz])]
    exact ⟨div_nonneg (sum_nonneg fun z _ => (hp_bounds _).1) (hfib_pos w).le,
      (div_le_one (hfib_pos w)).mpr <| (sum_le_sum fun z _ => (hp_bounds _).2).trans_eq
        (by simp only [sum_const, nsmul_eq_mul, mul_one])⟩
  have hq0_lb : 1 / (signRank (dlEq m k) : ℝ) - (m : ℝ) / (2 : ℝ) ^ k ≤ q 0 := by
    have hfib0_card : (#(fib 0) : ℝ) = ((2 : ℝ) ^ k - 1) ^ m := by
      rw [hfib_card 0]
      have h1 (i : Fin m) : (#(norFiber k ((0 : BitString m) i)) : ℝ) = (2 : ℝ) ^ k - 1 := by
        change (#(norFiber k false) : ℝ) = _
        rw [card_norFiber, ite_eq_right Bool.false_ne_true, Nat.cast_sub Nat.one_le_two_pow]
        norm_cast
      simp only [h1, prod_const, card_univ, Fintype.card_fin]
    have hgood : (∑ z ∈ fib 0,
        signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) =
        ((2 : ℝ) ^ k - 1) ^ m * q 0 := by
      dsimp only [q]
      rw [← hfib0_card, mul_div_cancel₀ _ (hfib_pos 0).ne']
      exact sum_congr rfl fun z hz => by rw [hfib_eval 0 hz, omb_zero, signVal_false, one_mul]
    have hbad : (∑ z ∈ univ \ fib 0,
        signVal (ombNorProd m k (Function.uncurry z)) * p (Function.uncurry z)) ≤
        ((2 : ℝ) ^ k) ^ m - ((2 : ℝ) ^ k - 1) ^ m :=
      (sum_le_sum fun z _ => (hp_bounds _).2).trans_eq <| by
        rw [sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Nat.cast_sub (Finset.card_le_univ _), hfib0_card, Fintype.card_fun,
          BitString.card, Fintype.card_fin]
        norm_cast
    rw [Fintype.expect_eq_sum_div_card,
      show (Fintype.card (Fin m × Fin k → Bool) : ℝ) = ((2 : ℝ) ^ k) ^ m by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, mul_comm, pow_mul]
        norm_cast,
      ← ((Equiv.curry (Fin m) (Fin k) Bool).symm.sum_comp _)] at hp_corr
    simp only [Equiv.curry_symm_apply] at hp_corr
    rw [← Finset.sum_sdiff (subset_univ (fib 0)), add_comm, hgood] at hp_corr
    have hstep : 1 / (signRank (dlEq m k) : ℝ) ≤
        (1 - 1 / (2 : ℝ) ^ k) ^ m * q 0 + (1 - (1 - 1 / (2 : ℝ) ^ k) ^ m) := by
      refine hp_corr.trans <|
        (div_le_div_of_nonneg_right (add_le_add le_rfl hbad) (by positivity)).trans_eq ?_
      rw [show 1 - 1 / (2 : ℝ) ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k by field_simp, div_pow]
      field_simp
    have h1_le : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have hratio_le1 : (1 - 1 / (2 : ℝ) ^ k) ^ m ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ k by positivity])
    have hbern : 1 - (m : ℝ) / (2 : ℝ) ^ k ≤ (1 - 1 / (2 : ℝ) ^ k) ^ m := by
      simpa only [sub_eq_add_neg, mul_neg, mul_one_div] using
        one_add_mul_le_pow (a := -(1 / (2 : ℝ) ^ k)) (by linarith) m
    nlinarith [show 0 ≤ q 0 by simpa only [omb_zero, signVal_false, one_mul] using (hq_bounds 0).1]
  exact ⟨q, c, hq_exp, hc_L1, hq_bounds, hq0_lb⟩

/-! #### Deterministic-`OMB` pair restriction and `2^{Ω(n^{1/4})}` sign-rank lower bound -/

/-- Pair-restriction slot `4 * j + 2 * b + (j % 2)` in `Fin (4 * m')`: preserves block order and
index parity identically for both `b = false` and `b = true`. -/
private def pairSlot (m' : ℕ) (j : Fin m') (b : Bool) : Fin (4 * m') :=
  ⟨4 * j.val + 2 * b.toNat + j.val % 2, by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

private theorem pairSlot_div_four (m' : ℕ) (j : Fin m') (b : Bool) :
    (pairSlot m' j b).val / 4 = j.val := by
  dsimp only [pairSlot]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem pairSlot_mod_two (m' : ℕ) (j : Fin m') (b : Bool) :
    (pairSlot m' j b).val % 2 = j.val % 2 := by
  dsimp only [pairSlot]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem pairSlot_lt_of_lt {m' : ℕ} {j₁ j₂ : Fin m'} (h : j₁ < j₂) (b₁ b₂ : Bool) :
    pairSlot m' j₁ b₁ < pairSlot m' j₂ b₂ := by
  rw [Fin.lt_def]
  dsimp only [pairSlot]
  have hlt : j₁.val < j₂.val := h
  cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem pairSlot_inj {m' : ℕ} {j₁ j₂ : Fin m'} {b₁ b₂ : Bool}
    (h : pairSlot m' j₁ b₁ = pairSlot m' j₂ b₂) : j₁ = j₂ ∧ b₁ = b₂ := by
  have hval := congrArg Fin.val h
  have hj : j₁ = j₂ := Fin.ext (by
    have := congrArg (· / 4) hval
    simpa only [pairSlot_div_four] using this)
  subst hj
  dsimp only [pairSlot] at hval
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at hval <;>
      first | rfl | omega
  exact ⟨rfl, hb⟩

/-- Pair-restriction embedding `u ↦ pairEmbed m' π u` from `BitString m'` into `BitString (4 * m')`,
placing bit `u j` at slot `pairSlot m' j (π j)` and setting all other coordinates to `false`. -/
private def pairEmbed (m' : ℕ) (π u : BitString m') (i : Fin (4 * m')) : Bool :=
  let j : Fin m' := ⟨i.val / 4, by omega⟩
  if pairSlot m' j (π j) = i then u j else false

private theorem pairEmbed_slot (m' : ℕ) (π u : BitString m') (j : Fin m') :
    pairEmbed m' π u (pairSlot m' j (π j)) = u j := by
  dsimp only [pairEmbed]
  have hj : (⟨(pairSlot m' j (π j)).val / 4, by omega⟩ : Fin m') = j :=
    Fin.ext (pairSlot_div_four m' j (π j))
  simp only [hj, ite_true]

private theorem pairEmbed_zero (m' : ℕ) (π : BitString m') : pairEmbed m' π 0 = 0 := by
  funext i
  dsimp only [pairEmbed]
  split_ifs <;> rfl

/-- For every choice `π : BitString m'`, the pair-restriction embedding preserves `OMB` exactly. -/
private theorem omb_pairEmbed (m' : ℕ) (π u : BitString m') :
    omb (4 * m') (pairEmbed m' π u) = omb m' u := by
  rw [Bool.eq_iff_iff, omb_eq_true_iff, omb_eq_true_iff]
  constructor
  · rintro ⟨h, htrue, hmod, hmax⟩
    let j : Fin m' := ⟨h.val / 4, by omega⟩
    have hslot : pairSlot m' j (π j) = h := by
      dsimp only [pairEmbed] at htrue
      by_contra hne
      simp only [j, hne, ite_false] at htrue
      exact Bool.false_ne_true htrue
    have huj : u j = true := by
      rw [← pairEmbed_slot m' π u j, hslot]
      exact htrue
    refine ⟨j, huj, ?_, fun j' hj' => ?_⟩
    · have := pairSlot_mod_two m' j (π j)
      rw [hslot] at this
      omega
    · have hlt : h < pairSlot m' j' (π j') := by
        rw [← hslot]
        exact pairSlot_lt_of_lt hj' (π j) (π j')
      rw [← pairEmbed_slot m' π u j']
      exact hmax _ hlt
  · rintro ⟨j, huj, hmod, hmax⟩
    refine ⟨pairSlot m' j (π j), ?_, ?_, fun i hi => ?_⟩
    · rw [pairEmbed_slot, huj]
    · rw [pairSlot_mod_two]; exact hmod
    · dsimp only [pairEmbed]
      split_ifs with hslot
      · let j' : Fin m' := ⟨i.val / 4, by omega⟩
        have hlt : j < j' := by
          by_contra hle
          rcases lt_or_eq_of_le (not_lt.mp hle) with hjlt | hjeq
          · have : i < pairSlot m' j (π j) := by
              rw [← hslot]; exact pairSlot_lt_of_lt hjlt (π j') (π j)
            exact not_lt.mpr hi.le this
          · have : i = pairSlot m' j (π j) := by
              rw [← hslot]
              exact congrArg (fun a : Fin m' => pairSlot m' a (π a)) hjeq
            exact ne_of_gt hi this
        exact hmax j' hlt
      · rfl

/-- Predicate that a monomial support `T ⊆ Fin (4 * m')` survives the pair restriction `π`. -/
private abbrev pairSurvives (m' : ℕ) (π : BitString m') (T : Finset (Fin (4 * m'))) : Prop :=
  ∀ i ∈ T, pairSlot m' ⟨i.val / 4, by omega⟩ (π ⟨i.val / 4, by omega⟩) = i

private theorem monomial_pairEmbed_eq_zero_of_not_survives {m' : ℕ} {π : BitString m'}
    {T : Finset (Fin (4 * m'))} (hnot : ¬ pairSurvives m' π T) (u : BitString m') :
    monomial ℝ T (pairEmbed m' π u) = 0 := by
  unfold pairSurvives at hnot
  push Not at hnot
  obtain ⟨i, hiT, hne⟩ := hnot
  rw [monomial_apply, ite_eq_right]
  intro hall
  have htrue := hall i hiT
  dsimp only [pairEmbed] at htrue
  simp only [hne, ite_false] at htrue
  exact Bool.false_ne_true htrue

private theorem monomial_pairEmbed_mem_lowDegree {m' d : ℕ} (π : BitString m')
    {T : Finset (Fin (4 * m'))} (hT : #T ≤ d) :
    (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) ∈ lowDegree ℝ (Fin m') d := by
  classical
  by_cases hs : pairSurvives m' π T
  · let J : Finset (Fin m') := T.image fun i => ⟨i.val / 4, by omega⟩
    have hcard : #J ≤ d := Finset.card_image_le.trans hT
    have heq : (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) = monomial ℝ J := by
      funext u
      rw [monomial_apply, monomial_apply]
      congr 1
      rw [propext_iff]
      constructor
      · intro h j hj
        obtain ⟨i, hiT, rfl⟩ := mem_image.mp hj
        have htrue := h i hiT
        have hslot := hs i hiT
        rw [← pairEmbed_slot m' π u ⟨i.val / 4, by omega⟩, hslot]
        exact htrue
      · intro h i hiT
        have hslot := hs i hiT
        have hj : (⟨i.val / 4, by omega⟩ : Fin m') ∈ J := mem_image.mpr ⟨i, hiT, rfl⟩
        rw [← hslot, pairEmbed_slot]
        exact h _ hj
    rw [heq]
    exact monomial_mem_lowDegree hcard
  · have heq : (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) = 0 :=
      funext fun u => monomial_pairEmbed_eq_zero_of_not_survives hs u
    rw [heq]
    exact Submodule.zero_mem _

private theorem card_filter_pairSurvives_le (m' : ℕ) (T : Finset (Fin (4 * m'))) :
    (#(univ.filter fun π : BitString m' => pairSurvives m' π T) : ℝ) ≤
      (2 : ℝ) ^ m' * (1 / 2 : ℝ) ^ #T := by
  classical
  by_cases hex : ∃ π₀ : BitString m', pairSurvives m' π₀ T
  · obtain ⟨π₀, hπ₀⟩ := hex
    let proj : Fin (4 * m') → Fin m' := fun i => ⟨i.val / 4, by omega⟩
    let J : Finset (Fin m') := T.image proj
    have hinjOn : Set.InjOn proj (T : Set (Fin (4 * m'))) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := hπ₀ i₁ hi₁
      have h2 := hπ₀ i₂ hi₂
      change pairSlot m' (proj i₁) (π₀ (proj i₁)) = i₁ at h1
      change pairSlot m' (proj i₂) (π₀ (proj i₂)) = i₂ at h2
      rw [← h1, ← h2, heq]
    have hJ_card : #J = #T := Finset.card_image_of_injOn hinjOn
    have hJ_le : #J ≤ m' := (Finset.card_le_univ J).trans_eq (Fintype.card_fin m')
    let S : Finset (BitString m') := univ.filter fun π : BitString m' => pairSurvives m' π T
    have hagree (π : BitString m') (hπ : π ∈ S) (j : Fin m') (hj : j ∈ J) : π j = π₀ j := by
      obtain ⟨i, hiT, rfl⟩ := mem_image.mp hj
      have h1 := (mem_filter.mp hπ).2 i hiT
      have h2 := hπ₀ i hiT
      exact (pairSlot_inj (h1.trans h2.symm)).2
    have hcard_le : #S ≤ 2 ^ (m' - #J) := by
      let rest : Finset (Fin m') := univ \ J
      have hrest_card : #rest = m' - #J := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let restrict : BitString m' → (rest → Bool) := fun π j => π j.val
      have hcard_inj : #S ≤ #(univ : Finset (rest → Bool)) := by
        refine Finset.card_le_card_of_injOn restrict (fun _ _ => mem_univ _) ?_
        intro π₁ hπ₁ π₂ hπ₂ heq
        funext j
        by_cases hj : j ∈ J
        · rw [hagree π₁ hπ₁ j hj, hagree π₂ hπ₂ j hj]
        · exact congrFun heq ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
      simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        hrest_card] using hcard_inj
    have hnat : #S * 2 ^ #T ≤ 2 ^ m' := by
      calc #S * 2 ^ #T ≤ 2 ^ (m' - #J) * 2 ^ #J := by
            rw [← hJ_card]; exact Nat.mul_le_mul_right _ hcard_le
        _ = 2 ^ m' := by rw [← pow_add, Nat.sub_add_cancel hJ_le]
    have hreal : (#S : ℝ) * (2 : ℝ) ^ #T ≤ (2 : ℝ) ^ m' := by exact_mod_cast hnat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ #T := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    exact hreal
  · have hempty : (univ.filter fun π : BitString m' => pairSurvives m' π T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ hsurv
      exact hex ⟨π, hsurv⟩
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- Explicit block count `m = 8 * (t + 3) * (12 * (t + 5) ^ 2 + 1) = Θ(t^3)` for `DL-EQ`. -/
@[expose] def dlEqBlocks (t : ℕ) : ℕ :=
  8 * (t + 3) * (12 * (t + 5) ^ 2 + 1)

/-- Explicit Equality block width `k = t + Nat.clog 2 (dlEqBlocks t + 1) + 6 = Θ(t)` for `DL-EQ`. -/
@[expose] def dlEqWidth (t : ℕ) : ℕ :=
  t + Nat.clog 2 (dlEqBlocks t + 1) + 6

/-- Total flat input bit-length `2 * dlEqBlocks t * dlEqWidth t = Θ(t^4)` for `DL-EQ`. -/
@[expose] def dlEqTotalLen (t : ℕ) : ℕ :=
  dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t

/-- Core parameter-decoupled `2^t < signRank (dlEq (4 * m') k)` step avoiding `Fin` casts. -/
private theorem two_pow_lt_signRank_dlEq_of_params {t d r m' k : ℕ}
    (hd : d = t + 5) (hr : r = t + 3) (hm' : m' = 2 * r * (12 * d ^ 2 + 1))
    (hk : k = t + Nat.clog 2 (4 * m' + 1) + 6) :
    2 ^ t < signRank (dlEq (4 * m') k) := by
  classical
  have hk1 : 1 ≤ k := by omega
  by_contra hle
  push Not at hle
  let R : ℝ := (signRank (dlEq (4 * m') k) : ℝ)
  have hR_pos : 0 < R := by
    dsimp only [R]
    exact_mod_cast signRank_pos (dlEq (4 * m') k)
  have hinvR_ge : 1 / (2 : ℝ) ^ t ≤ 1 / R :=
    one_div_le_one_div_of_le hR_pos (by dsimp only [R]; exact_mod_cast hle)
  obtain ⟨q, c, hq_exp, hc_L1, hq_bounds, hq_zero⟩ :=
    exists_nor_averaged_poly (m := 4 * m') hk1
  have hq_abs (w : BitString (4 * m')) : |q w| ≤ 1 := by
    have h : |signVal (omb (4 * m') w) * q w| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hq_bounds w).1], (hq_bounds w).2⟩
    rwa [abs_mul, abs_signVal, one_mul] at h
  let Q : BitString (4 * m') → ℝ := fun w => ∑ T : Finset (Fin (4 * m')), c T * monomial ℝ T w
  have hqQ (w : BitString (4 * m')) : |q w - Q w| ≤ 1 / ((2 : ℝ) ^ k - 1) := by
    rw [hq_exp w, show ∑ T, c T * norPhi k T w - Q w =
        ∑ T, c T * (norPhi k T w - monomial ℝ T w) by
      simp only [Q, ← Finset.sum_sub_distrib, mul_sub]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun T _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_norPhi_sub_monomial_le hk1 T w) (abs_nonneg _)).trans <|
      (Finset.sum_mul _ _ _).symm.trans_le <|
        (mul_le_mul_of_nonneg_right hc_L1
          (div_nonneg zero_le_one (two_pow_sub_one_pos hk1).le)).trans_eq (one_mul _)
  let tailW (π : BitString m') : ℝ :=
    ∑ T : Finset (Fin (4 * m')) with d < #T, if pairSurvives m' π T then |c T| else 0
  have htail_sum : (∑ π : BitString m', tailW π) ≤ (1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m' := by
    calc (∑ π : BitString m', tailW π)
        = ∑ T : Finset (Fin (4 * m')) with d < #T,
            (#(univ.filter fun π : BitString m' => pairSurvives m' π T) : ℝ) * |c T| := by
          dsimp only [tailW]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun T _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T : Finset (Fin (4 * m')) with d < #T,
            ((1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m') * |c T| :=
          sum_le_sum fun T hT => mul_le_mul_of_nonneg_right
            ((card_filter_pairSurvives_le m' T).trans <|
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hT).2)
                (by positivity)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      _ ≤ (1 / 2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ m' := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hc_L1)
            (by positivity)).trans_eq (mul_one _)
  obtain ⟨π, -, hπ_tail⟩ := Finset.exists_le_of_sum_le (f := tailW)
    (g := fun _ => (1 / 2 : ℝ) ^ (d + 1)) univ_nonempty <|
    htail_sum.trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_comm])
  let P : BitString m' → ℝ := fun u =>
    ∑ T : Finset (Fin (4 * m')) with #T ≤ d, c T * monomial ℝ T (pairEmbed m' π u)
  have hP_deg : P ∈ lowDegree ℝ (Fin m') d := by
    rw [show P = ∑ T : Finset (Fin (4 * m')) with #T ≤ d,
        c T • (fun u : BitString m' => monomial ℝ T (pairEmbed m' π u)) from
      funext fun u => by simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun T hT =>
      Submodule.smul_mem _ (c T) (monomial_pairEmbed_mem_lowDegree π (mem_filter.mp hT).2)
  have hQP (u : BitString m') : |Q (pairEmbed m' π u) - P u| ≤ (1 / 2 : ℝ) ^ (d + 1) := by
    dsimp only [Q, P]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (4 * m'))))
      (fun T => #T ≤ d), add_sub_cancel_left]
    simp_rw [not_le]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun T _ => ?_).trans hπ_tail
    by_cases hs : pairSurvives m' π T
    · rw [ite_eq_left hs, abs_mul]
      nlinarith [abs_nonneg (c T),
        show |monomial ℝ T (pairEmbed m' π u)| ≤ 1 by rw [monomial_apply]; split_ifs <;> norm_num]
    · rw [ite_eq_right hs, monomial_pairEmbed_eq_zero_of_not_survives hs u, mul_zero, abs_zero]
  set ε : ℝ := 1 / ((2 : ℝ) ^ k - 1) + (1 / 2 : ℝ) ^ (d + 1)
  have hqP (u : BitString m') : |q (pairEmbed m' π u) - P u| ≤ ε :=
    (abs_sub_le _ (Q (pairEmbed m' π u)) _).trans (add_le_add (hqQ _) (hQP u))
  have hbeigel := beigel_omb_noisy_bound hP_deg (M := 1 + ε)
    (A₀ := 1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k - ε) (ε := ε)
    (add_nonneg (div_nonneg zero_le_one (two_pow_sub_one_pos hk1).le) (by positivity))
    (fun u => abs_le.mpr <| by
      constructor <;> linarith [(abs_le.mp (hqP u)).1, (abs_le.mp (hqP u)).2,
        (abs_le.mp (hq_abs (pairEmbed m' π u))).1, (abs_le.mp (hq_abs (pairEmbed m' π u))).2])
    (fun u => by
      have hq_nn : 0 ≤ signVal (omb m' u) * q (pairEmbed m' π u) :=
        omb_pairEmbed m' π u ▸ (hq_bounds (pairEmbed m' π u)).1
      have hdiff : |signVal (omb m' u) * (q (pairEmbed m' π u) - P u)| ≤ ε := by
        simpa only [abs_mul, abs_signVal, one_mul] using hqP u
      linarith [(abs_le.mp hdiff).2])
    (by
      have h0 := hqP 0
      rw [pairEmbed_zero] at h0
      linarith [(abs_le.mp h0).2, hq_zero])
    hm'.ge
  set u : ℝ := 1 / (64 * (2 : ℝ) ^ t)
  have hu_pos : 0 < u := by positivity
  have hm_div : ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ u := by
    have hclog := Nat.le_pow_clog one_lt_two (4 * m' + 1)
    have hpow : 64 * ((4 * m' : ℕ) : ℝ) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (by rw [hk, pow_add, pow_add, show 2 ^ 6 = 64 by decide]; nlinarith :
        64 * (4 * m') * 2 ^ t ≤ 2 ^ k)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hinv2k : 1 / ((2 : ℝ) ^ k - 1) ≤ 2 * u := by
    have h1 : 2 ^ (t + 6) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add, show 2 ^ 6 = 64 by decide] at h1
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    refine (one_div_le_one_div_of_le (by positivity) (show 32 * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ k - 1 by
      linarith [show 32 * (2 : ℝ) ^ t + 1 ≤ (2 : ℝ) ^ k by
        exact_mod_cast (by omega : 32 * 2 ^ t + 1 ≤ 2 ^ k)])).trans_eq ?_
    dsimp only [u]
    field_simp
    norm_num
  have hinv2d : (1 / 2 : ℝ) ^ (d + 1) = u := by
    rw [show d + 1 = t + 6 by omega, one_div, inv_pow, pow_add,
      show (2 : ℝ) ^ 6 = 64 by norm_num, mul_comm, ← one_div]
  have hinvR64 : 64 * u ≤ 1 / R :=
    (show 64 * u = 1 / (2 : ℝ) ^ t by dsimp only [u]; field_simp).symm ▸ hinvR_ge
  have hε_le : ε ≤ 3 * u := by
    dsimp only [ε]
    linarith
  have hε_le1 : ε ≤ 1 := hε_le.trans <| by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have : 3 * u ≤ 3 / 64 := by
      dsimp only [u]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h4_eq : (4 : ℝ) = (2 : ℝ) ^ r * (32 * u) := by
    rw [hr, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
    dsimp only [u]
    field_simp
    ring
  have hlhs : 4 ≤ (2 : ℝ) ^ r * (1 / R - ((4 * m' : ℕ) : ℝ) / (2 : ℝ) ^ k - ε - 3 * ε) :=
    h4_eq.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith

/-- **Chattopadhyay–Mande (FOCS 2018) `2^{Ω(n^{1/4})}` sign-rank lower bound on `DL-EQ`**
[ChattopadhyayMande2018]: for every `t : ℕ`,
`2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t))` (on `dlEqTotalLen t = Θ(t^4)` input bits).
Combines robust Forster XOR duality (`exists_fourierL1_primal_of_signRank`), Krause–Pudlák
`NOR_k` fiber averaging (`exists_nor_averaged_poly`), conjunction-basis approximation
(`abs_norPhi_sub_monomial_le`), deterministic-`OMB` pair restriction (`omb_pairEmbed`,
`card_filter_pairSurvives_le`), and our noisy Beigel jump bound (`beigel_omb_noisy_bound`). -/
theorem two_pow_lt_signRank_dlEq (t : ℕ) :
    2 ^ t < signRank (dlEq (dlEqBlocks t) (dlEqWidth t)) := by
  have hm_eq : dlEqBlocks t = 4 * (2 * (t + 3) * (12 * (t + 5) ^ 2 + 1)) := by
    unfold dlEqBlocks; ring
  have hk_eq : dlEqWidth t =
      t + Nat.clog 2 (4 * (2 * (t + 3) * (12 * (t + 5) ^ 2 + 1)) + 1) + 6 := by
    unfold dlEqWidth; rw [hm_eq]
  rw [hm_eq]
  exact two_pow_lt_signRank_dlEq_of_params rfl rfl rfl hk_eq

/-! #### Language separation (`ConstDepthAt WeightedThreshold.interpretation 2`) and hierarchy -/

private theorem dlEqBlocks_strictMono : StrictMono dlEqBlocks := by
  intro a b hab
  unfold dlEqBlocks
  have h1 : a + 3 < b + 3 := by omega
  have h2 : 12 * (a + 5) ^ 2 + 1 < 12 * (b + 5) ^ 2 + 1 := by nlinarith
  have h3 : 8 * (a + 3) < 8 * (b + 3) := by omega
  exact Nat.mul_lt_mul_of_lt_of_lt h3 h2

private theorem dlEqWidth_strictMono : StrictMono dlEqWidth := by
  intro a b hab
  unfold dlEqWidth
  have hclog : Nat.clog 2 (dlEqBlocks a + 1) ≤ Nat.clog 2 (dlEqBlocks b + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (dlEqBlocks_strictMono hab).le 1)
  omega

private theorem dlEqTotalLen_strictMono : StrictMono dlEqTotalLen := by
  intro a b hab
  unfold dlEqTotalLen
  have h1 : dlEqBlocks a < dlEqBlocks b := dlEqBlocks_strictMono hab
  have h2 : dlEqWidth a < dlEqWidth b := dlEqWidth_strictMono hab
  have h3 : dlEqBlocks a * dlEqWidth a < dlEqBlocks b * dlEqWidth b :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  omega

/-- Padded `DL-EQ` slice on length `n` (active at `n = dlEqTotalLen t`, else `false`). -/
private noncomputable def dlEqSlice (n : ℕ) (z : BitString n) : Bool :=
  open scoped Classical in
  if h : ∃ t : ℕ, dlEqTotalLen t = n then
    dlEqFlat (dlEqBlocks (Nat.find h)) (dlEqWidth (Nat.find h))
      (fun i => z (Fin.cast (Nat.find_spec h) i))
  else false

/-- The padded `DL-EQ` language on `List Bool`. -/
noncomputable def dlEqLang : Language Bool :=
  Language.ofSlices dlEqSlice

private theorem dlEqSlice_at (t : ℕ) (z : BitString (dlEqTotalLen t)) :
    dlEqSlice (dlEqTotalLen t) z = dlEqFlat (dlEqBlocks t) (dlEqWidth t) z := by
  classical
  have hex : ∃ t' : ℕ, dlEqTotalLen t' = dlEqTotalLen t := ⟨t, rfl⟩
  simp only [dlEqSlice, hex, ↓reduceDIte]
  have heq : Nat.find hex = t := dlEqTotalLen_strictMono.injective (Nat.find_spec hex)
  generalize_proofs hspec
  revert hspec
  rw [heq]
  intro hspec
  rfl

/-- **`dlEqLang ∈ ConstDepthAt WeightedThreshold.interpretation 2`**: computed by linear-size
depth-2 real threshold circuits (`2 * m + 1 ≤ n + 1` gates). -/
theorem dlEqLang_mem_realThrDepth_two :
    (dlEqLang : Language Bool) ∈ ConstDepthAt WeightedThreshold.interpretation 2 := by
  classical
  refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
  have hcomp (C : Circuit WeightedThreshold.signature n 1)
      (hC : ∀ x : BitString n, C.eval interpretation x 0 = dlEqSlice n x) :
      C.Computes interpretation (single (dlEqLang.slice n)) := fun x => funext fun o => by
    rw [Subsingleton.elim o 0, single_apply]
    change C.eval interpretation x 0 =
      decide (List.ofFn x ∈ (Language.ofSlices dlEqSlice : Language Bool))
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Language.ofFn_mem_ofSlices, hC x]
  by_cases h : ∃ t : ℕ, dlEqTotalLen t = n
  · let t := Nat.find h
    have hspec : dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t = n := Nat.find_spec h
    obtain ⟨D, heval, hdepth, hsize⟩ := exists_depthTwo_dlEq (dlEqBlocks t) (dlEqWidth t)
    let inWire : Circuit WeightedThreshold.signature n
        (dlEqBlocks t * dlEqWidth t + dlEqBlocks t * dlEqWidth t) :=
      Circuit.wiring WeightedThreshold.signature fun i => Fin.cast hspec i
    let D' : Circuit WeightedThreshold.signature n 1 := D.comp inWire
    refine ⟨D', hcomp D' fun x => ?_, ?_, ?_⟩
    · simp only [dlEqSlice, h, ↓reduceDIte, D', inWire, Circuit.eval_comp, Circuit.eval_wiring,
        heval]
      rfl
    · refine (Circuit.depth_comp_le D inWire).trans ?_
      have hw : inWire.depth = 0 := Circuit.depth_wiring _
      omega
    · dsimp only [D', inWire]
      rw [Circuit.size_comp, Circuit.size_wiring, zero_add, hsize]
      have hk1 : 1 ≤ dlEqWidth t := by unfold dlEqWidth; omega
      have : dlEqBlocks t ≤ dlEqBlocks t * dlEqWidth t := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · let top0 : Op := ⟨0, Fin.elim0, 1⟩
    let D0 : Circuit WeightedThreshold.signature n 1 :=
      Circuit.oneGate (σ := WeightedThreshold.signature) top0 Fin.elim0
    refine ⟨D0, hcomp D0 fun x => ?_, by rw [Circuit.depth_oneGate]; omega,
      by rw [Circuit.size_oneGate]; exact Nat.le_add_left 1 n⟩
    simp only [dlEqSlice, h, ↓reduceDIte, D0, Circuit.eval_oneGate, interpretation_eq_ltfEval,
      ltfEval, top0, univ_eq_empty, sum_empty]
    norm_num

/-- **`dlEqLang ∉ ThrOfSymClass`** [ChattopadhyayMande2018]: any `THR_∞ ∘ SYM` family deciding
`dlEqLang` induces sign-rank at most `1 + gateCount * (maxBottomFanIn + 1)`, contradicting the
`2^{Ω(n^{1/4})}` sign-rank lower bound `two_pow_lt_signRank_dlEq`. -/
theorem dlEqLang_notMem_thrOfSymClass : (dlEqLang : Set (List Bool)) ∉ ThrOfSymClass := by
  rintro ⟨s, hs, hL⟩
  have hblocks_poly : PolynomiallyBounded dlEqBlocks := by
    unfold dlEqBlocks; fun_prop
  have hwidth_poly : PolynomiallyBounded dlEqWidth := by
    have hclog_le : ∀ t : ℕ, dlEqWidth t ≤ t + (dlEqBlocks t + 1) + 6 := fun t => by
      unfold dlEqWidth
      have hle : Nat.clog 2 (dlEqBlocks t + 1) ≤ dlEqBlocks t + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
      omega
    have hbound : PolynomiallyBounded (fun t => t + (dlEqBlocks t + 1) + 6) := by fun_prop
    exact hbound.mono (Filter.Eventually.of_forall hclog_le)
  have hlen_poly : PolynomiallyBounded dlEqTotalLen := by
    unfold dlEqTotalLen; fun_prop
  have hs_comp : PolynomiallyBounded (fun t => s (dlEqTotalLen t)) := hs.comp hlen_poly
  have hsr_poly : PolynomiallyBounded
      (fun t => 1 + s (dlEqTotalLen t) * (s (dlEqTotalLen t) + 1)) := by fun_prop
  obtain ⟨t, ht_lt⟩ := hsr_poly.eventually_lt_two_pow.exists
  obtain ⟨C, hg, hfan, heval⟩ := hL (dlEqTotalLen t)
  let m := dlEqBlocks t
  let k := dlEqWidth t
  have hcomp (x y : BitString (m * k)) :
      C.eval (Fin.append x y) = dlEqFlat m k (Fin.append x y) := by
    rw [Bool.eq_iff_iff, ← heval (Fin.append x y)]
    change List.ofFn (Fin.append x y) ∈ (Language.ofSlices dlEqSlice : Language Bool) ↔ _
    rw [Language.ofFn_mem_ofSlices]
    change dlEqSlice (dlEqTotalLen t) (Fin.append x y) = true ↔ _
    rw [dlEqSlice_at t (Fin.append x y)]
  have hsr_ub : signRank (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) ≤
      1 + C.gateCount * (C.maxBottomFanIn + 1) := by
    have hfun : (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) =
        fun x y => C.eval (Fin.append x y) :=
      funext fun x => funext fun y => (hcomp x y).symm
    rw [hfun]
    refine (signRank_le_one_add_mul_thrOfSym C).trans ?_
    have hdiv : C.maxBottomFanIn / 2 ≤ C.maxBottomFanIn := Nat.div_le_self _ 2
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hdiv 1)) 1
  have hsr_eq : signRank (dlEq m k) ≤
      signRank (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) := by
    let enc : (Fin m → BitString k) → BitString (m * k) :=
      fun x a => x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    have hcomap := signRank_comap_le
      (fun x y : BitString (m * k) => dlEqFlat m k (Fin.append x y)) enc enc
    have hfun : (fun x y : Fin m → BitString k =>
        dlEqFlat m k (Fin.append (enc x) (enc y))) = dlEq m k := by
      funext x y
      simp only [dlEqFlat, Fin.append_left, Fin.append_right, enc, Equiv.symm_apply_apply]
    rwa [hfun] at hcomap
  have hlb : 2 ^ t < signRank (dlEq m k) := two_pow_lt_signRank_dlEq t
  have hmono : 1 + C.gateCount * (C.maxBottomFanIn + 1) ≤
      1 + s (dlEqTotalLen t) * (s (dlEqTotalLen t) + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul hg (Nat.add_le_add_right hfan 1)) 1
  omega

/-- **`THR_∞ ∘ THR_∞ ⊄ THR_∞ ∘ SYM`** [ChattopadhyayMande2018]: `dlEqLang` lies in
`ConstDepthAt WeightedThreshold.interpretation 2` (linear size) but not in `ThrOfSymClass`. -/
theorem realThrDepth_two_not_subset_thrOfSymClass :
    ¬ (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) ⊆
        ThrOfSymClass :=
  fun h => dlEqLang_notMem_thrOfSymClass (h dlEqLang_mem_realThrDepth_two)

/-- **Strict inclusion `ThrOfPolyThrClass ⊂ ConstDepthAt WeightedThreshold.interpretation 2`**
(`THR_∞ ∘ MAJ ⊊ THR_∞ ∘ THR_∞`) [ChattopadhyayMande2018]. -/
theorem thrOfPolyThrClass_ssubset_realThrDepth_two :
    ThrOfPolyThrClass ⊂
      (ConstDepthAt WeightedThreshold.interpretation 2 : Set (Set (List Bool))) :=
  Set.ssubset_iff_subset_ne.mpr ⟨thrOfPolyThrClass_subset_realThrDepth_two, fun h =>
    dlEqLang_notMem_thrOfSymClass
      (thrOfPolyThrClass_subset_thrOfSymClass (h.symm ▸ dlEqLang_mem_realThrDepth_two))⟩

end Cslib.Circuits.Boolean.WeightedThreshold

