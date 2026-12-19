/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.ApproxSum.Discriminators
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.GoldmannHastadRazborov
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Tactic.Linarith

/-!
# Depth-2 Threshold Bridge and Exact-Threshold Collapse

Bridges canonical `Circuit Threshold.signature` depth-2 circuits (`MajDepth 2`) to
`MajOfMajClass` and proves the exact-threshold collapse (`MajOfEthrClass = MajOfMajClass`,
`OrOfEmajClass ⊆ MajOfMajClass`) [GoldmannHastadRazborov1992], [Hofmeister1996],
[HansenPodolskii2010].
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString
open scoped BigOperators

/-! ### Bridge between canonical `MajDepth 2` and `MajOfMajClass` -/

@[local simp]
private theorem not_intLtfEval {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) (x : BitString m) :
    (!intLtfEval w θ x) = intLtfEval (fun i => -w i) (1 - θ) x := by
  simp only [intLtfEval, neg_mul, sum_neg_distrib]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]
  omega

private theorem exists_thresholdCircuit_of_majOfMajGate {n : ℕ} (C : MajOfMajGate n) :
    ∃ D : Circuit Threshold.signature n 1,
      (∀ x : BitString n, D.eval Threshold.interpretation x 0 = C.eval x) ∧
      D.depthWith Threshold.thresholdCost ≤ 2 ∧
      D.depth ≤ 3 ∧
      D.size ≤ C.topWeightL1 * (n + 1) + 1 ∧
      D.totalFanIn ≤ C.topWeightL1 + C.topWeightL1 * (n + C.maxBottomWeightL1) := by
  classical
  let supp := univ.filter fun j : Fin C.gateCount => C.topWeight j ≠ 0
  have hsupp_card : supp.card ≤ C.topWeightL1 :=
    (by simp : supp.card = ∑ _ ∈ supp, 1).trans_le <|
      (sum_le_sum fun j hj => Int.natAbs_pos.mpr (mem_filter.mp hj).2).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let topW k : ℕ := (C.topWeight (e k).val).natAbs
  have hsum_supp {M : Type} [AddCommMonoid M] (f : Fin C.gateCount → M)
      (h0 : ∀ j, C.topWeight j = 0 → f j = 0) : (∑ k, f (e k).val) = ∑ j, f j := by
    rw [e.sum_comp (fun p : supp => f p.val), Finset.sum_coe_sort supp f]
    exact Finset.sum_subset (subset_univ supp) fun j _ hj =>
      h0 j (by simpa only [supp, mem_filter, mem_univ, true_and, not_not] using hj)
  let bw k a : ℤ :=
    if C.topWeight (e k).val < 0 then -C.bottomWeight (e k).val a else C.bottomWeight (e k).val a
  let bθ k : ℤ :=
    if C.topWeight (e k).val < 0 then
      1 - C.bottomThreshold (e k).val else C.bottomThreshold (e k).val
  let shift : ℤ := ∑ j, if C.topWeight j < 0 then ((C.topWeight j).natAbs : ℤ) else 0
  let bot := Circuit.pi fun k => signedIntLtfCircuit (bw k) (bθ k)
  let top := nonnegIntLtfGate topW (C.topThreshold + shift)
  refine ⟨top.comp bot, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [top, bot]
    rw [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi]
    let b j := intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x
    let b' j := if C.topWeight j < 0 then !b j else b j
    have hev k : (signedIntLtfCircuit (bw k) (bθ k)).eval Threshold.interpretation x 0 =
        b' (e k).val := by
      rw [eval_signedIntLtfCircuit]
      dsimp only [bw, bθ, b', b]
      split_ifs <;> simp
    simp only [hev, MajOfMajGate.eval]
    change intLtfEval (fun k => (topW k : ℤ)) (C.topThreshold + shift) (fun k => b' (e k).val) =
      intLtfEval C.topWeight C.topThreshold b
    rw [intLtfEval, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have h1 := hsum_supp (fun j => ((C.topWeight j).natAbs : ℤ) * ((b' j).toNat : ℤ))
      fun _ h0 => by simp [h0]
    have h2 := sum_int_mul_toNat_add_negWeightShift C.topWeight b
    simp only [Nat.cast_sum, Nat.cast_mul] at h2
    have : (∑ k, (topW k : ℤ) * ((b' (e k).val).toNat : ℤ)) =
        (∑ j, C.topWeight j * ((b j).toNat : ℤ)) + shift := h1.trans h2.symm
    omega
  · have := depthWith_nonnegIntLtfGate topW (C.topThreshold + shift)
    have := fun k => depthWith_signedIntLtfCircuit_le (bw k) (bθ k)
    circuit_bound [top, bot]
  · have := depth_nonnegIntLtfGate topW (C.topThreshold + shift)
    have := fun k => depth_signedIntLtfCircuit_le (bw k) (bθ k)
    circuit_bound [top, bot]
  · rw [Circuit.size_comp, Circuit.size_pi, size_nonnegIntLtfGate]
    exact Nat.add_le_add_right
      (((sum_le_sum fun k _ => size_signedIntLtfCircuit_le (bw k) (bθ k)).trans_eq
        (by simp : (∑ _ : Fin supp.card, (n + 1)) = supp.card * (n + 1))).trans
          (Nat.mul_le_mul_right _ hsupp_card)) 1
  · unfold Circuit.totalFanIn
    rw [Circuit.cost_program_comp, Circuit.cost_program_pi,
      (show top.program.cost Threshold.signature.Arity = C.topWeightL1 from
        (totalFanIn_nonnegIntLtfGate topW (C.topThreshold + shift)).trans
          (hsum_supp (fun j => (C.topWeight j).natAbs) fun _ h0 => by simp [h0])), add_comm]
    refine Nat.add_le_add_left ((sum_le_sum fun k _ =>
      (totalFanIn_signedIntLtfCircuit_le (bw k) (bθ k)).trans (Nat.add_le_add_left
        ((show (∑ i, (bw k i).natAbs) = ∑ i, (C.bottomWeight (e k).val i).natAbs from
          sum_congr rfl fun _ _ => by
            dsimp only [bw]
            split_ifs <;> simp) ▸ Finset.le_sup
            (f := fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs)
            (mem_univ (e k).val)) n)).trans <| by
        simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          MajOfMajGate.maxBottomWeightL1] using
            Nat.mul_le_mul_right (n + C.maxBottomWeightL1) hsupp_card) _

private theorem trace_gate_not {n g : ℕ} (p : Program Threshold.signature n g) (k : Fin g)
    (hop : (p.lines k).op = .not) (x : BitString n) :
    p.trace Threshold.interpretation x (.gate k) =
      !p.trace Threshold.interpretation x ((p.lines k).wires (Fin.cast (by rw [hop]) 0)) := by
  have hline : ∀ (l : Line Threshold.signature n g) (h : l.op = .not),
      Threshold.interpretation l.op (fun a => p.trace Threshold.interpretation x (l.wires a)) =
        !p.trace Threshold.interpretation x (l.wires (Fin.cast (by rw [h]) 0)) := by
    rintro ⟨op, wires⟩ h
    dsimp only at h ⊢
    subst h
    rfl
  exact (p.trace_gate Threshold.interpretation x k).trans (hline (p.lines k) hop)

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

attribute [local grind =]
  Threshold.thresholdCost_not Threshold.thresholdCost_threshold Program.wireDepthsWith_gateWire

private theorem arity_le_cost_arity {n g : ℕ} (p : Program Threshold.signature n g) (k : Fin g) :
    ((p.lines k).op).arity ≤ p.cost Threshold.signature.Arity := by
  rw [Program.cost_eq_sum]
  exact Finset.single_le_sum (f := fun r : Fin g => Threshold.signature.Arity (p.lines r).op)
    (fun _ _ => Nat.zero_le _) (mem_univ k)

local grind_pattern arity_le_cost_arity => ((p.lines k).op).arity

private theorem exists_signedLiteral_of_wireDepth_zero {n g : ℕ}
    (p : Program Threshold.signature n g) (w : Wire n g) :
    p.wireDepthsWith Threshold.thresholdCost w = 0 →
      ∃ (i : Fin n) (neg : Bool),
        ∀ x : BitString n, p.trace Threshold.interpretation x w = if neg then !x i else x i := by
  induction w using p.wire_induction with
  | input i => exact fun _ => ⟨i, false, fun _ => rfl⟩
  | gate k ih =>
    intro h0
    cases hop : (p.lines k).op with
    | threshold m j =>
      have := (p.lines k).cost_le_depthWith Threshold.thresholdCost
        (p.wireDepthsWith Threshold.thresholdCost)
      have := p.depthsWith_eq_depthWith_lines Threshold.thresholdCost k
      grind
    | not =>
      obtain ⟨i, neg, heval⟩ := ih (Fin.cast (by rw [hop]) 0)
        (by grind [p.wireDepthsWith_lines_add_le Threshold.thresholdCost k
          (Fin.cast (by rw [hop]) 0)])
      exact ⟨i, !neg, fun x => by
        rw [trace_gate_not p k hop x, heval x]
        cases neg <;> simp⟩

private theorem exists_intLtf_of_wireDepth_le_one {n g : ℕ}
    (p : Program Threshold.signature n g) (w : Wire n g) :
    p.wireDepthsWith Threshold.thresholdCost w ≤ 1 →
      ∃ (wt : Fin n → ℤ) (θ : ℤ),
        (∑ a : Fin n, (wt a).natAbs) ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = intLtfEval wt θ x := by
  induction w using p.wire_induction with
  | input i =>
    intro _
    refine ⟨fun a => if a = i then 1 else 0, 1, by simp [apply_ite Int.natAbs], fun x => ?_⟩
    simp only [Program.trace_input, intLtfEval, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ↓reduceIte]
    cases x i <;> decide
  | gate k ih =>
    intro hle
    cases hop : (p.lines k).op with
    | not =>
      obtain ⟨wt, θ, hwt, heval⟩ := ih (Fin.cast (by rw [hop]) 0)
        (by grind [p.wireDepthsWith_lines_add_le Threshold.thresholdCost k
          (Fin.cast (by rw [hop]) 0)])
      exact ⟨fun a => -wt a, 1 - θ, by simpa only [Int.natAbs_neg] using hwt,
        fun x => by simp [trace_gate_not p k hop x, heval x]⟩
    | threshold m j =>
      choose idx neg haeval using fun a =>
        exists_signedLiteral_of_wireDepth_zero p ((p.lines k).wires a)
          (by grind [p.wireDepthsWith_lines_add_le Threshold.thresholdCost k a])
      let wt (i : Fin n) : ℤ := ∑ a with idx a = i, if neg a then (-1 : ℤ) else 1
      let θ : ℤ := (j : ℤ) - ∑ a : Fin ((p.lines k).op).arity, if neg a then (1 : ℤ) else 0
      refine ⟨wt, θ, ?_, fun x => ?_⟩
      · have h1 (a : Fin ((p.lines k).op).arity) : (if neg a then (-1 : ℤ) else 1).natAbs = 1 := by
          cases neg a <;> decide
        have hle' : ∑ i : Fin n, (wt i).natAbs ≤ ((p.lines k).op).arity :=
          (sum_le_sum fun _ _ => Int.natAbs_sum_le _ _).trans_eq
            ((Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).trans (by simp [h1]))
        grind
      · rw [trace_gate_threshold p k hop x, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff,
          decide_eq_true_iff]
        have hpt a :
            ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ) =
              (if neg a then (1 : ℤ) else 0) +
                (if neg a then (-1 : ℤ) else 1) * ((x (idx a)).toNat : ℤ) := by
          rw [haeval a x]
          cases neg a <;> cases x (idx a) <;> decide
        have hsum_eq :
            (∑ a : Fin ((p.lines k).op).arity,
                ((p.trace Threshold.interpretation x ((p.lines k).wires a)).toNat : ℤ)) =
              (∑ a : Fin ((p.lines k).op).arity, if neg a then (1 : ℤ) else 0) +
                ∑ i : Fin n, wt i * ((x i).toNat : ℤ) := by
          simp_rw [hpt, sum_add_distrib]
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (fun _ _ => mem_univ _)]
          exact sum_congr rfl fun i _ => by
            rw [Finset.sum_mul]
            exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
        omega

private theorem exists_majOfMajGate_of_wireDepth_le_two {n g : ℕ}
    (p : Program Threshold.signature n g) (w : Wire n g) :
    p.wireDepthsWith Threshold.thresholdCost w ≤ 2 →
      ∃ C : MajOfMajGate n,
        C.topWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        C.maxBottomWeightL1 ≤ p.cost Threshold.signature.Arity + 1 ∧
        ∀ x : BitString n, p.trace Threshold.interpretation x w = C.eval x := by
  induction w using p.wire_induction with
  | input i =>
    intro _
    refine ⟨⟨1, fun _ => 1, 1, fun _ a => if a = i then 1 else 0, fun _ => 1⟩,
      by simp [MajOfMajGate.topWeightL1],
      by simp [MajOfMajGate.maxBottomWeightL1, apply_ite Int.natAbs], fun x => ?_⟩
    simp only [Program.trace_input, MajOfMajGate.eval, intLtfEval, Fin.sum_univ_one, ite_mul,
      one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    cases x i <;> decide
  | gate k ih =>
    intro hle
    cases hop : (p.lines k).op with
    | not =>
      obtain ⟨C, htop, hbot, heval⟩ := ih (Fin.cast (by rw [hop]) 0)
        (by grind [p.wireDepthsWith_lines_add_le Threshold.thresholdCost k
          (Fin.cast (by rw [hop]) 0)])
      exact ⟨⟨C.gateCount, fun j => -C.topWeight j, 1 - C.topThreshold,
        C.bottomWeight, C.bottomThreshold⟩,
        by simpa only [MajOfMajGate.topWeightL1, Int.natAbs_neg] using htop, hbot,
        fun x => by simp [trace_gate_not p k hop x, heval x, MajOfMajGate.eval]⟩
    | threshold m j =>
      choose bw bθ hbw hbeval using fun a =>
        exists_intLtf_of_wireDepth_le_one p ((p.lines k).wires a)
          (by grind [p.wireDepthsWith_lines_add_le Threshold.thresholdCost k a])
      refine ⟨⟨((p.lines k).op).arity, fun _ => 1, (j : ℤ), bw, bθ⟩, ?_,
        Finset.sup_le fun a _ => hbw a, fun x => ?_⟩
      · simp only [MajOfMajGate.topWeightL1, Int.natAbs_one, sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
        grind
      · rw [trace_gate_threshold p k hop x, MajOfMajGate.eval, intLtfEval]
        congr 2
        exact sum_congr rfl fun a _ => by rw [one_mul, hbeval a x]

/-- **Canonical `Circuit Threshold.signature` depth-2 equality (`MajDepth 2 = MajOfMajClass`)**:
polynomial-wire threshold-depth-2 unweighted threshold circuits (`MajDepth 2`) decide the exact
same language class as `MajOfMajClass`. -/
theorem majDepth_two_eq_majOfMajClass :
    (MajDepth 2 : Set (Set (List Bool))) = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => s n + 1, by fun_prop, fun n => ?_⟩
    obtain ⟨C, hcomp, hdw, -, -, hwire⟩ := hL n
    obtain ⟨M, htop, hbot, heval⟩ := exists_majOfMajGate_of_wireDepth_le_two C.program _
      ((C.wireDepthsWith_outputs_le_depthWith Threshold.thresholdCost 0).trans hdw)
    refine ⟨M, htop.trans (Nat.add_le_add_right hwire 1),
      hbot.trans (Nat.add_le_add_right hwire 1), fun x => ?_⟩
    classical
    have hx := congrFun (hcomp x) 0
    simp only [single_apply, Circuit.eval, Function.comp_apply, heval x, Language.slice] at hx
    change List.ofFn x ∈ L ↔ M.eval x = true
    rw [hx, decide_eq_true_iff]
  · rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => max (s n * (n + 1) + 1) (s n + s n * (n + s n)),
      PolynomiallyBounded.max (by fun_prop) (by fun_prop), fun n => ?_⟩
    obtain ⟨C, htop, hbot, heval⟩ := hL n
    obtain ⟨D, hDeval, hdw, hd, hsz, hwire⟩ := exists_thresholdCircuit_of_majOfMajGate C
    refine ⟨D, fun x => funext fun o => ?_, hdw, hd,
      (hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ htop) 1)).trans (le_max_left _ _),
      (hwire.trans (Nat.add_le_add htop
        (Nat.mul_le_mul htop (Nat.add_le_add_left hbot n)))).trans (le_max_right _ _)⟩
    classical
    rw [Subsingleton.elim o 0, single_apply, hDeval x, Language.slice, Bool.eq_iff_iff,
      decide_eq_true_iff]
    exact (heval x).symm

/-! ### Exact-threshold depth-2 collapse (`OR ∘ EMAJ ⊆ MAJ ∘ MAJ`, `MAJ ∘ ETHR_∞ = MAJ ∘ MAJ`) -/

/-- Exact real-weight threshold evaluation `decide (∑ i, w i * x_i = θ)` on `BitString n`. -/
@[expose]
noncomputable def exactLtfEval {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (x : BitString n) : Bool :=
  decide ((∑ i : Fin n, w i * ((x i).toNat : ℝ)) = θ)

/-- Exact-threshold evaluation on cast integer weights equals `exactIntLtfEval`. -/
@[simp]
theorem exactLtfEval_intCast {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : BitString n) :
    exactLtfEval (fun a => (w a : ℝ)) (θ : ℝ) x = exactIntLtfEval w θ x := by
  rw [exactLtfEval, exactIntLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    show (∑ a : Fin n, (w a : ℝ) * ((x a).toNat : ℝ)) =
      ((∑ a : Fin n, w a * ((x a).toNat : ℤ) : ℤ) : ℝ) by
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast], Int.cast_inj]

private theorem exactLtfEval_add_one {n : ℕ} (w : Fin n → ℝ) (θ : ℝ) (x : BitString n) :
    ((exactLtfEval w θ x).toNat : ℤ) + 1 =
      ((ltfEval w θ x).toNat : ℤ) + ((ltfEval (fun i => -w i) (-θ) x).toNat : ℤ) := by
  simp only [exactLtfEval, ltfEval, neg_mul, sum_neg_distrib]
  set S : ℝ := ∑ i : Fin n, w i * ((x i).toNat : ℝ)
  rcases lt_trichotomy S θ with hlt | rfl | hgt
  · simp [hlt.ne, not_le.mpr hlt, show -θ ≤ -S by linarith]
  · simp
  · simp [hgt.ne', hgt.le, show ¬ (-θ ≤ -S) by linarith]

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
    exact ⟨⟨0, Fin.elim0, Fin.elim0⟩, Nat.zero_le 1,
      by simp [OrOfEmajGate.maxBottomWeightL1], fun x => by simp [firstBitLang, OrOfEmajGate.eval]⟩
  | succ m =>
    refine ⟨⟨1, fun _ i => if i = 0 then 1 else 0, fun _ => 1⟩, le_rfl,
      by simp [OrOfEmajGate.maxBottomWeightL1, apply_ite Int.natAbs], fun x => ?_⟩
    simp only [firstBitLang, Set.mem_ofPred_eq, List.ofFn_succ, List.headD_cons,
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

/-- Every `MajOfEthrGate` compiles directly to a `MajOfThrGate` with `2 * gateCount` bottom gates
and `topWeightL1 = 2 * C.topWeightL1`, via `1[S = θ] = 1[θ ≤ S] + 1[-θ ≤ -S] - 1`
[HansenPodolskii2010]. -/
theorem exists_majOfThrGate_of_majOfEthrGate {n : ℕ} (C : MajOfEthrGate n) :
    ∃ D : MajOfThrGate n,
      D.gateCount = 2 * C.gateCount ∧
      D.topWeightL1 = 2 * C.topWeightL1 ∧
      ∀ z : BitString n, D.eval z = C.eval z := by
  let e : Fin (2 * C.gateCount) ≃ Fin 2 × Fin C.gateCount := finProdFinEquiv.symm
  refine ⟨⟨2 * C.gateCount, fun idx => C.topWeight (e idx).2,
    C.topThreshold + ∑ j : Fin C.gateCount, C.topWeight j,
    fun idx a => if (e idx).1 = 0 then C.bottomWeight (e idx).2 a else -C.bottomWeight (e idx).2 a,
    fun idx => if (e idx).1 = 0 then C.bottomTarget (e idx).2 else -C.bottomTarget (e idx).2⟩,
    rfl, ?_, fun z => ?_⟩
  · unfold MajOfThrGate.topWeightL1 MajOfEthrGate.topWeightL1
    rw [e.sum_comp (fun p : Fin 2 × Fin C.gateCount => (C.topWeight p.2).natAbs),
      Fintype.sum_prod_type, Fin.sum_univ_two, two_mul]
  · unfold MajOfThrGate.eval MajOfEthrGate.eval intLtfEval
    rw [e.sum_comp (fun p : Fin 2 × Fin C.gateCount => C.topWeight p.2 *
        ((ltfEval (fun a => if p.1 = 0 then C.bottomWeight p.2 a else -C.bottomWeight p.2 a)
          (if p.1 = 0 then C.bottomTarget p.2 else -C.bottomTarget p.2) z).toNat : ℤ)),
      Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    simp_rw [← mul_add, ← exactLtfEval_add_one, mul_add, mul_one]
    rw [Finset.sum_add_distrib, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact add_le_add_iff_right _

private theorem intLtfEval_eq_sum_exactLtfEval {n W : ℕ} (w : Fin n → ℤ) (θ c : ℤ)
    (hw : ∑ a : Fin n, (w a).natAbs ≤ W) (x : BitString n) :
    c * ((intLtfEval w θ x).toNat : ℤ) =
      ∑ r : Fin (2 * W + 1),
        (if θ ≤ (r.val : ℤ) - (W : ℤ) then c else 0) *
          ((exactLtfEval (fun a => (w a : ℝ))
            ((((r.val : ℤ) - (W : ℤ) : ℤ) : ℝ)) x).toNat : ℤ) := by
  set S : ℤ := ∑ a : Fin n, w a * ((x a).toNat : ℤ)
  have hSabs : S.natAbs ≤ W :=
    (Int.natAbs_sum_le _ _).trans <| (sum_le_sum fun a _ => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      cases x a <;> simp).trans hw
  let r₀ : Fin (2 * W + 1) := ⟨(S + (W : ℤ)).toNat, by omega⟩
  have hex (r : Fin (2 * W + 1)) :
      exactLtfEval (fun a => (w a : ℝ)) ((((r.val : ℤ) - (W : ℤ) : ℤ) : ℝ)) x =
        decide (S = (r.val : ℤ) - (W : ℤ)) := by
    rw [exactLtfEval_intCast, exactIntLtfEval]
  simp_rw [hex]
  rw [Finset.sum_eq_single_of_mem r₀ (mem_univ r₀) fun r _ hne => by
    simp [show S ≠ (r.val : ℤ) - (W : ℤ) from fun h => hne (Fin.ext (by
      dsimp only [r₀]
      omega))]]
  simp only [show (r₀.val : ℤ) - (W : ℤ) = S by
    dsimp only [r₀]
    omega, decide_true, Bool.toNat_true, Nat.cast_one, mul_one, intLtfEval]
  change c * ((decide (θ ≤ S)).toNat : ℤ) = _
  split_ifs with hle <;> simp [hle]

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
    let K := 2 * s n + 1
    let e : Fin (C.gateCount * K) ≃ Fin C.gateCount × Fin K := finProdFinEquiv.symm
    let targetVal (r : Fin K) : ℤ := (r.val : ℤ) - (s n : ℤ)
    refine ⟨⟨C.gateCount * K,
      fun idx => if C.bottomThreshold (e idx).1 ≤ targetVal (e idx).2 then
        C.topWeight (e idx).1 else 0,
      C.topThreshold, fun idx a => (C.bottomWeight (e idx).1 a : ℝ),
      fun idx => (targetVal (e idx).2 : ℝ)⟩, ?_, fun x => (heval x).trans ?_⟩
    · unfold MajOfEthrGate.topWeightL1
      rw [e.sum_comp (fun p : Fin C.gateCount × Fin K =>
        (if C.bottomThreshold p.1 ≤ targetVal p.2 then C.topWeight p.1 else 0).natAbs),
        Fintype.sum_prod_type]
      exact ((sum_le_sum (g := fun j => ∑ _ : Fin K, (C.topWeight j).natAbs) fun _ _ =>
        sum_le_sum fun _ _ => by
          dsimp only
          split_ifs <;> omega).trans_eq <| by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul,
          MajOfMajGate.topWeightL1, mul_comm K]).trans (Nat.mul_le_mul_right K htop)
    · rw [MajOfMajGate.eval, MajOfEthrGate.eval, intLtfEval, intLtfEval, decide_eq_true_iff,
        decide_eq_true_iff]
      dsimp only
      rw [e.sum_comp (fun p : Fin C.gateCount × Fin K =>
        (if C.bottomThreshold p.1 ≤ targetVal p.2 then C.topWeight p.1 else 0) *
          ((exactLtfEval (fun a => (C.bottomWeight p.1 a : ℝ)) (targetVal p.2 : ℝ) x).toNat : ℤ)),
        Fintype.sum_prod_type, sum_congr rfl fun j _ =>
          intLtfEval_eq_sum_exactLtfEval (C.bottomWeight j) (C.bottomThreshold j) (C.topWeight j)
            ((Finset.le_sup (f := fun j' : Fin C.gateCount =>
              ∑ a : Fin n, (C.bottomWeight j' a).natAbs) (mem_univ j)).trans hbot) x]

/-- **`OR ∘ EMAJ ⊆ MAJ ∘ MAJ`** [HansenPodolskii2010]: every `OrOfEmajGate` is a `MajOfEthrGate`
with unit top weights, top threshold `1`, and `topWeightL1 = gateCount`, so
`OrOfEmajClass ⊆ MajOfEthrClass = MajOfMajClass` via `majOfEthrClass_eq_majOfMajClass`. -/
theorem orOfEmajClass_subset_majOfMajClass : OrOfEmajClass ⊆ MajOfMajClass := by
  rw [← majOfEthrClass_eq_majOfMajClass]
  rintro L ⟨s, hs, hL⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨C, hm, -, heval⟩ := hL n
  refine ⟨⟨C.gateCount, fun _ => 1, 1, fun j a => (C.bottomWeight j a : ℝ),
    fun j => (C.bottomTarget j : ℝ)⟩, by simpa [MajOfEthrGate.topWeightL1] using hm,
    fun x => (heval x).trans ?_⟩
  rw [OrOfEmajGate.eval, MajOfEthrGate.eval, intLtfEval, decide_eq_true_iff, decide_eq_true_iff]
  simp only [one_mul, exactLtfEval_intCast]
  rw [show (1 : ℤ) ≤ ∑ j : Fin C.gateCount,
        ((exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat : ℤ) ↔
      0 < ∑ j : Fin C.gateCount,
        (exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x).toNat by norm_cast,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ, true_and]
  exact exists_congr fun j => by
    cases exactIntLtfEval (C.bottomWeight j) (C.bottomTarget j) x <;> decide

end Cslib.Circuits.Boolean.WeightedThreshold
