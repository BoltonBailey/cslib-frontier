/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Multiplicity
public import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.Internal.CircuitHelpers

/-!
# Wire-bounded constant-depth Boolean circuit classes

Defines the nonuniform polynomial-wire constant-depth classes `ConstDepthWires` and `TC0Wires`
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5], measuring wire count via
`Circuit.totalFanIn`, and establishes the characterizations and inclusions
`AC0 = ConstDepthWires Unbounded.interpretation`, `AC0Mod q = ConstDepthWires ...`,
`TC0Wires = ConstDepthWires Threshold.interpretation`, and `ACC0 ⊆ TC0Wires ⊆ TC0 ⊆ NC 1`.

## Main definitions

* `Cslib.Circuits.Boolean.ConstDepthWires`, `Cslib.Circuits.Boolean.TC0Wires`: constant-depth
  circuits with polynomially bounded gate and wire counts.

## Main results

* `Cslib.Circuits.Boolean.AC0_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.AC0Mod_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.TC0Wires_eq_constDepthWires_threshold`,
  `Cslib.Circuits.Boolean.ACC0_subset_TC0Wires`,
  `Cslib.Circuits.Boolean.TC0Wires_subset_NC_one`: wire-bounded class characterizations and
  inclusions [AllenderKoucky2010].

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset SelfReducibilityAmplification.Internal

/-- **Wire-bounded constant-depth class**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: languages decided at every
input length by circuits over `I` of constant depth and polynomially bounded gate and wire counts.
-/
@[expose] def ConstDepthWires {σ : Signature} (I : Interpretation σ Bool) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n}

/-- Every language in `ConstDepthWires I` belongs to `ConstDepth I`. -/
theorem ConstDepthWires.subset_constDepth {σ : Signature} {I : Interpretation σ Bool} :
    ConstDepthWires I ⊆ ConstDepth I :=
  fun _ ⟨d, s, hs, hC⟩ => ConstDepth.mem_iff.2
    ⟨d, s, hs, fun n => let ⟨C, hc, hd, hsz, _⟩ := hC n; ⟨C, hc, hd, hsz⟩⟩

/-- A meaning-preserving map of signatures embeds wire-bounded constant-depth classes. -/
theorem ConstDepthWires.mono {σ τ : Signature} (φ : σ.Hom τ)
    {I : Interpretation σ Bool} {J : Interpretation τ Bool} [φ.Preserves I J] :
    ConstDepthWires I ⊆ ConstDepthWires J := by
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  exact ⟨C.mapOp φ, hc.mapOp, C.depth_mapOp.trans_le hd,
    C.size_mapOp.trans_le hsz, (C.totalFanIn_mapOp φ).trans_le hw⟩

/-- **Nonuniform `TC⁰` with polynomial wire count**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: constant-depth majority
circuits of polynomially bounded gate and wire count. -/
@[expose] def TC0Wires : Set (Language Bool) :=
  ConstDepthWires (Unbounded.extInterpretation majority)

/-- `TC0Wires ⊆ TC0`. -/
theorem TC0Wires_subset_TC0 : TC0Wires ⊆ TC0 :=
  ConstDepthWires.subset_constDepth

/-- `AC⁰` equals wire-bounded `AC⁰`: deduplicating each gate's inputs keeps depth and gate count
while bounding wire count by `C.size * (n + C.size)`. -/
theorem AC0_eq_constDepthWires : AC0 = ConstDepthWires Unbounded.interpretation := by
  refine Set.Subset.antisymm (fun L hL => ?_) ConstDepthWires.subset_constDepth
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, fun n => s n + s n * (n + s n), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz⟩ := hC n
  have hw : (Unbounded.dedup C).totalFanIn ≤ C.size * (n + C.size) := by
    rw [Circuit.totalFanIn, Program.cost_eq_sum]
    refine (sum_le_card_nsmul _ _ (n + C.size) fun (k : Fin (Unbounded.dedup C).size) _ =>
      Unbounded.arity_lines_dedup_le C k).trans_eq ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul, Unbounded.size_dedup]
  have hmul : C.size * (n + C.size) ≤ s n * (n + s n) :=
    Nat.mul_le_mul hsz (Nat.add_le_add_left hsz n)
  refine ⟨Unbounded.dedup C, fun x => (congrFun (Unbounded.eval_dedup C) x).trans (hc x),
    (Unbounded.depth_dedup_le C).trans hd, ?_, ?_⟩
  · rw [Unbounded.size_dedup]
    exact Nat.le_add_right_of_le hsz
  · exact hw.trans (hmul.trans (Nat.le_add_left _ _))

/-- Simulating `Unbounded.multCircuit` for a symmetric gate family `f` (realized via `G` on input
count and Hamming weight) by constant-depth circuits with polynomially bounded gate and wire counts
places `ConstDepth (Unbounded.extInterpretation f)` inside `ConstDepthWires J`. -/
theorem ConstDepthWires.of_multSimulation {τ : Signature} {J : Interpretation τ Bool}
    {f : ∀ m, BooleanFunction m} {G : ℕ → ℕ → Bool}
    (hf : ∀ m x, f m x = G m (BitString.weight x))
    (impl : ∀ op : Unbounded.MultOp, Circuit τ (Unbounded.multSignature.Arity op) 1)
    (himpl : ∀ op, (impl op).Computes J (single (Unbounded.multInterpretation G op)))
    {D : ℕ} {S : ℕ → ℕ} (hS : Monotone S) (hS_poly : PolynomiallyBounded S)
    (hD : ∀ op, (impl op).depth ≤ D)
    (hsz : ∀ op, (impl op).size ≤ S (Unbounded.multSignature.Arity op))
    (hw : ∀ op, (impl op).totalFanIn ≤ S (Unbounded.multSignature.Arity op)) :
    ConstDepth (Unbounded.extInterpretation f) ⊆ ConstDepthWires J := by
  rintro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨D * d, fun n => s n * S (n + s n), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hszC⟩ := hC n
  have hsum : ∀ (cost : ∀ {k}, Circuit τ k 1 → ℕ),
      (∀ op, cost (impl op) ≤ S (Unbounded.multSignature.Arity op)) →
      (Unbounded.multCircuit C).program.cost (fun op => cost (impl op)) ≤
        C.size * S (n + C.size) := fun cost hcost => by
    rw [Program.cost_eq_sum]
    refine (sum_le_card_nsmul _ _ (S (n + C.size))
      fun (k : Fin (Unbounded.multCircuit C).size) _ =>
        (hcost _).trans (hS (Unbounded.arity_lines_multCircuit_le C k))).trans_eq ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul, Unbounded.size_multCircuit]
  have hmul : C.size * S (n + C.size) ≤ s n * S (n + s n) :=
    Nat.mul_le_mul hszC (hS (Nat.add_le_add_left hszC n))
  refine ⟨(Unbounded.multCircuit C).simulate impl, fun x =>
    (congrFun (Circuit.eval_simulate (Unbounded.multCircuit C) impl himpl) x).trans
      ((congrFun (Unbounded.eval_multCircuit hf C) x).trans (hc x)),
    (Circuit.depth_simulate_le _ _).trans
      (((Unbounded.multCircuit C).depthWith_le_mul_depth fun _ => hD _).trans
        (Nat.mul_le_mul_left D ((Unbounded.depth_multCircuit_le C).trans hd))),
    (Circuit.size_simulate _ _ ▸ hsum (·.size) hsz).trans hmul,
    (Circuit.totalFanIn_simulate _ _ ▸ hsum (·.totalFanIn) hw).trans hmul⟩

/-- Replacing a `MultOp` gate by one `MOD_q` gate with wire multiplicities reduced mod `q`. -/
private def modReduceOp (q : ℕ) : (op : Unbounded.MultOp) →
    Circuit Unbounded.extSignature (Unbounded.multSignature.Arity op) 1
  | .ac op => Circuit.oneGate (σ := Unbounded.extSignature) (.ac op) id
  | .gate _ mult => Circuit.oneGate (σ := Unbounded.extSignature) (.gate _)
      (Unbounded.expandIndex fun i => Unbounded.modMult q (mult i))

/-- `AC⁰[q]` equals wire-bounded `AC⁰[q]`: reducing each wire's multiplicity modulo `q` preserves
gate count and depth while bounding wire count by `C.size * max q 1 * (n + C.size)`. -/
theorem AC0Mod_eq_constDepthWires (q : ℕ) :
    AC0Mod q = ConstDepthWires (Unbounded.extInterpretation (modGate q)) := by
  refine Set.Subset.antisymm ?_ ConstDepthWires.subset_constDepth
  refine ConstDepthWires.of_multSimulation (Unbounded.modGate_eq_modCount q) (modReduceOp q) ?_
    (D := 1) (S := fun a => max q 1 * a + 1)
    (fun _ _ h => by
      dsimp only
      gcongr) (by fun_prop)
    (fun op => by cases op <;> exact (Circuit.depth_oneGate _ _).le)
    (fun op => by cases op <;> simp only [modReduceOp, Circuit.size_oneGate] <;>
      exact Nat.le_add_left 1 _) ?_
  · intro op x
    funext o
    rw [Subsingleton.elim o 0]
    cases op with
    | ac _ => rfl
    | gate N mult =>
      simp only [modReduceOp, single_apply, Unbounded.multInterpretation_gate, Unbounded.modCount]
      change decide (BitString.weight (x ∘ Unbounded.expandIndex _) % q ≠ 0) = _
      rw [Unbounded.weight_comp_expandIndex, decide_eq_decide]
      exact Unbounded.multWeight_modMult_mod_ne_zero_iff q mult x
  · intro op
    cases op with
    | ac op =>
      simp only [modReduceOp, Circuit.totalFanIn_oneGate]
      exact (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le zero_lt_one (le_max_right q 1))).trans
        (Nat.le_succ _)
    | gate N mult =>
      have hw : (modReduceOp q (.gate N mult)).totalFanIn =
          ∑ i : Fin N, Unbounded.modMult q (mult i) :=
        Circuit.totalFanIn_oneGate (σ := Unbounded.extSignature) (.gate _) _
      rw [hw]
      exact (Unbounded.sum_modMult_le q mult).trans (Nat.le_succ _)

private theorem totalFanIn_constCircuit {τ : Signature} (φ : Unbounded.signature.Hom τ) {n : ℕ}
    (b : Bool) : (Unbounded.constCircuit (n := n) φ b).totalFanIn = 0 := by
  cases b <;> simp [Unbounded.constCircuit]

private theorem totalFanIn_exactlyCircuitOfMajority {τ : Signature}
    (φ : Unbounded.signature.Hom τ) {n : ℕ} (M : Circuit τ (n + (n + 2)) 1) (k : ℕ) :
    (exactlyCircuitOfMajority φ M k).totalFanIn = 2 * M.totalFanIn + 3 := by
  simp only [exactlyCircuitOfMajority, thresholdCircuitOfMajority, padCircuit,
    Unbounded.binCircuit, Unbounded.notCircuit, Circuit.totalFanIn_comp,
    Circuit.totalFanIn_append, Circuit.totalFanIn_wiring, Circuit.totalFanIn_mapOp,
    Circuit.totalFanIn_oneGate, totalFanIn_constCircuit]
  change 0 + M.totalFanIn + (0 + M.totalFanIn + 1) + 2 = 2 * M.totalFanIn + 3
  omega

private theorem totalFanIn_modMultCircuit_le (q : ℕ) (op : Unbounded.MultOp) :
    (Unbounded.modMultCircuit q op).totalFanIn ≤
      9 * (max q 1 * Unbounded.multSignature.Arity op + 1) ^ 2 := by
  cases op with
  | ac op =>
    simp only [Unbounded.modMultCircuit, Circuit.totalFanIn_oneGate]
    have hle : op.arity ≤ max q 1 * op.arity := Nat.le_mul_of_pos_left _ (le_max_right q 1)
    change op.arity ≤ 9 * (max q 1 * op.arity + 1) ^ 2
    nlinarith
  | gate N mult =>
    set K := ∑ i : Fin N, Unbounded.modMult q (mult i)
    have hK : K ≤ max q 1 * N := Unbounded.sum_modMult_le q mult
    set M := Circuit.oneGate (σ := Unbounded.extSignature) (.gate (K + (K + 2))) id
    have hM : M.totalFanIn = 2 * K + 2 := by
      simp only [M, Circuit.totalFanIn_oneGate]
      change K + (K + 2) = 2 * K + 2
      omega
    have hsum : (∑ k : Fin (K + 1), (if k.val % q ≠ 0 then
        exactlyCircuitOfMajority Unbounded.toExt M k.val
      else Unbounded.constCircuit Unbounded.toExt false).totalFanIn) ≤
        (K + 1) * (2 * M.totalFanIn + 3) := by
      refine (sum_le_card_nsmul _ _ (2 * M.totalFanIn + 3) fun k _ => ?_).trans_eq
        (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
      split_ifs
      · exact (totalFanIn_exactlyCircuitOfMajority Unbounded.toExt M k.val).le
      · rw [totalFanIn_constCircuit]
        exact Nat.zero_le _
    simp only [Unbounded.modMultCircuit, modCircuitOfMajority, Circuit.totalFanIn_comp,
      Circuit.totalFanIn_wiring, Circuit.totalFanIn_pi, Circuit.totalFanIn_mapOp,
      Circuit.totalFanIn_oneGate, zero_add]
    change (∑ k : Fin (K + 1), (if k.val % q ≠ 0 then
        exactlyCircuitOfMajority Unbounded.toExt M k.val
      else Unbounded.constCircuit Unbounded.toExt false).totalFanIn) + (K + 1) ≤ _
    nlinarith

/-- **`TC0Wires` equals wire-bounded threshold circuits**: majority gates are threshold gates of
the same arity, and `Th^m_j` is simulated in depth `2`, `3` gates, and `2 m + 2` wires. -/
theorem TC0Wires_eq_constDepthWires_threshold :
    TC0Wires = ConstDepthWires Threshold.interpretation := by
  refine Set.Subset.antisymm (ConstDepthWires.mono Threshold.ofMajority) ?_
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨2 * d, fun n => 3 * s n + 2 * s n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  let D := C.simulate Threshold.majorityCircuit
  have hDsz : D.size ≤ 3 * C.size :=
    (C.size_simulate _).trans_le (C.program.cost_le_mul Threshold.size_majorityCircuit_le)
  have hDw : D.totalFanIn ≤ 2 * C.size + 2 * C.totalFanIn := by
    rw [Circuit.totalFanIn_simulate]
    exact cost_linear_le C _ 2 2
      fun op => (Threshold.totalFanIn_majorityCircuit_le op).trans (by
        change 2 * op.arity + 2 ≤ 2 + 2 * op.arity
        omega)
  refine ⟨D, fun x => (congrFun (C.eval_simulate _ Threshold.computes_majorityCircuit) x).trans
    (hc x), (C.depth_simulate_le _).trans
      ((C.depthWith_le_mul_depth fun _ => Threshold.depth_majorityCircuit_le _).trans
        (Nat.mul_le_mul_left 2 hd)), ?_, ?_⟩ <;> beta_reduce <;> omega

/-- **`ACC⁰ ⊆ TC0Wires`** [AllenderKoucky2010]: simulating each multiplicity-reduced `MOD_q` gate
via `Unbounded.modMultCircuit` keeps both gate count and wire count polynomial. -/
theorem ACC0_subset_TC0Wires : ACC0 ⊆ TC0Wires :=
  Set.iUnion₂_subset fun q _ =>
    ConstDepthWires.of_multSimulation (Unbounded.modGate_eq_modCount q)
      (Unbounded.modMultCircuit q) (Unbounded.computes_modMultCircuit q)
      (D := 5) (S := fun a => 9 * (max q 1 * a + 1) ^ 2)
      (fun _ _ h => by
      dsimp only
      gcongr) (by fun_prop)
      (Unbounded.depth_modMultCircuit_le q)
      (fun op => (Unbounded.size_modMultCircuit_le q op).trans (by
        rw [mul_assoc]
        generalize max q 1 * Unbounded.multSignature.Arity op = x
        nlinarith))
      (totalFanIn_modMultCircuit_le q)

/-- **`TC0Wires ⊆ NC¹`** [AllenderKoucky2010]: follows directly from `TC0Wires ⊆ TC0` and
`TC0 ⊆ NC 1` (`TC0_subset_NC_one`). -/
theorem TC0Wires_subset_NC_one : TC0Wires ⊆ NC 1 :=
  TC0Wires_subset_TC0.trans TC0_subset_NC_one

end Cslib.Circuits.Boolean
