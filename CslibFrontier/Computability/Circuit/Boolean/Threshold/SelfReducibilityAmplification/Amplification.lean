/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.WireClasses
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.Internal.CircuitHelpers
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pure and threshold downward self-reducibility and Allender–Koucký amplification

Defines pure and strong downward self-reducibility (`PureDownwardSelfReducible`,
`StronglyDownwardSelfReducible`) and threshold-oracle downward self-reducibility
(`Threshold.OracleOp`, `Threshold.DownwardSelfReducible`), proves iterated square-root composition
(`StronglyDownwardSelfReducible.of_sqrt_step`), and establishes Allender–Koucký's upper-bound
compression and contrapositive lower-bound amplification theorems against `TC0`, `TC0Wires`, and
`ACC0` [AllenderKoucky2010, Sections 3–4, Definitions 4–5, Theorem 16, Corollary 17, pp. 10, 18].

## Main definitions

* `Cslib.Circuits.Boolean.PureDownwardSelfReducible`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible`: pure and strong downward self-reducibility
  [AllenderKoucky2010, Section 3, Definitions 4–5, p. 10].
* `Cslib.Circuits.Boolean.Threshold.OracleOp`,
  `Cslib.Circuits.Boolean.Threshold.oracleSignature`,
  `Cslib.Circuits.Boolean.Threshold.oracleInterpretation`,
  `Cslib.Circuits.Boolean.Threshold.DownwardSelfReducible`: threshold-circuit downward
  self-reducibility [AllenderKoucky2010].

## Main results

* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.of_sqrt_step`: iterating an `O(√n)`-query
  pure self-reduction of adaptivity at most `2` gives strong downward self-reducibility of depth
  `O(1 / ε)` and linear gate/wire count.
* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepthWires_le`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepth_size_le`:
  Allender–Koucký upper-bound compression to `O(s n · n ^ ε)` wires and gates
  [AllenderKoucky2010, Theorem 16, p. 18].
* `Cslib.Circuits.Boolean.Threshold.exists_totalFanIn_le_of_downwardSelfReducible`,
  `Cslib.Circuits.Boolean.Threshold.exists_size_le_of_downwardSelfReducible`: amplification for
  bounded-depth threshold downward self-reductions.
* `Cslib.Circuits.Boolean.notMem_TC0_of_size_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_TC0Wires_of_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_ACC0_of_totalFanIn_lower_bound`: contrapositive lower-bound
  amplification from `Ω(n ^ (1 + ε))` to class non-membership
  [AllenderKoucky2010, Corollary 17, p. 18].

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset SelfReducibilityAmplification.Internal

/-! ### Pure and strong downward self-reducibility -/

/-- **Pure downward self-reducibility**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: eventually at every input
length `n`, `m n < n` and `A.slice n` is computed by a De Morgan oracle circuit
`C : Circuit oracleSignature n 1` querying `A` on inputs of length at most `m n`, with depth at
most `d`, at most `s n` gates, and at most `s n` wires. -/
@[expose] def PureDownwardSelfReducible (A : Language Bool) (m s : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ᶠ n in atTop, m n < n ∧ ∃ C : Circuit oracleSignature n 1,
    C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
    C.depth ≤ d ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n ∧ C.QueryArityAtMost (m n)

/-- **Strong downward self-reducibility** with size envelope `s`
[AllenderKoucky2010, Section 3, Definitions 4–5, p. 10]: there exist `ε₀ > 0` and `a : ℕ` such that
for every `ε` with `0 < ε ≤ ε₀`, some constant `c : ℕ` yields a pure downward self-reduction of `A`
to query length `⌊(n : ℝ) ^ ε⌋₊` of depth at most `⌈(a : ℝ) / ε⌉₊` and gate and wire counts at most
`c * s n`. -/
@[expose] def StronglyDownwardSelfReducible (A : Language Bool) (s : ℕ → ℕ) : Prop :=
  ∃ (ε₀ : ℝ) (a : ℕ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ c : ℕ, PureDownwardSelfReducible A (fun n => ⌊(n : ℝ) ^ ε⌋₊) (fun n => c * s n) ⌈(a : ℝ) / ε⌉₊

/-- Combined subadditivity and scaling of weighted wire depths in the operation cost. -/
private theorem wireDepthsWith_add_mul_le {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (c₁ c₂ : σ.Op → ℕ) (K : ℕ) (w : Wire n g) :
    p.wireDepthsWith (fun op => c₁ op + K * c₂ op) w ≤
      p.wireDepthsWith c₁ w + K * p.wireDepthsWith c₂ w := by
  induction p with
  | empty => cases w with
    | input _ => simp only [Program.wireDepthsWith_input, mul_zero, add_zero, le_rfl]
    | gate j => exact j.elim0
  | gate q line ih =>
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
        Line.depthWith_eq_sup, mul_add]
      have hsup :
          (univ.sup fun a => q.wireDepthsWith (fun op => c₁ op + K * c₂ op) (line.wires a)) ≤
          (univ.sup fun a => q.wireDepthsWith c₁ (line.wires a)) +
            K * (univ.sup fun a => q.wireDepthsWith c₂ (line.wires a)) :=
        Finset.sup_le fun a ha => (ih (line.wires a)).trans
          (Nat.add_le_add
            (Finset.le_sup (f := fun b => q.wireDepthsWith c₁ (line.wires b)) ha)
            (Nat.mul_le_mul_left K
              (Finset.le_sup (f := fun b => q.wireDepthsWith c₂ (line.wires b)) ha)))
      omega
    · simp only [Program.wireDepthsWith_gate_castSucc]
      exact ih w

/-- Depth bound when simulating an oracle circuit by keeping base gates of depth `≤ 1` and
replacing each oracle gate by a circuit of depth at most `K`. -/
private theorem depth_simulate_oracle_le {n m K : ℕ} (C : Circuit oracleSignature n m)
    (impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1)
    (hbase : ∀ op : Boolean.Op, (impl (.base op)).depth ≤ 1)
    (hquery : ∀ q : ℕ, (impl (.query q)).depth ≤ K) :
    (C.simulate impl).depth ≤ C.depth + K * C.depthWith OracleOp.queryWeight := by
  have hop : ∀ op : OracleOp,
      (impl op).depth ≤ (1 : OracleOp → ℕ) op + K * op.queryWeight := fun op => by
    cases op with
    | base op =>
      simpa only [Pi.one_apply, OracleOp.queryWeight_base, mul_zero, add_zero] using hbase op
    | query q =>
      simp only [Pi.one_apply, OracleOp.queryWeight_query, mul_one]
      exact (hquery q).trans (Nat.le_add_left _ 1)
  refine (C.depth_simulate_le impl).trans ((C.depthWith_mono hop).trans ?_)
  refine (C.depthWith_le_iff _).2 fun o =>
    (wireDepthsWith_add_mul_le C.program 1 OracleOp.queryWeight K (C.outputs o)).trans ?_
  have h1 := (C.wireDepthsWith_outputs_le_depthWith 1 o).trans (Circuit.depthWith_one C).le
  exact Nat.add_le_add h1
    (Nat.mul_le_mul_left K (C.wireDepthsWith_outputs_le_depthWith OracleOp.queryWeight o))

private theorem natSqrt_le_rpow_half (n : ℕ) : (Nat.sqrt n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact_mod_cast Nat.sqrt_le n)

/-- One composition step in the iterated square-root self-reduction: inlining `subC` into a
square-root oracle circuit `C` halves the query exponent, roughly doubles the depth, and keeps
linear gate and wire count. -/
private theorem sqrt_step_compose {A : Language Bool} {a₀ a₁ C₀ D₀ c_r r n : ℕ}
    (ha₁_pos : 1 ≤ a₁) (ha₀ : a₀ ≤ a₁) (hn1 : 1 ≤ n)
    {C : Circuit oracleSignature n 1}
    (hc : C.Computes (oracleInterpretation A) (single (A.slice n)))
    (hd : C.depth ≤ D₀) (hadapt : C.depthWith OracleOp.queryWeight ≤ 2)
    (hsz : C.size ≤ C₀ * n) (hw : C.totalFanIn ≤ C₀ * n)
    (hq : C.QueryArityAtMost (a₀ * Nat.sqrt n))
    (subC : ∀ q, Circuit oracleSignature q 1)
    (hsub_c : ∀ q, (subC q).Computes (oracleInterpretation A) (single (A.slice q)))
    (hsub_d : ∀ q, (subC q).depth ≤ (2 ^ (r + 1) - 1) * D₀)
    (hsub_sz : ∀ q, (subC q).size ≤ c_r * max q 1)
    (hsub_w : ∀ q, (subC q).totalFanIn ≤ c_r * max q 1)
    (hsub_q : ∀ q ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
      (q : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤ ℓ → (subC q).QueryArityAtMost ℓ) :
    ∃ D : Circuit oracleSignature n 1,
      D.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      D.depth ≤ (2 ^ (r + 2) - 1) * D₀ ∧
      D.size ≤ C₀ * (2 * c_r + 2) * max n 1 ∧
      D.totalFanIn ≤ C₀ * (2 * c_r + 2) * max n 1 ∧
      (∀ ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ (r + 1)) *
        (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 2)) ≤ ℓ → D.QueryArityAtMost ℓ) := by
  let impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1
    | .base op => Circuit.oneGate (σ := oracleSignature) (.base op) id
    | .query q => subC q
  have hmax : max n 1 = n := max_eq_left hn1
  have hmax_le : ∀ q : ℕ, c_r * max q 1 ≤ c_r + c_r * q := fun q => by
    nlinarith [max_le (Nat.le_succ q) (Nat.succ_pos q)]
  refine ⟨C.simulate impl, fun x => (congrFun (C.eval_simulate impl fun
      | .base _ => fun _ => funext fun o => Subsingleton.elim o 0 ▸ rfl
      | .query q => hsub_c q) x).trans (hc x), ?_, ?_, ?_, fun ℓ hℓ => ?_⟩
  · have h1 := (depth_simulate_oracle_le C impl (fun _ => (Circuit.depth_oneGate _ _).le)
      hsub_d).trans (Nat.add_le_add hd (Nat.mul_le_mul_left _ hadapt))
    have h2 : 1 + 2 * (2 ^ (r + 1) - 1) = 2 ^ (r + 2) - 1 := by
      have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
      rw [pow_succ 2 (r + 1)]
      omega
    nlinarith
  · rw [hmax, Circuit.size_simulate]
    have hlin := cost_linear_le C (fun op => (impl op).size) (c_r + 1) c_r fun
      | .base _ => ((Circuit.size_oneGate _ _).trans_le (Nat.succ_le_succ (Nat.zero_le c_r))).trans
          (Nat.le_add_right _ _)
      | .query q => (hsub_sz q).trans ((hmax_le q).trans (Nat.add_le_add_right (Nat.le_succ c_r) _))
    nlinarith
  · rw [hmax, Circuit.totalFanIn_simulate]
    have hlin := cost_linear_le C (fun op => (impl op).totalFanIn) c_r (c_r + 1) fun
      | .base op => (Circuit.totalFanIn_oneGate _ _).trans_le
          ((Nat.le_mul_of_pos_left (signature.Arity op) (Nat.succ_pos c_r)).trans
            (Nat.le_add_left _ _))
      | .query q => (hsub_w q).trans
          ((hmax_le q).trans (Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.le_succ c_r)) c_r))
    nlinarith
  · refine queryArityAtMost_simulate C impl fun k => ?_
    have hqk := Program.queryArityAtMost_iff.1 hq k
    generalize (C.program.lines k).op = op at hqk
    cases op with
    | base _ =>
      simp only [impl, Circuit.queryArityAtMost_oneGate, OracleOp.queryArity_base, Nat.zero_le]
    | query q =>
      simp only [OracleOp.queryArity_query] at hqk
      refine hsub_q q ℓ (le_trans ?_ hℓ)
      have hq_le : (q : ℝ) ≤ (a₁ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        (Nat.cast_le.2 hqk).trans (by
          rw [Nat.cast_mul]
          exact mul_le_mul (Nat.cast_le.2 ha₀) (natSqrt_le_rpow_half n) (by positivity)
            (by positivity))
      calc (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (q : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1))
          ≤ (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
              ((a₁ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (by positivity)) (by positivity)
        _ = (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ (r + 1)) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 2)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (Nat.cast_nonneg n), ← pow_succ' (1 / 2 : ℝ) (r + 1),
              ← mul_assoc, ← Real.rpow_add (Nat.cast_pos.2 ha₁_pos),
              show 2 - (1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) ^ (r + 1) = 2 - (1 / 2 : ℝ) ^ (r + 1) by
                rw [pow_succ]
                ring]

/-- Iterating a square-root oracle self-reduction of adaptivity at most `2` `r` times shrinks query
lengths to `a₁ ^ (2 - 2 ^ (-r)) · n ^ (2 ^ (-(r + 1)))` while keeping linear gate and wire count
and depth at most `(2 ^ (r + 1) - 1) · D₀`. -/
private theorem sqrt_step_iter {A : Language Bool} {a₀ c₀ d₀ N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d₀ ∧ C.depthWith OracleOp.queryWeight ≤ 2 ∧
      C.size ≤ c₀ * n ∧ C.totalFanIn ≤ c₀ * n ∧ C.QueryArityAtMost (a₀ * Nat.sqrt n)) :
    let a₁ := max a₀ 1
    ∃ D₀ : ℕ, ∀ r : ℕ, ∃ c_r : ℕ, ∀ n : ℕ, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ (2 ^ (r + 1) - 1) * D₀ ∧
      C.size ≤ c_r * max n 1 ∧
      C.totalFanIn ≤ c_r * max n 1 ∧
      (∀ ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
        (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤ ℓ → C.QueryArityAtMost ℓ) := by
  let a₁ := max a₀ 1
  let N₁ := max N₀ 1
  choose baseD hbaseD_comp _ using fun q =>
    exists_computes_size_eq_complexity (I := interpretation) (f := single (A.slice q))
  let baseOracle (q : ℕ) : Circuit oracleSignature q 1 := (baseD q).mapOp toOracle
  let Bsz : ℕ := (Finset.range N₁).sup fun q => 2 * (baseOracle q).size + 1
  let Bdp : ℕ := (Finset.range N₁).sup fun q => (baseOracle q).depth
  let D₀ := max d₀ Bdp
  let C₀ := max c₀ Bsz + 1
  have hc₀ : c₀ ≤ C₀ := (le_max_left c₀ Bsz).trans (Nat.le_succ _)
  have hd₀ : d₀ ≤ D₀ := le_max_left d₀ Bdp
  have hsmall : ∀ {n K c' : ℕ}, ¬ N₁ ≤ n → 1 ≤ K → C₀ ≤ c' * max n 1 →
      ∃ C : Circuit oracleSignature n 1,
        C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
        C.depth ≤ K * D₀ ∧ C.size ≤ c' * max n 1 ∧ C.totalFanIn ≤ c' * max n 1 ∧
        ∀ ℓ : ℕ, C.QueryArityAtMost ℓ := fun {n K c'} hn hK hc' => by
    have hmem : n ∈ Finset.range N₁ := mem_range.2 (not_le.1 hn)
    have hBsz : 2 * (baseOracle n).size + 1 ≤ C₀ :=
      (le_sup (f := fun q => 2 * (baseOracle q).size + 1) hmem).trans
        ((le_max_right c₀ Bsz).trans (Nat.le_succ _))
    have hw_le : (baseOracle n).totalFanIn ≤ 2 * (baseOracle n).size :=
      (Circuit.totalFanIn_mapOp toOracle _).trans_le
        ((baseD n).program.cost_le_mul Boolean.arity_le_two)
    exact ⟨baseOracle n, (hbaseD_comp n).mapOp,
      ((le_sup (f := fun q => (baseOracle q).depth) hmem).trans (le_max_right d₀ Bdp)).trans
        (Nat.le_mul_of_pos_left D₀ hK),
      by omega, by omega, fun _ => Circuit.queryArityAtMost_mapOp_toOracle (baseD n)⟩
  refine ⟨D₀, fun r => ?_⟩
  induction r with
  | zero =>
    refine ⟨C₀, fun n => ?_⟩
    by_cases hn : N₁ ≤ n
    · obtain ⟨C, hc, hd, -, hsz, hw, hq⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
      rw [max_eq_left ((le_max_right N₀ 1).trans hn)]
      refine ⟨C, hc, by simpa using hd.trans hd₀, hsz.trans (Nat.mul_le_mul_right n hc₀),
        hw.trans (Nat.mul_le_mul_right n hc₀), fun ℓ hℓ => hq.mono ?_⟩
      exact_mod_cast (show (a₀ * Nat.sqrt n : ℝ) ≤
          (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ 0) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ 1) by
        rw [pow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, pow_one]
        exact mul_le_mul (Nat.cast_le.2 (le_max_left a₀ 1)) (natSqrt_le_rpow_half n)
          (by positivity) (by positivity)).trans hℓ
    · obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hsmall (c' := C₀) hn le_rfl
        (by nlinarith [le_max_right n 1])
      exact ⟨C, hc, hd, hsz, hw, fun ℓ _ => hq ℓ⟩
  | succ r ih =>
    obtain ⟨c_r, hcr⟩ := ih
    choose subC hsub_c hsub_d hsub_sz hsub_w hsub_q using hcr
    refine ⟨C₀ * (2 * c_r + 2), fun n => ?_⟩
    by_cases hn : N₁ ≤ n
    · obtain ⟨C, hc, hd, hadapt, hsz, hw, hq⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
      exact sqrt_step_compose (le_max_right a₀ 1) (le_max_left a₀ 1) ((le_max_right N₀ 1).trans hn)
        hc (hd.trans hd₀) hadapt
        (hsz.trans (Nat.mul_le_mul_right n hc₀)) (hw.trans (Nat.mul_le_mul_right n hc₀)) hq
        subC hsub_c hsub_d hsub_sz hsub_w hsub_q
    · obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hsmall (c' := C₀ * (2 * c_r + 2)) hn
        (Nat.sub_pos_of_lt (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _)))
        ((Nat.le_mul_of_pos_right C₀ (Nat.succ_pos (2 * c_r + 1))).trans
          (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le zero_lt_one (le_max_right n 1))))
      exact ⟨C, hc, hd, hsz, hw, fun ℓ _ => hq ℓ⟩

/-- **Iterating a square-root pure self-reduction** (after [AllenderKoucky2010]): if a single pure
downward self-reduction of depth at most `d₀`, oracle adaptivity at most `2`, linear gate and wire
count `c₀ n`, and query length at most `a₀ √n` holds at all large lengths, composing it `r` times
gives `StronglyDownwardSelfReducible A id` with depth `O(1 / ε)` and linear gate and wire count for
every `0 < ε ≤ 1 / 2`. -/
theorem StronglyDownwardSelfReducible.of_sqrt_step {A : Language Bool} {a₀ c₀ d₀ : ℕ}
    (hstep : ∀ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d₀ ∧ C.depthWith OracleOp.queryWeight ≤ 2 ∧
      C.size ≤ c₀ * n ∧ C.totalFanIn ≤ c₀ * n ∧ C.QueryArityAtMost (a₀ * Nat.sqrt n)) :
    StronglyDownwardSelfReducible A id := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hstep
  obtain ⟨D₀, hiter⟩ := sqrt_step_iter hN₀
  let a₁ := max a₀ 1
  refine ⟨1 / 2, 4 * D₀, by norm_num, fun ε hε hε_half => ?_⟩
  let M := ⌈1 / ε⌉₊
  have h1_le : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith)
  have hM_ge : 2 ≤ M := by exact_mod_cast h1_le.trans (Nat.le_ceil _)
  let r := Nat.log 2 M
  have hr_lo : (1 / 2 : ℝ) ^ (r + 1) < ε := by
    have hinv : 1 / ε < (2 : ℝ) ^ (r + 1) :=
      (Nat.le_ceil (1 / ε)).trans_lt (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two M)
    rw [one_div_pow, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).1 hinv]
  have hr_hi : ((2 ^ (r + 1) - 1) * D₀ : ℕ) ≤ ⌈((4 * D₀ : ℕ) : ℝ) / ε⌉₊ := by
    have hle : 2 ^ r ≤ M := Nat.pow_log_le_self 2 (by omega)
    have hM_le : (M : ℝ) ≤ 1 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2r : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) ≤ 4 / ε := by
      have hsub : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        exact_mod_cast Nat.sub_le (2 ^ (r + 1)) 1
      have h2r' : (2 : ℝ) ^ (r + 1) ≤ 4 / ε := by
        have h4 : 4 / ε = 4 * (1 / ε) := by ring
        rw [pow_succ']
        cast_linarith
      exact hsub.trans h2r'
    have hprod : (((2 ^ (r + 1) - 1) * D₀ : ℕ) : ℝ) ≤ ((4 * D₀ : ℕ) : ℝ) / ε := by
      rw [Nat.cast_mul, show ((4 * D₀ : ℕ) : ℝ) / ε = (4 / ε) * D₀ by
        push_cast
        ring]
      exact mul_le_mul_of_nonneg_right h2r (Nat.cast_nonneg D₀)
    exact_mod_cast hprod.trans (Nat.le_ceil _)
  obtain ⟨c_r, hcr⟩ := hiter r
  refine ⟨c_r, ?_⟩
  have htend1 := (tendsto_rpow_atTop (sub_pos.2 hr_lo)).comp tendsto_natCast_atTop_atTop
  have htend2 := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, htend1.eventually_ge_atTop (2 * (a₁ : ℝ) ^ 2),
    htend2.eventually_ge_atTop 2] with n hn2 hgrow hge2
  refine ⟨?_, ?_⟩
  · have hlt : (n : ℝ) ^ ε < (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n by omega)) (by linarith)
    exact_mod_cast (Nat.floor_le (by positivity)).trans_lt (Real.rpow_one (n : ℝ) ▸ hlt)
  · obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hcr n
    have hn1 : max n 1 = n := max_eq_left (by omega)
    refine ⟨C, hc, hd.trans hr_hi, by rwa [hn1] at hsz, by rwa [hn1] at hw,
      hq (⌊(n : ℝ) ^ ε⌋₊) ?_⟩
    have ha_le : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) ≤ (a₁ : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (a₁ : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_max_right a₀ 1)
        (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity])
    have hsplit : (n : ℝ) ^ ε =
        (n : ℝ) ^ (ε - (1 / 2 : ℝ) ^ (r + 1)) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      ring_nf
    have h1 : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤
        (a₁ : ℝ) ^ 2 * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) :=
      mul_le_mul_of_nonneg_right ha_le (by positivity)
    have hfloor : (n : ℝ) ^ ε - 1 ≤ (⌊(n : ℝ) ^ ε⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    change 2 * (a₁ : ℝ) ^ 2 ≤ (n : ℝ) ^ (ε - (1 / 2 : ℝ) ^ (r + 1)) at hgrow
    change (2 : ℝ) ≤ (n : ℝ) ^ ε at hge2
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) by positivity]

/-! ### Amplifying constant-depth upper and lower bounds -/

private theorem polyBound_rpow_le {pA : ℕ → ℕ} {aA kA q n : ℕ} {δ γ : ℝ}
    (hkA : ∀ m, pA m ≤ aA * (m + 1) ^ kA) (hn1 : 1 ≤ n) (hδ_pos : 0 < δ)
    (hδk : δ * (max kA 1 : ℕ) ≤ γ) (hq : q ≤ ⌊(n : ℝ) ^ δ⌋₊) :
    (pA q : ℝ) ≤ (max 1 (aA * 2 ^ max kA 1) : ℕ) * (n : ℝ) ^ γ := by
  let k := max kA 1
  let B := max 1 (aA * 2 ^ k)
  have h1 : pA q ≤ aA * (q + 1) ^ k :=
    (hkA q).trans (Nat.mul_le_mul_left aA (Nat.pow_le_pow_right (Nat.succ_pos q)
      (le_max_left kA 1)))
  have hq_r : (q : ℝ) ≤ (n : ℝ) ^ δ :=
    (Nat.cast_le.2 hq).trans (Nat.floor_le (by positivity))
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast hn1) hδ_pos.le
  calc (pA q : ℝ)
      ≤ (aA : ℝ) * ((q : ℝ) + 1) ^ k := by exact_mod_cast h1
    _ ≤ (aA : ℝ) * (2 * (n : ℝ) ^ δ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
          (Nat.cast_nonneg aA)
    _ = ((aA * 2 ^ k : ℕ) : ℝ) * ((n : ℝ) ^ δ) ^ (k : ℝ) := by
        rw [mul_pow, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    _ ≤ (B : ℝ) * (n : ℝ) ^ (δ * k) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_right 1 _)) (by positivity)
    _ ≤ (B : ℝ) * (n : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hδk) (Nat.cast_nonneg B)

/-- Unified oracle-inlining simulation bounds (shared by pure and threshold downward
self-reducibility amplification): replacing base gates by single gates and oracle queries of arity
`≤ ⌊n ^ δ⌋₊` by depth-`≤ dA`, size-`≤ pA q` circuits produces a circuit of depth
`≤ max dA 1 * C.depth`, size `≤ C.size * (B * n ^ γ)`, and (when oracle replacements also have
`≤ pA q` wires) wire count `≤ (C.totalFanIn + C.size) * (B * n ^ γ)`. -/
private theorem simulate_oracle_poly_bounds {σ τ : Signature} {I : Interpretation σ Bool}
    {J : Interpretation τ Bool} {n dA aA kA : ℕ} {δ γ : ℝ} {pA : ℕ → ℕ}
    {f : BitString n → BitString 1}
    (C : Circuit σ n 1) (hCc : C.Computes I f)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (himpl_c : ∀ op, (impl op).Computes J (single (I op)))
    (isBase : σ.Op → Prop)
    (hbase : ∀ op, isBase op →
      (impl op).depth ≤ 1 ∧ (impl op).size ≤ 1 ∧ (impl op).totalFanIn ≤ σ.Arity op)
    (hquery_d : ∀ op, ¬ isBase op → (impl op).depth ≤ dA)
    (hquery : ∀ i : Fin C.size, ¬ isBase (C.program.lines i).op →
      (impl (C.program.lines i).op).size ≤ pA (σ.Arity (C.program.lines i).op) ∧
      σ.Arity (C.program.lines i).op ≤ ⌊(n : ℝ) ^ δ⌋₊)
    (hkA : ∀ m, pA m ≤ aA * (m + 1) ^ kA) (hn1 : 1 ≤ n) (hδ_pos : 0 < δ)
    (hδk : δ * (max kA 1 : ℕ) ≤ γ) :
    let B := max 1 (aA * 2 ^ max kA 1)
    (C.simulate impl).Computes J f ∧
    (C.simulate impl).depth ≤ max dA 1 * C.depth ∧
    ((C.simulate impl).size : ℝ) ≤ (C.size : ℝ) * ((B : ℝ) * (n : ℝ) ^ γ) ∧
    ((∀ i : Fin C.size, ¬ isBase (C.program.lines i).op →
        (impl (C.program.lines i).op).totalFanIn ≤ pA (σ.Arity (C.program.lines i).op)) →
      ((C.simulate impl).totalFanIn : ℝ) ≤
        ((C.totalFanIn : ℝ) + C.size) * ((B : ℝ) * (n : ℝ) ^ γ)) := by
  classical
  let B := max 1 (aA * 2 ^ max kA 1)
  let M : ℝ := (B : ℝ) * (n : ℝ) ^ γ
  have hγ_nonneg : 0 ≤ γ := le_trans (by positivity) hδk
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have hB1 : 1 ≤ B := le_max_left 1 _
    have hn_r : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hn1) hγ_nonneg
    dsimp only [M]
    cast_nlinarith
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM_ge1
  refine ⟨fun x => (congrFun (C.eval_simulate impl himpl_c) x).trans (hCc x),
    (C.depth_simulate_le impl).trans (C.depthWith_le_mul_depth fun i => by
      by_cases hb : isBase (C.program.lines i).op
      · exact (hbase _ hb).1.trans (le_max_right dA 1)
      · exact (hquery_d _ hb).trans (le_max_left dA 1)), ?_, ?_⟩
  · rw [Circuit.size_simulate, Program.cost_eq_sum, Nat.cast_sum]
    refine (sum_le_sum fun i _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    by_cases hb : isBase (C.program.lines i).op
    · exact (Nat.cast_le.2 (hbase _ hb).2.1).trans (by simpa only [Nat.cast_one] using hM_ge1)
    · exact (Nat.cast_le.2 (hquery i hb).1).trans
        (polyBound_rpow_le hkA hn1 hδ_pos hδk (hquery i hb).2)
  · intro hw
    rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum, Nat.cast_sum]
    refine (sum_le_sum (g := fun i => ((σ.Arity (C.program.lines i).op : ℝ) + 1) * M)
      fun i _ => ?_).trans_eq ?_
    · by_cases hb : isBase (C.program.lines i).op
      · exact ((Nat.cast_le.2 (hbase _ hb).2.2).trans (by linarith)).trans
          (le_mul_of_one_le_right (by positivity) hM_ge1)
      · exact ((Nat.cast_le.2 (hw i hb)).trans
          (polyBound_rpow_le hkA hn1 hδ_pos hδk (hquery i hb).2)).trans
          (le_mul_of_one_le_left hM_nonneg
            (by linarith [show (0 : ℝ) ≤ σ.Arity (C.program.lines i).op by positivity]))
    · rw [← sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Circuit.totalFanIn, Program.cost_eq_sum, Nat.cast_sum]

private theorem StronglyDownwardSelfReducible.exists_constDepth_of_bounds {τ : Signature}
    {I : Interpretation τ Bool} (φ : Boolean.signature.Hom τ)
    [φ.Preserves Boolean.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (dA : ℕ) (pA : ℕ → ℕ) (hpA : PolynomiallyBounded pA)
    (CA : ∀ n, Circuit τ n 1)
    (hCA_c : ∀ n, (CA n).Computes I (single (A.slice n)))
    (hCA_d : ∀ n, (CA n).depth ≤ dA)
    (hCA_sz : ∀ n, (CA n).size ≤ pA n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε ∧
      ((∀ q, (CA q).totalFanIn ≤ pA q) → (D.totalFanIn : ℝ) ≤ c * s n * (n : ℝ) ^ ε) := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := hsr
  obtain ⟨aA, kA, hkA⟩ := polynomiallyBounded_iff_le.1 hpA
  let k := max kA 1
  let δ := min ε₀ (ε / k)
  have hδ_pos : 0 < δ := lt_min hε₀ (div_pos hε (by positivity))
  have hδk : δ * (k : ℕ) ≤ ε := (le_div_iff₀ (by positivity : (0 : ℝ) < k)).1 (min_le_right _ _)
  obtain ⟨cR, hR⟩ := hred δ hδ_pos (min_le_left _ _)
  let impl : ∀ op : OracleOp, Circuit τ op.arity 1
    | .base op => (Circuit.oneGate (σ := Boolean.signature) op id).mapOp φ
    | .query q => CA q
  let B := max 1 (aA * 2 ^ k)
  refine ⟨max dA 1 * ⌈(a : ℝ) / δ⌉₊, 2 * cR * B, ?_⟩
  filter_upwards [hR, eventually_ge_atTop 1] with n ⟨_, C, hCc, hCd, hCsz, hCw, hCq⟩ hn1
  obtain ⟨hDc, hDd, hDsz, hDw⟩ := simulate_oracle_poly_bounds (J := I) C hCc impl
    (fun | .base op => fun y => funext fun o => by
            rw [Subsingleton.elim o 0]
            dsimp only [impl]
            rw [Circuit.eval_mapOp (I := Boolean.interpretation) (J := I)]
            simp only [Circuit.eval_oneGate, oracleInterpretation_base, id_eq, single_apply]
         | .query q => hCA_c q)
    (fun | .base _ => True | .query _ => False)
    (fun | .base op, _ => ⟨by simp [impl], by simp [impl], by simp [impl]⟩
         | .query _, h => h.elim)
    (fun | .base _, h => absurd trivial h | .query q, _ => hCA_d q)
    (fun i hi => by
      have hqi := Program.queryArityAtMost_iff.1 hCq i
      generalize (C.program.lines i).op = op at hi hqi
      cases op with
      | base _ => exact absurd trivial hi
      | query q => exact ⟨hCA_sz q, hqi⟩)
    hkA hn1 hδ_pos hδk
  have hCsz_r : (C.size : ℝ) ≤ (cR : ℝ) * s n := by exact_mod_cast hCsz
  have hCw_r : (C.totalFanIn : ℝ) ≤ (cR : ℝ) * s n := by exact_mod_cast hCw
  have hM_nonneg : (0 : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ ε := by positivity
  refine ⟨C.simulate impl, hDc, hDd.trans (Nat.mul_le_mul_left _ hCd), ?_, fun hCA_w => ?_⟩
  · have hstep := hDsz.trans (mul_le_mul_of_nonneg_right hCsz_r hM_nonneg)
    have : (0 : ℝ) ≤ (cR : ℝ) * s n * ((B : ℝ) * (n : ℝ) ^ ε) := by positivity
    dsimp only [B, k] at hstep this ⊢
    cast_linarith
  · have hstep := (hDw fun i hi => by
      generalize (C.program.lines i).op = op at hi
      cases op with
      | base _ => exact absurd trivial hi
      | query q => exact hCA_w q).trans
      (mul_le_mul_of_nonneg_right (add_le_add hCw_r hCsz_r) hM_nonneg)
    dsimp only [B, k] at hstep ⊢
    cast_linarith

/-- **Allender–Koucký upper-bound compression (wire and gate form)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: over any Boolean basis `I` extending
`Boolean.interpretation`, if `A` is strongly downward self-reducible with size envelope `s` and
`A ∈ ConstDepthWires I`, then for every `ε > 0` there exist constants `d` and `c` such that
eventually `A.slice n` is computed by a depth-`d` circuit with at most `c * s n * n ^ ε` gates and
at most `c * s n * n ^ ε` wires. -/
theorem StronglyDownwardSelfReducible.exists_constDepthWires_le {τ : Signature}
    {I : Interpretation τ Bool} (φ : Boolean.signature.Hom τ)
    [φ.Preserves Boolean.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (hA : A ∈ ConstDepthWires I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε ∧
      (D.totalFanIn : ℝ) ≤ c * s n * (n : ℝ) ^ ε := by
  obtain ⟨dA, pA, hpA, hCA⟩ := hA
  choose CA hCA_c hCA_d hCA_sz hCA_w using hCA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_of_bounds φ dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, hw⟩ => ⟨D, hc, hd, hsz, hw hCA_w⟩⟩

/-- **Allender–Koucký upper-bound compression (gate-size form)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: over any Boolean basis `I` extending
`Boolean.interpretation` (including canonical `TC0` and `ConstDepth Threshold.interpretation`), if
`A` is strongly downward self-reducible with size envelope `s` and `A ∈ ConstDepth I`, then for
every `ε > 0` there exist `d` and `c` such that eventually `A.slice n` has depth-`d` circuits with
at most `c * s n * n ^ ε` gates. -/
theorem StronglyDownwardSelfReducible.exists_constDepth_size_le {τ : Signature}
    {I : Interpretation τ Bool} (φ : Boolean.signature.Hom τ)
    [φ.Preserves Boolean.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (hA : A ∈ ConstDepth I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε := by
  obtain ⟨dA, pA, hpA, hCA⟩ := ConstDepth.mem_iff.1 hA
  choose CA hCA_c hCA_d hCA_sz using hCA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_of_bounds φ dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, _⟩ => ⟨D, hc, hd, hsz⟩⟩

private theorem contradiction_of_rpow_upper_lower {A : Language Bool} {τ : Signature}
    {I : Interpretation τ Bool} {ε : ℝ} (cost : ∀ {n}, Circuit τ n 1 → ℕ)
    {d c : ℕ} (hev : ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (cost D : ℝ) ≤ c * (id n : ℝ) * (n : ℝ) ^ ε)
    (hlb : ∃ᶠ n in atTop, ∀ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < cost D) : False := by
  obtain ⟨n, ⟨hn1, D, hDc, hDd, hDcst⟩, hgt⟩ :=
    (((eventually_ge_atTop 1).and hev).and_frequently hlb).exists
  have hlt := hgt D hDc hDd
  have hrpow : (c : ℝ) * (n : ℝ) * (n : ℝ) ^ ε = (c : ℝ) * (n : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add (Nat.cast_pos.2 hn1), Real.rpow_one, mul_assoc]
  dsimp only [id] at hDcst
  linarith

/-- Embedding the De Morgan basis into the threshold basis. -/
private def deMorganToThreshold : Boolean.signature.Hom Threshold.signature :=
  Threshold.ofUnbounded.comp Unbounded.deMorganToUnbounded

private instance : deMorganToThreshold.Preserves Boolean.interpretation Threshold.interpretation :=
  Signature.Hom.Preserves.comp (J := Unbounded.interpretation) inferInstance inferInstance

/-- **Contrapositive lower-bound amplification against `TC⁰` (gate form)**
[AllenderKoucky2010, Section 4, Corollary 17, p. 18]: if `A` is strongly downward self-reducible
with linear size and requires more than `c * n ^ (1 + ε)` gates in depth-`d` threshold circuits
infinitely often for a single `ε > 0` independent of `d` and `c`, then `A ∉ TC0`. Note that `TC0`
(`ConstDepth`) bounds gate count while allowing unbounded fan-in and wire multiplicity (`LT⁰`); see
`notMem_TC0Wires_of_totalFanIn_lower_bound` for polynomial wires. -/
theorem notMem_TC0_of_size_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.size) :
    A ∉ TC0 := by
  intro hA
  rw [TC0_eq_constDepth_threshold] at hA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_size_le deMorganToThreshold hA hε
  exact contradiction_of_rpow_upper_lower (fun D => D.size) hev (hlb d c)

/-- **Contrapositive lower-bound amplification against `TC0Wires` (wire form)**
[AllenderKoucky2010, Section 4, Corollary 17, p. 18]: if `A` is strongly downward self-reducible
with linear size and requires more than `c * n ^ (1 + ε)` wires in depth-`d` threshold circuits
infinitely often for a single `ε > 0` independent of `d` and `c`, then `A ∉ TC0Wires`. -/
theorem notMem_TC0Wires_of_totalFanIn_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    A ∉ TC0Wires := by
  intro hA
  rw [TC0Wires_eq_constDepthWires_threshold] at hA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepthWires_le deMorganToThreshold hA hε
  exact contradiction_of_rpow_upper_lower (fun D => D.totalFanIn)
    (hev.mono fun _ ⟨D, hc, hd, _, hw⟩ => ⟨D, hc, hd, hw⟩) (hlb d c)

/-- **Contrapositive lower-bound amplification against `ACC⁰` (wire form)**
[AllenderKoucky2010, Section 4, Corollary 17, p. 18]: if `A` is strongly downward self-reducible
with linear size and, for every modulus `q ≥ 2`, there is `ε > 0` (independent of `d` and `c`) such
that `A` requires more than `c * n ^ (1 + ε)` wires in depth-`d` `AC⁰[q]` circuits infinitely
often, then `A ∉ ACC0`. -/
theorem notMem_ACC0_of_totalFanIn_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id)
    (hlb : ∀ q ≥ 2, ∃ ε : ℝ, 0 < ε ∧ ∀ d c : ℕ, ∃ᶠ n in atTop,
      ∀ D : Circuit Unbounded.extSignature n 1,
        D.Computes (Unbounded.extInterpretation (modGate q)) (single (A.slice n)) →
          D.depth ≤ d → (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    A ∉ ACC0 := by
  intro hA
  obtain ⟨q, hq, hAq⟩ := mem_ACC0_iff.1 hA
  obtain ⟨ε, hε, hlbq⟩ := hlb q hq
  rw [AC0Mod_eq_constDepthWires q] at hAq
  have : (Unbounded.toExt.comp Unbounded.deMorganToUnbounded).Preserves
      Boolean.interpretation (Unbounded.extInterpretation (modGate q)) :=
    Signature.Hom.Preserves.comp (J := Unbounded.interpretation) inferInstance inferInstance
  obtain ⟨d, c, hev⟩ :=
    hsr.exists_constDepthWires_le (Unbounded.toExt.comp Unbounded.deMorganToUnbounded) hAq hε
  exact contradiction_of_rpow_upper_lower (fun D => D.totalFanIn)
    (hev.mono fun _ ⟨D, hc, hd, _, hw⟩ => ⟨D, hc, hd, hw⟩) (hlbq d c)

/-! ### Threshold-oracle downward self-reducibility -/

namespace Threshold

/-- Operations of a threshold oracle circuit [AllenderKoucky2010]: unweighted threshold and negation
gates (`Threshold.Op`) together with oracle gates of every arity. -/
inductive OracleOp where
  /-- A threshold or negation gate. -/
  | base (op : Threshold.Op)
  /-- An oracle gate of arity `q`. -/
  | query (q : ℕ)

/-- Arity of a threshold-oracle operation. -/
abbrev OracleOp.arity : OracleOp → ℕ
  | .base op => op.arity
  | .query q => q

/-- Arity of an oracle gate, and `0` on base threshold gates. -/
@[expose] def OracleOp.queryArity : OracleOp → ℕ
  | .base _ => 0
  | .query q => q

/-- The threshold basis augmented with oracle gates of every arity. -/
abbrev oracleSignature : Signature :=
  ⟨OracleOp, OracleOp.arity⟩

/-- Interpretation of threshold-oracle circuits with oracle language `A`. -/
@[expose] noncomputable def oracleInterpretation (A : Language Bool) :
    Interpretation oracleSignature Bool
  | .base op, x => Threshold.interpretation op x
  | .query q, x => A.slice q x

/-- **Threshold strong downward self-reducibility** [AllenderKoucky2010]: there is `ε₀ > 0` such
that for every `0 < ε ≤ ε₀`, some depth `d` and constant `c` give, eventually at every length `n`,
a depth-`d` threshold-oracle circuit for `A.slice n` with at most `c * n ^ (1 + ε)` gates and wires,
each oracle gate having arity at most `⌊(n : ℝ) ^ ε⌋₊` (allowing `O(n ^ (1 + ε))`-wire reductions
such as `MAJ` in [AllenderKoucky2010]). Every language satisfying
`StronglyDownwardSelfReducible A id` satisfies `Threshold.DownwardSelfReducible A`
(`of_stronglyDownwardSelfReducible`). -/
@[expose] def DownwardSelfReducible (A : Language Bool) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d ∧
      (C.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (C.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      ∀ i : Fin C.size, (C.program.lines i).op.queryArity ≤ ⌊(n : ℝ) ^ ε⌋₊

/-- Embedding pure De Morgan oracle circuits into threshold oracle circuits. -/
private def ofPureOracle : Boolean.oracleSignature.Hom oracleSignature where
  toFun
    | .base op => .base (deMorganToThreshold op)
    | .query q => .query q
  arity_eq op := by rcases op with ((_ | _) | _ | _ | _) | q <;> rfl

/-- Pure strong downward self-reducibility with linear size implies threshold downward
self-reducibility. -/
theorem DownwardSelfReducible.of_stronglyDownwardSelfReducible {A : Language Bool}
    (h : StronglyDownwardSelfReducible A id) : DownwardSelfReducible A := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε hε_le => ?_⟩
  obtain ⟨c, hc⟩ := hred ε hε hε_le
  have : ofPureOracle.Preserves (Boolean.oracleInterpretation A) (oracleInterpretation A) :=
    ⟨fun op x => by
      cases op with
      | base op =>
        exact Signature.Hom.Preserves.interpret_eq (φ := deMorganToThreshold)
          (I := Boolean.interpretation) (J := Threshold.interpretation) op x
      | query q => rfl⟩
  refine ⟨⌈(a : ℝ) / ε⌉₊, c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with n ⟨_, C, hCc, hCd, hCsz, hCw, hCq⟩ hn1
  have hrpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  refine ⟨C.mapOp ofPureOracle, hCc.mapOp, C.depth_mapOp.trans_le hCd, ?_, ?_, fun i => ?_⟩
  · rw [C.size_mapOp]
    exact (Nat.cast_le.2 hCsz).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg c))
  · rw [C.totalFanIn_mapOp]
    exact (Nat.cast_le.2 hCw).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg c))
  · change ((C.program.mapOp ofPureOracle).lines ⟨i.val, i.isLt⟩).op.queryArity ≤ ⌊(n : ℝ) ^ ε⌋₊
    rw [Program.lines_mapOp, Line.mapOp_op]
    have hqi := Program.queryArityAtMost_iff.1 hCq ⟨i.val, i.isLt⟩
    cases h : (C.program.lines ⟨i.val, i.isLt⟩).op with
    | base _ => exact Nat.zero_le _
    | query q =>
      rw [h] at hqi
      exact hqi

private theorem exists_of_downwardSelfReducible_bounds {A : Language Bool}
    (hsr : DownwardSelfReducible A) (dA : ℕ) (pA : ℕ → ℕ) (hpA : PolynomiallyBounded pA)
    (CA : ∀ n, Circuit Threshold.signature n 1)
    (hCA_c : ∀ n, (CA n).Computes Threshold.interpretation (single (A.slice n)))
    (hCA_d : ∀ n, (CA n).depth ≤ dA)
    (hCA_sz : ∀ n, (CA n).size ≤ pA n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      ((∀ q, (CA q).totalFanIn ≤ pA q) → (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε)) := by
  obtain ⟨ε₀, hε₀, hred⟩ := hsr
  obtain ⟨aA, kA, hkA⟩ := polynomiallyBounded_iff_le.1 hpA
  let k := max kA 1
  let δ := min ε₀ (ε / (k + 1))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min hε₀ (div_pos hε hk1_pos)
  have hδ_le_mul : δ * ((k : ℝ) + 1) ≤ ε := (le_div_iff₀ hk1_pos).1 (min_le_right _ _)
  obtain ⟨dR, cR, hR⟩ := hred δ hδ_pos (min_le_left _ _)
  let impl : ∀ op : OracleOp, Circuit Threshold.signature op.arity 1
    | .base op => Circuit.oneGate (σ := Threshold.signature) op id
    | .query q => CA q
  let B := max 1 (aA * 2 ^ k)
  refine ⟨max dA 1 * dR, 2 * cR * B, ?_⟩
  filter_upwards [hR, eventually_ge_atTop 1] with n ⟨C, hCc, hCd, hCsz, hCw, hCq⟩ hn1
  have hprod : (n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k) ≤ (n : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add (Nat.cast_pos.2 hn1)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hM_nonneg : (0 : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ (δ * k) := by positivity
  obtain ⟨hDc, hDd, hDsz, hDw⟩ := simulate_oracle_poly_bounds (J := Threshold.interpretation)
    C hCc impl
    (fun | .base _ => fun _ => funext fun o => Subsingleton.elim o 0 ▸ rfl
         | .query q => hCA_c q)
    (fun | .base _ => True | .query _ => False)
    (fun | .base op, _ => ⟨by simp [impl], by simp [impl], by simp [impl]⟩
         | .query _, h => h.elim)
    (fun | .base _, h => absurd trivial h | .query q, _ => hCA_d q)
    (fun i hi => by
      have hqi := hCq i
      generalize (C.program.lines i).op = op at hi hqi
      cases op with
      | base _ => exact absurd trivial hi
      | query q => exact ⟨hCA_sz q, hqi⟩)
    hkA hn1 hδ_pos le_rfl
  refine ⟨C.simulate impl, hDc, hDd.trans (Nat.mul_le_mul_left _ hCd), ?_, fun hCA_w => ?_⟩
  · have hstep : ((C.simulate impl).size : ℝ) ≤ (cR * B : ℝ) * (n : ℝ) ^ (1 + ε) := by
      have h1 : ((C.simulate impl).size : ℝ) ≤
          (cR * B : ℝ) * ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k)) := by
        have h0 := hDsz.trans (mul_le_mul_of_nonneg_right hCsz hM_nonneg)
        dsimp only [B, k] at h0 ⊢
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
    have : (0 : ℝ) ≤ (cR : ℝ) * B * (n : ℝ) ^ (1 + ε) := by positivity
    cast_linarith
  · have h1 : ((C.simulate impl).totalFanIn : ℝ) ≤
        ((2 * cR * B : ℕ) : ℝ) * ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k)) := by
      have h0 := (hDw fun i hi => by
        generalize (C.program.lines i).op = op at hi
        cases op with
        | base _ => exact absurd trivial hi
        | query q => exact hCA_w q).trans
        (mul_le_mul_of_nonneg_right (add_le_add hCw hCsz) hM_nonneg)
      dsimp only [B, k] at h0 ⊢
      cast_linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))

/-- **Threshold self-reducibility amplification (wire and gate form)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: if `A` admits a threshold downward
self-reduction and `A ∈ TC0Wires`, then for every `ε > 0` there exist constants `d` and `c` such
that eventually `A.slice n` is computed by a depth-`d` threshold circuit with at most
`c * n ^ (1 + ε)` gates and at most `c * n ^ (1 + ε)` wires. -/
theorem exists_totalFanIn_le_of_downwardSelfReducible {A : Language Bool}
    (hsr : DownwardSelfReducible A) (hA : A ∈ TC0Wires) {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  rw [TC0Wires_eq_constDepthWires_threshold] at hA
  obtain ⟨dA, pA, hpA, hCA⟩ := hA
  choose CA hCA_c hCA_d hCA_sz hCA_w using hCA
  obtain ⟨d, c, hev⟩ :=
    exists_of_downwardSelfReducible_bounds hsr dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, hw⟩ => ⟨D, hc, hd, hsz, hw hCA_w⟩⟩

/-- **Threshold self-reducibility amplification (gate form for `TC0`)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: if `A` admits a threshold downward
self-reduction and `A ∈ TC0`, then for every `ε > 0` there exist constants `d` and `c` such that
eventually `A.slice n` is computed by a depth-`d` threshold circuit with at most `c * n ^ (1 + ε)`
gates. Note that `TC0` bounds gate count with unbounded fan-in and wire multiplicity (`LT⁰`); see
`exists_totalFanIn_le_of_downwardSelfReducible` for polynomial wires (`TC0Wires`). -/
theorem exists_size_le_of_downwardSelfReducible {A : Language Bool}
    (hsr : DownwardSelfReducible A) (hA : A ∈ TC0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  rw [TC0_eq_constDepth_threshold] at hA
  obtain ⟨dA, pA, hpA, hCA⟩ := ConstDepth.mem_iff.1 hA
  choose CA hCA_c hCA_d hCA_sz using hCA
  obtain ⟨d, c, hev⟩ :=
    exists_of_downwardSelfReducible_bounds hsr dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, _⟩ => ⟨D, hc, hd, hsz⟩⟩

end Threshold

end Cslib.Circuits.Boolean
