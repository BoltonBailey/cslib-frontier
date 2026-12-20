/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar-block and direction-run capacity of native weighted threshold programs

A native program gives a block decomposition by revealing its gate values in topological order.
The history is its existing gate evaluation, masked to the gates already processed. Each gate
with a nonzero effective coefficient on an original input has capacity cost four. Every other
gate has cost one, even when its output changes with earlier gate values. Repeated argument
wires are counted through their aggregated coefficients, so cancelling input weights do not
create an input-reading block.

More generally, when the gates are partitioned into `B` consecutive runs along single input
directions (`DirectionRuns`), for each fixed valuation of the gates in preceding runs, run `i`
with `rᵢ` input-reading gates has at most `2 ^ rᵢ` pieces as a function of its shared directional
projection (`piecesAtMost_evalFrom`), forming a one-dimensional block with at most `2 ^ rᵢ - 1`
changes and cost at most `4 · 2 ^ rᵢ`. This yields `2 ^ n < 16 * K ^ 2 * 2 ^ |inputGates|` (C2)
and the `B`-run bound `2 ^ n < 4 * K ^ 2 * 4 ^ B * 2 ^ |inputGates|` (C3), alongside the
multilevel threshold transition bound `2 ^ n < 4 * K ^ 2 * max 1 (4 * T)` (C2′).

The resulting capacity bounds apply to any fixed Boolean readout of the gate values. The
single-output circuit corollaries require that the output wire selects a gate: an original-input
wire is not part of this readout.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.weightedBlockDecomposition`: a real-weight
  scalar-activation program as gate-by-gate scalar blocks.
* `Cslib.Circuits.Boolean.WeightedThreshold.blockDecomposition`: a native program as scalar blocks.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalFrom`: gate evaluation with fixed overrides and
  parametric input contributions.
* `Cslib.Circuits.Boolean.WeightedThreshold.DirectionRuns`: a partition of the gates into
  consecutive runs along single input directions, with `DirectionRuns.size`, `gateRuns`,
  `singleRun`, and `DirectionRuns.toBlockDecomposition`.
* `Cslib.Circuits.Boolean.WeightedThreshold.multilevelDecomposition`: a multilevel threshold
  representation `F (∑ i, w i * (x i).toNat)` as a single scalar block.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.cost_weightedBlockDecomposition`,
  `Cslib.Circuits.Boolean.WeightedThreshold.cost_blockDecomposition`: exact gate-by-gate costs
  `∏ j ∈ active, max 1 (4 * T j)` and `4 ^ |inputGates|`.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_mul_four_pow_inputGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lt_two_mul_add_two_mul_inputGates`: the C1 bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.piecesAtMost_evalFrom`,
  `Cslib.Circuits.Boolean.WeightedThreshold.changesAtMost_evalFrom`: Lemma 2 (at most `2 ^ r`
  pieces and `2 ^ r - 1` changes for a directional run of `r` active gates with fixed prior gates).
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_direction`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lt_of_direction`: the C2 single-direction bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_runs`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lt_of_runs`: the C3 direction-run bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_multilevel`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_sub_lt_of_multilevel`: the C2′ multilevel
  threshold bounds.

## References

* [S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*, Threshold and its internal
  lemmas][Schlesinger2026Algebraic]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ}

/-- The capacity cost of `BlockKind.oneDim T` equals `max 1 (4 * T)`. -/
theorem cost_oneDim_eq_max (T : ℕ) : (BlockKind.oneDim T).cost = max 1 (4 * T) := by
  grind [BlockKind.cost]

/-- Revealing one more gate of a masked valuation: the values of `v` before `gate + 1`, with
later gates reading `false`, are those before `gate` updated at `gate` to `v gate`. -/
private theorem ite_val_lt_succ_eq_update (v : Fin g → Bool) (gate : Fin g) :
    (fun j : Fin g => if j.val < gate.val + 1 then v j else false) =
      Function.update (fun j => if j.val < gate.val then v j else false) gate (v gate) :=
  funext fun _ => by grind [Function.update, Fin.ext_iff]

private theorem masked_weighted_step {σ : Signature} (p : Program σ n g)
    (weight : ∀ op : σ.Op, Fin (σ.Arity op) → ℝ) (activate : σ.Op → ℝ → Bool)
    (active : Finset (Fin g)) (T : Fin g → ℕ)
    (hzero : ∀ j ∉ active, ∀ i, wireWeight (p.lines j) weight (.input i) = 0)
    (hT : ∀ j ∈ active, ChangesAtMost (activate (p.lines j).op) (T j)) (gate : Fin g) :
    (BlockKind.oneDim (if gate ∈ active then T gate else 0)).Step
      (fun x j => if j.val < gate.val then
        p.eval (weightedInterpretation weight activate) x j else false)
      (fun x j => if j.val < gate.val + 1 then
        p.eval (weightedInterpretation weight activate) x j else false) := by
  classical
  refine ⟨fun i => wireWeight (p.lines gate) weight (.input i),
    fun z t => Function.update z gate (activate (p.lines gate).op
      ((if gate ∈ active then t else 0) +
        ∑ j, wireWeight (p.lines gate) weight (.gate j) * (z j).toNat)),
    fun z => ?_, fun x => ?_⟩
  · split_ifs with hgate
    · exact ((hT gate hgate).comp_monotone (monotone_id.add_const _)).comp (Function.update z gate)
    · exact ChangesAtMost.const _
  · dsimp only
    rw [ite_val_lt_succ_eq_update]
    congr 1
    rw [eval_weighted_gate_eq_of_forall_lt p weight activate x gate
      (v := fun j => if j.val < gate.val then
        p.eval (weightedInterpretation weight activate) x j else false) fun _ hj => by simp [hj]]
    split_ifs with hgate
    · rfl
    · simp [hzero gate hgate]

/-- Revealing the gate evaluation of any real-weight scalar-activation program one gate at a time
gives a scalar block decomposition: gates in `active` use change bound `T j`, and every gate
outside `active` has zero aggregated input weights and change bound `0`. -/
noncomputable abbrev weightedBlockDecomposition {σ : Signature} (p : Program σ n g)
    (weight : ∀ op : σ.Op, Fin (σ.Arity op) → ℝ) (activate : σ.Op → ℝ → Bool)
    (readout : (Fin g → Bool) → Bool) (active : Finset (Fin g)) (T : Fin g → ℕ)
    (hzero : ∀ j ∉ active, ∀ i, wireWeight (p.lines j) weight (.input i) = 0)
    (hT : ∀ j ∈ active, ChangesAtMost (activate (p.lines j).op) (T j)) :
    BlockDecomposition (fun x => readout (p.eval (weightedInterpretation weight activate) x))
      (Fin g → Bool) where
  length := g
  kind := fun i => .oneDim (if h : i < g then if ⟨i, h⟩ ∈ active then T ⟨i, h⟩ else 0 else 0)
  history := fun i x j =>
    if j.val < i then p.eval (weightedInterpretation weight activate) x j else false
  output := readout
  history_zero := by simp
  step := fun i hi => by
    simpa only [dite_eq_left hi] using
      masked_weighted_step p weight activate active T hzero hT ⟨i, hi⟩
  output_history := fun x => by simp

/-- Each gate `j ∈ active` costs `max 1 (4 * T j)`, and every other gate costs `1`. -/
theorem cost_weightedBlockDecomposition {σ : Signature} (p : Program σ n g)
    (weight : ∀ op : σ.Op, Fin (σ.Arity op) → ℝ) (activate : σ.Op → ℝ → Bool)
    (readout : (Fin g → Bool) → Bool) (active : Finset (Fin g)) (T : Fin g → ℕ)
    (hzero : ∀ j ∉ active, ∀ i, wireWeight (p.lines j) weight (.input i) = 0)
    (hT : ∀ j ∈ active, ChangesAtMost (activate (p.lines j).op) (T j)) :
    (weightedBlockDecomposition p weight activate readout active T hzero hT).cost =
      ∏ j ∈ active, max 1 (4 * T j) := by
  classical
  simp only [BlockDecomposition.cost, ← Fin.prod_univ_eq_prod_range, dite_eq_left, Fin.isLt,
    cost_oneDim_eq_max, apply_ite (fun t => max 1 (4 * t)), mul_zero,
    Nat.max_eq_left (Nat.zero_le 1), Finset.prod_ite_mem, Finset.univ_inter]

/-- Revealing the existing gate evaluation one gate at a time gives a scalar block decomposition.
The output may be any fixed Boolean readout of the gate values. -/
noncomputable def blockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) :
    BlockDecomposition (fun x => readout (p.eval interpretation x)) (Fin g → Bool) :=
  weightedBlockDecomposition p Op.weight (fun op t => decide (op.threshold ≤ t)) readout
    (inputGates p) (fun _ => 1) (fun _ hj => inputWeight_eq_zero_of_not_mem p hj)
    fun _ _ => ChangesAtMost.decide_le _

/-- Every effective input-reading gate costs four, and every other gate costs one. -/
theorem cost_blockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) :
    (blockDecomposition p readout).cost = 4 ^ (inputGates p).card :=
  (cost_weightedBlockDecomposition p Op.weight _ readout (inputGates p) (fun _ => 1)
    (fun _ hj => inputWeight_eq_zero_of_not_mem p hj) fun _ _ => ChangesAtMost.decide_le _).trans
    (by simp)

/-- Reduction from a gate-output single-output circuit to a Boolean readout of its program. -/
private theorem circuit_readout {c : Circuit signature n 1} {f : Cslib.BooleanFunction n}
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    {P : Prop} (h : ∀ readout : (Fin c.size → Bool) → Bool,
      (∀ x, readout (c.program.eval interpretation x) = f x) → P) : P := by
  obtain ⟨gate, hgate⟩ := houtput
  exact h (· gate) (by simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes)

/-- **C1 capacity bound.** Any Boolean readout of a weighted program's gate values computing a
function whose two fibers are `K`-rectangle-free satisfies this input-reading-gate bound. -/
theorem two_pow_lt_mul_four_pow_inputGates (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ (inputGates p).card := by
  simpa only [cost_blockDecomposition] using (blockDecomposition p readout).two_pow_lt_mul_cost
    fun b => by simpa only [hreadout] using hf b

/-- The C1 bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_mul_four_pow_inputGates (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ (inputGates c.program).card :=
  circuit_readout houtput hcomputes fun r hr => two_pow_lt_mul_four_pow_inputGates c.program r hr hf

/-! ### Parametric gate evaluation and piece bounds (Lemma 2) -/

/-- The gate values when every gate in `fixed` takes the value given by `η`, and every other
gate `gate` receives the real input contribution `z gate` in place of its weighted input sum. -/
noncomputable def evalFrom (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (z : Fin g → ℝ) (gate : Fin g) : Bool :=
  if gate ∈ fixed then η gate else
    decide ((p.lines gate).op.threshold ≤ z gate +
      ∑ prior : Fin g, if _h : prior < gate then
        gateWeight p gate prior * (evalFrom p fixed η z prior).toNat else 0)
termination_by gate

/-- Overriding gates by their true values and feeding the other gates their true weighted input
sums recovers the ordinary evaluation, gate by gate. -/
theorem evalFrom_eq_eval (p : Program signature n g) {fixed : Finset (Fin g)} {η : Fin g → Bool}
    {z : Fin g → ℝ} {x : Fin n → Bool} (gate : Fin g)
    (hfix : ∀ prior ≤ gate, prior ∈ fixed → η prior = p.eval interpretation x prior)
    (hz : ∀ prior ≤ gate, prior ∉ fixed → z prior = ∑ i, inputWeight p prior i * (x i).toNat) :
    evalFrom p fixed η z gate = p.eval interpretation x gate := by
  fun_induction evalFrom p fixed η z gate with
  | case1 gate hgate => exact hfix gate le_rfl hgate
  | case2 gate hgate ih =>
    rw [eval_gate_eq, hz gate le_rfl hgate]
    congr 3
    refine sum_congr rfl fun prior _ => ?_
    split_ifs with hprior
    · rw [ih prior hprior (fun k hk => hfix k (hk.trans hprior.le))
        (fun k hk => hz k (hk.trans hprior.le))]
    · rw [gateWeight_eq_zero_of_le p gate prior (le_of_not_gt hprior), zero_mul]

/-- The values of the first `d` gates under `evalFrom`, as functions of the parameter `t`. -/
private noncomputable def prefixValues (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) (d : ℕ) (t : ℝ) : Fin g → Bool :=
  fun gate => if gate.val < d then evalFrom p fixed η (fun k => slope k * t) gate else false

open scoped Classical in
/-- The number of unfixed gates with a nonzero slope among the first `d` gates. -/
private noncomputable def activeCount (fixed : Finset (Fin g)) (slope : Fin g → ℝ) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun gate : Fin g => gate.val < d ∧ gate ∉ fixed ∧ slope gate ≠ 0).card

private theorem activeCount_succ (fixed : Finset (Fin g)) (slope : Fin g → ℝ) {d : ℕ}
    (j₀ : Fin g) (hj₀ : j₀.val = d) :
    activeCount fixed slope (d + 1) = activeCount fixed slope d +
      if j₀ ∉ fixed ∧ slope j₀ ≠ 0 then 1 else 0 := by
  classical
  simp only [activeCount, card_filter, ← add_sum_erase _ _ (mem_univ j₀), hj₀,
    Nat.lt_succ_self, true_and, lt_irrefl, false_and, ite_false, zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by grind [Fin.ext_iff]

private theorem evalFrom_next (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) {d : ℕ} (j₀ : Fin g) (hj₀ : j₀.val = d) (t : ℝ) :
    evalFrom p fixed η (fun k => slope k * t) j₀ =
      if j₀ ∈ fixed then η j₀ else
        decide ((p.lines j₀).op.threshold ≤ slope j₀ * t +
          ∑ k : Fin g, if k < j₀ then
            gateWeight p j₀ k * (prefixValues p fixed η slope d t k).toNat else 0) := by
  rw [evalFrom]
  simp only [dite_eq_ite]
  congr 4
  exact sum_congr rfl fun k _ => by split_ifs with hk <;> simp [prefixValues, ← hj₀, hk]

/-- Deciding a weaker proposition gives a larger bit. -/
private theorem toNat_decide_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (decide P).toNat ≤ (decide Q).toNat := by
  by_cases hP : P <;> simp [hP, h]

private theorem piecesAtMost_prefixValues (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) (d : ℕ) (hd : d ≤ g) :
    PiecesAtMost (prefixValues p fixed η slope d) (2 ^ activeCount fixed slope d) := by
  induction d with
  | zero =>
    exact ⟨fun _ => 0, monotone_const, fun _ => by positivity,
      fun _ _ _ => funext fun _ => by simp [prefixValues]⟩
  | succ d ih =>
    obtain ⟨π, mono, lt, fac⟩ := ih (Nat.le_of_succ_le hd)
    let j₀ : Fin g := ⟨d, hd⟩
    have hsucc (t : ℝ) : prefixValues p fixed η slope (d + 1) t =
        Function.update (prefixValues p fixed η slope d t) j₀
          (evalFrom p fixed η (fun m => slope m * t) j₀) :=
      ite_val_lt_succ_eq_update _ j₀
    have hnext := evalFrom_next p fixed η slope (d := d) j₀ rfl
    rw [activeCount_succ fixed slope (d := d) j₀ rfl]
    by_cases hact : j₀ ∉ fixed ∧ slope j₀ ≠ 0
    · rw [ite_eq_left hact]
      let b (t : ℝ) : ℕ :=
        (if 0 < slope j₀ then evalFrom p fixed η (fun k => slope k * t) j₀
          else !evalFrom p fixed η (fun k => slope k * t) j₀).toNat
      have hbmono (t t' : ℝ) (htt' : t ≤ t') (e : π t = π t') : b t ≤ b t' := by
        simp only [b, hnext, ite_eq_right hact.1, fac t t' e, ← decide_not, not_le]
        split_ifs <;> exact toNat_decide_le fun _ => by nlinarith
      refine ⟨fun t => 2 * π t + b t,
        fun t t' htt' => by grind [mono htt', hbmono t t' htt', Bool.toNat_le],
        fun t => by grind [pow_succ, lt t, Bool.toNat_le], fun t t' e => ?_⟩
      rw [hsucc t, hsucc t', fac t t' (by grind [Bool.toNat_le])]
      exact congrArg _ (by grind [Bool.toNat_le, Bool.toNat_eq_one])
    · rw [ite_eq_right hact, add_zero]
      refine ⟨π, mono, lt, fun t t' e => ?_⟩
      rw [hsucc t, hsucc t', hnext t, hnext t', fac t t' e]
      split_ifs with hfix
      · rfl
      · simp [show slope j₀ = 0 by tauto]

open scoped Classical in
/-- **Lemma 2 (pieces of a run).** If every gate outside `fixed` receives the input contribution
`slope gate * t`, and the gates in `fixed` are set by `η`, the gate values have at most `2 ^ r`
pieces as functions of `t`, where `r` counts the gates outside `fixed` with a nonzero slope. -/
theorem piecesAtMost_evalFrom (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) :
    PiecesAtMost (fun t => evalFrom p fixed η (fun gate => slope gate * t))
      (2 ^ (Finset.univ.filter fun gate => gate ∉ fixed ∧ slope gate ≠ 0).card) := by
  convert piecesAtMost_prefixValues p fixed η slope g le_rfl using 1
  · exact funext fun _ => funext fun _ => by simp [prefixValues]
  · exact congrArg (2 ^ ·) (congrArg card (ext fun _ => by simp))

open scoped Classical in
/-- **Lemma 2, change form.** The same run of gates changes at most `2 ^ r - 1` times. -/
theorem changesAtMost_evalFrom (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) :
    ChangesAtMost (fun t => evalFrom p fixed η (fun gate => slope gate * t))
      (2 ^ (Finset.univ.filter fun gate => gate ∉ fixed ∧ slope gate ≠ 0).card - 1) :=
  (piecesAtMost_evalFrom p fixed η slope).changesAtMost

/-! ### Direction runs and block decompositions -/

/-- A split of the gates into `B` consecutive runs, numbered by the monotone map `run`, such
that every gate of run `i` reads the inputs along the direction `dir i`: its input weight
vector is a real multiple of `dir i`. A gate that reads no input fits every direction. -/
structure DirectionRuns (p : Program signature n g) (B : ℕ) where
  /-- The run of each gate. -/
  run : Fin g → ℕ
  /-- Runs are consecutive in the gate order. -/
  monotone : Monotone run
  /-- There are at most `B` runs. -/
  run_lt : ∀ gate, run gate < B
  /-- The direction of each run. -/
  dir : ℕ → Fin n → ℝ
  /-- Every gate reads the inputs along the direction of its run. -/
  along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • dir (run gate)

open scoped Classical in
/-- The number of input-reading gates in run `i`. -/
noncomputable def DirectionRuns.size {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) (i : ℕ) : ℕ :=
  ((inputGates p).filter fun gate => R.run gate = i).card

/-- The sizes `R.size i` of the runs partition the input-reading gates of `p`. -/
theorem DirectionRuns.sum_size {p : Program signature n g} {B : ℕ} (R : DirectionRuns p B) :
    ∑ i ∈ Finset.range B, R.size i = (inputGates p).card :=
  open scoped Classical in
  (Finset.card_eq_sum_card_fiberwise fun gate _ => Finset.mem_range.mpr (R.run_lt gate)).symm

/-- The split of the gates into single-gate runs, each along its own input weight vector. -/
def gateRuns (p : Program signature n g) : DirectionRuns p g where
  run gate := gate.val
  monotone := fun _ _ h => h
  run_lt gate := gate.isLt
  dir i := if h : i < g then inputWeight p ⟨i, h⟩ else 0
  along gate := ⟨1, by simp⟩

/-- The single run of a program whose input weight vectors are all multiples of `w`. -/
def singleRun (p : Program signature n g) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • w) : DirectionRuns p 1 where
  run _ := 0
  monotone := monotone_const
  run_lt _ := Nat.one_pos
  dir _ := w
  along := along

/-- The slope of a gate of run `i` along the direction of the run, and zero elsewhere. -/
private noncomputable def DirectionRuns.slope {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) (i : ℕ) (gate : Fin g) : ℝ :=
  open scoped Classical in
  if R.run gate = i ∧ gate ∈ inputGates p then (R.along gate).choose else 0

private theorem DirectionRuns.weightedSum_eq {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) {i : ℕ} {gate : Fin g} (hgate : R.run gate = i) (x : Fin n → Bool) :
    (∑ input, inputWeight p gate input * (x input).toNat) =
      R.slope i gate * ∑ input, R.dir i input * (x input).toNat := by
  classical
  by_cases hm : gate ∈ inputGates p
  · subst hgate
    rw [(R.along gate).choose_spec]
    simp only [DirectionRuns.slope, hm, and_self, ite_true, Finset.mul_sum, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  · simp [DirectionRuns.slope, hm, inputWeight_eq_zero_of_not_mem p hm]

private theorem DirectionRuns.toBlockDecomposition_step (p : Program signature n g) {B : ℕ}
    (R : DirectionRuns p B) (i : ℕ) :
    BlockKind.Step (.oneDim (2 ^ R.size i - 1))
      (fun x gate => if R.run gate < i then p.eval interpretation x gate else false)
      (fun x gate => if R.run gate < i + 1 then p.eval interpretation x gate else false) := by
  classical
  let fixed : Finset (Fin g) := Finset.univ.filter fun gate => R.run gate < i
  refine ⟨R.dir i, fun η t gate => if R.run gate < i + 1 then
    evalFrom p fixed η (fun k => R.slope i k * t) gate else false, fun η => ?_, fun x => ?_⟩
  · refine (((piecesAtMost_evalFrom p fixed η (R.slope i)).comp
        (fun v gate => if R.run gate < i + 1 then v gate else false)).mono
      (Nat.pow_le_pow_right Nat.two_pos (Finset.card_le_card fun gate hg => ?_))).changesAtMost
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DirectionRuns.slope,
      ne_eq, ite_eq_right_iff, Classical.not_imp] at hg ⊢
    exact ⟨hg.2.1.2, hg.2.1.1⟩
  · funext gate
    dsimp only
    split_ifs with hgate
    · exact (evalFrom_eq_eval p gate
        (fun _ _ hpf => by simp [(mem_filter.mp hpf).2])
        (fun prior hle hpf => (R.weightedSum_eq (by
          have := R.monotone hle
          simp only [fixed, mem_filter, mem_univ, true_and] at hpf
          omega) x).symm)).symm
    · rfl

/-- The block decomposition of a program along a split into direction runs: the history after
`i` blocks holds the values of the gates of the first `i` runs, and the output applies `readout`
to the complete gate valuation. -/
noncomputable def DirectionRuns.toBlockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {B : ℕ} (R : DirectionRuns p B) :
    BlockDecomposition (fun x => readout (p.eval interpretation x)) (Fin g → Bool) where
  length := B
  kind i := .oneDim (2 ^ R.size i - 1)
  history i x := fun gate => if R.run gate < i then p.eval interpretation x gate else false
  output := readout
  history_zero x y := by
    funext gate
    simp
  step i _ := by exact R.toBlockDecomposition_step p i
  output_history x := by
    congr 1
    funext gate
    simp [R.run_lt gate]

/-! ### Capacity and logarithmic corollaries (C1, C2, C3, C2′) -/

private theorem cost_oneDim_le_four_pow (r : ℕ) : (BlockKind.oneDim (2 ^ r - 1)).cost ≤ 4 ^ r := by
  rcases r with _ | _ | r <;> simp only [cost_oneDim_eq_max]
  · norm_num
  · norm_num
  · have h1 : 2 ^ (r + 1 + 1) ≤ 4 ^ (r + 1) :=
      (Nat.pow_le_pow_right Nat.two_pos (show r + 1 + 1 ≤ 2 * (r + 1) by omega)).trans_eq
        (by simp only [pow_mul]; norm_num)
    have h2 : 1 ≤ 4 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ' 4 (r + 1)]
    omega

private theorem cost_oneDim_le_four_mul (r : ℕ) :
    (BlockKind.oneDim (2 ^ r - 1)).cost ≤ 4 * 2 ^ r := by
  grind [cost_oneDim_eq_max, Nat.one_le_two_pow]

/-- The product of the one-dimensional block costs over all runs is at most
`4 ^ (inputGates p).card`. -/
theorem DirectionRuns.prod_cost_le_four_pow {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) :
    ∏ i ∈ Finset.range B, (BlockKind.oneDim (2 ^ R.size i - 1)).cost ≤
      4 ^ (inputGates p).card :=
  (Finset.prod_le_prod fun _ _ => cost_oneDim_le_four_pow _).trans_eq <| by
    rw [Finset.prod_pow_eq_pow_sum, R.sum_size]

private theorem DirectionRuns.prod_cost_le_four_pow_mul {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) :
    ∏ i ∈ Finset.range B, (BlockKind.oneDim (2 ^ R.size i - 1)).cost ≤
      4 ^ B * 2 ^ (inputGates p).card :=
  (Finset.prod_le_prod fun _ _ => cost_oneDim_le_four_mul _).trans_eq <| by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, R.sum_size]

/-- Binary logarithms of a capacity bound with `K ≤ 2 ^ k` and `X ≤ 2 ^ e`. -/
private theorem lt_of_two_pow_lt_mul {n k K X e : ℕ} (hK : K ≤ 2 ^ k) (hX : X ≤ 2 ^ e)
    (h : 2 ^ n < 4 * K ^ 2 * X) : n < 2 * k + 2 + e := by
  refine (Nat.pow_lt_pow_iff_right one_lt_two).mp (h.trans_le ?_)
  calc 4 * K ^ 2 * X ≤ 4 * (2 ^ k) ^ 2 * 2 ^ e := by gcongr
    _ = 2 ^ (2 * k + 2 + e) := by simp only [pow_add, ← pow_mul, mul_comm k 2]; ring

/-- **C1, logarithmic form.** With `K ≤ 2 ^ k`, every threshold program computing `f` has
`n < 2 * k + 2 + 2 * |inputGates p|`. -/
theorem lt_two_mul_add_two_mul_inputGates (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hK : K ≤ 2 ^ k) (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * (inputGates p).card :=
  lt_of_two_pow_lt_mul hK (by simp only [pow_mul]; norm_num)
    (two_pow_lt_mul_four_pow_inputGates p readout hreadout hf)

/-- The logarithmic C1 bound for a single-output circuit whose output selects a gate. -/
theorem circuit_lt_two_mul_add_two_mul_inputGates (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hK : K ≤ 2 ^ k) (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * (inputGates c.program).card :=
  lt_of_two_pow_lt_mul hK (by simp only [pow_mul]; norm_num)
    (circuit_two_pow_lt_mul_four_pow_inputGates c houtput hcomputes hf)

/-- **C3: direction runs.** If the gates of a threshold program computing `f` split into `B`
consecutive runs along single directions, then `2 ^ n < 4 * K ^ 2 * 4 ^ B * 2 ^ |inputGates p|`. -/
theorem two_pow_lt_of_runs (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {B : ℕ} (R : DirectionRuns p B)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ B * 2 ^ (inputGates p).card :=
  (((R.toBlockDecomposition p readout).two_pow_lt_mul_cost
    fun b => by simpa only [hreadout] using hf b).trans_le
    (Nat.mul_le_mul_left _ R.prod_cost_le_four_pow_mul)).trans_eq (by ring)

/-- **C3, logarithmic form.** With `K ≤ 2 ^ k` and `B` direction runs,
`n < 2 * k + 2 + 2 * B + |inputGates p|`. -/
theorem lt_of_runs (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {B : ℕ} (R : DirectionRuns p B)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * B + (inputGates p).card := by
  have := lt_of_two_pow_lt_mul hK (X := 4 ^ B * 2 ^ (inputGates p).card)
    (e := 2 * B + (inputGates p).card) (by simp only [pow_add, pow_mul]; norm_num)
    ((two_pow_lt_of_runs p readout R hreadout hf).trans_eq (by ring))
  omega

/-- The C3 direction-run bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_of_runs (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {B : ℕ} (R : DirectionRuns c.program B)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ B * 2 ^ (inputGates c.program).card :=
  circuit_readout houtput hcomputes fun r hr => two_pow_lt_of_runs c.program r R hr hf

/-- The logarithmic C3 direction-run bound for a single-output circuit whose output selects a
gate. -/
theorem circuit_lt_of_runs (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {B : ℕ} (R : DirectionRuns c.program B)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * B + (inputGates c.program).card :=
  circuit_readout houtput hcomputes fun r hr => lt_of_runs c.program r R hK hr hf

/-- **C2: one direction.** If every input weight vector of a threshold program computing `f` is a
real multiple of one vector `w`, then `2 ^ n < 16 * K ^ 2 * 2 ^ |inputGates p|`. -/
theorem two_pow_lt_of_direction (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • w)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 16 * K ^ 2 * 2 ^ (inputGates p).card :=
  (two_pow_lt_of_runs p readout (singleRun p w along) hreadout hf).trans_eq (by ring)

/-- **C2, logarithmic form.** With `K ≤ 2 ^ k`, a threshold program computing `f` whose input
weight vectors are all multiples of one vector has `n < 2 * k + 4 + |inputGates p|`. -/
theorem lt_of_direction (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • w)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 4 + (inputGates p).card := by
  have := lt_of_runs p readout (singleRun p w along) hK hreadout hf
  omega

/-- The C2 single-direction bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_of_direction (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ a : ℝ, inputWeight c.program gate = a • w)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 16 * K ^ 2 * 2 ^ (inputGates c.program).card :=
  circuit_readout houtput hcomputes fun r hr => two_pow_lt_of_direction c.program r w along hr hf

/-- The logarithmic C2 single-direction bound for a single-output circuit whose output selects a
gate. -/
theorem circuit_lt_of_direction (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ a : ℝ, inputWeight c.program gate = a • w)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 4 + (inputGates c.program).card :=
  circuit_readout houtput hcomputes fun r hr => lt_of_direction c.program r w along hK hr hf

/-- The one-block decomposition of a multilevel threshold function `F (∑ i, w i * (x i).toNat)`. -/
def multilevelDecomposition {f : Cslib.BooleanFunction n} (w : Fin n → ℝ) (F : ℝ → Bool) {T : ℕ}
    (hF : ChangesAtMost F T) (hfF : ∀ x, f x = F (∑ i, w i * (x i).toNat)) :
    BlockDecomposition f Bool where
  length := 1
  kind _ := .oneDim T
  history i x := if i = 0 then false else F (∑ j, w j * (x j).toNat)
  output := id
  history_zero _ _ := rfl
  step _ _ := ⟨w, fun _ t => F t, fun _ => hF, fun x => by simp⟩
  output_history x := by simp [hfF x]

/-- **C2′: multilevel threshold representations.** If `f x = F (∑ i, w i * (x i).toNat)` for a
function `F` changing at most `T` times, then `2 ^ n < 4 * K ^ 2 * max 1 (4 * T)`. -/
theorem two_pow_lt_of_multilevel {f : Cslib.BooleanFunction n} {K : ℕ}
    (w : Fin n → ℝ) (F : ℝ → Bool) {T : ℕ} (hF : ChangesAtMost F T)
    (hfF : ∀ x, f x = F (∑ i, w i * (x i).toNat))
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * max 1 (4 * T) := by
  simpa [BlockDecomposition.cost, multilevelDecomposition, cost_oneDim_eq_max] using
    (multilevelDecomposition w F hF hfF).two_pow_lt_mul_cost hf

/-- **C2′, logarithmic form.** With `K ≤ 2 ^ k` and `2 * k + 4 ≤ n`, a multilevel threshold
representation `f x = F (∑ i, w i * (x i).toNat)` needs more than `2 ^ (n - (2 * k + 4))`
transitions. -/
theorem two_pow_sub_lt_of_multilevel {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hK : K ≤ 2 ^ k) (w : Fin n → ℝ) (F : ℝ → Bool) {T : ℕ} (hF : ChangesAtMost F T)
    (hfF : ∀ x, f x = F (∑ i, w i * (x i).toNat))
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) (hn : 2 * k + 4 ≤ n) :
    2 ^ (n - (2 * k + 4)) < T := by
  by_contra hT
  have hpow : 2 ^ (n - (2 * k + 2)) = 4 * 2 ^ (n - (2 * k + 4)) := by
    rw [show n - (2 * k + 2) = (n - (2 * k + 4)) + 2 by omega, pow_add]
    ring
  have := lt_of_two_pow_lt_mul hK (e := n - (2 * k + 2)) (max_le Nat.one_le_two_pow (by omega))
    (two_pow_lt_of_multilevel w F hF hfF hf)
  omega

end Cslib.Circuits.Boolean.WeightedThreshold
