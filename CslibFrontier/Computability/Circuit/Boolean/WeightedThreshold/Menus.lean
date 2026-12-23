/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.CapacityCircuit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval

/-!
# Direction-menu capacity bounds for weighted threshold circuits

Partition the input-reading gates of a weighted threshold program into `d` directions (`dir : Fin g
→ Fin d`), so that each input-reading gate `gate` has input weight vector
`scale gate • w (dir gate)`. Unlike `DirectionRuns`, gates of different directions may be
arbitrarily interleaved in the topological order.

For each gate, its syntactic *bias menu* (`biasMenu p gate`) is the finite set of all internal sums
`∑ j, gateWeight p gate j * (u j).toNat` over Boolean valuations `u : Fin g → Bool`. Precomputing
the comparison table `(gate, β) ↦ decide (threshold ≤ scale gate * (w a · x) + β)` for all
input-reading gates in direction `a` and all `β ∈ biasMenu p gate` costs a single one-dimensional
scalar block with at most `T_a = ∑_{gate ∈ directionGates p dir a} |biasMenu p gate|` changes
(`changesAtMost_trueMenuTable`). Once the table for direction `a` is precomputed, every gate in
direction `a` becomes a zero-change (`oneDim 0`) lookup from its predecessor gate values.

Choosing for each direction `a` the cheaper of precomputing its menu table (`max 1 (4 * T_a)`) or
evaluating its `q_a` gates individually (`4 ^ q_a`) yields the direction-menu lower bound
(`two_pow_lt_of_directionMenus`, Theorem 7.3 of [*Threshold Circuits as Decision Trees and
Finite-State Programs*][ThresholdCircuitRepresentations2026]), together with its corollaries for
bounded internal fan-in (`two_pow_lt_of_directionMenus_fanIn`, Corollary 7.4) and bounded integer
internal weights (`two_pow_lt_of_directionMenus_intWeight`, `two_pow_lt_of_direction_intWeight`).

Replacing each syntactic bias by the actual Boolean cut it induces on an input domain `S` and
retaining only distinct nonconstant cuts gives the original `realizedCuts` table. Its answers
reconstruct every gate evaluation on `S` (`eval_eq_of_realizedCuts`), its cardinality never exceeds
the syntactic menu sum (`card_realizedCuts_le`), and precomputing only the realized cuts per
direction yields a strictly tighter capacity lower bound (`two_pow_lt_of_realizedCuts`) from which
`two_pow_lt_of_directionMenus` follows directly.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.gateSupport`: earlier gates with nonzero internal weight
  into a gate.
* `Cslib.Circuits.Boolean.WeightedThreshold.biasMenu`: syntactic menu of attainable internal bias
  offsets at a gate.
* `Cslib.Circuits.Boolean.WeightedThreshold.realizedCuts`: distinct nonconstant cuts on an input
  domain `S` obtained by freezing predecessors of gates in `G` at realized evaluations on `S`.
* `Cslib.Circuits.Boolean.WeightedThreshold.directionGates`: input-reading gates assigned to a
  direction `a : Fin d`.
* `Cslib.Circuits.Boolean.WeightedThreshold.directionMenuSum`: sum of bias-menu cardinalities over
  `directionGates p dir a`.
* `Cslib.Circuits.Boolean.WeightedThreshold.MenuTable`,
  `Cslib.Circuits.Boolean.WeightedThreshold.trueMenuTable`,
  `Cslib.Circuits.Boolean.WeightedThreshold.menuHistory`: precomputed bias-menu threshold tables and
  intermediate block histories.
* `Cslib.Circuits.Boolean.WeightedThreshold.menuBlockDecomposition`: the `(d + g)`-block
  decomposition precomputing menu tables for a chosen subset of directions.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.card_realizedCuts_le`: realized nonconstant cuts never
  outnumber the syntactic bias-menu sum.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_eq_of_realizedCuts`: answers to the realized
  nonconstant cuts on `S` determine every gate evaluation on `S`.
* `Cslib.Circuits.Boolean.WeightedThreshold.cost_menuBlockDecomposition`: capacity cost factors
  across directions.
* `Cslib.Circuits.Boolean.WeightedThreshold.card_biasMenu_le_two_pow_gateSupport`: bounded internal
  fan-in `k` bounds `|biasMenu p gate|` by `2 ^ k`.
* `Cslib.Circuits.Boolean.WeightedThreshold.card_biasMenu_le_one_add_sum_natAbs`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_biasMenu_le_one_add_mul`: integer internal weights
  of magnitude at most `W` bound `|biasMenu p gate|` by `1 + gate * W`.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_realizedCuts`: direction-cut capacity
  bound charging only distinct nonconstant realized cuts per direction (original).
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_directionMenus`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_directionMenus`: Theorem 7.3
  (direction-menu capacity bound).
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_directionMenus_fanIn`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_directionMenus_fanIn`:
  Corollary 7.4 (bounded internal fan-in).
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_directionMenus_intWeight`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_directionMenus_intWeight`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_direction_intWeight`: bounded integer
  internal weights.

## References

* [*Threshold Circuits as Decision Trees and Finite-State Programs*, Section 7.2]
  [ThresholdCircuitRepresentations2026]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g d : ℕ}

/-! ### Internal gate support and syntactic bias menus -/

/-- Earlier gates with a nonzero aggregated internal weight into `gate`. -/
noncomputable def gateSupport (p : Program signature n g) (gate : Fin g) : Finset (Fin g) :=
  open scoped Classical in
  univ.filter fun prior => gateWeight p gate prior ≠ 0

/-- A gate `prior` belongs to `gateSupport p gate` if and only if `gateWeight p gate prior ≠ 0`. -/
@[simp]
theorem mem_gateSupport (p : Program signature n g) (gate prior : Fin g) :
    prior ∈ gateSupport p gate ↔ gateWeight p gate prior ≠ 0 := by
  classical
  simp [gateSupport]

/-- Every gate in `gateSupport p gate` precedes `gate` in the topological order. -/
theorem gateSupport_subset_Iio (p : Program signature n g) (gate : Fin g) :
    ∀ prior ∈ gateSupport p gate, prior < gate := fun prior h =>
  lt_of_not_ge fun hle =>
    (mem_gateSupport p gate prior).mp h (gateWeight_eq_zero_of_le p gate prior hle)

/-- The syntactic menu of all possible internal gate biases at `gate` over Boolean valuations of
internal gates. -/
noncomputable def biasMenu (p : Program signature n g) (gate : Fin g) : Finset ℝ :=
  open scoped Classical in
  univ.image fun u : Fin g → Bool => ∑ j, gateWeight p gate j * (u j).toNat

/-- The internal gate sum of `gate` under any Boolean valuation `u` belongs to
`biasMenu p gate`. -/
theorem gateBias_mem_biasMenu (p : Program signature n g) (gate : Fin g) (u : Fin g → Bool) :
    (∑ j, gateWeight p gate j * (u j).toNat) ∈ biasMenu p gate :=
  open scoped Classical in mem_image_of_mem _ (mem_univ u)

/-- All distinct nonconstant tests on `S` obtained by freezing the predecessors of a gate in `G`
at an evaluation on `S`. Taking the image in the function space merges equal cuts even if their
gates, scales or biases differ. -/
noncomputable def realizedCuts (p : Program signature n g) (G : Finset (Fin g))
    (S : Finset (Fin n → Bool)) : Finset (S → Bool) :=
  open scoped Classical in
  (G.biUnion fun gate => S.image fun x (y : S) =>
    decide ((p.lines gate).op.threshold ≤
      (∑ i, inputWeight p gate i * (y.val i).toNat) +
      ∑ j, gateWeight p gate j * (p.eval interpretation x j).toNat)).filter
    fun q => ∃ x y, q x ≠ q y

/-- Replacing each syntactic bias by the nonconstant cut it induces on `S` never increases the
total menu size across `G`. -/
theorem card_realizedCuts_le (p : Program signature n g) (G : Finset (Fin g))
    (S : Finset (Fin n → Bool)) :
    (realizedCuts p G S).card ≤ ∑ gate ∈ G, (biasMenu p gate).card := by
  classical
  refine (card_filter_le _ _).trans (card_biUnion_le.trans (sum_le_sum fun gate _ => ?_))
  refine (card_le_card (image_subset_iff.mpr fun x _ =>
    mem_image_of_mem (f := fun β (y : S) => decide ((p.lines gate).op.threshold ≤
      (∑ i, inputWeight p gate i * (y.val i).toNat) + β))
      (gateBias_mem_biasMenu p gate (p.eval interpretation x)))).trans card_image_le

/-- Answers to the realized nonconstant cuts on `S` determine the entire gate evaluation on `S`,
even when gates with different directions and input-free gates are interleaved. -/
theorem eval_eq_of_realizedCuts (p : Program signature n g) {S : Finset (Fin n → Bool)}
    {x y : S} (h : ∀ q ∈ realizedCuts p (inputGates p) S, q x = q y) :
    p.eval interpretation x.val = p.eval interpretation y.val := by
  classical
  funext gate
  induction gate using Fin.strong_induction_on with
  | ind gate ih =>
    rw [eval_gate_eq p x.val gate, eval_gate_eq_of_forall_lt p y.val gate
      (v := p.eval interpretation x.val) fun j hj => (ih j hj).symm]
    by_cases hg : gate ∈ inputGates p
    · by_contra hne
      exact hne (h _ (mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨gate, hg, mem_image.mpr ⟨x.val, x.property, rfl⟩⟩, x, y, hne⟩))
    · simp only [inputWeight_eq_zero_of_not_mem p hg, zero_mul, sum_const_zero]

/-- The syntactic bias menu `biasMenu p gate` is nonempty. -/
theorem card_biasMenu_pos (p : Program signature n g) (gate : Fin g) :
    0 < (biasMenu p gate).card :=
  open scoped Classical in card_pos.mpr ⟨_, gateBias_mem_biasMenu p gate fun _ => false⟩

/-- If `gate` reads at most `k` earlier gates with nonzero weight, its bias menu has size at most
`2 ^ k`. -/
theorem card_biasMenu_le_two_pow_gateSupport (p : Program signature n g) (gate : Fin g) :
    (biasMenu p gate).card ≤ 2 ^ (gateSupport p gate).card := by
  classical
  refine (card_le_card (s := biasMenu p gate)
    (t := univ.image fun v : gateSupport p gate → Bool =>
      ∑ j : gateSupport p gate, gateWeight p gate j.val * (v j).toNat) fun β hβ => ?_).trans
    (card_image_le.trans_eq (by simp only [card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]))
  obtain ⟨u, -, rfl⟩ := mem_image.mp hβ
  refine mem_image.mpr ⟨fun j => u j.val, mem_univ _, ?_⟩
  rw [sum_coe_sort (gateSupport p gate) fun j => gateWeight p gate j * (u j).toNat]
  exact sum_subset (subset_univ _) fun j _ hj => by
    simp [not_not.mp ((mem_gateSupport p gate j).not.mp hj)]

/-- Integer internal weights `w` bound the bias menu of `gate` by `1 + ∑ j, |w j|`. -/
theorem card_biasMenu_le_one_add_sum_natAbs (p : Program signature n g) (gate : Fin g)
    (w : Fin g → ℤ) (hw : ∀ j, gateWeight p gate j = w j) :
    (biasMenu p gate).card ≤ 1 + ∑ j, (w j).natAbs := by
  classical
  let lo : ℤ := ∑ j, min 0 (w j)
  let hi : ℤ := ∑ j, max 0 (w j)
  have hsub : biasMenu p gate ⊆ (Icc lo hi).image (Int.cast : ℤ → ℝ) := fun β hβ => by
    obtain ⟨u, -, rfl⟩ := mem_image.mp hβ
    exact mem_image.mpr ⟨∑ j, w j * (u j).toNat, mem_Icc.mpr
      ⟨sum_le_sum fun j _ => by cases u j <;> simp,
       sum_le_sum fun j _ => by cases u j <;> simp⟩,
      by simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hw]⟩
  refine ((card_le_card hsub).trans card_image_le).trans_eq ?_
  rw [Int.card_Icc]
  have hdiff : hi - lo = ((∑ j, (w j).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by omega
  omega

/-- Integer internal weights of magnitude at most `W` on earlier gates bound `|biasMenu p gate|` by
`1 + gate.val * W`. -/
theorem card_biasMenu_le_one_add_mul (p : Program signature n g) (gate : Fin g) (W : ℕ)
    (w : Fin g → ℤ) (hw : ∀ j, gateWeight p gate j = w j)
    (hW : ∀ j < gate, (w j).natAbs ≤ W) :
    (biasMenu p gate).card ≤ 1 + gate.val * W := by
  let w' (j : Fin g) : ℤ := if j < gate then w j else 0
  have hw' (j : Fin g) : gateWeight p gate j = w' j := by
    dsimp only [w']
    split_ifs with hj
    · exact hw j
    · simpa using gateWeight_eq_zero_of_le p gate j (not_lt.mp hj)
  refine (card_biasMenu_le_one_add_sum_natAbs p gate w' hw').trans (Nat.add_le_add_left ?_ 1)
  have hle : ∑ j : Fin g, (w' j).natAbs ≤ ∑ _j ∈ Iio gate, W := by
    rw [← sum_subset (subset_univ (Iio gate)) fun j _ hj => by simp [w', mem_Iio.not.mp hj]]
    exact sum_le_sum fun j hj => by simpa [w', mem_Iio.mp hj] using hW j (mem_Iio.mp hj)
  simpa using hle

/-! ### Direction partition and menu sums -/

/-- Input-reading gates assigned to direction `a`. -/
noncomputable def directionGates (p : Program signature n g) (dir : Fin g → Fin d)
    (a : Fin d) : Finset (Fin g) :=
  (inputGates p).filter fun gate => dir gate = a

/-- A gate belongs to `directionGates p dir a` if and only if it is an input-reading gate with
`dir gate = a`. -/
@[simp]
theorem mem_directionGates (p : Program signature n g) (dir : Fin g → Fin d)
    (a : Fin d) (gate : Fin g) :
    gate ∈ directionGates p dir a ↔ gate ∈ inputGates p ∧ dir gate = a :=
  mem_filter

/-- Total syntactic bias-menu size of input-reading gates in direction `a`. -/
noncomputable def directionMenuSum (p : Program signature n g) (dir : Fin g → Fin d)
    (a : Fin d) : ℕ :=
  ∑ gate ∈ directionGates p dir a, (biasMenu p gate).card

/-- The sets `directionGates p dir a` partition `inputGates p` across all directions `a`. -/
theorem sum_card_directionGates (p : Program signature n g) (dir : Fin g → Fin d) :
    ∑ a : Fin d, (directionGates p dir a).card = (inputGates p).card :=
  open scoped Classical in (card_eq_sum_card_fiberwise fun gate _ => mem_univ (dir gate)).symm

/-- If direction `a` has at least one input-reading gate, then `directionMenuSum p dir a` is
positive. -/
theorem directionMenuSum_pos_of_nonempty (p : Program signature n g) (dir : Fin g → Fin d)
    {a : Fin d} (h : (directionGates p dir a).Nonempty) :
    0 < directionMenuSum p dir a :=
  let ⟨gate, hgate⟩ := h
  lt_of_lt_of_le (card_biasMenu_pos p gate)
    (single_le_sum (f := fun gate => (biasMenu p gate).card) (fun _ _ => Nat.zero_le _) hgate)

/-! ### Static menu precomputation and block decomposition -/

/-- A linear threshold predicate `decide (θ ≤ c * t + β)` changes at most once along `ℝ`. -/
theorem changesAtMost_linear_threshold (θ c β : ℝ) :
    ChangesAtMost (fun t : ℝ => decide (θ ≤ c * t + β)) 1 := by
  rcases le_or_gt 0 c with hc | hc
  · exact (ChangesAtMost.decide_le θ).comp_monotone ((monotone_id.const_mul hc).add_const β)
  · exact (ChangesAtMost.decide_le θ).comp_antitone
      ((monotone_id.const_mul_of_nonpos hc.le).add_const β)

/-- Type of the precomputed comparison table for direction `a`. -/
abbrev MenuTable (p : Program signature n g) (dir : Fin g → Fin d) (a : Fin d) : Type :=
  (gate : directionGates p dir a) → biasMenu p gate.val → Bool

/-- The precomputed comparison table for direction `a` at directional projection `t = w a · x`. -/
noncomputable def trueMenuTable (p : Program signature n g) (dir : Fin g → Fin d)
    (scale : Fin g → ℝ) (a : Fin d) (t : ℝ) : MenuTable p dir a :=
  fun gate β => decide ((p.lines gate.val).op.threshold ≤ scale gate.val * t + β.val)

/-- As a function of the scalar `t`, the menu table for direction `a` changes at most
`directionMenuSum p dir a` times. -/
theorem changesAtMost_trueMenuTable (p : Program signature n g) (dir : Fin g → Fin d)
    (scale : Fin g → ℝ) (a : Fin d) :
    ChangesAtMost (trueMenuTable p dir scale a) (directionMenuSum p dir a) := by
  classical
  exact ChangesAtMost.finset_pi fun gate _ => by
    simpa [Fintype.card_coe] using ChangesAtMost.pi (ι := biasMenu p gate) (T := fun _ => 1)
      fun β => changesAtMost_linear_threshold (p.lines gate).op.threshold (scale gate) β.val

private noncomputable def tableHistory {Table : Fin d → Type} (p : Program signature n g)
    (w : Fin d → Fin n → ℝ) (table : (a : Fin d) → ℝ → Table a)
    (defaultTable : (a : Fin d) → Table a) (S : Finset (Fin d))
    (i : ℕ) (x : Fin n → Bool) :
    ((a : Fin d) → Table a) × (Fin g → Bool) :=
  (fun a => if a.val < i ∧ a ∈ S then
      table a (∑ k, w a k * (x k).toNat)
    else defaultTable a,
   fun gate => if d + gate.val < i then p.eval interpretation x gate else false)

private theorem tableHistory_step_dir {Table : Fin d → Type} (p : Program signature n g)
    (w : Fin d → Fin n → ℝ) (table : (a : Fin d) → ℝ → Table a)
    (defaultTable : (a : Fin d) → Table a) (changes : Fin d → ℕ)
    (hchanges : ∀ a, ChangesAtMost (table a) (changes a)) (S : Finset (Fin d)) (a : Fin d) :
    (BlockKind.oneDim (if a ∈ S then changes a else 0)).Step
      (tableHistory p w table defaultTable S a.val)
      (tableHistory p w table defaultTable S (a.val + 1)) := by
  classical
  refine ⟨w a, fun η t =>
      (Function.update η.1 a (if a ∈ S then table a t else defaultTable a), η.2),
    fun η => ?_, fun x => Prod.ext (funext fun b => ?_) (funext fun gate => ?_)⟩
  · split_ifs
    · exact (hchanges a).comp fun tbl => (Function.update η.1 a tbl, η.2)
    · exact ChangesAtMost.const _
  · rcases eq_or_ne b a with rfl | hb
    · simp [tableHistory]
    · simp only [Function.update_of_ne hb, tableHistory, Nat.lt_succ_iff, le_iff_lt_or_eq,
        Fin.val_ne_of_ne hb, or_false]
  · simp only [tableHistory, show ¬ d + gate.val < a.val + 1 by omega,
      show ¬ d + gate.val < a.val by omega, ite_false]

private theorem tableHistory_step_gate {Table : Fin d → Type} (p : Program signature n g)
    (dir : Fin g → Fin d) (w : Fin d → Fin n → ℝ) (table : (a : Fin d) → ℝ → Table a)
    (defaultTable : (a : Fin d) → Table a)
    (lookup : (gate : Fin g) → gate ∈ inputGates p → Table (dir gate) → (Fin g → Bool) → Bool)
    (hlookup : ∀ gate (hin : gate ∈ inputGates p) x v,
      (∀ j < gate, p.eval interpretation x j = v j) →
      lookup gate hin (table (dir gate) (∑ k, w (dir gate) k * (x k).toNat)) v =
        p.eval interpretation x gate)
    (S : Finset (Fin d)) (gate : Fin g) :
    (BlockKind.oneDim (if gate ∈ inputGates p ∧ dir gate ∉ S then 1 else 0)).Step
      (tableHistory p w table defaultTable S (d + gate.val))
      (tableHistory p w table defaultTable S (d + gate.val + 1)) := by
  classical
  refine ⟨inputWeight p gate,
    fun η t => (η.1, Function.update η.2 gate
      (if gate ∈ inputGates p ∧ dir gate ∉ S then
        decide ((p.lines gate).op.threshold ≤ t + ∑ j, gateWeight p gate j * (η.2 j).toNat)
      else if hin : gate ∈ inputGates p then lookup gate hin (η.1 (dir gate)) η.2
      else decide ((p.lines gate).op.threshold ≤ ∑ j, gateWeight p gate j * (η.2 j).toNat))),
    fun η => ?_, fun x => Prod.ext (funext fun a => ?_) (funext fun j => ?_)⟩
  · by_cases hact : gate ∈ inputGates p ∧ dir gate ∉ S
    · simp only [hact]
      exact ((ChangesAtMost.decide_le _).comp_monotone (monotone_id.add_const _)).comp
        fun b => (η.1, Function.update η.2 gate b)
    · simp only [hact, ite_false]
      exact ChangesAtMost.const _
  · simp only [tableHistory, show a.val < d + gate.val + 1 by omega,
      show a.val < d + gate.val by omega]
  · rcases eq_or_ne j gate with rfl | hj
    · have hprev (k : Fin g) (hk : k < j) : p.eval interpretation x k =
          (tableHistory p w table defaultTable S (d + j.val) x).2 k := by
        simp only [tableHistory, show d + k.val < d + j.val by omega, ite_true]
      dsimp only
      rw [Function.update_self]
      change (if d + j.val < d + j.val + 1 then p.eval interpretation x j else false) = _
      rw [ite_eq_left (Nat.lt_succ_self _)]
      split_ifs with hact hin
      · exact eval_gate_eq_of_forall_lt p x j hprev
      · have haS : dir j ∈ S := by tauto
        simpa only [tableHistory, show (dir j).val < d + j.val by omega, haS, and_self,
          ite_true] using (hlookup j hin x _ hprev).symm
      · rw [eval_gate_eq_of_forall_lt p x j hprev]
        simp only [inputWeight_eq_zero_of_not_mem p hin, zero_mul, sum_const_zero, zero_add]
    · simp only [tableHistory, Function.update_of_ne hj, Nat.add_lt_add_iff_left,
        Nat.lt_succ_iff, le_iff_lt_or_eq, Nat.add_left_cancel_iff, Fin.val_ne_of_ne hj, or_false]

private noncomputable def tableBlockDecomposition {Table : Fin d → Type}
    (p : Program signature n g) (readout : (Fin g → Bool) → Bool)
    (dir : Fin g → Fin d) (w : Fin d → Fin n → ℝ) (table : (a : Fin d) → ℝ → Table a)
    (defaultTable : (a : Fin d) → Table a) (changes : Fin d → ℕ)
    (hchanges : ∀ a, ChangesAtMost (table a) (changes a))
    (lookup : (gate : Fin g) → gate ∈ inputGates p → Table (dir gate) → (Fin g → Bool) → Bool)
    (hlookup : ∀ gate (hin : gate ∈ inputGates p) x v,
      (∀ j < gate, p.eval interpretation x j = v j) →
      lookup gate hin (table (dir gate) (∑ k, w (dir gate) k * (x k).toNat)) v =
        p.eval interpretation x gate)
    (S : Finset (Fin d)) :
    BlockDecomposition (fun x => readout (p.eval interpretation x))
      (((a : Fin d) → Table a) × (Fin g → Bool)) where
  length := d + g
  kind i :=
    if h1 : i < d then
      .oneDim (if ⟨i, h1⟩ ∈ S then changes ⟨i, h1⟩ else 0)
    else if h2 : i - d < g then
      .oneDim (if ⟨i - d, h2⟩ ∈ inputGates p ∧ dir ⟨i - d, h2⟩ ∉ S then 1 else 0)
    else .oneDim 0
  history := tableHistory p w table defaultTable S
  output η := readout η.2
  history_zero _ _ :=
    Prod.ext (funext fun _ => by simp [tableHistory]) (funext fun _ => by simp [tableHistory])
  step i hi := by
    by_cases h1 : i < d
    · simpa only [dite_eq_left h1] using
        tableHistory_step_dir p w table defaultTable changes hchanges S ⟨i, h1⟩
    · have h2 : i - d < g := by omega
      have heq : d + (i - d) = i := by omega
      simp only [dite_eq_right h1, dite_eq_left h2]
      simpa only [heq] using
        tableHistory_step_gate p dir w table defaultTable lookup hlookup S ⟨i - d, h2⟩
  output_history x := by
    dsimp only [tableHistory]
    congr 1
    funext gate
    have : d + gate.val < d + g := by omega
    simp [this]

private theorem cost_dir_gate_prod (p : Program signature n g) (dir : Fin g → Fin d)
    (changes : Fin d → ℕ) (S : Finset (Fin d)) :
    (∏ i ∈ range (d + g),
      (if h1 : i < d then
        BlockKind.oneDim (if ⟨i, h1⟩ ∈ S then changes ⟨i, h1⟩ else 0)
      else if h2 : i - d < g then
        BlockKind.oneDim (if ⟨i - d, h2⟩ ∈ inputGates p ∧ dir ⟨i - d, h2⟩ ∉ S then 1 else 0)
      else BlockKind.oneDim 0).cost) =
      ∏ a : Fin d, if a ∈ S then max 1 (4 * changes a)
        else 4 ^ (directionGates p dir a).card := by
  classical
  rw [prod_range_add, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  simp only [Fin.isLt, dite_true, show ∀ gate : Fin g, ¬ d + gate.val < d by omega,
    dite_false, Nat.add_sub_cancel_left, Fin.eta]
  have h1 : (∏ a : Fin d, (BlockKind.oneDim (if a ∈ S then changes a else 0)).cost) =
      ∏ a : Fin d, if a ∈ S then max 1 (4 * changes a) else 1 :=
    prod_congr rfl fun a _ => by
      rw [cost_oneDim_eq_max]
      split_ifs <;> simp
  have h2 : (∏ gate : Fin g,
        (BlockKind.oneDim (if gate ∈ inputGates p ∧ dir gate ∉ S then 1 else 0)).cost) =
      ∏ a : Fin d, if a ∈ S then 1 else 4 ^ (directionGates p dir a).card := by
    rw [prod_congr rfl fun gate _ => show (BlockKind.oneDim _).cost =
        if gate ∈ inputGates p then (if dir gate ∈ S then 1 else 4) else 1 by
          simp only [BlockKind.cost]
          split_ifs <;> tauto,
      prod_ite_mem_eq, ← prod_fiberwise_of_maps_to (t := univ) (g := dir) fun _ _ => mem_univ _]
    refine prod_congr rfl fun a _ => ?_
    rw [prod_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], prod_const]
    split_ifs <;> simp [directionGates]
  rw [h1, h2, ← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by split_ifs <;> simp

private theorem two_pow_lt_of_table {Table : Fin d → Type} (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d) (w : Fin d → Fin n → ℝ)
    (table : (a : Fin d) → ℝ → Table a) (defaultTable : (a : Fin d) → Table a)
    (changes : Fin d → ℕ) (hchanges : ∀ a, ChangesAtMost (table a) (changes a))
    (lookup : (gate : Fin g) → gate ∈ inputGates p → Table (dir gate) → (Fin g → Bool) → Bool)
    (hlookup : ∀ gate (hin : gate ∈ inputGates p) x v,
      (∀ j < gate, p.eval interpretation x j = v j) →
      lookup gate hin (table (dir gate) (∑ k, w (dir gate) k * (x k).toNat)) v =
        p.eval interpretation x gate)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card) (max 1 (4 * changes a)) := by
  classical
  let S : Finset (Fin d) := univ.filter fun a =>
    max 1 (4 * changes a) ≤ 4 ^ (directionGates p dir a).card
  have h := (tableBlockDecomposition p readout dir w table defaultTable changes hchanges
    lookup hlookup S).two_pow_lt_mul_cost fun b => by simpa only [hreadout] using hf b
  simp only [BlockDecomposition.cost, tableBlockDecomposition, cost_dir_gate_prod] at h
  refine h.trans_eq (congrArg _ (prod_congr rfl fun a _ => ?_))
  simp only [S, mem_filter, mem_univ, true_and, min_comm (4 ^ _), min_def]

private theorem sum_inputWeight_eq_scale_mul (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    {gate : Fin g} (hin : gate ∈ inputGates p) (x : Fin n → Bool) :
    (∑ k, inputWeight p gate k * (x k).toNat) =
      scale gate * ∑ k, w (dir gate) k * (x k).toNat := by
  simp only [mul_sum, congrFun (hdir gate hin), Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem menuLookup_eq (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (gate : Fin g) (hin : gate ∈ inputGates p) (x : Fin n → Bool) (v : Fin g → Bool)
    (hv : ∀ j < gate, p.eval interpretation x j = v j) :
    trueMenuTable p dir scale (dir gate) (∑ k, w (dir gate) k * (x k).toNat)
        ⟨gate, (mem_directionGates p dir (dir gate) gate).mpr ⟨hin, rfl⟩⟩
        ⟨∑ j, gateWeight p gate j * (v j).toNat, gateBias_mem_biasMenu p gate v⟩ =
      p.eval interpretation x gate := by
  rw [eval_gate_eq_of_forall_lt p x gate hv, sum_inputWeight_eq_scale_mul p dir w scale hdir hin x]
  rfl

/-- Intermediate state of the `(d + g)`-step menu block decomposition at step `i`. -/
noncomputable def menuHistory (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ) (S : Finset (Fin d))
    (i : ℕ) (x : Fin n → Bool) :
    ((a : Fin d) → MenuTable p dir a) × (Fin g → Bool) :=
  (fun a => if a.val < i ∧ a ∈ S then
      trueMenuTable p dir scale a (∑ k, w a k * (x k).toNat)
    else fun _ _ => false,
   fun gate => if d + gate.val < i then p.eval interpretation x gate else false)

private theorem menuHistory_eq_tableHistory (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ) (S : Finset (Fin d)) (i : ℕ) :
    menuHistory p dir w scale S i =
      tableHistory p w (trueMenuTable p dir scale) (fun _ _ _ => false) S i :=
  rfl

/-- The `(d + g)`-block decomposition of `p` that precomputes menu tables for directions in `S` and
evaluates remaining input-reading gates individually. -/
noncomputable def menuBlockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (S : Finset (Fin d)) :
    BlockDecomposition (fun x => readout (p.eval interpretation x))
      (((a : Fin d) → MenuTable p dir a) × (Fin g → Bool)) where
  length := d + g
  kind i :=
    if h1 : i < d then
      .oneDim (if ⟨i, h1⟩ ∈ S then directionMenuSum p dir ⟨i, h1⟩ else 0)
    else if h2 : i - d < g then
      .oneDim (if ⟨i - d, h2⟩ ∈ inputGates p ∧ dir ⟨i - d, h2⟩ ∉ S then 1 else 0)
    else .oneDim 0
  history := menuHistory p dir w scale S
  output η := readout η.2
  history_zero _ _ :=
    Prod.ext (funext fun _ => by simp [menuHistory]) (funext fun _ => by simp [menuHistory])
  step i hi := by
    by_cases h1 : i < d
    · simpa only [dite_eq_left h1, menuHistory_eq_tableHistory] using
        tableHistory_step_dir p w (trueMenuTable p dir scale) (fun _ _ _ => false)
          (directionMenuSum p dir) (changesAtMost_trueMenuTable p dir scale) S ⟨i, h1⟩
    · have h2 : i - d < g := by omega
      have heq : d + (i - d) = i := by omega
      simp only [dite_eq_right h1, dite_eq_left h2, menuHistory_eq_tableHistory]
      simpa only [heq] using
        tableHistory_step_gate p dir w (trueMenuTable p dir scale) (fun _ _ _ => false)
          (fun gate hin tbl v =>
            tbl ⟨gate, (mem_directionGates p dir (dir gate) gate).mpr ⟨hin, rfl⟩⟩
              ⟨∑ j, gateWeight p gate j * (v j).toNat, gateBias_mem_biasMenu p gate v⟩)
          (menuLookup_eq p dir w scale hdir) S ⟨i - d, h2⟩
  output_history x := by
    dsimp [menuHistory]
    congr 1
    funext gate
    have : d + gate.val < d + g := by omega
    simp [this]

/-- The capacity cost of `menuBlockDecomposition` factors across the `d` directions. -/
theorem cost_menuBlockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (S : Finset (Fin d)) :
    (menuBlockDecomposition p readout dir w scale hdir S).cost =
      ∏ a : Fin d, if a ∈ S then max 1 (4 * directionMenuSum p dir a)
        else 4 ^ (directionGates p dir a).card :=
  cost_dir_gate_prod p dir (directionMenuSum p dir) S

/-! ### Realized-cut table precomputation and Theorem 7.3 -/

private theorem exists_rep_of_mem_realizedCuts {p : Program signature n g}
    {G : Finset (Fin g)} {S : Finset (Fin n → Bool)} {q : S → Bool}
    (hq : q ∈ realizedCuts p G S) :
    ∃ gate ∈ G, ∃ x ∈ S, ∀ y : S,
      q y = decide ((p.lines gate).op.threshold ≤
        (∑ i, inputWeight p gate i * (y.val i).toNat) +
        ∑ j, gateWeight p gate j * (p.eval interpretation x j).toNat) := by
  classical
  obtain ⟨gate, hgate, hx⟩ := mem_biUnion.mp (mem_filter.mp hq).1
  obtain ⟨x, hxS, hqeq⟩ := mem_image.mp hx
  exact ⟨gate, hgate, x, hxS, fun y => (congrFun hqeq y).symm⟩

private noncomputable def trueCutTable (p : Program signature n g) (dir : Fin g → Fin d)
    (scale : Fin g → ℝ) (a : Fin d) (t : ℝ)
    (q : realizedCuts p (directionGates p dir a) univ) : Bool :=
  let h := exists_rep_of_mem_realizedCuts q.property
  let gate := h.choose
  let x := h.choose_spec.2.choose
  decide ((p.lines gate).op.threshold ≤
    scale gate * t + ∑ j, gateWeight p gate j * (p.eval interpretation x j).toNat)

private theorem changesAtMost_trueCutTable (p : Program signature n g) (dir : Fin g → Fin d)
    (scale : Fin g → ℝ) (a : Fin d) :
    ChangesAtMost (trueCutTable p dir scale a)
      (realizedCuts p (directionGates p dir a) univ).card := by
  rw [show (realizedCuts p (directionGates p dir a) univ).card =
      ∑ _ : realizedCuts p (directionGates p dir a) univ, 1 by simp]
  exact ChangesAtMost.pi fun _ => changesAtMost_linear_threshold _ _ _

private theorem trueCutTable_apply (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (a : Fin d) (y : Fin n → Bool) (q : realizedCuts p (directionGates p dir a) univ) :
    trueCutTable p dir scale a (∑ k, w a k * (y k).toNat) q = q.val ⟨y, mem_univ y⟩ := by
  let h := exists_rep_of_mem_realizedCuts q.property
  obtain ⟨hin, hda⟩ := (mem_directionGates p dir a h.choose).mp h.choose_spec.1
  rw [h.choose_spec.2.choose_spec.2 ⟨y, mem_univ y⟩,
    sum_inputWeight_eq_scale_mul p dir w scale hdir hin y, hda]
  rfl

private noncomputable def cutLookup (p : Program signature n g) (dir : Fin g → Fin d)
    (gate : Fin g) (tbl : realizedCuts p (directionGates p dir (dir gate)) univ → Bool)
    (v : Fin g → Bool) : Bool :=
  open scoped Classical in
  let q : ↥(univ : Finset (Fin n → Bool)) → Bool := fun y =>
    decide ((p.lines gate).op.threshold ≤
      (∑ k, inputWeight p gate k * (y.val k).toNat) +
      ∑ j, gateWeight p gate j * (v j).toNat)
  if hq : q ∈ realizedCuts p (directionGates p dir (dir gate)) univ then
    tbl ⟨q, hq⟩
  else
    q ⟨fun _ => false, mem_univ _⟩

private theorem cutLookup_eq (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (gate : Fin g) (hin : gate ∈ inputGates p) (x : Fin n → Bool) (v : Fin g → Bool)
    (hv : ∀ j < gate, p.eval interpretation x j = v j) :
    cutLookup p dir gate
        (trueCutTable p dir scale (dir gate) (∑ k, w (dir gate) k * (x k).toNat)) v =
      p.eval interpretation x gate := by
  classical
  have hbias : (∑ j, gateWeight p gate j * (v j).toNat) =
      ∑ j, gateWeight p gate j * (p.eval interpretation x j).toNat :=
    (sum_mul_toNat_congr_of_lt (gateWeight_eq_zero_of_le p gate) hv).symm
  dsimp only [cutLookup]
  split_ifs with hq
  · rw [trueCutTable_apply p dir w scale hdir (dir gate) x ⟨_, hq⟩,
      eval_gate_eq_of_forall_lt p x gate hv]
  · rw [eval_gate_eq_of_forall_lt p x gate hv]
    by_contra hne
    exact hq (mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨gate, (mem_directionGates p dir (dir gate) gate).mpr ⟨hin, rfl⟩,
        mem_image.mpr ⟨x, mem_univ x, funext fun _ => by simp only [hbias]⟩⟩,
      ⟨fun _ => false, mem_univ _⟩, ⟨x, mem_univ x⟩, hne⟩)

/-- **Realized-cut direction lower bound (original).** Tightening `two_pow_lt_of_directionMenus`,
each direction `a` may precompute only the distinct nonconstant cuts in
`realizedCuts p (directionGates p dir a) univ`, merging equivalent gates, scales, and biases and
omitting unrealized or constant tests. -/
theorem two_pow_lt_of_realizedCuts (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card)
        (max 1 (4 * (realizedCuts p (directionGates p dir a) univ).card)) :=
  two_pow_lt_of_table p readout dir w (trueCutTable p dir scale) (fun _ _ => false)
    (fun a => (realizedCuts p (directionGates p dir a) univ).card)
    (changesAtMost_trueCutTable p dir scale)
    (fun gate _ => cutLookup p dir gate)
    (cutLookup_eq p dir w scale hdir) hreadout hf

/-- **Theorem 7.3 (Direction-menu lower bound).** If the input-reading gates of `p` are partitioned
into `d` directions (`inputWeight p gate = scale gate • w (dir gate)`), then every Boolean readout
computing a two-sided `K`-rectangle-free function `f` satisfies
`2 ^ n < 4 * K ^ 2 * ∏ a : Fin d, min (4 ^ q_a) (max 1 (4 * T_a))`. -/
theorem two_pow_lt_of_directionMenus (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card) (max 1 (4 * directionMenuSum p dir a)) :=
  (two_pow_lt_of_realizedCuts p readout dir w scale hdir hreadout hf).trans_le <|
    Nat.mul_le_mul_left _ <| prod_le_prod fun a _ =>
      min_le_min_left _ <| max_le_max_left 1 <| Nat.mul_le_mul_left 4 <|
        card_realizedCuts_le p (directionGates p dir a) univ

private theorem two_pow_lt_of_directionMenus_bound (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    {M : ℕ} (hM : ∀ gate ∈ inputGates p, (biasMenu p gate).card ≤ M)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card) (max 1 (4 * ((directionGates p dir a).card * M))) :=
  (two_pow_lt_of_directionMenus p readout dir w scale hdir hreadout hf).trans_le <|
    Nat.mul_le_mul_left _ <| prod_le_prod fun a _ => min_le_min_left _ <| max_le_max_left 1 <|
      Nat.mul_le_mul_left 4 <| (sum_le_sum fun gate hgate =>
        hM gate ((mem_directionGates p dir a gate).mp hgate).1).trans_eq (by simp)

/-- **Theorem 7.3 for circuits.** Direction-menu lower bound for a single-output circuit whose
output wire selects a gate. -/
theorem circuit_two_pow_lt_of_directionMenus (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (dir : Fin c.size → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin c.size → ℝ)
    (hdir : ∀ gate ∈ inputGates c.program, inputWeight c.program gate = scale gate • w (dir gate))
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates c.program dir a).card)
        (max 1 (4 * directionMenuSum c.program dir a)) :=
  houtput.elim fun gate hgate => two_pow_lt_of_directionMenus c.program (· gate) dir w scale hdir
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes) hf

/-- **Corollary 7.4 (Bounded predecessor fan-in).** If each input-reading gate reads at most `k`
earlier gate outputs with nonzero coefficients, then `T_a ≤ q_a * 2 ^ k` in every direction. -/
theorem two_pow_lt_of_directionMenus_fanIn (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (k : ℕ) (hfanIn : ∀ gate ∈ inputGates p, (gateSupport p gate).card ≤ k)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card)
        (max 1 (4 * ((directionGates p dir a).card * 2 ^ k))) :=
  two_pow_lt_of_directionMenus_bound p readout dir w scale hdir
    (fun gate hin => (card_biasMenu_le_two_pow_gateSupport p gate).trans
      (Nat.pow_le_pow_right Nat.two_pos (hfanIn gate hin))) hreadout hf

/-- **Corollary 7.4 for circuits.** Bounded internal fan-in direction-menu bound for a single-output
circuit whose output wire selects a gate. -/
theorem circuit_two_pow_lt_of_directionMenus_fanIn (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (dir : Fin c.size → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin c.size → ℝ)
    (hdir : ∀ gate ∈ inputGates c.program, inputWeight c.program gate = scale gate • w (dir gate))
    (k : ℕ) (hfanIn : ∀ gate ∈ inputGates c.program, (gateSupport c.program gate).card ≤ k)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates c.program dir a).card)
        (max 1 (4 * ((directionGates c.program dir a).card * 2 ^ k))) :=
  houtput.elim fun gate hgate =>
    two_pow_lt_of_directionMenus_fanIn c.program (· gate) dir w scale hdir k hfanIn
      (by simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes) hf

/-- **Bounded integer internal weights.** If every input-reading gate has integer internal weights
of magnitude at most `W`, then `|biasMenu p gate| ≤ 1 + (g - 1) * W`, yielding
`T_a ≤ q_a * (1 + (g - 1) * W)`. -/
theorem two_pow_lt_of_directionMenus_intWeight (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (W : ℕ) (w_int : Fin g → Fin g → ℤ)
    (hw_int : ∀ gate ∈ inputGates p, ∀ j, gateWeight p gate j = w_int gate j)
    (hW : ∀ gate ∈ inputGates p, ∀ j < gate, (w_int gate j).natAbs ≤ W)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card)
        (max 1 (4 * ((directionGates p dir a).card * (1 + (g - 1) * W)))) :=
  two_pow_lt_of_directionMenus_bound p readout dir w scale hdir
    (fun gate hin => (card_biasMenu_le_one_add_mul p gate W (w_int gate) (hw_int gate hin)
      (hW gate hin)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) 1)) hreadout hf

/-- **Bounded integer internal weights for circuits.** -/
theorem circuit_two_pow_lt_of_directionMenus_intWeight (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (dir : Fin c.size → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin c.size → ℝ)
    (hdir : ∀ gate ∈ inputGates c.program, inputWeight c.program gate = scale gate • w (dir gate))
    (W : ℕ) (w_int : Fin c.size → Fin c.size → ℤ)
    (hw_int : ∀ gate ∈ inputGates c.program, ∀ j, gateWeight c.program gate j = w_int gate j)
    (hW : ∀ gate ∈ inputGates c.program, ∀ j < gate, (w_int gate j).natAbs ≤ W)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates c.program dir a).card)
        (max 1 (4 * ((directionGates c.program dir a).card * (1 + (c.size - 1) * W)))) :=
  houtput.elim fun gate hgate =>
    two_pow_lt_of_directionMenus_intWeight c.program (· gate) dir w scale hdir W w_int hw_int hW
      (by simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes) hf

/-- **Single-direction bounded integer internal weights.** When all input-reading gates share one
direction `w` and have integer internal weights of magnitude at most `W`,
`2 ^ n < 4 * K ^ 2 * max 1 (4 * (|inputGates p| * (1 + (g - 1) * W)))`. -/
theorem two_pow_lt_of_direction_intWeight (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (w : Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w)
    (W : ℕ) (w_int : Fin g → Fin g → ℤ)
    (hw_int : ∀ gate ∈ inputGates p, ∀ j, gateWeight p gate j = w_int gate j)
    (hW : ∀ gate ∈ inputGates p, ∀ j < gate, (w_int gate j).natAbs ≤ W)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * max 1 (4 * ((inputGates p).card * (1 + (g - 1) * W))) := by
  have h := two_pow_lt_of_directionMenus_intWeight p readout (fun _ => (0 : Fin 1))
    (fun _ => w) scale hdir W w_int hw_int hW hreadout hf
  simp only [Fin.prod_univ_one, directionGates, filter_true] at h
  exact h.trans_le (Nat.mul_le_mul_left _ (min_le_right _ _))

end Cslib.Circuits.Boolean.WeightedThreshold
