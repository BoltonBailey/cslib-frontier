/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Selection
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Fine
import CslibFrontier.Computability.DecisionTree.Circuit
import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Mass production for adaptive and commuting table queries

Fix a Boolean table `F` with `L` address bits. A decision tree describes an adaptive computation:
each query label has an address function of the original input, and each leaf label has an output
function of that input. Batching all distinct addresses and evaluating `F` once via mass production
bounds the nonconstant-gate complexity (`ecomplexityFrom_eval_table_le`,
`ecomplexityFrom_eval_table_le_of_rank`).

Unfolding `q` adaptive oracle steps `oracleStep F A U` (query `F` at `A x`, then apply `U b`)
produces a decision tree of depth `q`, yielding finite bounds for a single block and repeated
blocks (`ecomplexityFrom_oracleStep_iterate_le`, `ecomplexityFrom_oracleStep_iterate_mul_le`).
When the two state updates `U false` and `U true` commute globally, the exponentially many answer
histories collapse to a `(q + 1) × (q + 1)` grid
(`ecomplexityFrom_oracleStep_iterate_le_of_commute`).
Combining these compilers with fine Boolean mass production gives asymptotic bounds with leading
table coefficient `1 / (1 - γ)` (`eventually_mul_ecomplexityFrom_eval_table_le`,
`eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le`,
`eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute`).

All statements concern nonconstant gates in nonuniform circuits with a fixed hard-wired table,
free constants, and unrestricted wiring; they do not bound uniform running time, oracle queries,
or circuit depth.

Adaptive unfolding followed by mass production already appears in
[Ren and Santhanam][RenSanthanam2021], proof of Claim 75, p. 35:41. The oracle-iteration,
commuting-grid, and quantitative fine consequences are original compositions of the library's
mass-production theorem.

## Main definitions

* `Cslib.Circuits.Boolean.MassProduction.oracleStep`: one Boolean table query followed by the
  selected state update.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_eval_table_le`,
  `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_eval_table_le_of_rank`: finite adaptive
  compilation for decision trees and bounded-rank trees.
* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_le`,
  `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_mul_le`: finite
  bounds for adaptive oracle iteration and repeated blocks.
* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_le_of_commute`:
  quadratic-grid compilation for commuting oracle updates.
* `Cslib.Circuits.Boolean.MassProduction.eventually_mul_ecomplexityFrom_eval_table_le`,
  `Cslib.Circuits.Boolean.MassProduction.eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le`,
  `eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute`:
  exponential-range fine mass-production bounds for adaptive and commuting queries.
-/

public section

namespace Cslib.Circuits.Boolean.MassProduction

/-! ### Decision-tree adaptive compilation -/

section DecisionTree

variable {n L p : ℕ} {ι β : Type*}

/-- Compile a decision tree whose answers come from a fixed Boolean table. All distinct
query labels are evaluated in one batch; repeated labels share the table answer. The address
and leaf costs are ordinary circuit size, so the conclusion also holds when they contain
constant gates. -/
theorem ecomplexityFrom_eval_table_le [DecidableEq ι] (t : DecisionTree ι β)
    (F : BooleanFunction L) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p) {A B : ℕ}
    (haddr : ∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B) :
    ecomplexityFrom interpretation nonconstantCost
        (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
      massComplexity F t.allQueries.card +
        (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount) : ℕ) := by
  obtain ⟨batch, decode, hbatch, hdecode, heval⟩ := t.exists_tableFactorization addr out haddr hout
  have hprepare := complexity_append_le (I := interpretation) (fun x : BitString n => x ∘ id) batch
  rw [complexity_wiring, zero_add] at hprepare
  have h := ecomplexityFrom_table_le F (fun x => Fin.append x (batch x)) decode
  simp only [Function.comp_def, Fin.append_left, Fin.append_right, heval] at h
  exact h.trans (add_le_add le_rfl
    (Nat.cast_le.mpr (Nat.add_le_add (hprepare.trans hbatch) hdecode)))

/-- A rank-`r`, depth-`d` tree needs at most `(∑ j ≤ r, choose d j) - 1` batched table
evaluations. In particular the rank, rather than the full depth, controls the branching
overhead for decision lists and other trees of small rank. -/
theorem ecomplexityFrom_eval_table_le_of_rank [DecidableEq ι] (t : DecisionTree ι β)
    (F : BooleanFunction L) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p) {A B r d : ℕ}
    (haddr : ∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B)
    (hr : t.rank ≤ r) (hd : t.depth ≤ d) :
    let leaves := ∑ j ∈ Finset.range (r + 1), d.choose j
    ecomplexityFrom interpretation nonconstantCost
        (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
      massComplexity F (leaves - 1) +
        ((leaves - 1) * A + p * (B * leaves + 4 * (leaves - 1)) : ℕ) := by
  dsimp only
  have hl := t.leafCount_le_sum_choose_of_rank_le hr hd
  have hn : t.nodeCount ≤ (∑ j ∈ Finset.range (r + 1), d.choose j) - 1 := by
    grind [t.leafCount_eq_nodeCount_add_one]
  have hc := t.card_allQueries_le_nodeCount.trans hn
  exact (ecomplexityFrom_eval_table_le t F addr out haddr hout).trans
    (add_le_add (massComplexity_mono hc) (Nat.cast_le.mpr (by gcongr)))

end DecisionTree

/-! ### Adaptive oracle iteration -/

section OracleIteration

variable {n L : ℕ}

/-- Read the fixed Boolean table `F` at address `A x`, then apply the update `U` selected by
the returned bit to the current state `x`. -/
@[expose] def oracleStep (F : BooleanFunction L) (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) (x : BitString n) : BitString n :=
  U (F (A x)) x

private abbrev BoundedState (n budget : ℕ) :=
  {g : BitString n → BitString n // complexity interpretation g ≤ budget}

/-- Unfold the oracle answers, keeping the ordinary state functions as query and leaf labels. -/
private theorem exists_oracleStep_tree (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) {s : ℕ}
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ∃ t : DecisionTree (BoundedState n (q * s)) (BoundedState n (q * s)),
      t.depth ≤ q ∧ ∀ (F : BooleanFunction L) (x : BitString n),
        (t.eval (fun g => F (A (g.val x)))).val x = (oracleStep F A U)^[q] x := by
  have hid : complexity interpretation (id : BitString n → BitString n) = 0 := by
    simpa only [Function.comp_def, Function.id_def] using
      complexity_wiring (I := interpretation) (id : Fin n → Fin n)
  induction q with
  | zero => exact ⟨.leaf ⟨id, by simp [hid]⟩, by simp, fun _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨t, ht, heval⟩ := ih
    let lift (b : Bool) (g : BoundedState n (q * s)) : BoundedState n ((q + 1) * s) :=
      ⟨g.val ∘ U b, (complexity_comp_le _ _).trans (by grind [hU b, g.property])⟩
    let branch (b : Bool) := (t.mapQueries (lift b)).map (lift b)
    refine ⟨.node ⟨id, by simp [hid]⟩ (branch false) (branch true), ?_, fun F x => ?_⟩
    · simpa only [branch, DecisionTree.depth_node, DecisionTree.depth_map,
        DecisionTree.depth_mapQueries, max_self] using Nat.add_le_add_right ht 1
    · cases h : F (A x) <;>
        simpa [branch, lift, DecisionTree.eval_map, DecisionTree.eval_mapQueries,
          Function.comp_def, oracleStep, h, Function.iterate_succ_apply] using heval F (U _ x)

/-- Compile `q` adaptive Boolean queries to a fixed table. If address computation costs at most
`a` gates and each answer-dependent state update costs at most `s` gates, all hypothetical
addresses and final states fit the displayed overhead. No decision tree or transcript compiler
is assumed: the proof constructs it from `A` and `U`. -/
theorem ecomplexityFrom_oracleStep_iterate_le (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n) {a s : ℕ}
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
      massComplexity F (2 ^ q) + (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ) := by
  classical
  obtain ⟨t, ht, heval⟩ := exists_oracleStep_tree A U hU q
  have h := ecomplexityFrom_eval_table_le (A := a + q * s) t F (fun g => A ∘ g.val)
    (fun g => g.val) (fun g _ => (complexity_comp_le g.val A).trans (by grind [g.property]))
    fun g j => by
      have h := complexity_comp_le (I := interpretation) g.val
        (fun y : BitString n => y ∘ (fun _ : Fin 1 => j))
      rw [complexity_wiring, Nat.add_zero] at h
      exact h.trans g.property
  rw [show (fun x => (t.eval (fun g => F ((A ∘ g.val) x))).val x) = (oracleStep F A U)^[q] from
    funext (heval F)] at h
  have hleaves := t.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) ht)
  have hnodes : t.nodeCount ≤ 2 ^ q := by grind [t.leafCount_eq_nodeCount_add_one]
  have hq := t.card_allQueries_le_nodeCount.trans hnodes
  refine h.trans (add_le_add (massComplexity_mono hq) (Nat.cast_le.mpr ?_))
  calc _ ≤ 2 ^ q * (a + q * s) + n * (q * s * 2 ^ q + 4 * 2 ^ q) := by gcongr
    _ = _ := by ring

/-- Repeat a block of `q` compiled oracle steps `r` times. This multiplies the block's
nonconstant-gate budget by `r`, and computes exactly `q * r` state transitions. -/
theorem ecomplexityFrom_oracleStep_iterate_mul_le (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n) {a s : ℕ}
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q r : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q * r] id ≤
      (r : ℕ∞) *
        (massComplexity F (2 ^ q) + (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ)) := by
  obtain ⟨c, hc, hcost⟩ := exists_computesFrom_cost_eq_ecomplexityFrom
    (I := interpretation) (cost := nonconstantCost) (sources := id)
    (Interpretation.IsComplete.exists_computes (oracleStep F A U)^[q])
  rw [Function.iterate_mul]
  refine (ecomplexityFrom_le_of_computesFrom _ (Circuit.Computes.iterate hc r)).trans ?_
  rw [Circuit.cost_program_iterate, Nat.cast_mul, hcost]
  exact mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_le F A U hA hU q) _

end OracleIteration

/-! ### Commuting oracle iterations -/

section Commuting

private def oracleGrid {n : ℕ} (U : Bool → BitString n → BitString n) (q : ℕ)
    (x : BitString n) (k : Fin ((q + 1) * (q + 1))) : BitString n :=
  (U false)^[(finProdFinEquiv.symm k).1.val]
    ((U true)^[(finProdFinEquiv.symm k).2.val] x)

private def oracleGridPrepare {n L : ℕ} (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) (q : ℕ) (x : BitString n) :
    BitString (((q + 1) * (q + 1)) * n + ((q + 1) * (q + 1)) * L) :=
  Fin.append (BitString.blocksEquiv.symm (oracleGrid U q x))
    (BitString.blocksEquiv.symm (fun k => A (oracleGrid U q x k)))

private theorem complexity_oracleGridPrepare_le {n L a s : ℕ}
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    complexity interpretation (oracleGridPrepare A U q) ≤
      q * (q + 2) * s + ((q + 1) * (q + 1)) * a := by
  obtain ⟨c₀, hc₀, hs₀⟩ := complexity_le_iff.mp (hU false)
  obtain ⟨c₁, hc₁, hs₁⟩ := complexity_le_iff.mp (hU true)
  obtain ⟨ca, hca, hsa⟩ := complexity_le_iff.mp hA
  let gridWires : Set (BooleanFunction n) :=
    ⋃ i : Fin (q + 1), ⋃ j : Fin (q + 1),
      Set.range fun bit x => (U false)^[i.val] ((U true)^[j.val] x) bit
  have hgridMem (k : Fin ((q + 1) * (q + 1))) (bit : Fin n) :
      (fun x => oracleGrid U q x k bit) ∈ gridWires :=
    Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm k).1,
      Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm k).2, bit, rfl⟩⟩
  have hgrid : Synthesis interpretation (inputs n) gridWires (q * (q + 2) * s) :=
    (show Synthesis interpretation (inputs n) gridWires _ by
      simpa only [gridWires, funext hc₀, funext hc₁, id_eq] using
        Synthesis.orbitGrid (I := interpretation) (s := inputs n) c₀ c₁ id
          (fun bit => ⟨bit, rfl⟩) q q).mono .rfl .rfl (by nlinarith [Nat.mul_le_mul_left q hs₀])
  let addressWires (k : Fin ((q + 1) * (q + 1))) :=
    Set.range fun bit x => A (oracleGrid U q x k) bit
  have haddress : Synthesis interpretation (inputs n ∪ gridWires)
      (⋃ k, addressWires k) (((q + 1) * (q + 1)) * a) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      Synthesis.iUnion addressWires (fun _ => a) fun k =>
        (show Synthesis interpretation (inputs n ∪ gridWires) (addressWires k) ca.size by
          simpa only [funext hca] using
            Synthesis.circuit (I := interpretation) (s := inputs n ∪ gridWires) ca
              (fun bit x => oracleGrid U q x k bit) (fun bit => Or.inr (hgridMem k bit))).mono
          .rfl .rfl hsa
  refine complexity_le_iff.mpr ((hgrid.comp haddress).mono .rfl ?_ le_rfl).exists_circuit_outputs
  rintro _ ⟨bit, rfl⟩
  exact Fin.addCases
    (fun p => by
      simp only [oracleGridPrepare, Fin.append_left, BitString.blocksEquiv_symm_apply]
      exact Or.inl (hgridMem (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2))
    (fun p => by
      simp only [oracleGridPrepare, Fin.append_right, BitString.blocksEquiv_symm_apply]
      exact Or.inr (Set.mem_iUnion.mpr
        ⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2, rfl⟩))
    bit

private def gridWalkCount (Y : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      let j := gridWalkCount Y t
      if Y (t - j) j then j + 1 else j

private theorem gridWalkCount_le (Y : ℕ → ℕ → Bool) (t : ℕ) :
    gridWalkCount Y t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih => grind [gridWalkCount]

private def gridFlags (Y : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, j => decide (j = 0)
  | t + 1, j =>
      (gridFlags Y t j && !(Y (t - j) j)) ||
        if j = 0 then false
        else gridFlags Y t (j - 1) && Y (t - (j - 1)) (j - 1)

private theorem gridFlags_eq (Y : ℕ → ℕ → Bool) (t j : ℕ) :
    gridFlags Y t j = decide (j = gridWalkCount Y t) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [gridFlags, ih, gridWalkCount]
    grind

private def gridAnswer (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (i j : ℕ) : Bool :=
  if hi : i < q + 1 then
    if hj : j < q + 1 then
      y (Fin.natAdd ((q + 1) * (q + 1) * n)
        (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)))
    else false
  else false

private def gridRecord (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (j : Fin (q + 1)) : BitString n :=
  fun bit => y (Fin.castAdd ((q + 1) * (q + 1))
    (finProdFinEquiv
      (finProdFinEquiv
        (⟨q - j.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, j), bit)))

private def gridRoute (q n : ℕ) :
    BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)) → BitString n :=
  fun y => Iteration.chooseRecord
    (fun j : Fin (q + 1) => gridFlags (gridAnswer q n y) q j.val)
    (gridRecord q n y) (fun _ => false) (q + 1)

private theorem gridRoute_spec (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1))) :
    gridRoute q n y = gridRecord q n y
      ⟨gridWalkCount (gridAnswer q n y) q,
        Nat.lt_succ_of_le (gridWalkCount_le _ _)⟩ := by
  let k : Fin (q + 1) := ⟨_, Nat.lt_succ_of_le (gridWalkCount_le (gridAnswer q n y) q)⟩
  obtain ⟨j, _, hj, he⟩ := Iteration.chooseRecord_spec
    (fun j : Fin (q + 1) => gridFlags (gridAnswer q n y) q j.val)
    (gridRecord q n y) (fun _ => false) (q + 1) ⟨k, k.isLt, by simp [gridFlags_eq, k]⟩
  exact he.trans (congrArg (gridRecord q n y) (Fin.ext (by simpa [gridFlags_eq] using hj)))

private theorem synthesis_gridFlags {m : ℕ} (q : ℕ)
    (Y : BitString m → ℕ → ℕ → Bool) (s : Set (BooleanFunction m))
    (hY : ∀ i ≤ q, ∀ j ≤ q, (fun x => Y x i j) ∈ s)
    (hconst : ∀ b : Bool, (fun _ : BitString m => b) ∈ s) :
    Synthesis interpretation s
      (Set.range fun j : Fin (q + 1) => fun x => gridFlags (Y x) q j.val)
      (4 * q * (q + 1)) := by
  let stages t := Set.range fun j : Fin (q + 1) => fun x => gridFlags (Y x) t j.val
  refine (Synthesis.steps stages ((q + 1) * 4) q
    (fun _ ⟨j, h⟩ => h ▸ hconst (decide (j.val = 0))) fun t ht => by
      let src := s ∪ Synthesis.stages stages t
      have hav (j : Fin (q + 1)) : (fun x => gridFlags (Y x) t j.val) ∈ src :=
        Or.inr (Synthesis.subset_stages stages le_rfl ⟨j, rfl⟩)
      simpa only [stages, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul] using
        Synthesis.family (I := interpretation) (s := src)
          (fun j : Fin (q + 1) => fun x => gridFlags (Y x) (t + 1) j.val) (fun _ => 4) fun j => by
            have hleft : Synthesis interpretation src
                {fun x => gridFlags (Y x) t j.val && !(Y x (t - j.val) j.val)} 2 := by
              simpa only [Nat.zero_add] using (Synthesis.of_mem (hav j)).and
                (Synthesis.of_mem (Or.inl (hY (t - j.val) (by omega) j.val (by omega)))).not
            have hright : Synthesis interpretation src
                {fun x => if j.val = 0 then false
                  else gridFlags (Y x) t (j.val - 1) && Y x (t - (j.val - 1)) (j.val - 1)} 1 := by
              by_cases hj : j.val = 0
              · simpa only [hj, ite_true] using
                  (Synthesis.of_mem (Or.inl (hconst false))).mono .rfl .rfl (by decide : 0 ≤ 1)
              · simpa only [hj, ite_false, Nat.zero_add] using
                  (Synthesis.of_mem (hav ⟨j.val - 1, by omega⟩)).and (Synthesis.of_mem
                    (Or.inl (hY (t - (j.val - 1)) (by omega) (j.val - 1) (by omega))))
            simpa only [gridFlags] using hleft.or hright).mono
    .rfl (Synthesis.subset_stages stages le_rfl) (le_of_eq (by ring))

private theorem complexity_gridRoute_le (q n : ℕ) :
    complexity interpretation (gridRoute q n) ≤
      2 + 4 * q * (q + 1) + 4 * n * (q + 1) := by
  let N := (q + 1) * (q + 1) * n + (q + 1) * (q + 1)
  let constants : Set (BooleanFunction N) := {fun _ => false, fun _ => true}
  let src := inputs N ∪ constants
  have hc (b : Bool) : (fun _ : BitString N => b) ∈ src := by cases b <;> simp [src, constants]
  obtain ⟨c, hcomp, hsize⟩ :=
    ((show Synthesis interpretation (inputs N) constants 2 by
        simpa [constants] using
          (Synthesis.const (s := inputs N) true).union (Synthesis.const false)).trans
      ((synthesis_gridFlags q (gridAnswer q n) src (fun i hi j hj => by
          simp only [gridAnswer, dite_eq_left (Nat.lt_succ_of_le hi),
            dite_eq_left (Nat.lt_succ_of_le hj)]
          exact Or.inl ⟨_, rfl⟩) hc).trans
        (Iteration.synthesis_chooseRecord
          (src ∪ Set.range fun j : Fin (q + 1) => fun x => gridFlags (gridAnswer q n x) q j.val)
          (fun x (j : Fin (q + 1)) => gridFlags (gridAnswer q n x) q j.val) (gridRecord q n)
          (fun _ _ => false) (fun j => Or.inr ⟨j, rfl⟩) (fun _ _ => Or.inl (Or.inl ⟨_, rfl⟩))
          (fun _ => Or.inl (hc false))))).exists_circuit_outputs
  exact (complexity_le_of_computes c hcomp).trans (hsize.trans_eq (by ring))

private theorem gridWalk_oracleStep {n L : ℕ} (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true)) (q : ℕ) (x : BitString n)
    (Y : ℕ → ℕ → Bool)
    (hY : ∀ i ≤ q, ∀ j ≤ q, Y i j = F (A ((U false)^[i] ((U true)^[j] x)))) :
    (U false)^[q - gridWalkCount Y q] ((U true)^[gridWalkCount Y q] x) =
      (oracleStep F A U)^[q] x := by
  suffices ∀ t ≤ q, (U false)^[t - gridWalkCount Y t] ((U true)^[gridWalkCount Y t] x) =
      (oracleStep F A U)^[t] x from this q le_rfl
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    have hc := gridWalkCount_le Y t
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply', oracleStep, ← ih',
      ← hY (t - gridWalkCount Y t) (by omega) (gridWalkCount Y t) (by omega)]
    cases hb : Y (t - gridWalkCount Y t) (gridWalkCount Y t)
    · simp only [gridWalkCount, hb, Bool.false_eq_true, ite_false]
      rw [show t + 1 - gridWalkCount Y t = (t - gridWalkCount Y t) + 1 by omega,
        Function.iterate_succ_apply']
    · simp only [gridWalkCount, hb, ite_true, Nat.add_sub_add_right]
      rw [Function.iterate_succ_apply', hcomm.iterate_left]

/-- Compile `q` actual adaptive queries using a quadratic batch when the two state updates
commute on every state. The proof shares all ordinary state prefixes, evaluates one batch of
fixed-table queries, and routes to the actual final state. The address and update budgets count
all gates; the conclusion charges only nonconstant gates. -/
theorem ecomplexityFrom_oracleStep_iterate_le_of_commute {n L a s : ℕ}
    (F : BooleanFunction L) (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true))
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
      massComplexity F ((q + 1) * (q + 1)) +
        (q * (q + 2) * s + (q + 1) * (q + 1) * a +
          (2 + 4 * q * (q + 1) + 4 * n * (q + 1)) : ℕ) := by
  let y (x : BitString n) := Fin.append
    (oracleGridPrepare A U q x ∘ Fin.castAdd ((q + 1) * (q + 1) * L))
    (directProduct F ((q + 1) * (q + 1))
      (oracleGridPrepare A U q x ∘ Fin.natAdd ((q + 1) * (q + 1) * n)))
  have heval (x : BitString n) : gridRoute q n (y x) = (oracleStep F A U)^[q] x := by
    rw [gridRoute_spec]
    refine Eq.trans
      (b := (U false)^[q - gridWalkCount (gridAnswer q n (y x)) q]
        ((U true)^[gridWalkCount (gridAnswer q n (y x)) q] x))
      (funext fun bit => by simp [y, gridRecord, oracleGridPrepare, oracleGrid]) ?_
    refine gridWalk_oracleStep F A U hcomm q x _ fun i hi j hj => ?_
    simp only [y, gridAnswer, dite_eq_left (Nat.lt_succ_of_le hi),
      dite_eq_left (Nat.lt_succ_of_le hj), Fin.append_right, directProduct]
    exact congrArg F <| funext fun bit => by
      simp only [BitString.block_apply, Function.comp_def, oracleGridPrepare, Fin.append_right,
        BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, oracleGrid]
  have h := ecomplexityFrom_table_le F (oracleGridPrepare A U q) (gridRoute q n)
  simp only [show ∀ x, gridRoute q n (Fin.append _ _) = (oracleStep F A U)^[q] x from heval] at h
  exact h.trans (add_le_add le_rfl (Nat.cast_le.mpr
    (Nat.add_le_add (complexity_oracleGridPrepare_le A U hA hU q) (complexity_gridRoute_le q n))))

end Commuting

/-! ### Fine mass-production consequences -/

section Fine

open Filter

/-- The exponential-range mass-production bound with every term of the adaptive tree's
ordinary overhead retained. The cutoff is uniform in the tree, the table, both external
dimensions, and the ordinary circuit budgets. -/
theorem eventually_mul_ecomplexityFrom_eval_table_le {ι β : Type*} [DecidableEq ι]
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n p : ℕ) (t : DecisionTree ι β) (F : BooleanFunction L)
      (addr : ι → BitString n → BitString L) (out : β → BitString n → BitString p)
      (A B : ℕ),
      (∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A) →
      (∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B) →
      t.allQueries.card ≤ 2 ^ (num * L / den + 1) →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost
            (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
        ((P + 1) * den * 2 ^ L + P * (den - num) * L *
          (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount)) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL n p t F addr out A B haddr hout hk
  exact (mul_le_mul_right (ecomplexityFrom_eval_table_le t F addr out haddr hout) _).trans <| by
    simpa only [mul_add, Nat.cast_add, Nat.cast_mul] using
      add_le_add (hL F t.allQueries.card hk) le_rfl

/-- Compile `r` blocks of `q` adaptive state transitions. The table contribution has
leading coefficient `den / (den - num)` per block; all ordinary computation appears
explicitly in the second summand. The cutoff is independent of the number of blocks. -/
theorem eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n q r a s : ℕ) (F : BooleanFunction L)
      (A : BitString n → BitString L) (U : Bool → BitString n → BitString n),
      complexity interpretation A ≤ a →
      (∀ b, complexity interpretation (U b) ≤ s) →
      q ≤ num * L / den →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q * r] id ≤
        (r * ((P + 1) * den * 2 ^ L +
          P * (den - num) * L * (2 ^ q * (a + q * s + n * (q * s + 4)))) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL n q r a s F A U hA hU hq
  have hk := Nat.pow_le_pow_right (n := 2) (by decide) (hq.trans (Nat.le_add_right _ 1))
  refine (mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_mul_le F A U hA hU q r) _).trans ?_
  rw [← mul_assoc, mul_comm ((P * (den - num) * L : ℕ) : ℕ∞) (r : ℕ∞), mul_assoc, mul_add]
  simpa only [Nat.cast_mul, Nat.cast_add] using
    mul_le_mul_right (add_le_add (hL F (2 ^ q) hk) le_rfl) (r : ℕ∞)

/-- Compile exponentially many actual oracle steps when the two updates commute globally.
The leading table coefficient is `den / (den - num)` and the entire ordinary overhead is
retained. The parameter `P` makes the coefficient arbitrarily close to that value. -/
theorem eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n q a s : ℕ) (F : BooleanFunction L)
      (A : BitString n → BitString L) (U : Bool → BitString n → BitString n),
      Function.Commute (U false) (U true) →
      complexity interpretation A ≤ a →
      (∀ b, complexity interpretation (U b) ≤ s) →
      q < 2 ^ (num * L / (2 * den)) →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
        ((P + 1) * den * 2 ^ L + P * (den - num) * L *
          (q * (q + 2) * s + (q + 1) * (q + 1) * a +
            (2 + 4 * q * (q + 1) + 4 * n * (q + 1))) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL n q a s F A U hcomm hA hU hq
  have hexp : 2 * (num * L / (2 * den)) ≤ num * L / den :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [Nat.div_mul_le_self (num * L) (2 * den)])
  have hk : (q + 1) * (q + 1) ≤ 2 ^ (num * L / den + 1) :=
    (Nat.mul_le_mul hq hq).trans <| by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (mul_le_mul_right
    (ecomplexityFrom_oracleStep_iterate_le_of_commute F A U hcomm hA hU q) _).trans <| by
      simpa only [mul_add, Nat.cast_add, Nat.cast_mul] using
        add_le_add (hL F ((q + 1) * (q + 1)) hk) le_rfl

end Fine

end Cslib.Circuits.Boolean.MassProduction
