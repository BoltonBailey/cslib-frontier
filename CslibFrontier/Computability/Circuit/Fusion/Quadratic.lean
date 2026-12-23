/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Fusion.Cyclic.Compiler
public import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Computability.Circuit.Simps

/-!
# Quadratic completeness of semifilter covers

A cover of length `t` yields an acyclic set circuit with exactly `t²` charged AND gates.
Unions and constants are free. The construction works on arbitrary carriers: at each point,
only the `t` pair coordinates can become true, so `t` synchronous rounds suffice.

Counting every gate instead, unions and constants included, the circuit over `n` supplied sets
has at most `4 (t + 1)² (n + t + 1)` gates: each round reads at most `n + t` seeds per argument
through a union tree.

## Main definitions

* `Cslib.Circuits.Fusion.PairClosureCompiler.step`,
  `Cslib.Circuits.Fusion.PairClosureCompiler.stages`: one synchronous pair-propagation step and
  iterated synchronous pair propagation.
* `Cslib.Circuits.Fusion.PairClosureCompiler.roundCircuit`,
  `Cslib.Circuits.Fusion.PairClosureCompiler.initialCircuit`,
  `Cslib.Circuits.Fusion.PairClosureCompiler.stageCircuit`: the single-round update circuit,
  initial state circuit, and unrolled stage circuit.
* `Cslib.Circuits.Fusion.PairCover.toCircuit`: an acyclic circuit realizing an unrestricted cover.

## Main results

* `Cslib.Circuits.Fusion.PairClosureCompiler.stages_stable`: point pair state stabilizes within
  the listed pair count.
* `Cslib.Circuits.Fusion.PairClosureCompiler.readState_stages`: `t` rounds recover the closure.
* `Cslib.Circuits.Fusion.PairCover.cost_toCircuit`: exactly `t²` AND gates.
* `Cslib.Circuits.Fusion.PairCover.size_toCircuit_le`: at most `4 (t + 1)² (n + t + 1)` gates.
* `Cslib.Circuits.Fusion.PairCover.eval_toCircuit`: evaluation gives the target.
* `Cslib.Circuits.Fusion.ecomplexityFrom_le_pairCoverComplexity_sq`: the minimum AND cost is at
  most the square of unrestricted cover complexity.

* `Cslib.Circuits.Fusion.PairClosureCompiler.exists_circuit_of_levels`: an original refinement
  using a sum of squares for any partial-order level assignment nondecreasing along strict pair
  dependencies, recovering any closure coordinate.

## References

* [B. P. Cavalar and I. C. Oliveira, *Boolean Circuit Complexity and Two-Dimensional Cover
  Problems*, Theorem 24][CavalarOliveira2025]. This formalization uses the native monotone
  basis with free bottom and top constants, and includes empty inputs and trivial targets.
-/

@[expose] public section

namespace Cslib.Circuits.Fusion.PairClosureCompiler

universe u

variable {U : Type u} {n : ℕ}
variable (target : Set U) (input : Fin n → Set U)
  (pairs : List (Set ↥(targetᶜ) × Set ↥(targetᶜ)))

/-- Apply every listed intersection rule to the reconstructed state. -/
def step (state : Fin pairs.length → Set U) : Fin pairs.length → Set U :=
  fun j => readState target input pairs state (pairs.get j).1 ∩
    readState target input pairs state (pairs.get j).2

/-- Pair values after `k` synchronous rounds, starting with all pair values empty. -/
def stages : ℕ → Fin pairs.length → Set U
  | 0 => ⊥
  | k + 1 => step target input pairs (stages k)

/-- Reconstruction is monotone in the supplied pair values. -/
theorem readState_mono {s t : Fin pairs.length → Set U} (h : s ≤ t) :
    readState target input pairs s ≤ readState target input pairs t :=
  fun _ _ hp => hp.imp_right <| Or.imp_right <| Exists.imp fun j => And.imp_right (h j ·)

/-- Pair propagation is monotone. -/
theorem step_mono : Monotone (step target input pairs) :=
  fun _ _ h _ => Set.inter_subset_inter (readState_mono target input pairs h _)
    (readState_mono target input pairs h _)

/-- Pair values only grow as rounds proceed. -/
theorem stages_mono : Monotone (stages target input pairs) :=
  monotone_nat_of_le_succ fun k => by
    induction k with
    | zero => exact bot_le
    | succ _ ih => exact step_mono target input pairs ih

private theorem readState_congr_point {s t : Fin pairs.length → Set U} {point : U}
    (h : ∀ j, point ∈ s j ↔ point ∈ t j) (a : Set ↥(targetᶜ)) :
    point ∈ readState target input pairs s a ↔ point ∈ readState target input pairs t a := by
  change (_ ∨ _ ∨ ∃ j, _ ∧ point ∈ s j) ↔ (_ ∨ _ ∨ ∃ j, _ ∧ point ∈ t j)
  simp only [h]

private theorem block_stable {t : ℕ} (b : Finset (Fin t)) (x : ℕ → Fin t → Set U)
    (hx : Monotone x) (hoff : ∀ k, ∀ i ∉ b, x (k + 1) i = x k i)
    (hstep : ∀ k (p : U), (∀ j, p ∈ x k j ↔ p ∈ x (k + 1) j) →
      ∀ i ∈ b, (p ∈ x (k + 1) i ↔ p ∈ x (k + 2) i)) :
    x b.card = x (b.card + 1) := by
  classical
  funext i
  by_cases hi : i ∈ b
  · ext p
    let a (k : ℕ) := b.filter fun j => p ∈ x k j
    have ha : Monotone a := fun _ _ h _ hj =>
      Finset.mem_filter.mpr ((Finset.mem_filter.mp hj).imp_right (hx h _ ·))
    have hanti : Antitone fun k => b.card - (a k).card :=
      fun _ _ h => Nat.sub_le_sub_left (Finset.card_le_card (ha h)) _
    have heq (k : ℕ) (h : b.card - (a k).card = b.card - (a (k + 1)).card) : a k = a (k + 1) := by
      refine Finset.eq_of_subset_of_card_le (ha (Nat.le_succ k)) ?_
      have := Finset.card_filter_le b (fun j => p ∈ x k j)
      have := Finset.card_filter_le b (fun j => p ∈ x (k + 1) j)
      lia
    have hnext (k : ℕ) (h : a k = a (k + 1)) : a (k + 1) = a (k + 2) := by
      have hpt (j) : p ∈ x k j ↔ p ∈ x (k + 1) j := by
        by_cases hj : j ∈ b
        · simpa only [a, Finset.mem_filter, hj, true_and] using Finset.ext_iff.mp h j
        · rw [hoff k j hj]
      ext j
      by_cases hj : j ∈ b
      · simpa only [a, Finset.mem_filter, hj, true_and] using hstep k p hpt j hj
      · simp only [a, Finset.mem_filter, hj, false_and]
    obtain ⟨k, _, hs⟩ := Nat.stabilises_of_antitone hanti fun k h => by rw [hnext k (heq k h)]
    have hfin := heq b.card <| (hs b.card (by lia)).trans (hs (b.card + 1) (by lia)).symm
    simpa only [a, Finset.mem_filter, hi, true_and] using Finset.ext_iff.mp hfin i
  · exact (hoff b.card i hi).symm

/-- Every point's pair state stabilizes within the number of listed pairs, independently of
how many points the carrier contains. -/
theorem stages_stable :
    stages target input pairs pairs.length = stages target input pairs (pairs.length + 1) := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    block_stable Finset.univ (stages target input pairs) (stages_mono target input pairs)
      (fun _ _ hi => (hi (Finset.mem_univ _)).elim)
      fun _ _ hpt _ _ => and_congr (readState_congr_point target input pairs hpt _)
        (readState_congr_point target input pairs hpt _)

/-- All finite propagation stages are contained in the generated pair values. -/
private theorem stages_le_pairValues (k : ℕ) :
    stages target input pairs k ≤ pairValues target input pairs := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    exact fun j => by
      simpa only [readState_pairValues, stages, step, pairValues] using
        step_mono target input pairs ih j

/-- After one round per pair, reconstruction is exactly the generated semifilter closure. -/
theorem readState_stages :
    readState target input pairs (stages target input pairs pairs.length) =
      pairClosure target input pairs := by
  apply le_antisymm
  · exact (readState_mono target input pairs (stages_le_pairValues target input pairs _)).trans_eq
      (readState_pairValues target input pairs)
  · apply pairClosure_le_readState
    intro j
    change stages target input pairs (pairs.length + 1) j ⊆ _
    rw [← stages_stable]

/-- Preserve the external inputs while performing one native circuit update. -/
noncomputable def roundCircuit : Circuit Monotone.signature
    (n + (pairs.length + 1)) (n + (pairs.length + 1)) :=
  (Circuit.wiring Monotone.signature (Fin.castAdd (pairs.length + 1))).append
    (updateCircuit target input pairs)

/-- The initial state has the supplied inputs and empty pair coordinates. -/
def initialCircuit : Circuit Monotone.signature n (n + (pairs.length + 1)) :=
  (Circuit.id Monotone.signature n).append
    (Circuit.pi (fun _ : Fin (pairs.length + 1) =>
      (Monotone.const false : Formula Monotone.signature n).toCircuit))

/-- Unroll the finite update program, retaining the input wires at every round. -/
noncomputable def stageCircuit (k : ℕ) :
    Circuit Monotone.signature n (n + (pairs.length + 1)) :=
  ((roundCircuit target input pairs).iterate k).comp (initialCircuit target pairs)

/-- Each propagation round charges one conjunction per listed pair. -/
private theorem cost_stageCircuit (k : ℕ) :
    (stageCircuit target input pairs k).program.cost Monotone.andCost = k * pairs.length := by
  simp only [circuit_simps, stageCircuit, roundCircuit, cost_updateCircuit, initialCircuit,
    Monotone.const, Monotone.andCost, add_zero, zero_add, mul_zero]

/-- The unrolled program carries the intended pair values; the extra output is a free read
from the preceding round and is ignored by all subsequent pair updates. -/
theorem eval_stageCircuit (k : ℕ) :
    ∃ output, (stageCircuit target input pairs k).eval (Monotone.setInterpretation U) input =
      Fin.append input (Fin.lastCases output (stages target input pairs k)) := by
  induction k with
  | zero =>
    refine ⟨∅, ?_⟩
    simp only [circuit_simps, stageCircuit, Circuit.iterate, Function.comp_id, initialCircuit]
    congr 1 with j : 1
    induction j using Fin.lastCases <;> simp [Monotone.const, stages]
  | succ k ih =>
    obtain ⟨output, houtput⟩ := ih
    refine ⟨readState target input pairs (stages target input pairs k) ∅, ?_⟩
    have hrestrict : Fin.lastCases output (stages target input pairs k) ∘ Fin.castSucc =
        stages target input pairs k :=
      funext fun j => Fin.lastCases_castSucc (motive := fun _ => Set U) j
    simp only [stageCircuit, Circuit.iterate, Circuit.eval_comp] at houtput ⊢
    rw [houtput]
    simp only [circuit_simps, roundCircuit, Fin.append_comp_castAdd, eval_updateCircuit, hrestrict]
    rfl

open scoped Classical in
/-- Zero out every pair wire whose intersection already subsumes the intersection of pair `j`. -/
private noncomputable def strictMask (j : Fin pairs.length)
    (state : Fin pairs.length → Set U) (i : Fin pairs.length) : Set U :=
  if (pairs.get i).1 ∩ (pairs.get i).2 ⊆ (pairs.get j).1 ∩ (pairs.get j).2 then ∅ else state i

/-- One pair-propagation step that ignores pair wires already subsuming the target pair. -/
private noncomputable def strictStep (state : Fin pairs.length → Set U)
    (j : Fin pairs.length) : Set U :=
  step target input pairs (strictMask target pairs j state) j

/-- Closure under `strictStep` still recovers the full `pairClosure`: if a point already lies in a
wire subsuming pair `j`, `readState` derives pair `j`'s intersection directly from that wire. -/
private theorem pairClosure_le_readState_of_strictStep (state : Fin pairs.length → Set U)
    (hstate : ∀ j, strictStep target input pairs state j ⊆ state j) :
    pairClosure target input pairs ≤ readState target input pairs state := by
  refine pairClosure_le _ (fun _ _ => Or.inl rfl)
    (fun i _ hx => Or.inr (Or.inl ⟨i, Set.Subset.rfl, hx⟩)) fun p hp point ⟨h1, h2⟩ => ?_
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
  by_cases hsub : ∃ i, (pairs.get i).1 ∩ (pairs.get i).2 ⊆ (pairs.get j).1 ∩ (pairs.get j).2 ∧
      point ∈ state i
  · exact Or.inr (Or.inr hsub)
  · have lift {a} (ha : point ∈ readState target input pairs state a) :
        point ∈ readState target input pairs (strictMask target pairs j state) a :=
      ha.imp_right <| Or.imp_right <| Exists.imp fun i ⟨hi, hmem⟩ =>
        ⟨hi, by
          have hnot : ¬ (pairs.get i).1 ∩ (pairs.get i).2 ⊆
              (pairs.get j).1 ∩ (pairs.get j).2 := fun h => hsub ⟨i, h, hmem⟩
          simpa only [strictMask, hnot, ↓reduceIte] using hmem⟩
    exact Or.inr (Or.inr ⟨j, Set.Subset.rfl, hstate j ⟨lift h1, lift h2⟩⟩)

open scoped Classical in
/-- Formula substitution zeroing out pair wires whose intersection subsumes pair `j`. -/
private noncomputable def maskSubst (n : ℕ) (j : Fin pairs.length) :
    Fin (n + (pairs.length + 1)) → Formula Monotone.signature (n + (pairs.length + 1)) :=
  Fin.append (fun i => .input (Fin.castAdd (pairs.length + 1) i))
    (Fin.lastCases (Monotone.const false) fun i =>
      if (pairs.get i).1 ∩ (pairs.get i).2 ⊆ (pairs.get j).1 ∩ (pairs.get j).2 then
        Monotone.const false
      else .input (Fin.natAdd n i.castSucc))

/-- One propagation round updating only the pairs in `b` via `strictStep` and forwarding all
external inputs and non-block pair wires. -/
private noncomputable def blockRoundCircuit (b : Finset (Fin pairs.length)) :
    Circuit Monotone.signature (n + (pairs.length + 1)) (n + (pairs.length + 1)) :=
  (Circuit.wiring Monotone.signature (Fin.castAdd (pairs.length + 1))).append <|
    Circuit.pi fun r =>
      (Fin.lastCases (motive := fun _ => Formula Monotone.signature (n + (pairs.length + 1)))
        (Monotone.const false)
        (fun i => if i ∈ b then
          (updateFormula target input pairs i.castSucc).bind (maskSubst target pairs n i)
        else .input (Fin.natAdd n i.castSucc)) r).toCircuit

private theorem cost_blockRoundCircuit (b : Finset (Fin pairs.length)) :
    (blockRoundCircuit target input pairs b).program.cost Monotone.andCost = b.card := by
  have hbind {r m : ℕ} {s : Fin r → Formula Monotone.signature m}
      (hs : ∀ k, (s k).cost Monotone.andCost = 0) (F : Formula Monotone.signature r) :
      (F.bind s).cost Monotone.andCost = F.cost Monotone.andCost := by
    induction F with
    | input k => exact hs k
    | gate _ _ ih => simp only [Formula.gate_bind, Formula.cost_gate, ih]
  have hmask (j : Fin pairs.length) : ∀ k,
      (maskSubst target pairs n j k).cost Monotone.andCost = 0 :=
    Fin.addCases (fun _ => by simp [maskSubst]) fun k => by
      simp only [maskSubst, Fin.append_right]
      exact Fin.lastCases (by simp [Monotone.const])
        (fun _ => by simp [apply_ite, Monotone.const]) k
  simp [circuit_simps, blockRoundCircuit, Fin.sum_univ_castSucc, Monotone.const, apply_ite,
    hbind (hmask _), updateFormula, Monotone.and, cost_readFormula]

private theorem eval_blockRoundCircuit (b : Finset (Fin pairs.length)) :
    Function.Semiconj
      (fun s : Fin pairs.length → Set U => Fin.append input (Fin.lastCases ∅ s))
      (fun s i => if i ∈ b then strictStep target input pairs s i else s i)
      ((blockRoundCircuit target input pairs b).eval (Monotone.setInterpretation U)) := fun s =>
  funext <| Fin.addCases (fun _ => by simp [circuit_simps, blockRoundCircuit]) fun k => by
    have hmask (j : Fin pairs.length) : (fun r => (maskSubst target pairs n j r).eval
        (Monotone.setInterpretation U) (Fin.append input (Fin.lastCases ∅ s))) =
        Fin.append input (Fin.lastCases ∅ (strictMask target pairs j s)) :=
      funext <| Fin.addCases (fun _ => by simp [maskSubst]) fun r => by
        simp only [maskSubst, Fin.append_right]
        exact Fin.lastCases (by simp [Monotone.const]) (fun i => by
          by_cases h : pairs[i.val].1 ∩ pairs[i.val].2 ⊆ pairs[j.val].1 ∩ pairs[j.val].2 <;>
            simp [strictMask, h, Monotone.const]) r
    simp only [circuit_simps, blockRoundCircuit]
    exact Fin.lastCases (by simp [Monotone.const]) (fun i => by
      by_cases hi : i ∈ b <;> simp [hi, updateFormula, Monotone.and, hmask, eval_readFormula,
        strictStep, step, Function.comp_def]) k

/-- Iterate a single block for `b.card` rounds with all other pair wires frozen. -/
private theorem compile_block (b : Finset (Fin pairs.length))
    (c : Circuit Monotone.signature n (n + (pairs.length + 1)))
    (s : Fin pairs.length → Set U)
    (hc : c.eval (Monotone.setInterpretation U) input = Fin.append input (Fin.lastCases ∅ s))
    (hzero : ∀ i ∈ b, s i = ∅) (hs : s ≤ pairValues target input pairs) :
    ∃ (d : Circuit Monotone.signature n (n + (pairs.length + 1))) (t : Fin pairs.length → Set U),
      d.program.cost Monotone.andCost = c.program.cost Monotone.andCost + b.card ^ 2 ∧
      d.eval (Monotone.setInterpretation U) input = Fin.append input (Fin.lastCases ∅ t) ∧
      t ≤ pairValues target input pairs ∧ (∀ i ∉ b, t i = s i) ∧
      ∀ i ∈ b, strictStep target input pairs t i ⊆ t i := by
  let f (x : Fin pairs.length → Set U) (i : Fin pairs.length) :=
    if i ∈ b then strictStep target input pairs x i else x i
  have hf_mono : Monotone f := fun _ _ h i => by
    by_cases hi : i ∈ b
    · simpa only [f, hi, ↓reduceIte, strictStep] using step_mono target input pairs (fun j => by
        by_cases hsub : (pairs.get j).1 ∩ (pairs.get j).2 ⊆ (pairs.get i).1 ∩ (pairs.get i).2 <;>
          simp only [strictMask, hsub, ↓reduceIte, Set.Subset.rfl, h j]) i
    · simpa only [f, hi, ↓reduceIte] using h i
  have hx : Monotone (fun k => f^[k] s) :=
    monotone_nat_of_le_succ fun k => by
      rw [Function.iterate_succ_apply]
      exact hf_mono.iterate k fun i => by
        by_cases hi : i ∈ b <;> simp [f, hi, hzero]
  have hf_pv : f (pairValues target input pairs) ≤ pairValues target input pairs := fun i => by
    by_cases hi : i ∈ b
    · simpa only [f, hi, ↓reduceIte, strictStep, step, readState_pairValues, pairValues] using
        step_mono target input pairs (b := pairValues target input pairs) (fun j => by
          by_cases hsub : (pairs.get j).1 ∩ (pairs.get j).2 ⊆ (pairs.get i).1 ∩ (pairs.get i).2 <;>
            simp only [strictMask, hsub, ↓reduceIte, Set.empty_subset, Set.Subset.rfl]) i
    · simp [f, hi]
  have hle (k : ℕ) : f^[k] s ≤ pairValues target input pairs :=
    Nat.rec hs (fun _ ih => Function.iterate_succ_apply' f _ s ▸ (hf_mono ih).trans hf_pv) k
  have hoff (k : ℕ) (i : Fin pairs.length) (hi : i ∉ b) : f^[k] s i = s i :=
    Nat.rec rfl (fun _ ih => by simp only [Function.iterate_succ_apply', f, hi, ↓reduceIte, ih]) k
  have hstab : f^[b.card] s = f^[b.card + 1] s :=
    block_stable b (fun k => f^[k] s) hx
      (fun k i hi => by simp only [Function.iterate_succ_apply', f, hi, ↓reduceIte])
      fun k p hpt i hi => by
        have hmask (j) : p ∈ strictMask target pairs i (f^[k] s) j ↔
            p ∈ strictMask target pairs i (f^[k + 1] s) j := by
          by_cases hsub : (pairs.get j).1 ∩ (pairs.get j).2 ⊆ (pairs.get i).1 ∩ (pairs.get i).2 <;>
            simp only [strictMask, hsub, ↓reduceIte, hpt j]
        rw [Function.iterate_succ_apply' f k s, Function.iterate_succ_apply' f (k + 1) s]
        simp only [f, hi, ↓reduceIte, strictStep, step, Set.mem_inter_iff]
        exact and_congr (readState_congr_point target input pairs hmask _)
          (readState_congr_point target input pairs hmask _)
  refine ⟨((blockRoundCircuit target input pairs b).iterate b.card).comp c, f^[b.card] s, ?_, ?_,
    hle b.card, hoff b.card, fun i hi => ?_⟩
  · simp only [circuit_simps, cost_blockRoundCircuit, pow_two, add_comm]
  · rw [Circuit.eval_comp, hc, Circuit.eval_iterate]
    exact ((eval_blockRoundCircuit target input pairs b).iterate_right b.card s).symm
  · simpa only [Function.iterate_succ_apply', f, hi, ↓reduceIte] using (congrFun hstab i).ge

/-- Original blockwise compilation. Assign each pair a level in a partial order, weakly increasing
along strict pair dependencies (where one pair's intersection feeds an operand of another without
already subsuming its intersection). Each nonempty level costs the square of its own cardinality in
charged AND gates; constants and binary unions remain free. For an unrestricted cover, choosing
`s = ∅` yields the target by `PairCover.pairClosure_empty`. -/
theorem exists_circuit_of_levels {α : Type*} [PartialOrder α] [DecidableEq α]
    (level : Fin pairs.length → α)
    (hdep : ∀ i j,
      ¬ ((pairs.get i).1 ∩ (pairs.get i).2 ⊆ (pairs.get j).1 ∩ (pairs.get j).2) →
      ((pairs.get i).1 ∩ (pairs.get i).2 ⊆ (pairs.get j).1 ∨
       (pairs.get i).1 ∩ (pairs.get i).2 ⊆ (pairs.get j).2) →
      level i ≤ level j) (s : Set ↥(targetᶜ)) :
    ∃ c : Circuit Monotone.signature n 1,
      c.program.cost Monotone.andCost =
        ∑ k ∈ Finset.univ.image level, (Finset.univ.filter fun i => level i = k).card ^ 2 ∧
      c.eval (Monotone.setInterpretation U) input = fun _ => pairClosure target input pairs s := by
  let I := Finset.univ.image level
  let B (l : α) := Finset.univ.filter fun i => level i = l
  let w (l : α) := (B l).card ^ 2
  have hmemI (i) : level i ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have build (k : ℕ) : ∀ S ⊆ I, S.card = k → (∀ a ∈ I, ∀ b ∈ S, a ≤ b → a ∈ S) →
      ∃ (c : Circuit Monotone.signature n (n + (pairs.length + 1))) (st : Fin pairs.length → Set U),
        c.program.cost Monotone.andCost = ∑ l ∈ S, w l ∧
        c.eval (Monotone.setInterpretation U) input = Fin.append input (Fin.lastCases ∅ st) ∧
        st ≤ pairValues target input pairs ∧ (∀ i, level i ∉ S → st i = ∅) ∧
        ∀ i, level i ∈ S → strictStep target input pairs st i ⊆ st i := by
    induction k with
    | zero =>
      rintro S _ hcard _
      obtain rfl := Finset.card_eq_zero.mp hcard
      refine ⟨initialCircuit _ _, ⊥, by simp [circuit_simps, initialCircuit, Monotone.const],
        ?_, bot_le, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
      simp only [circuit_simps, initialCircuit]
      congr 1 with j
      induction j using Fin.lastCases <;> simp [Monotone.const]
    | succ k ih =>
      rintro S hSI hcard hdown
      obtain ⟨m, hmS, hmax⟩ := Finset.exists_maximal (Finset.card_pos.mp (by omega : 0 < S.card))
      have hdown' : ∀ a ∈ I, ∀ b ∈ S.erase m, a ≤ b → a ∈ S.erase m := fun a ha b hb hab =>
        Finset.mem_erase.mpr ⟨fun ham => (Finset.mem_erase.mp hb).1 <| le_antisymm
          (hmax (Finset.mem_of_mem_erase hb) (ham ▸ hab)) (ham ▸ hab),
          hdown a ha b (Finset.mem_of_mem_erase hb) hab⟩
      obtain ⟨c, st, hc, he, hst, hz, hcl⟩ := ih (S.erase m) ((Finset.erase_subset _ _).trans hSI)
        (by simp [Finset.card_erase_of_mem hmS, hcard]) hdown'
      have hb (i) : i ∈ B m ↔ level i = m := by simp [B]
      obtain ⟨d, t, hd, het, ht, hoff, hon⟩ := compile_block target input pairs (B m) c st he
        (fun i hi => hz i fun hm => (Finset.mem_erase.mp hm).1 ((hb i).mp hi)) hst
      refine ⟨d, t, hd.trans <| hc ▸ (add_comm _ _).trans (Finset.add_sum_erase S w hmS),
        het, ht, fun i hi => ?_, fun j hj => ?_⟩
      · rw [hoff i fun h => hi (((hb i).mp h) ▸ hmS), hz i fun h => hi (Finset.mem_of_mem_erase h)]
      · by_cases hjm : level j = m
        · exact hon j ((hb j).mpr hjm)
        have hj' : level j ∈ S.erase m := Finset.mem_erase.mpr ⟨hjm, hj⟩
        let P (i : Fin pairs.length) := (pairs.get i).1 ∩ (pairs.get i).2
        have read {a} (ha : ∀ i, ¬ P i ⊆ P j → P i ⊆ a → level i ≤ level j) :
            readState target input pairs (strictMask target pairs j t) a ⊆
              readState target input pairs (strictMask target pairs j st) a := fun _ hp =>
          hp.imp_right <| Or.imp_right <| Exists.imp fun i ⟨hi, hmem⟩ => ⟨hi, by
            by_cases hsub : P i ⊆ P j
            · simpa only [strictMask, P, hsub, ↓reduceIte] using hmem
            · have hi' := hdown' _ (hmemI i) _ hj' (ha i hsub hi)
              simpa only [strictMask, P, hsub, ↓reduceIte,
                hoff i fun h => (Finset.mem_erase.mp hi').1 ((hb i).mp h)] using hmem⟩
        rw [hoff j (mt (hb j).mp hjm)]
        exact (Set.inter_subset_inter (read fun i hs ha => hdep i j hs (.inl ha))
          (read fun i hs ha => hdep i j hs (.inr ha))).trans (hcl j hj')
  obtain ⟨c, st, hc, hout, hst, _, hcl⟩ := build I.card I Finset.Subset.rfl rfl (fun _ h _ _ _ => h)
  have hread := le_antisymm ((readState_mono target input pairs hst).trans_eq
    (readState_pairValues target input pairs))
    (pairClosure_le_readState_of_strictStep target input pairs st fun i => hcl i (hmemI i))
  exact ⟨(readFormula target input pairs s).toCircuit.comp c,
    by simpa only [circuit_simps, cost_readFormula, add_zero] using hc, funext fun _ => by
      simp only [circuit_simps, hout, eval_readFormula, hread,
        show Fin.lastCases ∅ st ∘ Fin.castSucc = st from
          funext fun j => Fin.lastCases_castSucc (motive := fun _ => Set U) j]⟩

/-- Boundary witness: a two-pair chain whose second pair has empty intersection admits two
singleton levels (AND cost `1² + 1² = 2 < 2²`) and computes the target `{0}` at `s = ∅`. -/
private example :
    ∃ c : Circuit Monotone.signature 3 1,
      c.program.cost Monotone.andCost = 2 ∧
      c.eval (Monotone.setInterpretation ℕ) ![{0, 1, 2}, {0, 2, 3}, {0, 1, 3}] =
        fun _ => {0} := by
  let target : Set ℕ := {0}
  let inp : Fin 3 → Set ℕ := ![{0, 1, 2}, {0, 2, 3}, {0, 1, 3}]
  let p0 : Set ↥(targetᶜ) × Set ↥(targetᶜ) :=
    ({x | x.val = 1 ∨ x.val = 2}, {x | x.val = 2 ∨ x.val = 3})
  let p1 : Set ↥(targetᶜ) × Set ↥(targetᶜ) := ({x | x.val = 2}, {x | x.val = 1 ∨ x.val = 3})
  let ps : List (Set ↥(targetᶜ) × Set ↥(targetᶜ)) := [p0, p1]
  let hcov : PairCover target inp := PairCover.ofDerivesEmpty ps fun x hx => by
    obtain rfl : x = 0 := hx
    have h0 : PairDerivation target inp ps 0 (p0.1 ∩ p0.2) :=
      PairDerivation.inter p0 (by simp [ps])
        ((PairDerivation.input (target := target) (input := inp) (pairs := ps) (0 : Fin 3)
          (by simp [inp])).mono fun ⟨a, ha⟩ h => by
          rcases h with rfl | rfl | rfl
          · exact (ha rfl).elim
          · exact Or.inl rfl
          · exact Or.inr rfl)
        ((PairDerivation.input (target := target) (input := inp) (pairs := ps) (1 : Fin 3)
          (by simp [inp])).mono fun ⟨a, ha⟩ h => by
          rcases h with rfl | rfl | rfl
          · exact (ha rfl).elim
          · exact Or.inl rfl
          · exact Or.inr rfl)
    have h1 : PairDerivation target inp ps 0 (p1.1 ∩ p1.2) :=
      PairDerivation.inter p1 (by simp [ps])
        (h0.mono fun ⟨a, _⟩ ⟨h1, h2⟩ => by
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first | exact h | cases h)
        ((PairDerivation.input (target := target) (input := inp) (pairs := ps) (2 : Fin 3)
          (by simp [inp])).mono fun ⟨a, ha⟩ h => by
          rcases h with rfl | rfl | rfl
          · exact (ha rfl).elim
          · exact Or.inl rfl
          · exact Or.inr rfl)
    exact h1.mono fun ⟨a, _⟩ ⟨h1, h2⟩ => by
      rcases h1 with rfl
      rcases h2 with h | h <;> cases h
  obtain ⟨c, hcost, heval⟩ := exists_circuit_of_levels target inp ps (id : Fin 2 → Fin 2)
    (fun i j hnsub _ => by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact le_rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact Nat.zero_le 1
      | ⟨1, _⟩, ⟨0, _⟩ =>
        exact (hnsub fun ⟨a, _⟩ ⟨h1, h2⟩ => by
          rcases h1 with rfl
          rcases h2 with h | h <;> cases h).elim) ∅
  refine ⟨c, hcost.trans (by decide), heval.trans <| funext fun _ => ?_⟩
  exact hcov.pairClosure_empty

/-- A union tree has one disjunction per argument and its seed constant. -/
theorem size_joinFormula {r : ℕ} (seed : Bool) (fs : List (Formula Monotone.signature r)) :
    (joinFormula seed fs).size = (fs.map (·.size)).sum + fs.length + 1 := by
  induction fs with
  | nil => simp [joinFormula, Monotone.const]
  | cons f fs ih =>
    simp only [circuit_simps, joinFormula, Monotone.or, ih, List.map_cons, List.sum_cons,
      List.length_cons]
    lia

/-- Reading a closure coordinate uses at most two gates per input seed and pair value. -/
@[circuit_bound]
theorem size_readFormula_le (s : Set ↥(targetᶜ)) :
    (readFormula target input pairs s).size ≤ 2 * (n + pairs.length) + 1 := by
  classical
  circuit_bound [readFormula, size_joinFormula, Monotone.const]

/-- The update circuit has at most `(t + 1) (4 (n + t) + 3)` gates for `t` pairs. -/
@[circuit_bound]
theorem size_updateCircuit_le :
    (updateCircuit target input pairs).size ≤
      (pairs.length + 1) * (4 * (n + pairs.length) + 3) := by
  have : ∀ j : Fin (pairs.length + 1),
      (updateFormula target input pairs j).size ≤ 4 * (n + pairs.length) + 3 := fun j => by
    induction j using Fin.lastCases with
    | last => circuit_bound [updateFormula, Fin.lastCases_last]
    | cast j => circuit_bound [updateFormula, Fin.lastCases_castSucc, Monotone.and]
  circuit_bound [updateCircuit]

/-- Each propagation round charges the gates of one update circuit. -/
theorem size_stageCircuit (k : ℕ) :
    (stageCircuit target input pairs k).size =
      (pairs.length + 1) + k * (updateCircuit target input pairs).size := by
  simp [stageCircuit, roundCircuit, initialCircuit, Circuit.id, Formula.size_toCircuit,
    Monotone.const]

end Cslib.Circuits.Fusion.PairClosureCompiler

namespace Cslib.Circuits.Fusion

universe u

variable {U : Type u} {n : ℕ} {target : Set U} {input : Fin n → Set U}

/-- Compile an unrestricted pair cover to an ordinary acyclic set circuit, using one
propagation round per pair. Constants and binary unions are free. -/
noncomputable def PairCover.toCircuit (c : PairCover target input) :
    Circuit Monotone.signature n 1 :=
  (PairClosureCompiler.readFormula target input c.pairs ∅).toCircuit.comp
    (PairClosureCompiler.stageCircuit target input c.pairs c.pairs.length)

/-- The unrolled cover compiler uses exactly the square of the pair count in AND gates. -/
@[simp] theorem PairCover.cost_toCircuit (c : PairCover target input) :
    c.toCircuit.program.cost Monotone.andCost = c.pairs.length ^ 2 := by
  rw [PairCover.toCircuit, Circuit.cost_program_comp, Formula.cost_toCircuit,
    PairClosureCompiler.cost_readFormula, PairClosureCompiler.cost_stageCircuit,
    Nat.add_zero, pow_two]

/-- The acyclic circuit compiled from an unrestricted cover computes its target set. -/
@[simp] theorem PairCover.eval_toCircuit (c : PairCover target input) :
    c.toCircuit.eval (Monotone.setInterpretation U) input = fun _ => target := by
  obtain ⟨output, houtput⟩ := PairClosureCompiler.eval_stageCircuit target input c.pairs
    c.pairs.length
  have hrestrict : Fin.lastCases output
      (PairClosureCompiler.stages target input c.pairs c.pairs.length) ∘ Fin.castSucc =
        PairClosureCompiler.stages target input c.pairs c.pairs.length :=
    funext fun j => Fin.lastCases_castSucc (motive := fun _ => Set U) j
  funext i
  rw [PairCover.toCircuit, Circuit.eval_comp, houtput, Formula.eval_toCircuit,
    PairClosureCompiler.eval_readFormula, hrestrict, PairClosureCompiler.readState_stages,
    c.pairClosure_empty]

/-- The compiled circuit of a `t`-pair cover over `n` inputs has at most `4 (t + 1)² (n + t + 1)`
gates in total, counting unions and constants. -/
theorem PairCover.size_toCircuit_le (c : PairCover target input) :
    c.toCircuit.size ≤ 4 * (c.pairs.length + 1) ^ 2 * (n + c.pairs.length + 1) := by
  circuit_bound [PairCover.toCircuit, PairClosureCompiler.size_stageCircuit]

/-- Every unrestricted pair cover yields a quadratic upper bound for native AND complexity. -/
theorem PairCover.ecomplexityFrom_le_sq (c : PairCover target input) :
    ecomplexityFrom (Monotone.setInterpretation U) Monotone.andCost
      (fun _ : Unit => fun _ : Fin 1 => target) (fun _ => input) ≤
        (c.pairs.length : ℕ∞) ^ 2 := by
  have h := ecomplexityFrom_le_of_computesFrom (cost := Monotone.andCost)
    c.toCircuit (fun _ : Unit => c.eval_toCircuit)
  simpa only [PairCover.cost_toCircuit, Nat.cast_pow] using h

/-- **Quadratic completeness of Fusion**, in the native basis with free constants and unions.
No assumption on the carrier, target, or input-family size is needed with this convention. -/
theorem ecomplexityFrom_le_pairCoverComplexity_sq (target : Set U) (input : Fin n → Set U) :
    ecomplexityFrom (Monotone.setInterpretation U) Monotone.andCost
      (fun _ : Unit => fun _ : Fin 1 => target) (fun _ => input) ≤
        pairCoverComplexity target input ^ 2 := by
  by_cases htop : pairCoverComplexity target input = ⊤
  · simp [htop]
  have : Nonempty (PairCover target input) := ENat.iInf_natCast_ne_top.mp htop
  obtain ⟨c, hc⟩ := ENat.exists_eq_iInf (fun c : PairCover target input =>
    (c.pairs.length : ℕ∞))
  exact c.ecomplexityFrom_le_sq.trans_eq (congrArg (fun x => x ^ 2) hc)

end Cslib.Circuits.Fusion
