/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Refine
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMSolve
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Foundations.Data.List.RowMajorFinRange

/-!
# Cost-scaling solver, Word-RAM program, and polynomial-time Turing transfer

Defines the executable Goldberg–Tarjan integer cost-scaling solver (`refinePhase`, `costScale`,
`CostFlowInstance.solve`, `CostFlowInstance.answerWords`) and the compiled standard-basis Word-RAM
program (`program`), proving:
* `isMinCost_of_scaled_one_optimal` and `exists_compSlackness_of_scaled_one_optimal`: exact
  optimality and complementary slackness at `ε = 1` via Klein's negative-cycle criterion
  ([Klein1967]; [Schrijver2003], Section 12.2).
* `relabel_count_le_three_mul_n` and `refinePhase_spec`: sharp `3(n - 1)` per-vertex relabeling
  bound and `O(n³)` nonsaturating-push bound for one `refine(ε)` phase.
* `costScale_spec`: whole-algorithm exact optimality, complementary slackness, and geometric-series
  potential bounds `|π v| ≤ 12 n (n + 1) C`.
* `CostFlowInstance.solve_eq_none_iff` and `CostFlowInstance.solve_some_isMinCost`: exact
  two-phase feasibility and optimality characterization for arbitrary `CostFlowInstance`.
* `program_spec` and `computesListInTime_costScalingMinCostFlow`: unconditional
  `O(n³ log(n(C + 1) + 2))` Word-RAM execution certificate on `Basis.standard`.
* `not_readsWidth_program`, `isRandFree_program`, and `turingComputableInPolyTime_costScaling`:
  width-independence, determinism, and multi-tape Turing-machine polynomial-time transfer.

## Implementation notes

* All internal loop invariants, Phase-I helpers, and Word-RAM subroutine proofs live under
  `Internal/` and are imported privately here so the public module interface stays compact.
* `CostFlowInstance.answerWords` is `@[expose]` and depends only on `CostFlowInstance.solve`,
  allowing downstream callers (such as `MaxFlow`) to inspect the serialized output format.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.WordRAM
open Turing.MultiTapeTM

/-! ### Exact optimality and complementary slackness at `ε = 1` -/

section ScaledOptimality

variable {V : Type*} [Fintype V]

private theorem resCost_scaledNetwork (M : CostNetwork V ℤ) (a : ResArc V) :
    (scaledNetwork M).resCost a = ((Fintype.card V + 1 : ℕ) : ℤ) * M.resCost a := by
  rcases a with ⟨u, v, b⟩
  cases b <;> simp [CostNetwork.resCost, scaledNetwork]

private theorem walkCost_scaledNetwork (M : CostNetwork V ℤ) :
    ∀ arcs : List (ResArc V),
      (scaledNetwork M).walkCost arcs = ((Fintype.card V + 1 : ℕ) : ℤ) * M.walkCost arcs
  | [] => by simp [CostNetwork.walkCost]
  | a :: rs => by
    rw [CostNetwork.walkCost_cons, CostNetwork.walkCost_cons, resCost_scaledNetwork,
      walkCost_scaledNetwork M rs, ← Int.mul_add]

/-- **Exact optimality at `ε = 1` via Klein's negative-cycle theorem** ([Klein1967]):
if a feasible flow `f` is `1`-optimal for `scaledNetwork M`, then `f` has minimum cost on `M`. -/
theorem isMinCost_of_scaled_one_optimal {M : CostNetwork V ℤ} {f : M.Flow} {π : V → ℤ}
    (hopt : ∀ a : ResArc V, 0 < f.resCap a → -1 ≤ resReducedCost (scaledNetwork M) π a) :
    f.IsMinCost := by
  rw [CostNetwork.isMinCost_iff_not_exists_negCycle]
  rintro ⟨arcs, hc, hneg⟩
  have hlen : arcs.length ≤ Fintype.card V := by
    cases arcs with
    | nil => exact hc.elim
    | cons a rest => simpa [List.length_map] using hc.2.length_le_card
  have hlb : (arcs.length : ℤ) * (-1) ≤ (arcs.map (resReducedCost (scaledNetwork M) π)).sum := by
    classical
    have hnd := Flow.isResCycle_nodup hc
    rw [← List.sum_toFinset _ hnd]
    calc (arcs.length : ℤ) * (-1)
        = (arcs.toFinset.card : ℤ) * (-1) := by rw [List.toFinset_card_of_nodup hnd]
      _ = ∑ _ ∈ arcs.toFinset, (-1 : ℤ) := by simp
      _ ≤ ∑ a ∈ arcs.toFinset, resReducedCost (scaledNetwork M) π a :=
          Finset.sum_le_sum fun a ha =>
            hopt a (Flow.pos_resCap_of_mem_isResCycle hc (List.mem_toFinset.mp ha))
  rw [sum_resReducedCost_isResCycle (scaledNetwork M) π hc, walkCost_scaledNetwork,
    mul_neg_one] at hlb
  have hmul : ((Fintype.card V + 1 : ℕ) : ℤ) * M.walkCost arcs ≤ -((Fintype.card V + 1 : ℕ) : ℤ) :=
    (Int.mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt hneg) (Int.natCast_nonneg _)).trans
      (mul_neg_one _).le
  exact Nat.not_lt_of_ge hlen (Int.ofNat_le.mp (neg_le_neg_iff.mp (hlb.trans hmul)))

/-- **Complementary slackness at `ε = 1`** ([Schrijver2003], Section 12.2, Corollary 12.1a):
any feasible flow `1`-optimal for `scaledNetwork M` admits exact complementary-slackness
potentials on `M`. -/
theorem exists_compSlackness_of_scaled_one_optimal {M : CostNetwork V ℤ} {f : M.Flow} {π : V → ℤ}
    (hopt : ∀ a : ResArc V, 0 < f.resCap a → -1 ≤ resReducedCost (scaledNetwork M) π a) :
    ∃ πStar : V → ℤ, M.CompSlackness f πStar :=
  (CostNetwork.isMinCost_iff_exists_compSlackness f).mp (isMinCost_of_scaled_one_optimal hopt)

end ScaledOptimality

/-! ### Pure `refine(ε)`, `costScale`, and two-phase `CostFlowInstance.solve` -/

section PureSolver

/-- Execute one full Goldberg–Tarjan `refine(ε)` phase starting from pseudoflow `f₀` and
potentials `π₀`. -/
def refinePhase {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : Pseudoflow M) (π₀ : Fin n → ℤ) :
    RefineState M :=
  Internal.refineLoop M ε (3 * n * n * n + n + 1) (Internal.initRefineState M f₀ π₀)

/-- Sharp per-vertex relabeling bound: every vertex is relabeled at most `3 * (n - 1)` times
during `refinePhase M ε (ofFlow f₀) π₀` when `(f₀, π₀)` is `(2ε)`-optimal. -/
theorem relabel_count_le_three_mul_n {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) (v : Fin n) :
    (refinePhase M ε (ofFlow f₀) π₀).relCount v ≤ 3 * (n - 1) :=
  (Internal.refinePhase_inv hε hopt).1.relBound v

/-- Complete phase specification for `refinePhase M ε (ofFlow f₀) π₀`:
produces a feasible `ε`-optimal flow with valid admissible-DAG topological order, at most
`3 * n * (n - 1)` total relabels, at most `3 * n ^ 3` nonsaturating pushes, and per-vertex
potential decrease at most `3 * (n - 1) * ε`. -/
theorem refinePhase_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    (∀ v, (refinePhase M ε (ofFlow f₀) π₀).flow.excess v = 0) ∧
      (refinePhase M ε (ofFlow f₀) π₀).flow.IsEpsOptimal
        (refinePhase M ε (ofFlow f₀) π₀).pi (ε : ℤ) ∧
      AdmissibleOrdered (refinePhase M ε (ofFlow f₀) π₀).flow
        (refinePhase M ε (ofFlow f₀) π₀).pi (refinePhase M ε (ofFlow f₀) π₀).ord ∧
      (∑ v : Fin n, (refinePhase M ε (ofFlow f₀) π₀).relCount v) ≤ 3 * n * (n - 1) ∧
      (refinePhase M ε (ofFlow f₀) π₀).nonsatPushes ≤ 3 * n ^ 3 ∧
      (∀ v, 0 ≤ π₀ v - (refinePhase M ε (ofFlow f₀) π₀).pi v ∧
        π₀ v - (refinePhase M ε (ofFlow f₀) π₀).pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ)) :=
  Internal.refinePhase_core_bounds hε hopt

/-- Executable Goldberg–Tarjan integer cost-scaling algorithm on `M` starting from a pseudoflow
`f₀` (interpreted on `scaledNetwork M`, which shares capacities and balances with `M`). -/
def costScale {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f₀ : Pseudoflow M) :
    Pseudoflow (scaledNetwork M) × (Fin n → ℤ) :=
  Internal.costScaleLoop (scaledNetwork M) (Internal.maxScaledCost M).size (Internal.initScale M)
    ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)

/-- **Whole-algorithm correctness & geometric-series potential bound for `costScale`:**
produces an optimal feasible flow `f` on `M` certified by `1`-optimal scaled potentials `π`
satisfying `|π v| ≤ 12 * n * (n + 1) * C` and `|c̃_π a| ≤ (24 * n + 1) * (n + 1) * C`. -/
theorem costScale_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {C : ℕ}
    (hC : ∀ u v, (M.cost u v).natAbs ≤ C) (f₀ : M.Flow) :
    ∃ f : M.Flow,
      f.toFun = (costScale M (ofFlow f₀)).fst.toFun ∧
      f.IsMinCost ∧
      (∃ πStar : Fin n → ℤ, M.CompSlackness f πStar) ∧
      (∀ a : ResArc (Fin n), 0 < f.resCap a →
        -1 ≤ resReducedCost (scaledNetwork M) (costScale M (ofFlow f₀)).snd a) ∧
      (∀ v, ((costScale M (ofFlow f₀)).snd v).natAbs ≤ 12 * n * (n + 1) * C) ∧
      (∀ a : ResArc (Fin n),
        (resReducedCost (scaledNetwork M) (costScale M (ofFlow f₀)).snd a).natAbs ≤
          (24 * n + 1) * (n + 1) * C) := by
  let f₀Sc : (scaledNetwork M).Flow := ⟨f₀.toFun, f₀.le_cap, f₀.balance_eq⟩
  have hmax_le : Internal.maxScaledCost M ≤ (n + 1) * C := Finset.sup_le fun p _ => by
    simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left (n + 1) (hC p.fst p.snd)
  obtain ⟨hex, hopt1, hpi_rng⟩ :=
    Internal.costScaleLoop_spec (M := scaledNetwork M) (Internal.maxScaledCost M).size f₀Sc
      (fun _ => 0) (Internal.isEpsOptimal_init_zero_pi M f₀Sc)
  set res := costScale M (ofFlow f₀)
  let fSc := Internal.pseudoflowToFlow res.fst hex
  let f : M.Flow := ⟨fSc.toFun, fSc.le_cap, fSc.balance_eq⟩
  have hpi_abs : ∀ v, (res.snd v).natAbs ≤ 6 * n * (n + 1) * C := fun v => by
    obtain ⟨hlo, hhi⟩ := hpi_rng v
    simp only [zero_sub] at hlo hhi
    rw [← Int.ofNat_natAbs_of_nonpos (neg_nonneg.mp hlo), ← Nat.cast_mul] at hhi
    exact ((Int.ofNat_le.mp hhi).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.sub_le n 1))
      ((Internal.two_pow_size_sub_one_le _).trans (Nat.mul_le_mul_left 2 hmax_le)))).trans
      (by rw [← Nat.mul_assoc, Nat.mul_right_comm 3 n 2, ← Nat.mul_assoc])
  refine ⟨f, rfl, isMinCost_of_scaled_one_optimal hopt1,
    exists_compSlackness_of_scaled_one_optimal hopt1, hopt1,
    fun v => (hpi_abs v).trans (Nat.mul_le_mul_right C (Nat.mul_le_mul_right (n + 1)
      (Nat.mul_le_mul_right n (Nat.le_of_ble_eq_true rfl)))), fun a => ?_⟩
  have hrc_cost : ((scaledNetwork M).resCost a).natAbs ≤ (n + 1) * C :=
    CostNetwork.resCost_natAbs_le (scaledNetwork M) (fun u v => by
      simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left (n + 1) (hC u v)) a
  have htri : (resReducedCost (scaledNetwork M) res.snd a).natAbs ≤
      (1 + 6 * n + 6 * n) * ((n + 1) * C) := by
    rw [Nat.add_mul, Nat.add_mul, one_mul, ← Nat.mul_assoc]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hrc_cost (hpi_abs a.src))) (hpi_abs a.dst))
  exact htri.trans ((Nat.mul_le_mul_right ((n + 1) * C) (by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_comm 1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_of_ble_eq_true rfl)) 1)).trans
    (Nat.mul_assoc (24 * n + 1) (n + 1) C).symm.le)

/-- Complete two-phase executable solver on `inst : CostFlowInstance`: returns `none` if infeasible
and `some (f, π)` (optimal flow matrix and `1`-optimal scaled potentials) if feasible. -/
def CostFlowInstance.solve (inst : CostFlowInstance) :
    Option ((Fin inst.n → Fin inst.n → ℕ) × (Fin inst.n → ℤ)) :=
  if hn : inst.n = 0 then
    some (fun u _ => Fin.elim0 (hn ▸ u), fun u => Fin.elim0 (hn ▸ u))
  else if Internal.balanceCheck inst then
    let M₁ := Internal.phase1Network inst
    let fz : Pseudoflow M₁ := ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩
    let res₁ := costScale M₁ fz
    if decide (Internal.Phase1Saturated inst res₁.fst.toFun) then
      let res₂ := costScale inst.toCostNetwork
        (Internal.restrictPhase1Pseudoflow inst ⟨res₁.fst.toFun, res₁.fst.le_cap⟩)
      some (res₂.fst.toFun, res₂.snd)
    else none
  else none

/-- Encoded Word-RAM output list: `[]` when infeasible, or
`1 :: flattenFlow ++ encodedScaledPotentials` (length `1 + n² + n`) when feasible. -/
@[expose] def CostFlowInstance.answerWords (inst : CostFlowInstance) : List ℕ :=
  match inst.solve with
  | none => []
  | some res =>
    1 :: (((List.finRange inst.n).flatMap fun u =>
            (List.finRange inst.n).map fun v => res.fst u v) ++
          ((List.finRange inst.n).map fun v => Signed.encode (res.snd v)))

private theorem phase1_costScale_spec (inst : CostFlowInstance) :
    ∃ g : (Internal.phase1Network inst).Flow,
      g.toFun =
        (costScale (Internal.phase1Network inst)
          ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.toFun ∧
      g.IsMinCost := by
  obtain ⟨g, hgeq, hgmin, _, _, _, _⟩ :=
    costScale_spec (Internal.phase1_cost_le_one inst) (Internal.phase1WitnessFlow inst)
  exact ⟨g, hgeq, hgmin⟩

theorem CostFlowInstance.solve_eq_none_iff (inst : CostFlowInstance) :
    inst.solve = none ↔ ¬ Nonempty inst.toCostNetwork.Flow := by
  unfold CostFlowInstance.solve
  by_cases hn : inst.n = 0
  · simp only [hn, ↓reduceDIte, reduceCtorEq, false_iff, not_not]
    exact ⟨⟨fun u _ => Fin.elim0 (hn ▸ u), fun u _ => Fin.elim0 (hn ▸ u),
      fun v => Fin.elim0 (hn ▸ v)⟩⟩
  · simp only [hn, ↓reduceDIte]
    by_cases hbc : Internal.balanceCheck inst = true
    · simp only [hbc, ↓reduceIte]
      obtain ⟨g, hgeq, hgmin⟩ := phase1_costScale_spec inst
      split_ifs with hsat
      · simp only [false_iff, not_not]
        exact ⟨Internal.restrictPhase1Flow inst g (hgeq.symm ▸ of_decide_eq_true hsat)⟩
      · simp only [true_iff]
        rintro ⟨f⟩
        have hsat_g := Internal.phase1_saturated_of_feasible_minCost inst g hgmin f
        exact hsat (decide_eq_true (hgeq ▸ hsat_g))
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte, true_iff]
      rintro ⟨f⟩
      exact hbc (Internal.balanceCheck_of_flow inst f)

theorem CostFlowInstance.solve_some_isMinCost {inst : CostFlowInstance}
    {res : (Fin inst.n → Fin inst.n → ℕ) × (Fin inst.n → ℤ)} (h : inst.solve = some res) :
    ∃ f : inst.toCostNetwork.Flow,
      f.toFun = res.fst ∧ f.IsMinCost ∧
      (∃ πStar : Fin inst.n → ℤ, inst.toCostNetwork.CompSlackness f πStar) ∧
      ∀ a : ResArc (Fin inst.n), 0 < f.resCap a →
        -1 ≤ resReducedCost (scaledNetwork inst.toCostNetwork) res.snd a := by
  unfold CostFlowInstance.solve at h
  by_cases hn : inst.n = 0
  · simp only [hn, ↓reduceDIte, Option.some.injEq] at h
    subst h
    refine ⟨⟨fun u _ => Fin.elim0 (hn ▸ u), fun u _ => Fin.elim0 (hn ▸ u),
      fun v => Fin.elim0 (hn ▸ v)⟩, rfl, fun g => ?_, ⟨fun v => Fin.elim0 (hn ▸ v),
      fun u _ => Fin.elim0 (hn ▸ u), fun u _ => Fin.elim0 (hn ▸ u)⟩,
      fun a _ => Fin.elim0 (hn ▸ a.src)⟩
    have h0 : ∀ x : inst.toCostNetwork.Flow, x.totalCost = 0 := fun x =>
      Finset.sum_eq_zero fun u _ => Fin.elim0 (hn ▸ u)
    rw [h0, h0]
  · simp only [hn, ↓reduceDIte] at h
    by_cases hbc : Internal.balanceCheck inst = true
    · simp only [hbc, ↓reduceIte] at h
      obtain ⟨g, hgeq, _⟩ := phase1_costScale_spec inst
      split_ifs at h with hsat
      · obtain ⟨rfl⟩ := Option.some.inj h
        let f₀ : inst.toCostNetwork.Flow :=
          Internal.restrictPhase1Flow inst g (hgeq.symm ▸ of_decide_eq_true hsat)
        have hf₀_eq :
            Internal.restrictPhase1Pseudoflow inst
              ⟨(costScale (Internal.phase1Network inst)
                  ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.toFun,
               (costScale (Internal.phase1Network inst)
                  ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩).fst.le_cap⟩ = ofFlow f₀ := by
          apply Internal.pseudoflow_ext
          funext u v
          exact (congrFun (congrFun hgeq u.castSucc) v.castSucc).symm
        obtain ⟨f, hfeq, hfmin, hfcs, h1opt, _, _⟩ :=
          costScale_spec inst.cost_natAbs_le_maxAbsCost f₀
        refine ⟨f, ?_, hfmin, hfcs, ?_⟩
        · change f.toFun = (costScale inst.toCostNetwork _).fst.toFun
          rw [hf₀_eq, hfeq]
        · intro a ha
          change -1 ≤ resReducedCost (scaledNetwork inst.toCostNetwork)
            (costScale inst.toCostNetwork _).snd a
          rw [hf₀_eq]
          exact h1opt a ha
    · simp [hbc] at h

end PureSolver

/-! ### Compiled Word-RAM program and Turing-machine polynomial-time transfer -/

section WordRAMProgram

/-- Fixed deterministic standard-basis Word-RAM program solving minimum-cost flow. -/
def program : Program .standard 38 :=
  Internal.solver.program Internal.outBase

private theorem answerWords_eq_solveNonZeroOutput {inst : CostFlowInstance} (hn : 0 < inst.n) :
    inst.answerWords = Internal.solveNonZeroOutput inst := by
  have hne : inst.n ≠ 0 := Nat.ne_of_gt hn
  unfold CostFlowInstance.answerWords CostFlowInstance.solve Internal.solveNonZeroOutput costScale
  simp only [hne, ↓reduceDIte]
  cases hbc : Internal.balanceCheck inst
  · simp
  · simp only [↓reduceIte]
    split_ifs <;> rfl

private theorem length_answerWords_le (inst : CostFlowInstance) :
    inst.answerWords.length ≤ 1 + inst.n * inst.n + inst.n := by
  unfold CostFlowInstance.answerWords
  cases inst.solve with
  | none => exact Nat.zero_le _
  | some res =>
    simp only [List.length_cons, List.length_append, List.length_flatMap_finRange,
      List.length_map, List.length_finRange]
    rw [Nat.add_comm _ 1, ← Nat.add_assoc]

/-- **`O(n³ log(n(C + 1) + 2))` Word-RAM execution certificate (`ExecutesList`).** -/
theorem program_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) :
    ∃ steps ≤ mcfTime inst.n inst.maxAbsCost,
      ExecutesList w program (.init inst.encode) inst.answerWords steps := by
  obtain ⟨x₁, hx₁_ex, hx₁_c⟩ := Internal.setupCode_spec inst hw
  have hsol : ∃ y, ExecWithin w Internal.solver (.init inst.encode) y
      (4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
        500 * (inst.n + 1) ^ 3 + 25) ∧
      Internal.CtxInv inst y ∧ outputList y.mem (y.regs Internal.outBase) = inst.answerWords := by
    rcases Nat.eq_zero_or_pos inst.n with hn0 | hn_pos
    · obtain ⟨y, hy_ex, hy_c, hy_out⟩ := Internal.zeroNOutCode_spec inst hw hx₁_c
      have hbr := ExecWithin.branch_pos (cond := .eq Internal.rNOrig Internal.cZero)
        (neg := Internal.solveNonZeroCode)
        (by simp [Cond.holds_eq, hx₁_c.hrNOrig, hx₁_c.hcZero, hn0]) hy_ex
      have hans0 : inst.answerWords = [1] := by
        unfold CostFlowInstance.answerWords CostFlowInstance.solve
        simp [hn0]
      exact ⟨y, (hx₁_ex.seq hbr).mono
        ((Nat.le_of_ble_eq_true rfl : 17 + (1 + 3) ≤ 25).trans (Nat.le_add_left 25 _)),
        hy_c, hy_out.trans hans0.symm⟩
    · obtain ⟨y, hy_ex, hy_c, hy_out⟩ := Internal.solveNonZeroCode_spec inst hw hin hn_pos hx₁_c
      have hbr := ExecWithin.branch_neg (cond := .eq Internal.rNOrig Internal.cZero)
        (pos := Internal.zeroNOutCode)
        (by
          simp only [Cond.holds_eq, hx₁_c.hrNOrig, hx₁_c.hcZero]
          exact Nat.ne_of_gt hn_pos) hy_ex
      exact ⟨y, (hx₁_ex.seq hbr).mono (by
        rw [Nat.add_comm 17, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _),
        hy_c, hy_out.trans (answerWords_eq_solveNonZeroOutput hn_pos).symm⟩
  obtain ⟨y, ⟨steps, hsteps, hex⟩, hy_c, hy_out⟩ := hsol
  have hfit : Fits w (y.regs Internal.outBase +
      (outputList y.mem (y.regs Internal.outBase)).length) := by
    rw [hy_out, hy_c.houtBase]
    exact Internal.fits_outAddr_add hw ((length_answerWords_le inst).trans (by
      rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _))
  refine ⟨steps + 1, (Nat.add_le_add_right hsteps 1).trans ?_,
    hy_out ▸ hex.executesList Internal.outBase hfit⟩
  rw [mcfTime, Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)))
    ((Nat.add_le_add_left (Nat.le_mul_of_pos_right 26
        (Nat.one_le_pow 3 (inst.n + 1) (Nat.succ_pos _))) _).trans
      ((Nat.add_mul 500 26 ((inst.n + 1) ^ 3)).symm.le.trans
        (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl : 500 + 26 ≤ 50000))))

/-- Fixed-program `Program.ComputesListInTime` certificate for deterministic integer cost-scaling
minimum-cost flow on `Basis.standard`. -/
theorem computesListInTime_costScalingMinCostFlow :
    program.ComputesListInTime (fun _ inst => inst.encode)
      (fun inst _ => mcfTime inst.n inst.maxAbsCost)
      (fun inst w => Fits w inst.wordBound)
      CostFlowInstance.answerWords := by
  intro inst w hw hin
  obtain ⟨steps, hle, hex⟩ := program_spec inst hw hin
  exact ⟨steps, hex, hle⟩

/-- `program` does not inspect the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree := by
  rw [program, Code.isRandFree_program]
  decide +kernel

private theorem mem_encode_cap (inst : CostFlowInstance) (u v : Fin inst.n) :
    inst.cap u v ∈ inst.encode :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩)))

private theorem mem_encode_cost (inst : CostFlowInstance) (u v : Fin inst.n) :
    Signed.encode (inst.cost u v) ∈ inst.encode :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩)))

private theorem val_lt_two_pow_encLen {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < 2 ^ (encList encNat l).length :=
  lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true rfl) (by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun v => (encNat v).length) hx)).trans
        (sum_length_le_length_encList encNat l)))

private theorem encLen_ge_encode_len (inst : CostFlowInstance) :
    1 + 2 * inst.n * inst.n + inst.n ≤ (encCostFlowInstance inst).length :=
  inst.length_encode ▸ length_le_length_encList encNat inst.encode

private theorem n_le_encLen (inst : CostFlowInstance) :
    inst.n ≤ (encCostFlowInstance inst).length :=
  (Nat.le_add_left _ _).trans (encLen_ge_encode_len inst)

private theorem maxAbsCost_le_two_pow_encLen (inst : CostFlowInstance) :
    inst.maxAbsCost ≤ 2 ^ (encCostFlowInstance inst).length :=
  Finset.sup_le fun p _ => (by
    unfold Signed.encode
    split_ifs
    · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)).trans (Nat.le_succ _)
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos 1) :
      (inst.cost p.fst p.snd).natAbs ≤ Signed.encode (inst.cost p.fst p.snd)).trans
    (val_lt_two_pow_encLen (mem_encode_cost inst p.fst p.snd)).le

private theorem mul3_le {a b c P k1 k2 k3 : ℕ} (ha : a ≤ k1 * P) (hb : b ≤ k2 * P)
    (hc : c ≤ k3 * P) : a * b * c ≤ (k1 * k2 * k3) * P ^ 3 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  rwa [Nat.mul_mul_mul_comm k1 P k2 P, Nat.mul_mul_mul_comm (k1 * k2) (P * P) k3 P,
    ← Nat.pow_two, ← pow_succ] at h

private theorem wordBound_lt_two_pow_encLen (inst : CostFlowInstance) :
    inst.wordBound < 2 ^ (3 * (encCostFlowInstance inst).length + 16) := by
  set P := 2 ^ (encCostFlowInstance inst).length
  have h1P : 1 ≤ P := Nat.one_le_two_pow
  have hnP : inst.n ≤ P := (n_le_encLen inst).trans Nat.lt_two_pow_self.le
  have hadd (c : ℕ) {a} (ha : a ≤ P) : a + c ≤ (c + 1) * P :=
    (Nat.add_le_add ha (Nat.le_mul_of_pos_right c h1P)).trans
      (by rw [Nat.succ_mul c, Nat.add_comm])
  have ht1 := mul3_le ((Nat.mul_le_mul_left 8 ((Nat.add_le_add (Nat.mul_le_mul_left 24 hnP)
      (Nat.mul_le_mul_left 2 h1P)).trans (Nat.add_mul 24 2 P).symm.le)).trans
      (Nat.mul_assoc 8 26 P).symm.le) (hadd 2 hnP) (hadd 2 (maxAbsCost_le_two_pow_encLen inst))
  have hcapP : inst.maxCap ≤ P := Finset.sup_le fun p _ =>
    (val_lt_two_pow_encLen (mem_encode_cap inst p.fst p.snd)).le
  have ht2 := mul3_le ((Nat.mul_le_mul_left 16 (hadd 1 hnP)).trans (Nat.mul_assoc 16 2 P).symm.le)
    (hadd 1 hnP) (hadd 2 hcapP)
  rw [Nat.mul_assoc 16, ← Nat.pow_two] at ht2
  rw [CostFlowInstance.wordBound, pow_add, pow_mul', Nat.mul_comm _ (2 ^ 16)]
  have hsum := Nat.add_le_add (Nat.add_le_add ht1 ht2)
    (Nat.le_mul_of_pos_right 32 (Nat.one_le_pow 3 P h1P))
  rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.lt_of_le_of_lt hsum
    (Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.one_le_pow 3 P h1P))

private theorem log_cost_le_encLen (inst : CostFlowInstance) :
    Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) ≤
      2 * (encCostFlowInstance inst).length + 3 := by
  set P := 2 ^ (encCostFlowInstance inst).length
  have h1P : 1 ≤ P := Nat.one_le_two_pow
  have h2P {a} (ha : a ≤ P) : a + 1 ≤ 2 * P :=
    (Nat.add_le_add ha h1P).trans (Nat.two_mul P).symm.le
  refine (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) ?_).le
  rw [pow_add, Nat.two_mul, pow_add, Nat.mul_comm _ (2 ^ 3)]
  have h6 := Nat.add_le_add ((Nat.mul_le_mul (h2P ((n_le_encLen inst).trans Nat.lt_two_pow_self.le))
      (h2P (maxAbsCost_le_two_pow_encLen inst))).trans (Nat.mul_mul_mul_comm 2 P 2 P).le)
    (Nat.le_mul_of_pos_right 2 (Nat.mul_pos h1P h1P))
  rw [← Nat.add_mul] at h6
  exact Nat.lt_of_le_of_lt h6
    (Nat.mul_lt_mul_of_pos_right (Nat.le_of_ble_eq_true rfl) (Nat.mul_pos h1P h1P))

/-- **Unconditional multi-tape Turing-machine polynomial-time transfer:**
minimum-cost flow (`CostFlowInstance.answerWords`) is computable in polynomial time on a
deterministic multi-tape Turing machine via `WordRAM.Turing.ListOutput`. -/
theorem turingComputableInPolyTime_costScaling :
    Turing.MultiTapeTM.ComputableInPolyTime CostFlowInstance.answerWords
      encCostFlowInstance (encList encNat) := by
  let L : CostFlowInstance → ℕ := fun inst => (encCostFlowInstance inst).length
  obtain ⟨width, hwidth_tm, hwidth_ge⟩ := exists_unary_majorant
    (show PolyBounded L (fun inst => 3 * L inst + 16) by growth_poly)
  have hallowed : ∀ inst : CostFlowInstance, Fits (width inst) inst.wordBound := fun inst =>
    lt_of_lt_of_le (wordBound_lt_two_pow_encLen inst)
      (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true rfl) (hwidth_ge inst))
  have hfits : ∀ inst : CostFlowInstance, InputFits (width inst) inst.encode := fun inst =>
    inputFits_of_length_encList_le
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos 2)).trans ((Nat.le_add_right _ 16).trans
        (hwidth_ge inst)))
  have hencode : Turing.MultiTapeTM.ComputableInPolyTime CostFlowInstance.encode
      encCostFlowInstance (encList encNat) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.id' (encIn := encCostFlowInstance)).of_enc_eq
      fun _ => rfl
  have htime : PolyBounded L (fun inst => mcfTime inst.n inst.maxAbsCost) := by
    unfold mcfTime
    growth_poly [n_le_encLen, log_cost_le_encLen]
  have hlen : PolyBounded L (fun inst => inst.answerWords.length) := by
    growth_poly [length_answerWords_le, n_le_encLen]
  exact computesListInTime_costScalingMinCostFlow.turingComputableInPolyTime_of_width
    Cslib.WordRAM.checkedOp_polyTime hwidth_tm hallowed hfits hencode htime hlen

end WordRAMProgram

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
