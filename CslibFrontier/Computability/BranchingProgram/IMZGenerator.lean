/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Extractor.Trevisan
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Impagliazzo–Meka–Zuckerman (FOCS 2012) PRG for general branching programs

This module formalizes the Impagliazzo–Meka–Zuckerman [ImpagliazzoMekaZuckerman2012]
pseudorandom generator for arbitrary-order deterministic branching programs
(`Cslib.BranchingPrograms.BranchingProgram`) of size at most `S` on `n` Boolean inputs, with
explicit seed length `(⌊√S⌋ + 1) · 2 ^ (O(√(log₂(n + S + invEps))))` (`imzSeedLength`), fooling
every size-`S` branching program to within additive error `1 / (invEps + 1)`:

1. **Heavy/light variable split and compressed residual transition summaries:**
   With degree threshold `S / B` (`B = ⌊√S⌋ + 1`), at most `B - 1` variables are heavy. For any
   bucket `B_j` containing at most `t_heavy` heavy variables and at most `M_light` light query
   nodes, fixing all inputs outside `B_j` compresses `P` into a transition summary of at most
   `(M_light + 2) ^ ((2 * M_light + 1) * 2 ^ t_heavy)` possibilities, and `P` depends on at most
   `M_light + t_heavy` variables inside `B_j`.
2. **IMZ12 PRG construction and hybrid fooling proof (`imzSeedLength`, `imzPRG`, `imzPRGBits`,
   `imzPRG_fools_branchingProgram`):**
   Partitions `Fin n` into `r = 2 ^ ⌈log₂(B · 2 ^ s_sqrt)⌉` buckets via a `6 * L`-wise independent
   `trinomialPolyHash`, extracts per-bucket `(M_light + t_heavy)`-wise independent hash seeds from
   a shared uniform source `X` using independent seeds `Y_0, …, Y_{r - 1}` of
   `Cslib.Probability.trevisanExtractor`, and proves additive fooling error `≤ 1 / (invEps + 1)`
   via `k`-wise independent bucket concentration (`dens_kWise_heavyBucket_le`,
   `dens_kWise_weightedBucket_le`), the min-entropy chain rule
   (`minEntropy_map_conditionalSnd_ge_of_apply_ge`), and `isExtractor_trevisanExtractor`.
3. **Sublinear seed length for subquadratic branching programs (`imzSeedLength_le`,
   `imzSeedLength_le_rpow_of_subquadratic`, `imzSeedLength_sublinear_of_subquadratic`):**
   Establishes `imzSeedLength n S invEps ≤ 2 ^ 16 * (⌊√S⌋ + 1) * 2 ^ (2 * (⌊√L⌋ + 1)) * L ^ 2`,
   yielding `imzSeedLength n ⌊n ^ (2 - ε)⌋₊ (n ^ c) ≤ 2 ^ 19 * n ^ (1 - min (ε / 4) (1 / 4))` and
   hence genuine `o(n)` sublinearity whenever `S ≤ n ^ (2 - ε)` (`ε > 0`) and `invEps ≤ n ^ c`.
   As in `ForbesKelleyPRG` and `ModCompositePolyPRG.Generator`, evaluation running time /
   polynomial-time constructibility (e.g., `WordRAM` or `MultiTapeTM` time bounds) is not
   certified here, although `imzPRGBits` gives a bit-exact executable word-level evaluator.

## Main definitions

* `Cslib.BranchingPrograms.imzSeedLength`, `Cslib.BranchingPrograms.imzPRG`,
  `Cslib.BranchingPrograms.imzPRGBits`: IMZ12 seed length and typed/word-level PRG evaluators.

## Main results

* `Cslib.BranchingPrograms.imzPRGBits_eq`: executable word-level PRG agrees with `imzPRG`.
* `Cslib.BranchingPrograms.imzPRG_fools_branchingProgram`: `imzPRG` fools every
  `BranchingProgram (Fin n) Bool` of size `≤ S` within `1 / (invEps + 1)`.
* `Cslib.BranchingPrograms.imzSeedLength_le`,
  `Cslib.BranchingPrograms.imzSeedLength_le_rpow_of_subquadratic`,
  `Cslib.BranchingPrograms.imzSeedLength_sublinear_of_subquadratic`: explicit polynomial-in-`√S`
  and `o(n)` sublinear seed-length bounds for subquadratic branching programs.

## References

* [R. Impagliazzo, R. Meka, D. Zuckerman, *Pseudorandomness from
  Shrinkage*][ImpagliazzoMekaZuckerman2012], FOCS 2012.
* [R. Raz, O. Reingold, S. Vadhan, *Extracting All the Randomness and Reducing the Error in
  Trevisan's Extractors*][RazReingoldVadhan2002].
* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001].
-/

namespace Cslib.BranchingPrograms

open Finset Fintype Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF

/-! ### Section 1: Node degrees, heavy/light split, and residual transition summaries -/

section ResidualSummary

/-- Extract the step at node `v : Fin s` from `Nodes ι α s`, with successors in `Fin v.val`. -/
private def BranchingProgram.Nodes.stepAt {ι α : Type*} :
    {s : ℕ} → BranchingProgram.Nodes ι α s → (v : Fin s) → BranchingProgram.Step ι α (Fin v.val)
  | _, .empty, v => v.elim0
  | _, .node P step, v => Fin.lastCases step (fun w => P.stepAt w) v

/-- Optional variable queried by node `v : Fin s` of `Nodes ι α s`. -/
private def BranchingProgram.Nodes.queryVar {ι α : Type*} :
    {s : ℕ} → BranchingProgram.Nodes ι α s → Fin s → Option ι
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases (match step with | .sink _ => none | .branch i _ => some i) P.queryVar v

private theorem BranchingProgram.Nodes.queryVar_eq_stepAt {ι α : Type*} :
    ∀ {s : ℕ} (P : BranchingProgram.Nodes ι α s) (v : Fin s),
      P.queryVar v = match P.stepAt v with | .sink _ => none | .branch i _ => some i
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      simp only [BranchingProgram.Nodes.queryVar, BranchingProgram.Nodes.stepAt, Fin.lastCases_last]
      cases step <;> rfl
    | cast w =>
      simp only [BranchingProgram.Nodes.queryVar, BranchingProgram.Nodes.stepAt,
        Fin.lastCases_castSucc, P.queryVar_eq_stepAt w]
      cases P.stepAt w <;> rfl

private theorem BranchingProgram.Nodes.eval_eq_stepAt {ι α : Type*} (x : ι → α) :
    ∀ {s : ℕ} (P : BranchingProgram.Nodes ι α s) (v : Fin s),
      P.eval x v = match P.stepAt v with
        | .sink b => b
        | .branch i next => P.eval x ((next (x i)).castLT ((next (x i)).isLt.trans v.isLt))
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [BranchingProgram.Nodes.stepAt]
      | branch i next =>
        simp only [BranchingProgram.Nodes.stepAt, Fin.lastCases_last,
          BranchingProgram.Nodes.eval_node_last_branch]
        exact (BranchingProgram.Nodes.eval_node_castSucc P (.branch i next) x (next (x i))).symm
    | cast w =>
      simp only [BranchingProgram.Nodes.stepAt, Fin.lastCases_castSucc,
        BranchingProgram.Nodes.eval_node_castSucc, eval_eq_stepAt x P w]
      cases P.stepAt w with
      | sink b => rfl
      | branch i next => exact (BranchingProgram.Nodes.eval_node_castSucc P step x _).symm

/-- Optional variable queried by node `v` of `P`. -/
private def BranchingProgram.queryVar {ι α : Type*} (P : BranchingProgram ι α) (v : Fin P.size) :
    Option ι :=
  P.nodes.queryVar v

private theorem BranchingProgram.queryVar_eq_stepAt {ι α : Type*} (P : BranchingProgram ι α)
    (v : Fin P.size) :
    P.queryVar v = match P.nodes.stepAt v with | .sink _ => none | .branch i _ => some i := by
  dsimp only [BranchingProgram.queryVar]
  rw [P.nodes.queryVar_eq_stepAt v]
  cases P.nodes.stepAt v <;> rfl

/-- Number of nodes of `P` that query coordinate `i : Fin n`. -/
private def BranchingProgram.varDegree {n : ℕ} (P : BranchingProgram (Fin n) Bool) (i : Fin n) :
    ℕ :=
  #(Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i)

/-- The sum of variable degrees is at most `P.size`. -/
private theorem BranchingProgram.sum_varDegree_le {n : ℕ} (P : BranchingProgram (Fin n) Bool) :
    ∑ i : Fin n, P.varDegree i ≤ P.size := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i) :=
    fun _ _ _ _ hij => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hij (Option.some.inj (h1.symm.trans h2))
  exact (Finset.card_biUnion hdisj).symm.trans_le
    ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))

/-- Heavy variables of `P` at cutoff `B`: coordinates queried strictly more than `P.size / B`
times. -/
private def BranchingProgram.heavyVars {n : ℕ} (P : BranchingProgram (Fin n) Bool) (B : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => P.size / B < P.varDegree i

/-- Light variables of `P` at cutoff `B`: the complement of `heavyVars P B`. -/
private def BranchingProgram.lightVars {n : ℕ} (P : BranchingProgram (Fin n) Bool) (B : ℕ) :
    Finset (Fin n) :=
  Finset.univ \ P.heavyVars B

/-- At most `B - 1` variables are heavy (strictly fewer than `B` whenever `1 ≤ B`). -/
private theorem BranchingProgram.card_heavyVars_lt {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    {B : ℕ} (hB : 1 ≤ B) :
    #(P.heavyVars B) < B := by
  by_contra hge
  push Not at hge
  have hsum : #(P.heavyVars B) * (P.size / B + 1) ≤ P.size := by
    calc #(P.heavyVars B) * (P.size / B + 1) = ∑ _i ∈ P.heavyVars B, (P.size / B + 1) := by simp
      _ ≤ ∑ i ∈ P.heavyVars B, P.varDegree i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ P.size := (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans P.sum_varDegree_le
  have := Nat.lt_mul_div_succ P.size hB
  nlinarith

/-- Every light variable has degree at most `P.size / B`. -/
private theorem BranchingProgram.varDegree_le_of_mem_lightVars {n : ℕ}
    (P : BranchingProgram (Fin n) Bool) (B : ℕ) {i : Fin n} (hi : i ∈ P.lightVars B) :
    P.varDegree i ≤ P.size / B := by
  have hnot := (Finset.mem_sdiff.mp hi).2
  simpa only [BranchingProgram.heavyVars, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    using hnot

/-- Follow deterministic transitions outside `V_j` (using `α` on `H_j` and `x_out` outside
`V_j ∪ H_j`) until reaching either a node in `V_j` or a sink. -/
private def nextStop {n : ℕ} (P : BranchingProgram (Fin n) Bool) (V_j : Finset (Fin P.size))
    (H_j : Finset (Fin n)) (x_out : BitString n) (α : H_j → Bool) (v : Fin P.size) :
    V_j ⊕ Bool :=
  if hv : v ∈ V_j then Sum.inl ⟨v, hv⟩
  else match P.nodes.stepAt v with
    | .sink b => Sum.inr b
    | .branch i next =>
      let bit : Bool := if hi : i ∈ H_j then α ⟨i, hi⟩ else x_out i
      nextStop P V_j H_j x_out α ((next bit).castLT ((next bit).isLt.trans v.isLt))
termination_by v.val
decreasing_by exact (next bit).isLt

/-- Compressed residual transition summary of `P` on bucket `(V_j, H_j)` given outside assignment
`x_out`: maps each heavy-variable assignment `α : H_j → Bool` and each entry point
(`none` = `P.start`, `some (v, b)` = leaving `v ∈ V_j` on bit `b`) to the next stop in
`V_j ⊕ Bool`. -/
private def residualSummary {n : ℕ} (P : BranchingProgram (Fin n) Bool) (V_j : Finset (Fin P.size))
    (H_j : Finset (Fin n)) (x_out : BitString n) :
    (H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool :=
  fun α e =>
    match e with
    | none => nextStop P V_j H_j x_out α P.start
    | some (⟨v, _⟩, b) =>
      match P.nodes.stepAt v with
      | .sink out => Sum.inr out
      | .branch _ next =>
        nextStop P V_j H_j x_out α ((next b).castLT ((next b).isLt.trans v.isLt))

private theorem nextStop_congr_outside {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (V_j : Finset (Fin P.size))
    (hV : ∀ v : Fin P.size, ∀ i ∈ B_j, i ∉ H_j → P.queryVar v = some i → v ∈ V_j)
    {x y : BitString n} (hxy : ∀ i ∉ B_j, x i = y i) (α : H_j → Bool) :
    ∀ v : Fin P.size, nextStop P V_j H_j x α v = nextStop P V_j H_j y α v := by
  intro v
  induction hvn : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    subst hvn
    rw [nextStop, nextStop]
    split_ifs with hv
    · rfl
    · cases hst : P.nodes.stepAt v with
      | sink b => rfl
      | branch i next =>
        have hbit : (if hi : i ∈ H_j then α ⟨i, hi⟩ else x i) =
            (if hi : i ∈ H_j then α ⟨i, hi⟩ else y i) := by
          split_ifs with hiH
          · rfl
          · exact hxy i fun hmem => hv (hV v i hmem hiH (by rw [P.queryVar_eq_stepAt, hst]))
        dsimp only
        simp_rw [hbit]
        exact ih _ (next _).isLt _ rfl

/-- `residualSummary` depends only on `x_out` outside `B_j`. -/
private theorem residualSummary_congr_outside {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (V_j : Finset (Fin P.size))
    (hV : ∀ v : Fin P.size, ∀ i ∈ B_j, i ∉ H_j → P.queryVar v = some i → v ∈ V_j)
    {x y : BitString n} (hxy : ∀ i ∉ B_j, x i = y i) :
    residualSummary P V_j H_j x = residualSummary P V_j H_j y := funext fun α => funext fun
  | none => nextStop_congr_outside P B_j H_j V_j hV hxy α P.start
  | some (⟨v, _⟩, _) => by
    dsimp only [residualSummary]
    cases P.nodes.stepAt v with
    | sink _ => rfl
    | branch _ _ => exact nextStop_congr_outside P B_j H_j V_j hV hxy α _

/-- Evaluate a branching program from a compressed `residualSummary` and the bucket bits
`z : B_j → Bool` (recursing on a fuel bound `fuel : ℕ`). -/
private def evalFromSummaryAux {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (σ : (H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) (z : B_j → Bool) :
    ℕ → V_j ⊕ Bool → Bool
  | _, Sum.inr out => out
  | 0, Sum.inl _ => false
  | fuel + 1, Sum.inl ⟨v, hv⟩ =>
    let α : H_j → Bool := fun i => z ⟨i.val, hHB i.property⟩
    match P.nodes.stepAt v with
    | .sink out => out
    | .branch i _ =>
      let bit := if hi : i ∈ B_j then z ⟨i, hi⟩ else false
      evalFromSummaryAux P B_j H_j hHB V_j σ z fuel (σ α (some (⟨v, hv⟩, bit)))

/-- Reconstruct `P.eval x` deterministically from `residualSummary P V_j H_j x` and
`B_j.restrict x`. -/
private def evalFromSummary {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (σ : (H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) (z : B_j → Bool) : Bool :=
  let α : H_j → Bool := fun i => z ⟨i.val, hHB i.property⟩
  evalFromSummaryAux P B_j H_j hHB V_j σ z P.size (σ α none)

private theorem eval_eq_evalFromSummaryAux {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (hV_in : ∀ v ∈ V_j, ∀ i, P.queryVar v = some i → i ∈ B_j) (x : BitString n) :
    ∀ (v : Fin P.size) (fuel : ℕ), v.val < fuel →
      P.nodes.eval x v =
        evalFromSummaryAux P B_j H_j hHB V_j (residualSummary P V_j H_j x)
          (B_j.restrict x) fuel (nextStop P V_j H_j x (fun i => x i.val) v) := by
  intro v
  induction hvn : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    subst hvn
    intro fuel hfuel
    rw [BranchingProgram.Nodes.eval_eq_stepAt, nextStop]
    split_ifs with hv
    · obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      cases hst : P.nodes.stepAt v with
      | sink b => simp [evalFromSummaryAux, hst]
      | branch i next =>
        have hiB : i ∈ B_j := hV_in v hv i (by rw [P.queryVar_eq_stepAt, hst])
        simp only [evalFromSummaryAux, hst, hiB, ↓reduceDIte, Finset.restrict, residualSummary]
        exact ih _ (next (x i)).isLt _ rfl fuel' (by omega)
    · cases hst : P.nodes.stepAt v with
      | sink b => simp [evalFromSummaryAux]
      | branch i next =>
        simp only [dite_eq_ite, ite_self]
        exact ih _ (next (x i)).isLt _ rfl fuel (by omega)

/-- Exact reconstruction of `P.eval x` from `residualSummary P V_j H_j x` and `B_j.restrict x`. -/
private theorem eval_eq_evalFromSummary {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (hV_in : ∀ v ∈ V_j, ∀ i, P.queryVar v = some i → i ∈ B_j) (x : BitString n) :
    P.eval x =
      evalFromSummary P B_j H_j hHB V_j (residualSummary P V_j H_j x) (B_j.restrict x) :=
  eval_eq_evalFromSummaryAux P B_j H_j hHB V_j hV_in x P.start P.size P.start.isLt

/-- Evaluation of `P` depends only on coordinates with positive degree `0 < P.varDegree i`. -/
private theorem eval_eq_of_eqOn_queried {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    {x y : BitString n} (hxy : ∀ i : Fin n, 0 < P.varDegree i → x i = y i) :
    P.eval x = P.eval y := by
  suffices h : ∀ v : Fin P.size, P.nodes.eval x v = P.nodes.eval y v from h P.start
  intro v
  induction hvn : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    subst hvn
    rw [BranchingProgram.Nodes.eval_eq_stepAt, BranchingProgram.Nodes.eval_eq_stepAt]
    cases hst : P.nodes.stepAt v with
    | sink b => rfl
    | branch i next =>
      have hpos : 0 < P.varDegree i :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [P.queryVar_eq_stepAt, hst]⟩⟩
      dsimp only
      simp_rw [hxy i hpos]
      exact ih _ (next (y i)).isLt _ rfl

/-- Exact cardinality of the residual summary type. -/
private theorem card_residualSummary {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (V_j : Finset (Fin P.size)) (H_j : Finset (Fin n)) :
    Fintype.card ((H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) =
      (#V_j + 2) ^ ((2 * #V_j + 1) * 2 ^ #H_j) := by
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_coe, ← pow_mul]
  congr 1
  ring

end ResidualSummary

/-! ### Section 2: IMZ12 parameters, PRG definition, and word-level evaluator -/

section IMZParametersAndPRG

/-- Explicit parameter schedule for the IMZ12 PRG fooling size-`S` branching programs on `n`
Boolean inputs to within `1 / (invEps + 1)`. -/
structure IMZParams where
  /-- Input length `n`. -/
  n : ℕ
  /-- Size bound `S`. -/
  S : ℕ
  /-- Inverse additive error parameter `invEps` (target error `1 / (invEps + 1)`). -/
  invEps : ℕ
  deriving DecidableEq

namespace IMZParams

variable (p : IMZParams)

/-- Logarithmic scale `L = ⌊log₂(n + S + invEps + 16)⌋ + 4 ≥ 8`. -/
abbrev logScale : ℕ := Nat.log 2 (p.n + p.S + p.invEps + 16) + 4

/-- Square-root scale `s_sqrt = ⌊√L⌋ + 1 ≥ 3`. -/
abbrev sqrtLog : ℕ := Nat.sqrt p.logScale + 1

/-- Heavy-variable degree cutoff `B = ⌊√S⌋ + 1`. -/
abbrev heavyCutoff : ℕ := Nat.sqrt p.S + 1

/-- Bucket oversampling factor `Q = 2 ^ s_sqrt`. -/
abbrev bucketFactor : ℕ := 2 ^ p.sqrtLog

/-- Log₂ of the bucket count `r_log = ⌈log₂(B · Q)⌉`. -/
abbrev numBucketsLog : ℕ := Nat.clog 2 (p.heavyCutoff * p.bucketFactor)

/-- Exact power-of-2 number of variable buckets `r = 2 ^ r_log`. -/
abbrev numBuckets : ℕ := 2 ^ p.numBucketsLog

/-- Maximum allowed heavy variables per bucket `t_heavy = 2 * s_sqrt + 2`. -/
abbrev heavyCap : ℕ := 2 * p.sqrtLog + 2

/-- Moment order `m_h = 3 * L` for light-variable concentration. -/
abbrev hashMoment : ℕ := 3 * p.logScale

/-- Independence `k_hash = 6 * L` of the bucket hash `h : Fin n → Fin r`. -/
abbrev hashIndep : ℕ := 6 * p.logScale

/-- Trinomial step for the bucket hash `h : Fin n → Fin (2 ^ r_log)`. -/
abbrev hashTrinStep : ℕ := trinomialStep p.n p.numBucketsLog

/-- Trinomial field degree for the bucket hash `h`. -/
abbrev hashTrinDeg : ℕ := 2 * 3 ^ p.hashTrinStep

/-- Maximum light-variable degree bound `W_max = max 1 (S / B)`. -/
abbrev lightDegCap : ℕ := max 1 (p.S / p.heavyCutoff)

/-- Light query-node cap per bucket `M_light = max 1 (S / B) * (12 * L + 2)`. -/
abbrev lightNodeCap : ℕ := max 1 (p.S / p.heavyCutoff) * (12 * p.logScale + 2)

/-- Per-bucket independence `K_buck = M_light + t_heavy`. -/
abbrev bucketIndep : ℕ := p.lightNodeCap + p.heavyCap

/-- Trinomial step for each per-bucket hash `g_j : Fin n → Fin 2`. -/
abbrev buckTrinStep : ℕ := trinomialStep p.n 1

/-- Trinomial field degree for each per-bucket hash `g_j`. -/
abbrev buckTrinDeg : ℕ := 2 * 3 ^ p.buckTrinStep

/-- Output length `m_out = K_buck * d_g` of the Trevisan extractor (one per-bucket hash seed). -/
abbrev extOutLen : ℕ := p.bucketIndep * p.buckTrinDeg

/-- Inverse error `invEps_ext = 4 * r * (invEps + 1)` of each Trevisan extraction step. -/
abbrev extInvEps : ℕ := 4 * p.numBuckets * (p.invEps + 1)

/-- Upper bound on the bit-length `log₂ |Σ_j|` of the residual branching-program summary. -/
abbrev leakBits : ℕ :=
  2 ^ p.heavyCap * (2 * p.lightNodeCap + 1) * (Nat.log 2 (p.lightNodeCap + 2) + 1)

/-- Shared source length `m_X` for `X : BitString m_X`. -/
abbrev sourceLen : ℕ :=
  trevisanMinEntReq p.extOutLen p.extInvEps + p.leakBits + (Nat.log 2 p.extInvEps + 1) + 1

/-- Trinomial step for the Reed–Solomon ∘ Hadamard field inside `trevisanExtractor`. -/
abbrev rsTrinStep : ℕ := trevisanRsTrinStep p.extOutLen p.extInvEps p.sourceLen

/-- Per-bucket Trevisan extractor seed length `d_ext`. -/
abbrev extSeedLen : ℕ := trevisanSeedLength p.rsTrinStep

/-- Bucket-hash seed length `k_hash * d_h`. -/
abbrev hashSeedLen : ℕ := p.hashIndep * p.hashTrinDeg

/-- Total IMZ12 seed length `hashSeedLen + sourceLen + r * extSeedLen`. -/
abbrev seedLength : ℕ :=
  p.hashSeedLen + p.sourceLen + p.numBuckets * p.extSeedLen

private theorem eight_le_logScale : 8 ≤ p.logScale :=
  Nat.add_le_add_right ((Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)) 4

private theorem lt_two_pow_logScale : 8 * (p.n + p.S + p.invEps + 16) < 2 ^ p.logScale := by
  have := Nat.lt_pow_succ_log_self one_lt_two (p.n + p.S + p.invEps + 16)
  rw [show 2 ^ p.logScale = 8 * 2 ^ (Nat.log 2 (p.n + p.S + p.invEps + 16) + 1) by
    dsimp only [logScale]
    rw [show Nat.log 2 (p.n + p.S + p.invEps + 16) + 4 =
      Nat.log 2 (p.n + p.S + p.invEps + 16) + 1 + 3 by omega, pow_add]
    ring]
  omega

private theorem clog_n_le_logScale : Nat.clog 2 (max p.n 2) ≤ p.logScale :=
  (Nat.clog_le_iff_le_pow one_lt_two).mpr (by have := p.lt_two_pow_logScale; omega)

private theorem heavyCutoff_le_two_pow_logScale : p.heavyCutoff ≤ 2 ^ p.logScale := by
  have := p.lt_two_pow_logScale
  have := Nat.sqrt_le_self p.S
  linarith

private theorem three_le_sqrtLog : 3 ≤ p.sqrtLog := by
  have := p.eight_le_logScale
  have : 2 ≤ Nat.sqrt p.logScale := Nat.le_sqrt.mpr (by omega)
  linarith

private theorem logScale_lt_sq_sqrtLog : p.logScale < p.sqrtLog ^ 2 :=
  sq p.sqrtLog ▸ Nat.lt_succ_sqrt p.logScale

private theorem two_mul_sqrtLog_le_logScale : 2 * p.sqrtLog ≤ p.logScale := by
  have h8 := p.eight_le_logScale
  have := Nat.sqrt_le p.logScale
  by_cases h4 : 4 ≤ Nat.sqrt p.logScale <;> nlinarith

private theorem heavyCap_le_hashIndep : p.heavyCap ≤ p.hashIndep := by
  have := p.two_mul_sqrtLog_le_logScale
  have := p.eight_le_logScale
  linarith

private theorem heavyCutoff_mul_le_numBuckets : p.heavyCutoff * p.bucketFactor ≤ p.numBuckets :=
  Nat.le_pow_clog one_lt_two _

private theorem numBuckets_le_two_mul : p.numBuckets ≤ 2 * (p.heavyCutoff * p.bucketFactor) :=
  Nat.pow_clog_le_mul one_lt_two (by positivity)

private theorem numBuckets_le_two_pow : p.numBuckets ≤ 2 ^ (p.logScale + p.sqrtLog) := by
  have hB : 2 * p.heavyCutoff ≤ 2 ^ p.logScale := by
    have := p.lt_two_pow_logScale
    have := Nat.sqrt_le_self p.S
    linarith
  calc p.numBuckets ≤ (2 * p.heavyCutoff) * 2 ^ p.sqrtLog :=
        p.numBuckets_le_two_mul.trans_eq (by ring)
    _ ≤ 2 ^ p.logScale * 2 ^ p.sqrtLog := by gcongr
    _ = 2 ^ (p.logScale + p.sqrtLog) := (pow_add 2 _ _).symm

private theorem one_le_extOutLen : 1 ≤ p.extOutLen :=
  Nat.succ_le_of_lt (by positivity)

private theorem lightDegCap_le_heavyCutoff : p.lightDegCap ≤ p.heavyCutoff :=
  max_le (Nat.succ_pos _) (Nat.div_lt_of_lt_mul (Nat.lt_succ_sqrt p.S)).le

end IMZParams

/-- Explicit IMZ12 seed length `s_seed(n, S, invEps)` (bounded by
`O((⌊√S⌋ + 1) · 2 ^ (O(√(log₂(n + S + invEps + 16)))))`). -/
public def imzSeedLength (n S invEps : ℕ) : ℕ :=
  (IMZParams.mk n S invEps).seedLength

/-- Unpack a flat bit string of length `k * d` into `k` `d`-bit integers `< 2 ^ d`. -/
abbrev unpackWordsEquiv (k d : ℕ) : BitString (k * d) ≃ (Fin k → Fin (2 ^ d)) :=
  BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.equivFin d)

abbrev unpackFinVec {k d : ℕ} (s : BitString (k * d)) : Fin k → Fin (2 ^ d) :=
  unpackWordsEquiv k d s

/-- Split a typed IMZ12 seed into `(h_seed, X, Y_0..Y_{r-1})`. -/
private def imzSeedSplitEquiv (p : IMZParams) :
    BitString p.seedLength ≃
      (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg)) ×
      BitString p.sourceLen ×
      (Fin p.numBuckets → BitString p.extSeedLen) :=
  ((((Fin.appendEquiv (p.hashSeedLen + p.sourceLen) (p.numBuckets * p.extSeedLen)).symm.trans
    (Equiv.prodCongr (Fin.appendEquiv p.hashSeedLen p.sourceLen).symm (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)).trans
    (Equiv.prodCongr (unpackWordsEquiv p.hashIndep p.hashTrinDeg)
      (Equiv.prodCongr (Equiv.refl _) BitString.blocksEquiv)))

/-- Per-bucket `K_buck`-wise independent Boolean hash evaluated from an `extOutLen`-bit seed. -/
private noncomputable def imzBucketHash (p : IMZParams)
    (seed : BitString p.extOutLen) (i : Fin p.n) : Bool :=
  let coeffs := unpackFinVec (k := p.bucketIndep) (d := p.buckTrinDeg) seed
  decide ((trinomialPolyHash p.buckTrinStep p.bucketIndep p.n 1 coeffs i).val = 1)

/-- `imzBucketHash p` is an exact `p.bucketIndep`-wise independent Boolean hash on `Fin p.n`. -/
private theorem isKWiseIndependentHash_imzBucketHash (p : IMZParams) :
    IsKWiseIndependentHash p.bucketIndep (imzBucketHash p) := by
  have hseed := (isKWiseIndependentHash_trinomialPolyHash (t := p.buckTrinStep)
    (k := p.bucketIndep) (U := p.n) (M := 1) (le_two_pow_trinomialDeg p.n 1)
    (le_trinomialDeg p.n 1)).comp_seedEquiv (unpackWordsEquiv p.bucketIndep p.buckTrinDeg)
  simpa only [show (fun s i =>
      ((BitString.equivFin 1).symm.trans (Equiv.funUnique (Fin 1) Bool))
        (trinomialPolyHash p.buckTrinStep p.bucketIndep p.n 1 (unpackFinVec s) i)) =
      imzBucketHash p from funext fun s => funext fun i => by
        dsimp only [imzBucketHash]
        generalize trinomialPolyHash p.buckTrinStep p.bucketIndep p.n 1 (unpackFinVec s) i = v
        fin_cases v <;> decide] using
    hseed.map_equiv ((BitString.equivFin 1).symm.trans (Equiv.funUnique (Fin 1) Bool))

/-- Evaluate the IMZ12 generator from its decomposed components `(h_seed, X, Y)`. -/
private noncomputable def imzPRGOfParts (p : IMZParams)
    (h_seed : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))
    (X : BitString p.sourceLen)
    (Y : Fin p.numBuckets → BitString p.extSeedLen) : BitString p.n :=
  fun i =>
    let j : Fin p.numBuckets :=
      trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog h_seed i
    let Z_j : BitString p.extOutLen :=
      trevisanExtractor p.rsTrinStep p.sourceLen p.extOutLen X (Y j)
    imzBucketHash p Z_j i

/-- **The Impagliazzo–Meka–Zuckerman (FOCS 2012) PRG** on typed bit strings. -/
public noncomputable def imzPRG (n S invEps : ℕ) :
    BitString (imzSeedLength n S invEps) → BitString n :=
  fun s =>
    let p := IMZParams.mk n S invEps
    let ⟨h_seed, X, Y⟩ := imzSeedSplitEquiv p s
    imzPRGOfParts p h_seed X Y

/-- Parameterized executable word-level IMZ12 PRG. -/
private def imzPRGBitsOfParams (p : IMZParams) (seedBits : List Bool) : List Bool :=
  let hCoeffs := bitListToCodes p.hashTrinDeg p.hashIndep (seedBits.take p.hashSeedLen)
  let xBits := (seedBits.drop p.hashSeedLen).take p.sourceLen
  let yAll := seedBits.drop (p.hashSeedLen + p.sourceLen)
  (List.range p.n).map fun i =>
    let j := (trinomialHorner p.hashTrinStep hCoeffs i) % p.numBuckets
    let yjBits := (yAll.drop (j * p.extSeedLen)).take p.extSeedLen
    let zjBits := trevisanExtractorBits p.rsTrinStep p.sourceLen p.extOutLen xBits yjBits
    let gCoeffs := bitListToCodes p.buckTrinDeg p.bucketIndep zjBits
    decide ((trinomialHorner p.buckTrinStep gCoeffs i) % 2 = 1)

/-- Executable word-level IMZ12 PRG returning an `n`-bit `List Bool` from raw seed bits. -/
public def imzPRGBits (n S invEps : ℕ) (seedBits : List Bool) : List Bool :=
  imzPRGBitsOfParams (IMZParams.mk n S invEps) seedBits

private theorem trinomialHorner_eq_val_trinomialPolyEval (t k U : ℕ)
    (hU : U ≤ 2 ^ (2 * 3 ^ t))
    (c : Fin k → Fin (2 ^ (2 * 3 ^ t))) (u : Fin U) :
    trinomialHorner t (List.ofFn fun j : Fin k => (c j).val) u.val =
      (trinomialPolyEval t k U c u).val := by
  have hlt := trinomialHorner_lt t _ u.val
    (fun _ hx => let ⟨j, hj⟩ := List.mem_ofFn.mp hx; hj ▸ (c j).isLt) (u.isLt.trans_le hU)
  have hmk_eq :
      AdjoinRoot.mk (trinomial t) (polyOfCode (trinomialHorner t
        (List.ofFn fun j : Fin k => (c j).val) u.val)) =
        polynomialHash (fun j => (TrinomialField.equivFin t).symm (c j))
          (AdjoinRoot.mk (trinomial t) (polyOfCode u.val)) := by
    rw [mk_polyOfCode_trinomialHorner, polynomialHash]
    refine Finset.sum_equiv (finCongr List.length_ofFn) (fun _ => by simp) fun j _ => ?_
    simp only [finCongr_apply, Fin.val_cast, List.getElem_ofFn,
      TrinomialField.equivFin_symm_eq_mk_polyOfCode]
    rfl
  exact (hmk_eq ▸ TrinomialField.val_equivFin_mk_polyOfCode t hlt).symm

private theorem bitListToCodes_ofFn_eq (k d : ℕ) (s : BitString (k * d)) :
    bitListToCodes d k (List.ofFn s) = List.ofFn fun j : Fin k => (unpackFinVec s j).val := by
  refine List.ext_getElem (by simp [bitListToCodes]) fun j hj1 _ => ?_
  have hj : j < k := by simpa [bitListToCodes] using hj1
  simp only [bitListToCodes, List.getElem_map, List.getElem_range, List.getElem_ofFn, unpackFinVec]
  exact (congrArg BitString.lsbValue (BitString.listBlock_ofFn s ⟨j, hj⟩)).trans
    (BitString.lsbValue_ofFn _)

private theorem ofFn_drop_take {α : Type*} {N a b : ℕ} (h : a + b ≤ N) (s : Fin N → α) :
    ((List.ofFn s).drop a).take b = List.ofFn fun i : Fin b => s ⟨a + i.val, by omega⟩ :=
  List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega)
    fun _ _ _ => by simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

private theorem imzPRGBitsOfParams_eq (p : IMZParams) (s : BitString p.seedLength) :
    imzPRGBitsOfParams p (List.ofFn s) =
      List.ofFn (let ⟨h_seed, X, Y⟩ := imzSeedSplitEquiv p s; imzPRGOfParts p h_seed X Y) := by
  have hseed : p.seedLength = p.hashSeedLen + p.sourceLen + p.numBuckets * p.extSeedLen := rfl
  let sh : BitString p.hashSeedLen := fun k => s ⟨k.val, by omega⟩
  let sx : BitString p.sourceLen := fun k => s ⟨p.hashSeedLen + k.val, by omega⟩
  let sy : BitString (p.numBuckets * p.extSeedLen) := fun k =>
    s ⟨p.hashSeedLen + p.sourceLen + k.val, by omega⟩
  have htake_h : (List.ofFn s).take p.hashSeedLen = List.ofFn sh := by
    simpa [sh] using ofFn_drop_take (a := 0) (b := p.hashSeedLen) (by omega) s
  have hx_eq : ((List.ofFn s).drop p.hashSeedLen).take p.sourceLen = List.ofFn sx :=
    ofFn_drop_take (a := p.hashSeedLen) (b := p.sourceLen) (by omega) s
  have hy_eq : (List.ofFn s).drop (p.hashSeedLen + p.sourceLen) = List.ofFn sy := by
    have := ofFn_drop_take (a := p.hashSeedLen + p.sourceLen)
      (b := p.numBuckets * p.extSeedLen) (by omega) s
    rwa [List.take_of_length_le (by simp only [List.length_drop, List.length_ofFn]; omega)] at this
  change imzPRGBitsOfParams p (List.ofFn s) =
    List.ofFn (imzPRGOfParts p (unpackFinVec sh) sx (BitString.blocksEquiv sy))
  refine List.ext_getElem (by simp [imzPRGBitsOfParams]) fun i hi1 _ => ?_
  have hi : i < p.n := by simpa [imzPRGBitsOfParams] using hi1
  simp only [imzPRGBitsOfParams, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    imzPRGOfParts, htake_h, hx_eq, hy_eq, bitListToCodes_ofFn_eq,
    trinomialHorner_eq_val_trinomialPolyEval p.hashTrinStep p.hashIndep p.n
      (le_two_pow_trinomialDeg p.n p.numBucketsLog) (unpackFinVec sh) ⟨i, hi⟩]
  set j : Fin p.numBuckets :=
    trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog (unpackFinVec sh) ⟨i, hi⟩
  rw [show (trinomialPolyEval p.hashTrinStep p.hashIndep p.n (unpackFinVec sh) ⟨i, hi⟩).val %
      p.numBuckets = j.val from rfl,
    show ((List.ofFn sy).drop (j.val * p.extSeedLen)).take p.extSeedLen =
      List.ofFn (BitString.blocksEquiv sy j) from BitString.listBlock_ofFn sy j,
    trevisanExtractorBits_eq, bitListToCodes_ofFn_eq,
    trinomialHorner_eq_val_trinomialPolyEval p.buckTrinStep p.bucketIndep p.n
      (le_two_pow_trinomialDeg p.n 1) _ ⟨i, hi⟩]
  simp only [imzBucketHash, trinomialPolyHash, pow_one]

/-- Executable `imzPRGBits` agrees bit-for-bit with typed `imzPRG`. -/
public theorem imzPRGBits_eq (n S invEps : ℕ) (s : BitString (imzSeedLength n S invEps)) :
    imzPRGBits n S invEps (List.ofFn s) = List.ofFn (imzPRG n S invEps s) :=
  imzPRGBitsOfParams_eq (IMZParams.mk n S invEps) s

end IMZParametersAndPRG

/-! ### Section 3: IMZ12 hybrid fooling proof -/

section IMZFooling

private def GoodHash (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (lightCap : ℕ) (h : Fin p.n → Fin p.numBuckets) : Prop :=
  (∀ j : Fin p.numBuckets, #(H.filter fun i => h i = j) ≤ p.heavyCap) ∧
  (∀ j : Fin p.numBuckets, ∑ i ∈ (Finset.univ \ H) with h i = j, deg i ≤ lightCap)

private instance instDecidableGoodHash (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (lightCap : ℕ) (h : Fin p.n → Fin p.numBuckets) : Decidable (GoodHash p H deg lightCap h) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Failure probability of the heavy-variable bucket bound under a `k_hash`-wise independent
hash. -/
private theorem dens_badHeavy_le (p : IMZParams) (H : Finset (Fin p.n))
    (hH_lt : #H < p.heavyCutoff) :
    (dens {hs : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg) |
      ∃ j : Fin p.numBuckets,
        p.heavyCap < #(H.filter fun i =>
          trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog hs i = j)} : ℝ) ≤
      1 / (8 * (p.invEps + 1 : ℝ)) := by
  let h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  have hh : IsKWiseIndependentHash p.hashIndep h :=
    isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg p.n p.numBucketsLog)
      (le_trinomialDeg p.n p.numBucketsLog)
  have hunion :
      (dens {hs | ∃ j : Fin p.numBuckets, p.heavyCap < #(H.filter fun i => h hs i = j)} : ℝ) ≤
        (p.numBuckets : ℝ) * ((#H : ℝ) / (p.numBuckets : ℝ)) ^ p.heavyCap :=
    (NNRat.cast_le.mpr (dens_le_dens fun _ hhs => by
      obtain ⟨h1, j, hj⟩ := Finset.mem_filter.mp hhs
      exact Finset.mem_filter.mpr ⟨h1, j, hj.le⟩)).trans
      (dens_kWise_heavyBucket_le hh H p.heavyCap_le_hashIndep)
  have hH_div : (#H : ℝ) / (p.numBuckets : ℝ) ≤ 1 / (p.bucketFactor : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ hH_lt.le).trans p.heavyCutoff_mul_le_numBuckets
  have hexp_le : p.logScale + p.sqrtLog + p.logScale ≤ p.sqrtLog * p.heavyCap := by
    have := p.logScale_lt_sq_sqrtLog
    dsimp only [IMZParams.heavyCap]
    nlinarith [p.three_le_sqrtLog]
  have hpow_bound : p.numBuckets * (8 * (p.invEps + 1)) ≤ p.bucketFactor ^ p.heavyCap := by
    have h8 : 8 * (p.invEps + 1) ≤ 2 ^ p.logScale := by have := p.lt_two_pow_logScale; omega
    calc p.numBuckets * (8 * (p.invEps + 1))
        ≤ 2 ^ (p.logScale + p.sqrtLog) * 2 ^ p.logScale := Nat.mul_le_mul p.numBuckets_le_two_pow h8
      _ = 2 ^ (p.logScale + p.sqrtLog + p.logScale) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (p.sqrtLog * p.heavyCap) := Nat.pow_le_pow_right two_pos hexp_le
      _ = p.bucketFactor ^ p.heavyCap := by dsimp only [IMZParams.bucketFactor]; rw [pow_mul]
  calc _ ≤ (p.numBuckets : ℝ) * (1 / (p.bucketFactor : ℝ)) ^ p.heavyCap := hunion.trans (by gcongr)
    _ = (p.numBuckets : ℝ) / (p.bucketFactor : ℝ) ^ p.heavyCap := by simp [div_eq_mul_inv]
    _ ≤ 1 / (8 * (p.invEps + 1 : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast hpow_bound

/-- Failure probability of the light-node bucket bound under a `k_hash`-wise independent hash. -/
private theorem dens_badLight_le (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (W lightCap : ℕ)
    (hw : ∀ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ W)
    (hsum_le : ∑ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ 2 * p.heavyCutoff * W)
    (hW_cap : W * (12 * p.logScale + 2) ≤ lightCap) :
    (dens {hs : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg) |
      ∃ j : Fin p.numBuckets,
        lightCap < ∑ i ∈ (Finset.univ \ H) with
          trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog hs i = j,
          deg i} : ℝ) ≤
      1 / (8 * (p.invEps + 1 : ℝ)) := by
  let h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  set Lvars := (Finset.univ : Finset (Fin p.n)) \ H
  rcases Nat.eq_zero_or_pos W with rfl | hW_pos
  · rw [show (Finset.univ.filter fun hs =>
        ∃ j : Fin p.numBuckets, lightCap < ∑ i ∈ Lvars with h hs i = j, deg i) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun hs _ ⟨j, hj⟩ => by
          have : ∑ i ∈ Lvars with h hs i = j, deg i = 0 :=
            Finset.sum_eq_zero fun i hi => Nat.le_zero.mp (hw i (Finset.mem_filter.mp hi).1)
          omega,
      dens_empty, NNRat.cast_zero]
    positivity
  have hh : IsKWiseIndependentHash (2 * p.hashMoment) h :=
    (show p.hashIndep = 2 * p.hashMoment by ring) ▸
      isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg p.n p.numBucketsLog)
        (le_trinomialDeg p.n p.numBucketsLog)
  have hmean : (∑ i ∈ Lvars, (deg i : ℝ)) / ((W : ℝ) * (p.numBuckets : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hr_ge : p.heavyCutoff ≤ p.numBuckets :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans p.heavyCutoff_mul_le_numBuckets
    exact_mod_cast hsum_le.trans (by nlinarith)
  have hcap : (W : ℝ) * ((2 : ℝ) + 4 * (p.hashMoment : ℝ)) ≤ (lightCap : ℝ) := by
    exact_mod_cast (show W * (2 + 4 * p.hashMoment) ≤ lightCap by
      simpa only [show 2 + 4 * p.hashMoment = 12 * p.logScale + 2 by ring] using hW_cap)
  have hm_ge : (2 : ℕ) ≤ p.hashMoment := by
    have := p.eight_le_logScale
    linarith
  refine ((NNRat.cast_le.mpr (dens_le_dens fun _ hhs => by
      obtain ⟨h1, j, hj⟩ := Finset.mem_filter.mp hhs
      exact Finset.mem_filter.mpr ⟨h1, j, hj.le⟩)).trans
    (dens_kWise_weightedBucket_le hW_pos hh Lvars deg hw hmean
      (by exact_mod_cast hm_ge) le_rfl hcap)).trans ?_
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h8 : 8 * (p.invEps + 1) ≤ 2 ^ p.logScale := by
    have := p.lt_two_pow_logScale
    omega
  have hexp : p.logScale + p.sqrtLog + 1 + p.logScale ≤ 3 * p.logScale := by
    have := p.two_mul_sqrtLog_le_logScale
    have := p.eight_le_logScale
    omega
  exact_mod_cast
    (calc p.numBuckets * 2 * (8 * (p.invEps + 1))
        ≤ (2 ^ (p.logScale + p.sqrtLog) * 2 ^ 1) * 2 ^ p.logScale :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 2 p.numBuckets_le_two_pow) h8
      _ = 2 ^ (p.logScale + p.sqrtLog + 1 + p.logScale) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (3 * p.logScale) := Nat.pow_le_pow_right two_pos hexp)

/-- Combined good-hash bound: a random `trinomialPolyHash` fails `GoodHash p H deg lightCap` with
density at most `1 / (4 * (p.invEps + 1))`. -/
private theorem dens_not_goodHash_le (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (W lightCap : ℕ) (hH_lt : #H < p.heavyCutoff)
    (hw : ∀ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ W)
    (hsum_le : ∑ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ 2 * p.heavyCutoff * W)
    (hW_cap : W * (12 * p.logScale + 2) ≤ lightCap) :
    (dens {hs : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg) |
      ¬ GoodHash p H deg lightCap
          (trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog hs)} : ℝ) ≤
      1 / (4 * (p.invEps + 1 : ℝ)) := by
  classical
  set h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  have hsub :
      (Finset.univ.filter fun hs => ¬ GoodHash p H deg lightCap (h hs)) ⊆
        (Finset.univ.filter fun hs =>
          ∃ j : Fin p.numBuckets, p.heavyCap < #(H.filter fun i => h hs i = j)) ∪
        (Finset.univ.filter fun hs =>
          ∃ j : Fin p.numBuckets, lightCap < ∑ i ∈ (Finset.univ \ H) with h hs i = j, deg i) := by
    intro hs hhs
    have hnot := (Finset.mem_filter.mp hhs).2
    simp only [GoodHash, not_and_or, not_forall, not_le] at hnot
    exact hnot.elim (fun h1 => mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
      (fun h2 => mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩))
  calc (dens {hs | ¬ GoodHash p H deg lightCap (h hs)} : ℝ)
      ≤ (dens {hs | ∃ j : Fin p.numBuckets, p.heavyCap < #(H.filter fun i => h hs i = j)} : ℝ) +
        (dens {hs | ∃ j : Fin p.numBuckets,
          lightCap < ∑ i ∈ (Finset.univ \ H) with h hs i = j, deg i} : ℝ) := by
        simpa only [NNRat.cast_add] using
          (NNRat.cast_le (K := ℝ)).mpr ((dens_le_dens hsub).trans (dens_union_le _ _))
    _ ≤ 1 / (8 * (p.invEps + 1 : ℝ)) + 1 / (8 * (p.invEps + 1 : ℝ)) :=
        add_le_add (dens_badHeavy_le p H hH_lt)
          (dens_badLight_le p H deg W lightCap hw hsum_le hW_cap)
    _ = 1 / (4 * (p.invEps + 1 : ℝ)) := by field_simp; ring

/-- Generic bucket-hybrid output for a bucket map `h : Fin n → Fin r` and per-bucket bit map
`bucketEval : Fin r → BitString extOutLen → Fin n → Bool`: buckets `< t` use fresh uniform strings
`U j`, while buckets `≥ t` use `trevisanExtractor rsTrinStep sourceLen extOutLen X (Y j)`. -/
private noncomputable def trevisanBucketHybridOutput {n r rsTrinStep sourceLen extOutLen : ℕ}
    (h : Fin n → Fin r) (bucketEval : Fin r → BitString extOutLen → Fin n → Bool) (t : ℕ)
    (X : BitString sourceLen) (Y : Fin r → BitString (trevisanSeedLength rsTrinStep))
    (U : Fin r → BitString extOutLen) : BitString n :=
  fun i =>
    let j := h i
    let vec :=
      if j.val < t then U j
      else trevisanExtractor rsTrinStep sourceLen extOutLen X (Y j)
    bucketEval j vec i

/-- Output distribution of `eval : BitString n → Bool` on `trevisanBucketHybridOutput`. -/
private noncomputable def trevisanBucketHybridPMF {n r extOutLen : ℕ}
    (rsTrinStep sourceLen : ℕ) (eval : BitString n → Bool) (h : Fin n → Fin r)
    (bucketEval : Fin r → BitString extOutLen → Fin n → Bool) (t : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (BitString sourceLen ×
    (Fin r → BitString (trevisanSeedLength rsTrinStep)) ×
    (Fin r → BitString extOutLen))).map
      fun ⟨X, Y, U⟩ => eval (trevisanBucketHybridOutput h bucketEval t X Y U)

private theorem trevisanBucketHybridPMF_zero {n r extOutLen : ℕ}
    (rsTrinStep sourceLen : ℕ) (eval : BitString n → Bool) (h : Fin n → Fin r)
    (bucketEval : Fin r → BitString extOutLen → Fin n → Bool) :
    trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval 0 =
      (PMF.uniformOfFintype (BitString sourceLen ×
        (Fin r → BitString (trevisanSeedLength rsTrinStep)))).map fun ⟨X, Y⟩ =>
          eval fun i =>
            bucketEval (h i) (trevisanExtractor rsTrinStep sourceLen extOutLen X (Y (h i))) i := by
  rw [trevisanBucketHybridPMF]
  have heq :
      (PMF.uniformOfFintype (BitString sourceLen ×
        (Fin r → BitString (trevisanSeedLength rsTrinStep)) ×
        (Fin r → BitString extOutLen))).map
        (fun ⟨X, Y, U⟩ => eval (trevisanBucketHybridOutput h bucketEval 0 X Y U)) =
      (PMF.uniformOfFintype ((Fin r → BitString extOutLen) ×
        (BitString sourceLen × (Fin r → BitString (trevisanSeedLength rsTrinStep))))).map
        (fun ⟨U, X, Y⟩ => eval (trevisanBucketHybridOutput h bucketEval 0 X Y U)) := by
    relabel_uniform ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _))
  rw [heq, ← PMF.uniformOfFintype_prod]
  simp only [pmf_norm]
  drop_uniform with U
  exact congrArg (PMF.map · _) (funext fun ⟨X, Y⟩ => congrArg eval (funext fun i => by
    simp [trevisanBucketHybridOutput]))

private theorem trevisanBucketHybridPMF_top {n r extOutLen : ℕ}
    (rsTrinStep sourceLen : ℕ) (eval : BitString n → Bool) (h : Fin n → Fin r)
    (bucketEval : Fin r → BitString extOutLen → Fin n → Bool) :
    trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval r =
      (PMF.uniformOfFintype (Fin r → BitString extOutLen)).map fun U =>
        eval fun i => bucketEval (h i) (U (h i)) i := by
  rw [trevisanBucketHybridPMF, ← PMF.uniformOfFintype_prod]
  simp only [pmf_norm]
  drop_uniform with X
  rw [← PMF.uniformOfFintype_prod]
  simp only [pmf_norm]
  drop_uniform with Y
  exact congrArg (PMF.map · _) (funext fun U => congrArg eval (funext fun i => by
    simp [trevisanBucketHybridOutput, (h i).isLt]))

private theorem logb_two_le_of_le_two_pow {a k : ℕ} (ha : 0 < a) (hle : a ≤ 2 ^ k) :
    Real.logb 2 (a : ℝ) ≤ (k : ℝ) := by
  have h := Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast ha)
    (Nat.cast_le (α := ℝ).mpr hle)
  rwa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one] at h

/-- Single-environment Trevisan extractor step with bounded leakage: if
`leakFn : BitString sourceLen → Summary` has `|Summary| ≤ 2 ^ leakBits`, replacing
`trevisanExtractor X yj` by fresh uniform `uj` shifts the joint distribution `(leakFn X, ·)` pushed
through `evalWith` by at most `2 / extInvEps`. -/
private theorem dist_trevisan_leak_le
    {rsTrinStep sourceLen extOutLen extInvEps minEntReq leakBits : ℕ}
    (hExtOut : 1 ≤ extOutLen) (hInvEps : 1 ≤ extInvEps)
    (hTrin : rsTrinStep = trinomialStep (16 * (sourceLen + 1) * extInvEps ^ 2 * extOutLen ^ 2) 1)
    (hMinEnt : minEntReq = 3 * extOutLen + 3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) + 6)
    (hSrc : sourceLen = minEntReq + leakBits + (Nat.log 2 extInvEps + 1) + 1)
    {Summary : Type*} [Fintype Summary]
    (leakFn : BitString sourceLen → Summary) (hcard_S : Fintype.card Summary ≤ 2 ^ leakBits)
    (evalWith : Summary → BitString extOutLen → Bool) :
    dist
      ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
        (PMF.uniformOfFintype (BitString (trevisanSeedLength rsTrinStep))).map fun yj =>
          evalWith (leakFn X) (trevisanExtractor rsTrinStep sourceLen extOutLen X yj))
      ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
        (PMF.uniformOfFintype (BitString extOutLen)).map fun uj =>
          evalWith (leakFn X) uj) ≤ 2 / (extInvEps : ℝ) := by
  have : Nonempty Summary := ⟨leakFn fun _ => false⟩
  set ε_ext : ℝ := 1 / (extInvEps : ℝ)
  have hε_pos : 0 < ε_ext := by positivity
  have hext : IsExtractor (trevisanExtractor rsTrinStep sourceLen extOutLen)
      (minEntReq : ℝ) ε_ext := by
    rw [hTrin, hMinEnt]
    exact isExtractor_trevisanExtractor_of_params hExtOut hInvEps
  set J : PMF (Summary × BitString sourceLen) :=
    (PMF.uniformOfFintype (BitString sourceLen)).map fun X => (leakFn X, X)
  set μ : PMF Summary := J.map Prod.fst
  let pK (σ : Summary) : PMF Bool :=
    ((PMF.conditionalSnd J σ).bind fun X =>
      (PMF.uniformOfFintype (BitString (trevisanSeedLength rsTrinStep))).map
        fun yj => trevisanExtractor rsTrinStep sourceLen extOutLen X yj).map (evalWith σ)
  let qK (σ : Summary) : PMF Bool := (PMF.uniformOfFintype (BitString extOutLen)).map (evalWith σ)
  have hL_eq :
      ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
        (PMF.uniformOfFintype (BitString (trevisanSeedLength rsTrinStep))).map fun yj =>
          evalWith (leakFn X) (trevisanExtractor rsTrinStep sourceLen extOutLen X yj)) =
      μ.bind pK := by
    trans (J.bind fun ⟨σ, X⟩ =>
      (PMF.uniformOfFintype (BitString (trevisanSeedLength rsTrinStep))).map fun yj =>
        evalWith σ (trevisanExtractor rsTrinStep sourceLen extOutLen X yj))
    · simp only [J, pmf_norm]
    · rw [← PMF.bind_conditionalSnd J]
      simp only [μ, pK, pmf_norm]
  rw [hL_eq, show ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
        (PMF.uniformOfFintype (BitString extOutLen)).map fun uj => evalWith (leakFn X) uj) =
      μ.bind qK by simp only [μ, J, qK, pmf_norm]]
  set G : Set Summary := {σ | ε_ext / (Fintype.card Summary : ℝ) ≤ (μ σ).toReal}
  refine (PMF.dist_bind_le_of_compl_le μ pK qK G hε_pos.le
    (by simpa only [G, Set.compl_ofPred, not_le] using PMF.toOuterMeasure_badLeak_le μ hε_pos.le)
    fun σ hσG _ => ?_).trans_eq (by dsimp only [ε_ext]; ring)
  have hchain := PMF.minEntropy_map_conditionalSnd_ge_of_apply_ge J id hε_pos (k := (sourceLen : ℝ))
    (by
      rw [show (J.map Prod.snd).map id = PMF.uniformOfFintype (BitString sourceLen) by
        simp only [J, pmf_norm, id_eq]; exact PMF.map_id _, PMF.minEntropy_uniformOfFintype]
      simp [Real.logb_pow, Real.logb_self_eq_one]) hσG
  rw [PMF.map_id] at hchain
  have h1 := logb_two_le_of_le_two_pow Fintype.card_pos hcard_S
  have h2 : Real.logb 2 ε_ext⁻¹ ≤ (Nat.log 2 extInvEps + 1 : ℝ) := by
    simpa only [ε_ext, one_div, inv_inv, Nat.cast_succ] using
      logb_two_le_of_le_two_pow hInvEps (Nat.lt_pow_succ_log_self one_lt_two extInvEps).le
  exact (PMF.dist_map_le _ _ (evalWith σ)).trans (hext _ (by cast_linarith [hSrc, hchain, h1, h2]))

/-- Single-bucket IMZ12 hybrid step `t → t + 1`: replacing bucket `j = ⟨t, ht⟩`'s
`trevisanExtractor` output with fresh uniform bits shifts `trevisanBucketHybridPMF` by at most
`2 / extInvEps`. -/
private theorem dist_trevisanBucketHybridPMF_succ_le
    {n r rsTrinStep sourceLen extOutLen extInvEps minEntReq leakBits : ℕ}
    (hExtOut : 1 ≤ extOutLen) (hInvEps : 1 ≤ extInvEps)
    (hTrin : rsTrinStep = trinomialStep (16 * (sourceLen + 1) * extInvEps ^ 2 * extOutLen ^ 2) 1)
    (hMinEnt : minEntReq = 3 * extOutLen + 3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) + 6)
    (hSrc : sourceLen = minEntReq + leakBits + (Nat.log 2 extInvEps + 1) + 1)
    (eval : BitString n → Bool) (h : Fin n → Fin r)
    (bucketEval : Fin r → BitString extOutLen → Fin n → Bool)
    {t : ℕ} (ht : t < r)
    {Summary : Type*} [Fintype Summary]
    (leak : BitString n → Summary)
    (evalFrom : Summary → ((Finset.univ.filter fun i : Fin n => h i = ⟨t, ht⟩) → Bool) → Bool)
    (hcard_S : Fintype.card Summary ≤ 2 ^ leakBits)
    (hleak_out : ∀ x y : BitString n,
      (∀ i ∉ Finset.univ.filter (fun i : Fin n => h i = ⟨t, ht⟩), x i = y i) →
      leak x = leak y)
    (heval_from : ∀ x : BitString n,
      eval x = evalFrom (leak x) ((Finset.univ.filter fun i : Fin n => h i = ⟨t, ht⟩).restrict x)) :
    dist (trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval t)
      (trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval (t + 1)) ≤
      2 / (extInvEps : ℝ) := by
  classical
  let j : Fin r := ⟨t, ht⟩
  let B_j : Finset (Fin n) := Finset.univ.filter fun i => h i = j
  set extSeedLen : ℕ := trevisanSeedLength rsTrinStep
  let eY := Equiv.piSplitAt j (fun _ : Fin r => BitString extSeedLen)
  let eU := Equiv.piSplitAt j (fun _ : Fin r => BitString extOutLen)
  let Env := ({a : Fin r // a ≠ j} → BitString extSeedLen) ×
    ({a : Fin r // a ≠ j} → BitString extOutLen)
  let eAll : (BitString sourceLen × (Fin r → BitString extSeedLen) ×
      (Fin r → BitString extOutLen)) ≃
      Env × BitString sourceLen × BitString extSeedLen × BitString extOutLen :=
    { toFun := fun ⟨X, Y, U⟩ => (((eY Y).2, (eU U).2), X, (eY Y).1, (eU U).1)
      invFun := fun ⟨⟨yr, ur⟩, X, yj, uj⟩ => (X, eY.symm (yj, yr), eU.symm (uj, ur))
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => by simp }
  let outBits (env : Env) (X : BitString sourceLen) : BitString n := fun i =>
    if hne : h i ≠ j then
      let vec := if (h i).val < t then env.2 ⟨h i, hne⟩
        else trevisanExtractor rsTrinStep sourceLen extOutLen X (env.1 ⟨h i, hne⟩)
      bucketEval (h i) vec i
    else false
  let leakFn (env : Env) (X : BitString sourceLen) : Summary := leak (outBits env X)
  let evalWith (σ : Summary) (vec_j : BitString extOutLen) : Bool :=
    evalFrom σ (B_j.restrict (bucketEval j vec_j))
  have hhyb (k : ℕ) (hk : k = t ∨ k = t + 1) (env : Env) (X : BitString sourceLen)
      (yj : BitString extSeedLen) (uj : BitString extOutLen) :
      eval (trevisanBucketHybridOutput h bucketEval k X (eY.symm (yj, env.1))
          (eU.symm (uj, env.2))) =
        evalWith (leakFn env X)
          (if k = t then trevisanExtractor rsTrinStep sourceLen extOutLen X yj else uj) := by
    rw [heval_from, show leak (trevisanBucketHybridOutput h bucketEval k X (eY.symm (yj, env.1))
        (eU.symm (uj, env.2))) = leakFn env X from hleak_out _ _ fun i hiB => by
      have hne : h i ≠ j := by simpa [B_j] using hiB
      have hlt_iff : (h i).val < k ↔ (h i).val < t := by
        have : (h i).val ≠ t := fun hv => hne (Fin.ext hv)
        rcases hk with rfl | rfl <;> omega
      simp [trevisanBucketHybridOutput, outBits, hne, hlt_iff, eY, eU, Equiv.piSplitAt]]
    refine congrArg _ (funext fun ⟨i, hi⟩ => ?_)
    have heq : h i = j := (Finset.mem_filter.mp hi).2
    rcases hk with rfl | rfl <;>
      simp [Finset.restrict, trevisanBucketHybridOutput, heq, j, eY, eU, Equiv.piSplitAt]
  have hdecomp (k : ℕ) :
      trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval k =
        (PMF.uniformOfFintype Env).bind fun env =>
          (PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
            (PMF.uniformOfFintype (BitString extSeedLen)).bind fun yj =>
              (PMF.uniformOfFintype (BitString extOutLen)).map fun uj =>
                eval (trevisanBucketHybridOutput h bucketEval k X
                  (eY.symm (yj, env.1)) (eU.symm (uj, env.2))) := by
    rw [trevisanBucketHybridPMF]
    relabel_uniform eAll.symm
  rw [hdecomp t, hdecomp (t + 1)]
  simp_rw [hhyb t (Or.inl rfl), hhyb (t + 1) (Or.inr rfl)]
  have hconst (c : Bool) : (PMF.uniformOfFintype (BitString extOutLen)).map (fun _ => c) = _ :=
    PMF.map_const _ c
  have hbp (g : BitString extSeedLen → Bool) :
      (PMF.uniformOfFintype (BitString extSeedLen)).bind (fun x => PMF.pure (g x)) =
        (PMF.uniformOfFintype (BitString extSeedLen)).map g := rfl
  simp only [↓reduceIte, Nat.add_one_ne_self, hconst, hbp, PMF.bind_const]
  exact (PMF.dist_bind_le_of_compl_le (PMF.uniformOfFintype Env) _ _ Set.univ (δ := 0)
    (by positivity) (by simp) fun env _ _ =>
      dist_trevisan_leak_le hExtOut hInvEps hTrin hMinEnt hSrc (leakFn env) hcard_S evalWith
    ).trans_eq (zero_add _)

/-- Output distribution of `f` on the IMZ12 hybrid `t` (`0 ≤ t ≤ r`) for a fixed bucket map `h`. -/
private noncomputable def imzHybridPMF (p : IMZParams) (f : BitString p.n → Bool)
    (h : Fin p.n → Fin p.numBuckets) (t : ℕ) : PMF Bool :=
  trevisanBucketHybridPMF p.rsTrinStep p.sourceLen f h (fun _ seed i => imzBucketHash p seed i) t

/-- On a good bucket map `h`, the final hybrid `imzHybridPMF p f h p.numBuckets` (independent
`K_buck`-wise independent seeds per bucket) has the exact same distribution as `f` on uniform
inputs whenever `f` depends only on `H ∪ {i | 0 < deg i}` and `lightCap ≤ p.lightNodeCap`. -/
private theorem imzHybridPMF_final_eq_uniform (p : IMZParams) (f : BitString p.n → Bool)
    (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ) (lightCap : ℕ)
    (hlightCap_le : lightCap ≤ p.lightNodeCap)
    (hdep : ∀ x y : BitString p.n, (∀ i, i ∈ H ∨ 0 < deg i → x i = y i) → f x = f y)
    (h : Fin p.n → Fin p.numBuckets) (hgood : GoodHash p H deg lightCap h) :
    imzHybridPMF p f h p.numBuckets =
      (PMF.uniformOfFintype (BitString p.n)).map f := by
  classical
  let Q (j : Fin p.numBuckets) : Finset (Fin p.n) :=
    Finset.univ.filter fun i => h i = j ∧ (i ∈ H ∨ 0 < deg i)
  have hQ_card (j : Fin p.numBuckets) : #(Q j) ≤ p.bucketIndep := by
    let L_j := ((Finset.univ : Finset (Fin p.n)) \ H).filter fun i => h i = j ∧ 0 < deg i
    have hL_card : #L_j ≤ lightCap :=
      ((Finset.card_eq_sum_ones L_j).trans_le (Finset.sum_le_sum fun i hi =>
        (Finset.mem_filter.mp hi).2.2)).trans
        ((Finset.sum_le_sum_of_subset fun _ hi =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.1⟩).trans
          (hgood.2 j))
    calc #(Q j) ≤ #((H.filter fun i => h i = j) ∪ L_j) := Finset.card_le_card fun i hi => by
            obtain ⟨hij, hact⟩ := (Finset.mem_filter.mp hi).2
            by_cases hH : i ∈ H
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hH, hij⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hH⟩, hij, hact.resolve_left hH⟩)
      _ ≤ #(H.filter fun i => h i = j) + #L_j := Finset.card_union_le _ _
      _ ≤ p.heavyCap + p.lightNodeCap := Nat.add_le_add (hgood.1 j) (hL_card.trans hlightCap_le)
      _ = p.bucketIndep := add_comm _ _
  ext b
  rw [imzHybridPMF, trevisanBucketHybridPMF_top]
  ennreal_to_real
  rw [Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply,
    Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply,
    ← Fintype.expect_boole, ← Fintype.expect_boole]
  let mix (k : ℕ) (U : Fin p.numBuckets → BitString p.extOutLen) (x : BitString p.n) :
      BitString p.n :=
    fun i => if (h i).val < k then x i else imzBucketHash p (U (h i)) i
  let F (k : ℕ) (U : Fin p.numBuckets → BitString p.extOutLen) (x : BitString p.n) : ℝ :=
    if f (mix k U x) = b then 1 else 0
  have hstep_k (k : ℕ) (hk : k < p.numBuckets) :
      (𝔼 U, 𝔼 x, F k U x) = 𝔼 U, 𝔼 x, F (k + 1) U x := by
    set j : Fin p.numBuckets := ⟨k, hk⟩
    let eU := Equiv.piSplitAt j (fun _ : Fin p.numBuckets => BitString p.extOutLen)
    let eX := Equiv.piEquivPiSubtypeProd (fun i : Fin p.n => i ∈ Q j) (fun _ => Bool)
    have hsplit (m : ℕ) :
        (𝔼 U, 𝔼 x, F m U x) =
          𝔼 ur, 𝔼 xr, 𝔼 uj, 𝔼 xq, F m (eU.symm (uj, ur)) (eX.symm (xq, xr)) := by
      rw [Fintype.expect_equiv eU _ (fun q => 𝔼 x, F m (eU.symm q) x) (fun _ => by simp),
        Fintype.expect_prod_type, Finset.expect_comm]
      refine Finset.expect_congr rfl fun ur _ => ?_
      simp_rw [fun uj => (Fintype.expect_equiv eX (fun x => F m (eU.symm (uj, ur)) x)
        (fun q => F m (eU.symm (uj, ur)) (eX.symm q)) (fun _ => by simp)).trans
        (Fintype.expect_prod_type _)]
      rw [Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _, Finset.expect_comm]
    rw [hsplit k, hsplit (k + 1)]
    refine Finset.expect_congr rfl fun ur _ => Finset.expect_congr rfl fun xr _ => ?_
    let evalQ (y : Q j → Bool) : ℝ :=
      if f (fun i => if hiQ : i ∈ Q j then y ⟨i, hiQ⟩
        else if (h i).val < k then xr ⟨i, hiQ⟩
        else if hne : h i ≠ j then imzBucketHash p (ur ⟨h i, hne⟩) i else false) = b then 1 else 0
    have hpt (m : ℕ) (hm : m = k ∨ m = k + 1) (uj : BitString p.extOutLen) (xq : Q j → Bool) :
        F m (eU.symm (uj, ur)) (eX.symm (xq, xr)) =
          evalQ (if m = k then (Q j).restrict (imzBucketHash p uj) else xq) := by
      refine congrArg (fun c => if c = b then (1 : ℝ) else 0) (hdep _ _ fun i hact => ?_)
      by_cases hij : h i = j
      · have hiQ : i ∈ Q j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hact⟩
        rcases hm with rfl | rfl <;> simp [mix, hiQ, hij, j, eU, eX, Finset.restrict]
      · have hiQ : i ∉ Q j := fun hmem => hij (Finset.mem_filter.mp hmem).2.1
        have hlt_iff : (h i).val < m ↔ (h i).val < k := by
          have : (h i).val ≠ k := fun hv => hij (Fin.ext hv)
          rcases hm with rfl | rfl <;> omega
        simp [mix, hiQ, hij, hlt_iff, eX, eU, Equiv.piEquivPiSubtypeProd, Equiv.piSplitAt]
    simp only [hpt k (Or.inl rfl), hpt (k + 1) (Or.inr rfl), ↓reduceIte,
      Nat.add_one_ne_self, Fintype.expect_const]
    exact (isKWiseIndependentHash_imzBucketHash p).expect_restrict (hQ_card j) evalQ
  have hchain : ∀ k ≤ p.numBuckets,
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen,
        if f (fun i => imzBucketHash p (U (h i)) i) = b then (1 : ℝ) else 0) =
        𝔼 U, 𝔼 x, F k U x := fun k hk => by
    induction k with
    | zero => exact Finset.expect_congr rfl fun U _ => by simp [F, mix]
    | succ k ih => exact (ih (by omega)).trans (hstep_k k (by omega))
  refine (hchain p.numBuckets le_rfl).trans ?_
  simp_rw [show ∀ U x, F p.numBuckets U x = if f x = b then 1 else 0 from
    fun U x => congrArg (fun z => if f z = b then (1 : ℝ) else 0)
      (funext fun i => by simp [mix, (h i).isLt]), Fintype.expect_const]

/-- **Generic IMZ12 bucket-summary fooling theorem:** for any `p : IMZParams` and any Boolean
function `f : BitString p.n → Bool` admitting a heavy-variable set `H` (`#H < p.heavyCutoff`),
coordinate incidence weights `deg` bounded by `W` on `Hᶜ` with total light weight
`≤ 2 * p.heavyCutoff * W`, a light-bucket cap `lightCap` with `W * (12 * p.logScale + 2) ≤ lightCap`
and `lightCap ≤ p.lightNodeCap`, dependence only on `H ∪ {i | 0 < deg i}`, and per-bucket residual
summaries of cardinality `≤ 2 ^ p.leakBits` on every good hash `h`, `imzPRG` fools `f` to within
additive error `1 / (p.invEps + 1)`. -/
private theorem imzPRG_fools_of_bucketSummary (p : IMZParams) (f : BitString p.n → Bool)
    (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ) (W lightCap : ℕ)
    (hH_lt : #H < p.heavyCutoff)
    (hdeg_light : ∀ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ W)
    (hsum_light : ∑ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ 2 * p.heavyCutoff * W)
    (hW_cap : W * (12 * p.logScale + 2) ≤ lightCap)
    (hlightCap_le : lightCap ≤ p.lightNodeCap)
    (hdep : ∀ x y : BitString p.n, (∀ i, i ∈ H ∨ 0 < deg i → x i = y i) → f x = f y)
    (hsummary : ∀ (h : Fin p.n → Fin p.numBuckets),
      (∀ j : Fin p.numBuckets, #(H.filter fun i => h i = j) ≤ p.heavyCap) →
      (∀ j : Fin p.numBuckets, ∑ i ∈ (Finset.univ \ H) with h i = j, deg i ≤ lightCap) →
      ∀ j : Fin p.numBuckets,
        ∃ (Summary : Type) (_ : Fintype Summary)
          (leak : BitString p.n → Summary)
          (evalFrom : Summary → ((Finset.univ.filter fun i : Fin p.n => h i = j) → Bool) → Bool),
          Fintype.card Summary ≤ 2 ^ p.leakBits ∧
          (∀ x y : BitString p.n,
            (∀ i ∉ Finset.univ.filter (fun i => h i = j), x i = y i) → leak x = leak y) ∧
          (∀ x : BitString p.n,
            f x = evalFrom (leak x) ((Finset.univ.filter fun i => h i = j).restrict x))) :
    |((Finset.univ.filter fun s => f (imzPRG p.n p.S p.invEps s) = true).card : ℝ) /
        (2 ^ imzSeedLength p.n p.S p.invEps : ℝ) -
      ((Finset.univ.filter fun x => f x = true).card : ℝ) / (2 ^ p.n : ℝ)| ≤
      1 / (p.invEps + 1 : ℝ) := by
  classical
  have hdens_eq {m : ℕ} (g : BitString m → Bool) :
      ((Finset.univ.filter fun s : BitString m => g s = true).card : ℝ) / (2 ^ m : ℝ) =
        (((PMF.uniformOfFintype (BitString m)).map g) true).toReal := by
    rw [Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply_true, dens]
    simp
  rw [hdens_eq (fun s => f (imzPRG p.n p.S p.invEps s)), hdens_eq f,
    ← Cslib.Probability.PMF.dist_bool]
  set h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  have hmix :
      (PMF.uniformOfFintype (BitString (imzSeedLength p.n p.S p.invEps))).map
          (fun s => f (imzPRG p.n p.S p.invEps s)) =
        (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).bind
          fun hs => imzHybridPMF p f (h hs) 0 := by
    simp_rw [imzHybridPMF, trevisanBucketHybridPMF_zero]
    have hlen : imzSeedLength p.n p.S p.invEps = p.seedLength := by cases p; rfl
    relabel_uniform ((Equiv.cast (congrArg BitString hlen)).trans (imzSeedSplitEquiv p))
  rw [hmix]
  set U_f := (PMF.uniformOfFintype (BitString p.n)).map f
  rw [← PMF.bind_const (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))) U_f]
  set G_h : Set (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg)) :=
    {hs | GoodHash p H deg lightCap (h hs)}
  have hbad_h :
      ((PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).toOuterMeasure
        G_hᶜ).toReal ≤ 1 / (4 * (p.invEps + 1 : ℝ)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simpa only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Set.mem_compl_iff, G_h, Set.mem_ofPred_eq, dens, div_eq_mul_inv,
      NNRat.cast_mul, NNRat.cast_inv, NNRat.cast_natCast] using
      dens_not_goodHash_le p H deg W lightCap hH_lt hdeg_light hsum_light hW_cap
  have hinv_ge1 : 1 ≤ p.extInvEps :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.succ_pos _)
  have hgood_h : ∀ hs ∈ G_h,
      hs ∈ (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).support →
      dist (imzHybridPMF p f (h hs) 0) U_f ≤ 1 / (2 * (p.invEps + 1 : ℝ)) := fun hs hhs _ => by
    have htele : ∀ k ≤ p.numBuckets,
        dist (imzHybridPMF p f (h hs) 0) (imzHybridPMF p f (h hs) k) ≤
          (k : ℝ) * (2 / (p.extInvEps : ℝ)) := fun k hk => by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨Summary, _, leak, evalFrom, hcard_S, hleak_out, heval_from⟩ :=
          hsummary (h hs) hhs.1 hhs.2 ⟨k, Nat.lt_of_succ_le hk⟩
        have hstep := dist_trevisanBucketHybridPMF_succ_le p.one_le_extOutLen hinv_ge1 rfl rfl rfl
          f (h hs) (fun _ seed i => imzBucketHash p seed i) (Nat.lt_of_succ_le hk)
          leak evalFrom hcard_S hleak_out heval_from
        exact (dist_triangle _ _ _).trans
          ((add_le_add (ih (by omega)) hstep).trans_eq (by rw [Nat.cast_succ]; ring))
    have hfinal := htele p.numBuckets le_rfl
    rw [imzHybridPMF_final_eq_uniform p f H deg lightCap hlightCap_le hdep (h hs) hhs] at hfinal
    refine hfinal.trans_eq ?_
    have hr_pos : (p.numBuckets : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine (PMF.dist_bind_le_of_compl_le
    (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg)))
    (fun hs => imzHybridPMF p f (h hs) 0) (fun _ => U_f) G_h (by positivity) hbad_h hgood_h
    ).trans ?_
  have hpos : (0 : ℝ) < (p.invEps + 1 : ℝ) := by positivity
  simp only [one_div, mul_inv_rev]
  nlinarith [inv_pos.mpr hpos]

/-- **Impagliazzo–Meka–Zuckerman PRG fooling theorem** [ImpagliazzoMekaZuckerman2012]:
for every `n S invEps : ℕ` and every deterministic `BranchingProgram (Fin n) Bool` of size `≤ S`,
`imzPRG n S invEps` fools `P` to within additive error `1 / (invEps + 1)` (evaluation running time
/ polynomial-time constructibility is not certified here). -/
public theorem imzPRG_fools_branchingProgram (n S invEps : ℕ)
    (P : BranchingProgram (Fin n) Bool) (hS : P.size ≤ S) :
    |((Finset.univ.filter fun s => P.eval (imzPRG n S invEps s) = true).card : ℝ) /
        (2 ^ imzSeedLength n S invEps : ℝ) -
      ((Finset.univ.filter fun x => P.eval x = true).card : ℝ) / (2 ^ n : ℝ)| ≤
      1 / (invEps + 1 : ℝ) := by
  classical
  let p := IMZParams.mk n S invEps
  have hsum_light : ∑ i ∈ (Finset.univ : Finset (Fin n)) \ P.heavyVars p.heavyCutoff,
      P.varDegree i ≤ 2 * p.heavyCutoff * p.lightDegCap := by
    have hle : ∑ i ∈ (Finset.univ : Finset (Fin n)) \ P.heavyVars p.heavyCutoff,
        P.varDegree i ≤ p.S :=
      ((sum_le_sum_of_subset (subset_univ _)).trans P.sum_varDegree_le).trans hS
    have := Nat.lt_mul_div_succ p.S (Nat.succ_pos (Nat.sqrt p.S) : 0 < p.heavyCutoff)
    nlinarith [le_max_right 1 (p.S / p.heavyCutoff), le_max_left 1 (p.S / p.heavyCutoff)]
  refine imzPRG_fools_of_bucketSummary p P.eval (P.heavyVars p.heavyCutoff) P.varDegree
    p.lightDegCap p.lightNodeCap (P.card_heavyVars_lt (Nat.succ_pos _))
    (fun i hi => (P.varDegree_le_of_mem_lightVars p.heavyCutoff hi).trans
      ((Nat.div_le_div_right hS).trans (le_max_right _ _)))
    hsum_light le_rfl le_rfl
    (fun _ _ hxy => eval_eq_of_eqOn_queried P fun i hpos => hxy i (Or.inr hpos))
    fun h hH_good hL_good j => ?_
  set B_j : Finset (Fin n) := Finset.univ.filter fun i => h i = j
  set H_j : Finset (Fin n) := (P.heavyVars p.heavyCutoff).filter fun i => h i = j
  set V_j : Finset (Fin P.size) :=
    Finset.univ.filter fun v => ∃ i ∈ P.lightVars p.heavyCutoff ∩ B_j, P.queryVar v = some i
  have hHB : H_j ⊆ B_j := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hV_card : #V_j ≤ p.lightNodeCap := by
    calc #V_j ≤ #((P.lightVars p.heavyCutoff ∩ B_j).biUnion fun i =>
            Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i) :=
          Finset.card_le_card fun v hv => by
            obtain ⟨i, hi, hq⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      _ ≤ ∑ i ∈ P.lightVars p.heavyCutoff ∩ B_j, P.varDegree i := Finset.card_biUnion_le
      _ = ∑ i ∈ P.lightVars p.heavyCutoff with h i = j, P.varDegree i := by
          congr 1; ext i; simp [B_j]
      _ ≤ p.lightNodeCap := hL_good j
  have hcard_S :
      Fintype.card ((H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) ≤ 2 ^ p.leakBits := by
    rw [card_residualSummary]
    calc (#V_j + 2) ^ ((2 * #V_j + 1) * 2 ^ #H_j)
        ≤ (p.lightNodeCap + 2) ^ ((2 * p.lightNodeCap + 1) * 2 ^ p.heavyCap) := by
          have := hH_good j
          gcongr
          omega
      _ ≤ (2 ^ (Nat.log 2 (p.lightNodeCap + 2) + 1)) ^
            ((2 * p.lightNodeCap + 1) * 2 ^ p.heavyCap) :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two _).le _
      _ = 2 ^ p.leakBits := by
          rw [← pow_mul]
          exact congrArg (2 ^ ·) (by ring)
  exact ⟨(H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool, inferInstance,
    residualSummary P V_j H_j, evalFromSummary P B_j H_j hHB V_j, hcard_S,
    fun _ _ hxy => residualSummary_congr_outside P B_j H_j V_j (fun v i hiB hiH hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
          hiH (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hiB).2⟩)⟩, hiB⟩, hq⟩) hxy,
    eval_eq_evalFromSummary P B_j H_j hHB V_j fun v hv i hq => by
      obtain ⟨i', hi', hq'⟩ := (Finset.mem_filter.mp hv).2
      exact Option.some.inj (hq'.symm.trans hq) ▸ (Finset.mem_inter.mp hi').2⟩

/-! ### Section 4: Explicit upper bound and sublinearity of `imzSeedLength` -/

private theorem sixteen_mul_le_two_pow {k : ℕ} (hk : 8 ≤ k) : 16 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk8 : 8 ≤ k
    · have := ih hk8
      rw [pow_succ]
      omega
    · obtain rfl : k = 7 := by omega
      norm_num

private theorem imz_hashSeedLen_le (p : IMZParams) : p.hashSeedLen ≤ 36 * p.logScale ^ 2 := by
  have := p.eight_le_logScale
  have := p.two_mul_sqrtLog_le_logScale
  have := p.clog_n_le_logScale
  have hr_log_le : p.numBucketsLog ≤ p.logScale + p.sqrtLog :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr
      (p.heavyCutoff_mul_le_numBuckets.trans p.numBuckets_le_two_pow)
  have hdh_le : p.hashTrinDeg ≤ 6 * p.logScale := by
    have := trinomialDeg_le_three_mul p.n p.numBucketsLog
    dsimp only [trinomialDeg, IMZParams.hashTrinDeg, IMZParams.hashTrinStep] at this ⊢
    omega
  dsimp only [IMZParams.hashSeedLen, IMZParams.hashIndep]
  nlinarith

private theorem imz_lightNodeCap_le (p : IMZParams) :
    p.lightNodeCap ≤ 14 * p.heavyCutoff * p.logScale := by
  have := p.eight_le_logScale
  have := p.lightDegCap_le_heavyCutoff
  dsimp only [IMZParams.lightNodeCap]
  nlinarith

private theorem imz_extOutLen_le (p : IMZParams) :
    p.extOutLen ≤ 48 * p.heavyCutoff * p.logScale ^ 2 := by
  have := p.eight_le_logScale
  have := p.two_mul_sqrtLog_le_logScale
  have := p.clog_n_le_logScale
  have hdg_le : p.buckTrinDeg ≤ 3 * p.logScale := by
    have := trinomialDeg_le_three_mul p.n 1
    dsimp only [trinomialDeg, IMZParams.buckTrinDeg, IMZParams.buckTrinStep] at this ⊢
    omega
  have hM_le := imz_lightNodeCap_le p
  have hK_le : p.bucketIndep ≤ 16 * p.heavyCutoff * p.logScale := by
    have : 1 ≤ p.heavyCutoff := Nat.succ_pos _
    dsimp only [IMZParams.bucketIndep, IMZParams.heavyCap]
    nlinarith
  calc p.extOutLen ≤ (16 * p.heavyCutoff * p.logScale) * (3 * p.logScale) :=
        Nat.mul_le_mul hK_le hdg_le
    _ = 48 * p.heavyCutoff * p.logScale ^ 2 := by ring

private theorem imz_extInvEps_le_pow (p : IMZParams) : p.extInvEps ≤ 2 ^ (3 * p.logScale) := by
  have := p.two_mul_sqrtLog_le_logScale
  have h4 : 4 * (p.invEps + 1) ≤ 2 ^ p.logScale := by have := p.lt_two_pow_logScale; omega
  calc p.extInvEps = p.numBuckets * (4 * (p.invEps + 1)) := by ring
    _ ≤ 2 ^ (p.logScale + p.sqrtLog) * 2 ^ p.logScale := Nat.mul_le_mul p.numBuckets_le_two_pow h4
    _ = 2 ^ (p.logScale + p.sqrtLog + p.logScale) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (3 * p.logScale) := Nat.pow_le_pow_right two_pos (by omega)

private theorem imz_extOutLen_add_two_le_pow (p : IMZParams) :
    p.extOutLen + 2 ≤ 2 ^ (3 * p.logScale) := by
  have h8 := p.eight_le_logScale
  have h16 := sixteen_mul_le_two_pow h8
  have hL2 : 64 * p.logScale ^ 2 ≤ 2 ^ (2 * p.logScale) := by
    calc 64 * p.logScale ^ 2 ≤ (16 * p.logScale) * (16 * p.logScale) := by nlinarith
      _ ≤ 2 ^ p.logScale * 2 ^ p.logScale := Nat.mul_le_mul h16 h16
      _ = 2 ^ (2 * p.logScale) := by rw [← pow_add, two_mul]
  have hBL1 : 0 < p.heavyCutoff * p.logScale ^ 2 := by positivity
  calc p.extOutLen + 2 ≤ p.heavyCutoff * (64 * p.logScale ^ 2) := by
        have := imz_extOutLen_le p
        nlinarith
    _ ≤ 2 ^ p.logScale * 2 ^ (2 * p.logScale) :=
        Nat.mul_le_mul p.heavyCutoff_le_two_pow_logScale hL2
    _ = 2 ^ (3 * p.logScale) := by
        rw [← pow_add, show p.logScale + 2 * p.logScale = 3 * p.logScale by ring]

private theorem imz_sourceLen_le (p : IMZParams) :
    p.sourceLen ≤ 700 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by
  have h8 := p.eight_le_logScale
  have hmout_le := imz_extOutLen_le p
  have hinv_le_pow := imz_extInvEps_le_pow p
  have hmout_pow := imz_extOutLen_add_two_le_pow p
  have hM_le := imz_lightNodeCap_le p
  have hBL_pos : 0 < p.heavyCutoff * p.logScale := by positivity
  have hlog_M : Nat.log 2 (p.lightNodeCap + 2) + 1 ≤ 4 * p.logScale := by
    have hlt : p.lightNodeCap + 2 < 2 ^ (4 * p.logScale) :=
      calc p.lightNodeCap + 2
          ≤ p.heavyCutoff * (16 * p.logScale) := by linarith
        _ ≤ 2 ^ p.logScale * 2 ^ p.logScale :=
            Nat.mul_le_mul p.heavyCutoff_le_two_pow_logScale (sixteen_mul_le_two_pow h8)
        _ = 2 ^ (2 * p.logScale) := by rw [← pow_add, two_mul]
        _ < 2 ^ (4 * p.logScale) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  set U := p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2
  have hleak_U : p.leakBits ≤ 480 * U := by
    dsimp only [IMZParams.leakBits, IMZParams.heavyCap, U]
    rw [show 2 ^ (2 * p.sqrtLog + 2) = 4 * 2 ^ (2 * p.sqrtLog) by rw [pow_add]; ring]
    calc 4 * 2 ^ (2 * p.sqrtLog) * (2 * p.lightNodeCap + 1) * (Nat.log 2 (p.lightNodeCap + 2) + 1)
        ≤ 4 * 2 ^ (2 * p.sqrtLog) * (30 * p.heavyCutoff * p.logScale) * (4 * p.logScale) := by
          gcongr
          linarith
      _ = 480 * (p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2) := by ring
  have hlog_inv : Nat.log 2 p.extInvEps + 1 ≤ 3 * p.logScale + 1 :=
    Nat.add_le_add_right ((Nat.log_mono_right hinv_le_pow).trans_eq (Nat.log_pow one_lt_two _)) 1
  have hlog_prod : Nat.log 2 (p.extInvEps * p.extOutLen + 2) + 1 ≤ 6 * p.logScale + 1 := by
    have hinv_pos : 0 < p.extInvEps := by positivity
    have hprod_le : p.extInvEps * p.extOutLen + 2 ≤ 2 ^ (6 * p.logScale) :=
      calc p.extInvEps * p.extOutLen + 2
          ≤ p.extInvEps * (p.extOutLen + 2) := by nlinarith
        _ ≤ 2 ^ (3 * p.logScale) * 2 ^ (3 * p.logScale) := Nat.mul_le_mul hinv_le_pow hmout_pow
        _ = 2 ^ (6 * p.logScale) := by
            rw [← pow_add, show 3 * p.logScale + 3 * p.logScale = 6 * p.logScale by ring]
    exact Nat.add_le_add_right ((Nat.log_mono_right hprod_le).trans_eq (Nat.log_pow one_lt_two _)) 1
  have hBL2 : p.logScale ≤ U := by
    have : 0 < p.heavyCutoff * 2 ^ (2 * p.sqrtLog) := by positivity
    dsimp only [U]
    nlinarith
  have hmout_U : p.extOutLen ≤ 48 * U := by
    have := hmout_le.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (2 * p.sqrtLog)))
    dsimp only [U]
    nlinarith
  exact (show p.sourceLen ≤ 700 * U by linarith).trans_eq (by ring)

private theorem imz_extSeedLen_le (p : IMZParams) : p.extSeedLen ≤ 28800 * p.logScale ^ 2 := by
  have h8 := p.eight_le_logScale
  have h2s := p.two_mul_sqrtLog_le_logScale
  have hinv_le_pow := imz_extInvEps_le_pow p
  have hmout_pow := imz_extOutLen_add_two_le_pow p
  have hsrc_pow : 16 * (p.sourceLen + 1) ≤ 2 ^ (8 * p.logScale) := by
    have hL2 : 16 * 701 * p.logScale ^ 2 ≤ 2 ^ (6 * p.logScale) :=
      calc 16 * 701 * p.logScale ^ 2
        ≤ 2 ^ (2 * p.logScale) * (2 ^ p.logScale) ^ 2 :=
          Nat.mul_le_mul ((by norm_num : 16 * 701 ≤ 2 ^ 14).trans (by gcongr; omega))
            (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
        _ = 2 ^ (4 * p.logScale) := by rw [← pow_mul, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
        _ ≤ 2 ^ (6 * p.logScale) := Nat.pow_le_pow_right two_pos (by omega)
    set U := p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2
    have h1_term : 0 < U := by positivity
    have hsrc1 : p.sourceLen + 1 ≤ 701 * U := by
      have : p.sourceLen ≤ 700 * U := (imz_sourceLen_le p).trans_eq (by dsimp only [U]; ring)
      omega
    calc 16 * (p.sourceLen + 1)
        ≤ p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * (16 * 701 * p.logScale ^ 2) := by
          dsimp only [U] at hsrc1 ⊢
          nlinarith
      _ ≤ 2 ^ p.logScale * 2 ^ p.logScale * 2 ^ (6 * p.logScale) :=
          Nat.mul_le_mul (Nat.mul_le_mul p.heavyCutoff_le_two_pow_logScale
            (Nat.pow_le_pow_right two_pos h2s)) hL2
      _ = 2 ^ (8 * p.logScale) := by rw [← pow_add, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hbig : 16 * (p.sourceLen + 1) * p.extInvEps ^ 2 * p.extOutLen ^ 2 ≤
      2 ^ (20 * p.logScale) :=
    calc 16 * (p.sourceLen + 1) * p.extInvEps ^ 2 * p.extOutLen ^ 2
        ≤ 2 ^ (8 * p.logScale) * (2 ^ (3 * p.logScale)) ^ 2 * (2 ^ (3 * p.logScale)) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hsrc_pow (Nat.pow_le_pow_left hinv_le_pow 2))
            (Nat.pow_le_pow_left ((Nat.le_add_right _ 2).trans hmout_pow) 2)
      _ = 2 ^ (20 * p.logScale) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
  have hrs_deg_le : 2 * 3 ^ p.rsTrinStep ≤ 60 * p.logScale := by
    have h1 := trinomialDeg_le_three_mul
      (16 * (p.sourceLen + 1) * p.extInvEps ^ 2 * p.extOutLen ^ 2) 1
    have hclog : Nat.clog 2 (max (16 * (p.sourceLen + 1) * p.extInvEps ^ 2 * p.extOutLen ^ 2) 2) ≤
        20 * p.logScale :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr
        (max_le hbig ((by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))))
    dsimp only [trinomialDeg, IMZParams.rsTrinStep, trevisanRsTrinStep] at h1 ⊢
    omega
  calc p.extSeedLen = 8 * (2 * 3 ^ p.rsTrinStep) ^ 2 := by
        dsimp only [IMZParams.extSeedLen, trevisanSeedLength, trevisanBlockSize]
        ring
    _ ≤ 8 * (60 * p.logScale) ^ 2 := by gcongr
    _ = 28800 * p.logScale ^ 2 := by ring

/-- Explicit polynomial-in-`√S` and `2^{O(√log)}` upper bound on `imzSeedLength n S invEps`. -/
public theorem imzSeedLength_le (n S invEps : ℕ) :
    let L := Nat.log 2 (n + S + invEps + 16) + 4
    imzSeedLength n S invEps ≤
      2 ^ 16 * (Nat.sqrt S + 1) * 2 ^ (2 * (Nat.sqrt L + 1)) * L ^ 2 := by
  let p := IMZParams.mk n S invEps
  dsimp only [imzSeedLength, IMZParams.seedLength]
  set K := p.heavyCutoff * 2 ^ (2 * p.sqrtLog)
  set U := K * p.logScale ^ 2
  have hhash_U : p.hashSeedLen ≤ 36 * U :=
    ((imz_hashSeedLen_le p).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < K))).trans_eq
      (by dsimp only [U, K]; ring)
  have hsrc_U : p.sourceLen ≤ 700 * U := (imz_sourceLen_le p).trans_eq (by dsimp only [U, K]; ring)
  have hrext_U : p.numBuckets * p.extSeedLen ≤ 57600 * U :=
    (Nat.mul_le_mul (p.numBuckets_le_two_mul.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ two_pos)))))
      (imz_extSeedLen_le p)).trans_eq (by dsimp only [U, K]; ring)
  have htot : p.hashSeedLen + p.sourceLen + p.numBuckets * p.extSeedLen ≤ 2 ^ 16 * U := by omega
  exact htot.trans_eq (by dsimp only [U, K]; ring)

/-- Explicit polynomial-savings bound
`imzSeedLength n ⌊n ^ (2 - ε)⌋₊ (n ^ c) ≤ 2 ^ 19 * n ^ (1 - δ)` for `δ = min (ε / 4) (1 / 4)` and
all sufficiently large `n`. -/
public theorem imzSeedLength_le_rpow_of_subquadratic {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (imzSeedLength n (Nat.floor ((n : ℝ) ^ (2 - ε))) (n ^ c) : ℝ) ≤
        (2 : ℝ) ^ 19 * (n : ℝ) ^ (1 - min (ε / 4) (1 / 4)) := by
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_eps : 4 * δ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 4)]
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (n : ℝ) ^ (δ / 4) < 1 / (2 * ((c + 4 : ℕ) : ℝ)) :=
    (((isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / 4 by positivity)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr fun _ => by simp).eventually (Iio_mem_nhds (by positivity))
  let M₂ : ℕ := Nat.ceil (16 * ((c + 4 : ℕ) : ℝ) / δ ^ 2) + 1
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hev_log, Filter.eventually_ge_atTop (max (2 ^ M₂) 16)] with n hlog_small hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hnM₂ : 2 ^ M₂ ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set S := Nat.floor ((n : ℝ) ^ (2 - ε))
  set L := Nat.log 2 (n + S + n ^ c + 16) + 4
  have hS_le_r : (S : ℝ) ≤ (n : ℝ) ^ (2 - ε) := Nat.floor_le (by positivity)
  have hS_le_n2 : S ≤ n ^ 2 := by
    exact_mod_cast (show (S : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) by
      simpa [Real.rpow_natCast] using hS_le_r.trans
        (Real.rpow_le_rpow_of_exponent_le hn1 (show (2 - ε : ℝ) ≤ 2 by linarith)))
  have hsqrt_le {k : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (k : ℝ) ≤ x ^ 2) : (Nat.sqrt k : ℝ) ≤ x :=
    (Real.le_sqrt_of_sq_le (by
      simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ).mpr (Nat.sqrt_le k)))).trans
      ((Real.sqrt_le_left hx).mpr h)
  have hlog2_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    (Real.le_logb_iff_rpow_le one_lt_two hn_pos).mpr (by
      norm_num
      exact_mod_cast hn16)
  have hL_le : (L : ℝ) ≤ ((c + 4 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := by
    have hsum_le : n + S + n ^ c + 16 ≤ 4 * n ^ (c + 2) := by
      have := Nat.le_self_pow (by omega : c + 2 ≠ 0) n
      have := Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 2 ≤ c + 2)
      have := Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : c ≤ c + 2)
      omega
    have h2 := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr
      (show (2 : ℝ) ^ (Nat.log 2 (n + S + n ^ c + 16) : ℝ) ≤ 4 * (n : ℝ) ^ (c + 2 : ℕ) by
        rw [Real.rpow_natCast]
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega)).trans hsum_le)
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
      norm_num
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, hlog4] at h2
    dsimp only [L]
    cast_linarith [h2, hlog2_ge4]
  have hL_sq : (L : ℝ) ^ 2 ≤ (n : ℝ) ^ (δ / 2) := by
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      (div_le_iff₀ (Real.log_pos one_lt_two)).mpr
        (by nlinarith [Real.log_two_gt_d9, Real.log_nonneg hn1])
    have hL1 : (L : ℝ) ≤ (n : ℝ) ^ (δ / 4) := by
      have hmul := (div_lt_iff₀ (by positivity)).mp hlog_small
      have h2c : (0 : ℝ) < 2 * ((c + 4 : ℕ) : ℝ) := by positivity
      have := mul_lt_mul_of_pos_left hmul h2c
      rw [← mul_assoc, mul_one_div_cancel h2c.ne', one_mul] at this
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) hL1 2).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, show δ / 4 * (2 : ℕ) = δ / 2 by ring])
  have h2sqrt_le : (2 : ℝ) ^ (2 * (Nat.sqrt L + 1) : ℕ) ≤ 4 * (n : ℝ) ^ (δ / 2) := by
    have hlog2_geM : 16 * ((c + 4 : ℕ) : ℝ) / δ ^ 2 ≤ Real.logb 2 (n : ℝ) :=
      ((Nat.le_ceil _).trans (show _ ≤ (M₂ : ℝ) from Nat.cast_le.mpr (Nat.le_add_right _ 1))).trans
        ((Real.le_logb_iff_rpow_le one_lt_two hn_pos).mpr (by
          rw [Real.rpow_natCast]
          exact_mod_cast hnM₂))
    have hlin : (2 * (Nat.sqrt L : ℝ)) ≤ (δ / 2) * Real.logb 2 (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hlog2_geM)
        (by linarith : (0 : ℝ) ≤ Real.logb 2 (n : ℝ))
      have := hsqrt_le (k := L) (x := (δ / 4) * Real.logb 2 (n : ℝ)) (by nlinarith) (by nlinarith)
      linarith
    rw [mul_add, pow_add, mul_comm _ ((2 : ℝ) ^ (2 * 1)), show (2 : ℝ) ^ (2 * 1) = 4 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlin).trans_eq (by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num) hn_pos])
  have hsqrtS_le : (Nat.sqrt S + 1 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 2 * δ) := by
    have := hsqrt_le (k := S) (x := (n : ℝ) ^ (1 - 2 * δ)) (by positivity) (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
        show (1 - 2 * δ) * 2 = 2 - 4 * δ by ring]
      exact hS_le_r.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
    linarith [Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 1 - 2 * δ by linarith)]
  calc (imzSeedLength n S (n ^ c) : ℝ)
      ≤ (2 : ℝ) ^ 16 * (Nat.sqrt S + 1 : ℝ) * (2 : ℝ) ^ (2 * (Nat.sqrt L + 1) : ℕ) * (L : ℝ) ^ 2 :=
        by exact_mod_cast imzSeedLength_le n S (n ^ c)
    _ ≤ (2 : ℝ) ^ 16 * (2 * (n : ℝ) ^ (1 - 2 * δ)) * (4 * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (δ / 2) :=
        by gcongr
    _ = (2 : ℝ) ^ 19 * ((n : ℝ) ^ (1 - 2 * δ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) := by ring
    _ = (2 : ℝ) ^ 19 * (n : ℝ) ^ (1 - δ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          show 1 - 2 * δ + δ / 2 + δ / 2 = 1 - δ by ring]

/-- **Sublinear seed length for subquadratic branching programs:**
for every `ε > 0`, polynomial inverse-error exponent `c : ℕ`, and linear slope `α > 0`, eventually
for all large `n`, `imzSeedLength n ⌊n ^ (2 - ε)⌋₊ (n ^ c) ≤ α * n` (i.e., seed length `o(n)`,
yielding `2 ^ (o(n))` seeds; no evaluation running-time bound is certified here). -/
public theorem imzSeedLength_sublinear_of_subquadratic {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    ∀ α : ℝ, 0 < α → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (imzSeedLength n (Nat.floor ((n : ℝ) ^ (2 - ε))) (n ^ c) : ℝ) ≤ α * (n : ℝ) := fun α hα => by
  set δ : ℝ := min (ε / 4) (1 / 4)
  obtain ⟨n₁, hn₁⟩ := imzSeedLength_le_rpow_of_subquadratic hε c
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [((tendsto_rpow_atTop (lt_min (by positivity) (by positivity) : 0 < δ)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ 19 / α)),
    Filter.eventually_ge_atTop (max n₁ 1)] with n hpow hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have : 1 ≤ n := (le_max_right _ _).trans hn; positivity
  calc (imzSeedLength n (Nat.floor ((n : ℝ) ^ (2 - ε))) (n ^ c) : ℝ)
      ≤ (2 : ℝ) ^ 19 * (n : ℝ) ^ (1 - δ) := hn₁ n ((le_max_left _ _).trans hn)
    _ ≤ (α * (n : ℝ) ^ δ) * (n : ℝ) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_right
          (((div_le_iff₀ hα).mp (show _ ≤ (n : ℝ) ^ δ from hpow)).trans_eq (mul_comm _ _))
          (by positivity)
    _ = α * (n : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos, show δ + (1 - δ) = (1 : ℝ) by ring, Real.rpow_one]

end IMZFooling

end Cslib.BranchingPrograms
