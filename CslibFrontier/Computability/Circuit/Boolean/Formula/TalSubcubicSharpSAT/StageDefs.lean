/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.ShrinkageTree
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue
public import Mathlib.Data.Nat.NthRoot.Defs

import Mathlib.Tactic.Ring

/-!
# Algorithm stages, parameters, and canonical token conversion for Tal `#FormulaSAT`

Defines the canonical `FormulaToken → NnfTok` De Morgan-to-NNF translator
(`formulaTokensToNnf`), the asymptotic parameter schedule (`talK`, `talA`, `talM`, `talStop`,
`talGuardBool`), the node/round record types and `enc_structure` encodings, and the executable
branching stages (`heavyStage`, `fixStage`, `shrinkRound`, `talFinalStage`, `talSharpSAT`) built
on `ShrinkageTree.chooseFreeSet` and `Canonicalizer`.

## Main definitions

* `nnfOfDeMorgan`, `negateNnfTok`, `negateNnfToks`, `toNnfStep`, `formulaTokensToNnf`:
  conversion from canonical `Formula Boolean.signature n` / `Formula.tokens` to Polish-prefix
  `NnfTok` lists without introducing a parallel formula encoding.
* `talK`, `talA`, `talM`, `talStop`, `talGuardBool`: block-size, restriction-exponent,
  surviving-variable, stop-threshold, and subcubic leaf-size guard parameters.
* `satCountOnVars`, `WeightedNode`, `FormulaNode`, `HeavyNode`, `FixNode`, `RoundEnv`,
  `RoundState`, `HeavyStageIn`, `FixParam`, `FixStageIn`, `RoundHdr`, `FinalIn`: stage records and
  their binary-tape encodings.
* `branchWeightedStep`, `branchWeightedPass`, `bruteForceWeighted`, `varDegToks`,
  `splitHeavyNode`, `heavyBranchStep`, `heavyBranchPass`, `heavyStage`, `fixBranchStep`,
  `fixBranchPass`, `decompAndChoose`, `fixStage`, `roundHdr`, `roundStopFlag`, `roundBX`,
  `roundReassembled`, `roundBadNext`, `roundWork`, `shrinkRoundElse`, `shrinkRound`,
  `talFinalUniq`, `talFinalStage`, `talInitState`, `talSharpSAT`:
  executable stages of the deterministic subcubic `#FormulaSAT` algorithm.

## Main results

* `eval_nnfOfDeMorgan`, `leafSize_nnfOfDeMorgan`, `nnfToTokens_dual`, `formulaTokensToNnf_eq`:
  correctness of canonical token-to-NNF translation.
* `talGuardBool_eq_leafSize`, `le_length_encDeMorganFormula`: guard equivalence and encoding-size
  lower bounds on canonical `Cslib.Circuits.Boolean.encDeMorganFormula`.
* `two_mul_talK_le_log`, `two_pow_two_mul_talK_le`, `three_pow_two_mul_talK_le`, `talK_le`,
  `two_pow_talA_le`, `bruteForceWeighted_le_sum`: elementary parameter and branching-volume bounds.

## References

* Avishay Tal, *#SAT Algorithms from Shrinkage*, Electronic Colloquium on Computational Complexity
  (ECCC), TR15-114, 2015.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Cslib.Complexity Turing.MultiTapeTM Function

/-! ### Canonical `FormulaToken` to `NnfTok` translation -/

/-- Convert a De Morgan `Formula signature n` into an equivalent `DMFormula n` without constant
folding (matching `formulaTokensToNnf F.tokens`). -/
@[expose]
def nnfOfDeMorgan {n : ℕ} : Formula signature n → DMFormula n
  | .input i => .lit i false
  | .gate op args =>
    match op with
    | .const c => .const c
    | .not => (nnfOfDeMorgan (args 0)).dual
    | .and => .and (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))
    | .or => .or (nnfOfDeMorgan (args 0)) (nnfOfDeMorgan (args 1))

private theorem gate_const_eq {n : ℕ} (c : Bool) (args : Fin 0 → Formula signature n) :
    Formula.gate (Op.const c) args = Formula.const c :=
  congrArg (Formula.gate _) (funext fun j => j.elim0)

/-- Semantic preservation of `nnfOfDeMorgan`. -/
theorem eval_nnfOfDeMorgan {n : ℕ} (F : Formula signature n) (x : BitString n) :
    (nnfOfDeMorgan F).eval x = F.eval interpretation x := by
  induction F with
  | input _ => simp [nnfOfDeMorgan]
  | gate op args ih =>
    cases op with
    | const c => rw [gate_const_eq, Formula.eval_const]; rfl
    | not =>
      dsimp only [nnfOfDeMorgan]
      simp [Formula.gate_not_eq, ih 0]
    | and | or =>
      dsimp only [nnfOfDeMorgan]
      simp [Formula.gate_and_eq, Formula.gate_or_eq, ih 0, ih 1]

/-- Exact leaf-size preservation of `nnfOfDeMorgan`. -/
theorem leafSize_nnfOfDeMorgan {n : ℕ} (F : Formula signature n) :
    (nnfOfDeMorgan F).leafSize = F.leafSize := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | const c => rw [gate_const_eq]; rfl
    | not =>
      dsimp only [nnfOfDeMorgan]
      simp [Formula.gate_not_eq, ih 0]
    | and | or =>
      dsimp only [nnfOfDeMorgan]
      simp [Formula.gate_and_eq, Formula.gate_or_eq, ih 0, ih 1]

/-- Token-level negation corresponding to `DMFormula.dual`. -/
@[expose]
def negateNnfTok (t : NnfTok) : NnfTok :=
  if t.tag = 0 then ⟨1, t.varIdx⟩
  else if t.tag = 1 then ⟨0, t.varIdx⟩
  else if t.tag = 2 then ⟨3, 0⟩
  else if t.tag = 3 then ⟨2, 0⟩
  else if t.tag = 4 then ⟨5, 0⟩
  else ⟨4, 0⟩

/-- De Morgan negation of a Polish-prefix `NnfTok` list. -/
@[expose]
def negateNnfToks (toks : List NnfTok) : List NnfTok :=
  toks.map negateNnfTok

/-- Token serialization commutes with NNF negation (`DMFormula.dual` ↔ `negateNnfToks`). -/
theorem nnfToTokens_dual {n : ℕ} (F : DMFormula n) :
    nnfToTokens F.dual = negateNnfToks (nnfToTokens F) := by
  induction F with
  | const c | lit _ c => cases c <;> rfl
  | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp [nnfToTokens, negateNnfToks, negateNnfTok, ihA, ihB]

/-- Stack step converting canonical Polish-prefix `FormulaToken`s to `NnfTok` lists
(right-to-left). -/
@[expose]
def toNnfStep (stk : List (List NnfTok)) : FormulaToken → List (List NnfTok)
  | .input v => [⟨1, v⟩] :: stk
  | .const false => [⟨2, 0⟩] :: stk
  | .const true => [⟨3, 0⟩] :: stk
  | .not =>
    match stk with
    | a :: rest => negateNnfToks a :: rest
    | [] => stk
  | .and =>
    match stk with
    | a :: b :: rest => (⟨4, 0⟩ :: a ++ b) :: rest
    | _ => stk
  | .or =>
    match stk with
    | a :: b :: rest => (⟨5, 0⟩ :: a ++ b) :: rest
    | _ => stk

/-- Translate a canonical Polish-prefix `FormulaToken` stream into `NnfTok` via a stack fold. -/
@[expose]
def formulaTokensToNnf (toks : List FormulaToken) : List NnfTok :=
  (toks.reverse.foldl toNnfStep []).headD [⟨2, 0⟩]

private theorem foldl_toNnfStep_eq {n : ℕ} (F : Formula signature n)
    (stk : List (List NnfTok)) :
    F.tokens.reverse.foldl toNnfStep stk = nnfToTokens (nnfOfDeMorgan F) :: stk := by
  induction F generalizing stk with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | const c => rw [gate_const_eq]; cases c <;> rfl
    | not =>
      simp [Formula.tokens, nnfOfDeMorgan, List.foldl_append, ih 0 stk, toNnfStep,
        nnfToTokens_dual]
    | and | or =>
      simp [Formula.tokens, nnfOfDeMorgan, List.foldl_append, ih 1 stk, ih 0 _, toNnfStep,
        nnfToTokens]

/-- `formulaTokensToNnf F.tokens` produces `nnfToTokens (nnfOfDeMorgan F)`. -/
theorem formulaTokensToNnf_eq {n : ℕ} (F : Formula signature n) :
    formulaTokensToNnf F.tokens = nnfToTokens (nnfOfDeMorgan F) := by
  unfold formulaTokensToNnf
  rw [foldl_toNnfStep_eq]
  rfl

/-- Elementary length lower bounds on canonical `encDeMorganFormula`: both `n` and `F.leafSize`
are bounded by `(encDeMorganFormula ⟨n, F⟩).length`. -/
theorem le_length_encDeMorganFormula (x : Σ n, Formula signature n) :
    x.1 ≤ (encDeMorganFormula x).length ∧ x.2.leafSize ≤ (encDeMorganFormula x).length := by
  have hleaf_toks : ∀ {n : ℕ} (F : Formula signature n), F.leafSize ≤ F.tokens.length := by
    intro n F
    induction F with
    | input _ => simp [Formula.tokens]
    | gate op args ih =>
      cases op with
      | const c => rw [gate_const_eq]; simp [Formula.const, Formula.tokens]
      | not =>
        have := ih 0
        rw [Formula.gate_not_eq, Formula.leafSize_not]
        simp [Formula.not, Formula.tokens]
        omega
      | and | or =>
        have := ih 0
        have := ih 1
        simp [Formula.gate_and_eq, Formula.gate_or_eq, Formula.tokens]
        omega
  have htoks_len : x.2.tokens.length ≤ (encFormula x.2).length :=
    encFormula_apply x.2 ▸ length_le_length_encList encFormulaToken x.2.tokens
  have hsig : (encDeMorganFormula x).length = 2 * x.1 + 1 + (encFormula x.2).length := by
    simp [encDeMorganFormula, encSigma_apply, length_delimit, encUnary_apply]
  have := hleaf_toks x.2
  omega

/-! ### Asymptotic parameter schedule and guarded subcubic predicate -/

/-- Block-size parameter `k = Θ(log n / log log n)` ensuring `2 ^ (2 k) ≤ n + 4`,
`3 ^ (2 k) ≤ n + 16`, and `(4 k + 5) ^ (4 k + 1) ≤ n + 64` for large `n`. -/
@[expose]
def talK (n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (n + 4) / (32 * (Nat.log 2 (Nat.log 2 (n + 4) + 2) + 1)))

/-- Per-round restriction exponent `a = max 1 (3 * log₂ k / 8)`, giving `p_step = 2 ^ (-a)`. -/
@[expose]
def talA (n : ℕ) : ℕ :=
  max 1 (3 * Nat.log 2 (talK n) / 8)

/-- Final surviving-variable target `m = (Nat.nthRoot q n) ^ 2 ≈ n ^ (2 / q)`. -/
@[expose]
def talM (q n : ℕ) : ℕ :=
  (Nat.nthRoot q n) ^ 2

/-- Shrinkage stop threshold `n_stop = 200 * m * k ^ 5`. -/
@[expose]
def talStop (q n : ℕ) : ℕ :=
  200 * talM q n * (talK n) ^ 5

/-- Computable Boolean check for the subcubic leaf-size promise
`17 ≤ q ∧ x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)` (guarding `17 ≤ q` so truncated `ℕ`
subtraction at `q ≤ 5` cannot accept arbitrary formulas). -/
@[expose]
def talGuardBool (q : ℕ) (x : Σ n, Formula signature n) : Bool :=
  decide (17 ≤ q ∧ (leafCountToks (formulaTokensToNnf x.2.tokens)) ^ q ≤ x.1 ^ (3 * q - 16))

/-- Specification of `talGuardBool` against `Formula.leafSize`. -/
theorem talGuardBool_eq_leafSize (q : ℕ) (x : Σ n, Formula signature n) :
    talGuardBool q x = true ↔ 17 ≤ q ∧ x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16) := by
  unfold talGuardBool
  rw [formulaTokensToNnf_eq, leafCountToks_nnfToTokens, leafSize_nnfOfDeMorgan, decide_eq_true_eq]

private theorem mul_talK_le_log {c : ℕ} (hc2 : 2 ≤ c) (hc32 : c ≤ 32) (n : ℕ) :
    c * talK n ≤ Nat.log 2 (n + 2 ^ c) := by
  unfold talK
  set ℓ := Nat.log 2 (n + 4)
  have hℓc : c ≤ Nat.log 2 (n + 2 ^ c) :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_add_left _ _)
  have hℓ_le : ℓ ≤ Nat.log 2 (n + 2 ^ c) :=
    Nat.log_mono_right (Nat.add_le_add_left (show 2 ^ 2 ≤ 2 ^ c from
      Nat.pow_le_pow_right (by decide) hc2) n)
  have hdiv : ℓ / (32 * (Nat.log 2 (ℓ + 2) + 1)) ≤ ℓ / 32 :=
    Nat.div_le_div_left (Nat.le_mul_of_pos_right 32 (Nat.succ_pos _)) (by decide)
  have h32 : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
  rcases le_total 1 (ℓ / (32 * (Nat.log 2 (ℓ + 2) + 1))) with h | h
  · rw [max_eq_right h]; nlinarith only [hc32, hℓ_le, hdiv, h32]
  · rw [max_eq_left h]; omega

/-- `2 * talK n ≤ log₂ (n + 4)`. -/
theorem two_mul_talK_le_log (n : ℕ) :
    2 * talK n ≤ Nat.log 2 (n + 4) :=
  mul_talK_le_log le_rfl (by decide) n

/-- `2 ^ (2 * talK n) ≤ n + 4`. -/
theorem two_pow_two_mul_talK_le (n : ℕ) :
    2 ^ (2 * talK n) ≤ n + 4 :=
  (Nat.pow_le_pow_right (by decide) (two_mul_talK_le_log n)).trans
    (Nat.pow_log_le_self 2 (by omega))

/-- `3 ^ (2 * talK n) ≤ n + 16`. -/
theorem three_pow_two_mul_talK_le (n : ℕ) :
    3 ^ (2 * talK n) ≤ n + 16 := by
  calc 3 ^ (2 * talK n) ≤ (2 ^ 2) ^ (2 * talK n) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (4 * talK n) := by rw [← pow_mul, show 2 * (2 * talK n) = 4 * talK n by ring]
    _ ≤ 2 ^ Nat.log 2 (n + 16) :=
        Nat.pow_le_pow_right (by decide) (mul_talK_le_log (by decide) (by decide) n)
    _ ≤ n + 16 := Nat.pow_log_le_self 2 (by omega)

/-- `talK n ≤ n + 4`. -/
theorem talK_le (n : ℕ) : talK n ≤ n + 4 := by
  have h := two_pow_two_mul_talK_le n
  have hlt : 2 * talK n < 2 ^ (2 * talK n) := Nat.lt_two_pow_self
  omega

/-- `2 ^ talA n ≤ 2 * talK n`. -/
theorem two_pow_talA_le (n : ℕ) : 2 ^ talA n ≤ 2 * talK n := by
  have h1 : 1 ≤ talK n := le_max_left _ _
  have ha : talA n ≤ max 1 (Nat.log 2 (talK n)) := by unfold talA; omega
  rcases le_total 1 (Nat.log 2 (talK n)) with h | h
  · rw [max_eq_right h] at ha
    calc 2 ^ talA n ≤ 2 ^ Nat.log 2 (talK n) := Nat.pow_le_pow_right (by decide) ha
      _ ≤ talK n := Nat.pow_log_le_self 2 (by omega)
      _ ≤ 2 * talK n := by omega
  · rw [max_eq_left h] at ha
    calc 2 ^ talA n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) ha
      _ = 2 := rfl
      _ ≤ 2 * talK n := by omega

/-! ### Stage records, encodings, and executable algorithm definitions -/

/-- Exact `#SAT` of an `NnfTok` formula over the given active variable list `vars`. -/
@[expose]
def satCountOnVars : List ℕ → List NnfTok → ℕ
  | [], toks => if evalNnfToks [] toks then 1 else 0
  | v :: vs, toks =>
      satCountOnVars vs (restrictNnfToks [(v, false)] toks) +
      satCountOnVars vs (restrictNnfToks [(v, true)] toks)

/-- Weighted active formula node used in brute-force `#SAT` doubling passes. -/
structure WeightedNode where
  /-- Remaining active variable indices to branch on. -/
  vars : List ℕ
  /-- Prefix-token NNF formula representation. -/
  toks : List NnfTok
  /-- Multiplicity weight of this formula. -/
  weight : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `WeightedNode`. -/
enc_structure encWeightedNode : WeightedNode where
  vars : (encList encNat),
  toks : encNnfToks,
  weight : encNat

/-- One variable-branching step on a `WeightedNode`. -/
@[expose]
def branchWeightedStep (p : WeightedNode) : List WeightedNode :=
  match p.vars with
  | [] => [p]
  | v :: vs =>
      [⟨vs, restrictNnfToks [(v, false)] p.toks, p.weight⟩,
       ⟨vs, restrictNnfToks [(v, true)] p.toks, p.weight⟩]

/-- Apply `branchWeightedStep` across a list of `WeightedNode`s. -/
@[expose]
def branchWeightedPass (L : List WeightedNode) : List WeightedNode :=
  L.flatMap branchWeightedStep

/-- Brute-force weighted `#SAT` after `steps` branching passes. -/
@[expose]
def bruteForceWeighted (steps : ℕ) (L : List WeightedNode) : ℕ :=
  ((branchWeightedPass^[steps] L).map fun q => if evalNnfToks [] q.toks then q.weight else 0).sum

/-- Total weight upper bound on `bruteForceWeighted`. -/
theorem bruteForceWeighted_le_sum (m : ℕ) (L : List WeightedNode) :
    bruteForceWeighted m L ≤ (L.map (·.weight)).sum * 2 ^ m := by
  have hinv : ∀ k (W : List WeightedNode),
      ((branchWeightedPass^[k] W).map (·.weight)).sum ≤ (W.map (·.weight)).sum * 2 ^ k := by
    intro k
    induction k with
    | zero => intro W; simp
    | succ k ih =>
      intro W
      rw [Function.iterate_succ_apply']
      have hstep : ∀ l : List WeightedNode,
          ((branchWeightedPass l).map (·.weight)).sum ≤ 2 * (l.map (·.weight)).sum := fun l => by
        induction l with
        | nil => simp [branchWeightedPass]
        | cons a _ ihx =>
          simp only [branchWeightedPass, List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons] at ihx ⊢
          cases hvs : a.vars <;> simp [branchWeightedStep, hvs] <;> omega
      exact (hstep _).trans <|
        (Nat.mul_le_mul_left 2 (ih W)).trans_eq (by rw [pow_succ]; ring)
  exact (List.sum_le_sum fun q _ => by split_ifs <;> omega).trans (hinv m L)

/-- Active formula node maintained across shrinkage rounds. -/
structure FormulaNode where
  /-- Active variable indices. -/
  vars : List ℕ
  /-- Prefix-token NNF formula representation. -/
  toks : List NnfTok
  deriving DecidableEq

/-- Binary-tape encoding of `FormulaNode`. -/
enc_structure encFormulaNode : FormulaNode where
  vars : (encList encNat),
  toks : encNnfToks

/-- Heavy-variable branching node partitioning active variables into heavy and light lists. -/
structure HeavyNode where
  /-- Remaining heavy variables to branch on. -/
  heavyVars : List ℕ
  /-- Remaining light variables passed to macro-tree decomposition. -/
  lightVars : List ℕ
  /-- Prefix-token NNF formula representation. -/
  toks : List NnfTok
  deriving DecidableEq

/-- Binary-tape encoding of `HeavyNode`. -/
enc_structure encHeavyNode : HeavyNode where
  heavyVars : (encList encNat),
  lightVars : (encList encNat),
  toks : encNnfToks

/-- Binary-tape encoding of `MinNnfEntry` (unary `leafSz`, bit-list `tt`, NNF tokens `toks`). -/
enc_structure encMinNnfEntry : MinNnfEntry where
  tt : encBits,
  leafSz : encUnary,
  toks : encNnfToks

/-- Binary-tape encoding of `MacroTok` (unary `tag`, NNF token list `comp`). -/
enc_structure encMacroTok : MacroTok where
  tag : encUnary,
  comp : encNnfToks

/-- Post-decomposition branching node tracking a macro-tree, chosen free variables, remaining
fixed variables, and accumulated partial assignment. -/
structure FixNode where
  /-- Tokenized macro-tree decomposition. -/
  macroToks : List MacroTok
  /-- Variables chosen to remain free for the next round. -/
  freeVars : List ℕ
  /-- Remaining variables to branch on. -/
  fixVars : List ℕ
  /-- Accumulated partial assignment on branched variables. -/
  rho : List (ℕ × Bool)
  deriving DecidableEq

/-- Binary-tape encoding of `FixNode`. -/
enc_structure encFixNode : FixNode where
  macroToks : (encList encMacroTok),
  freeVars : (encList encNat),
  fixVars : (encList encNat),
  rho : (encList (encProd encNat encBool))

/-- Round-invariant environment carrying the input variable count and canonicalizer table. -/
structure RoundEnv where
  /-- Original formula variable count `n`. -/
  n : ℕ
  /-- Precomputed small-subformula minimum-leaf table. -/
  table : List MinNnfEntry
  deriving DecidableEq

/-- Binary-tape encoding of `RoundEnv` (unary variable count `n`, table list `table`). -/
enc_structure encRoundEnv : RoundEnv where
  n : encUnary,
  table : (encList encMinNnfEntry)

/-- Full round state maintained across iterations of `shrinkRound`. -/
structure RoundState where
  /-- Round-invariant environment `(n, table)`. -/
  env : RoundEnv
  /-- Current active variable count. -/
  nCur : ℕ
  /-- Current leaf-size budget. -/
  lCur : ℕ
  /-- Surviving good formula nodes. -/
  good : List FormulaNode
  /-- Accumulated bad-branch satisfying assignment count. -/
  bad : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `RoundState` (unary `nCur`/`lCur`, binary `bad`, `encRoundEnv` `env`).
-/
enc_structure encRoundState : RoundState where
  env : encRoundEnv,
  nCur : encUnary,
  lCur : encUnary,
  good : (encList encFormulaNode),
  bad : encNat

/-- Literal-occurrence count of variable `v` in `toks`. -/
@[expose]
def varDegToks (v : ℕ) (toks : List NnfTok) : ℕ :=
  toks.countP fun t => (decide (t.tag = 0) || decide (t.tag = 1)) && decide (t.varIdx = v)

/-- Split active variables of `node` into `hCnt` heavy variables (including all with degree
`> dMax`) and the remaining light variables. -/
@[expose]
def splitHeavyNode (hCnt dMax : ℕ) (node : FormulaNode) : HeavyNode :=
  let heavyCand := node.vars.filter fun v => decide (dMax < varDegToks v node.toks)
  let heavyVars := ((heavyCand ++ node.vars).eraseDupsBy fun a b => decide (a = b)).take hCnt
  let vLight := node.vars.filter fun v => !(heavyVars.contains v)
  ⟨heavyVars, vLight, node.toks⟩

/-- One branching step over `heavyVars` in a `HeavyNode`. -/
@[expose]
def heavyBranchStep (p : HeavyNode) : List HeavyNode :=
  match p.heavyVars with
  | [] => [p]
  | v :: vs =>
      [⟨vs, p.lightVars, restrictNnfToks [(v, false)] p.toks⟩,
       ⟨vs, p.lightVars, restrictNnfToks [(v, true)] p.toks⟩]

/-- Apply `heavyBranchStep` across a list of `HeavyNode`s. -/
@[expose]
def heavyBranchPass (L : List HeavyNode) : List HeavyNode :=
  L.flatMap heavyBranchStep

/-- One branching step over `fixVars` in a `FixNode`. -/
@[expose]
def fixBranchStep (p : FixNode) : List FixNode :=
  match p.fixVars with
  | [] => [p]
  | v :: vs =>
      [⟨p.macroToks, p.freeVars, vs, (v, false) :: p.rho⟩,
       ⟨p.macroToks, p.freeVars, vs, (v, true) :: p.rho⟩]

/-- Apply `fixBranchStep` across a list of `FixNode`s. -/
@[expose]
def fixBranchPass (L : List FixNode) : List FixNode :=
  L.flatMap fixBranchStep

/-- Decompose one light-variable node into a macro-tree and select `(J, fixVars)`
deterministically using `chooseFreeSet`. -/
@[expose]
def decompAndChoose (n : ℕ) (table : List MinNnfEntry) (bX mLo : ℕ)
    (node : FormulaNode) : FixNode :=
  let mt := macroTreeDecompToks (talK n) node.toks
  let jf := chooseFreeSet (2 * talK n) table (talA n) bX mLo node.vars (macroLeafComps mt)
  ⟨mt, jf.1, jf.2, []⟩

/-- Input bundle for `heavyStage`. -/
structure HeavyStageIn where
  /-- Number of heavy variables to branch on. -/
  hCnt : ℕ
  /-- Degree threshold for heavy variables. -/
  dMax : ℕ
  /-- Active formula nodes entering Stage A. -/
  nodes : List FormulaNode
  deriving DecidableEq

/-- Binary-tape encoding of `HeavyStageIn` (unary `hCnt`/`dMax`, node list `nodes`). -/
enc_structure encHeavyStageIn : HeavyStageIn where
  hCnt : encUnary,
  dMax : encUnary,
  nodes : (encList encFormulaNode)

/-- Stage A of `shrinkRound`: split heavy variables, branch `hCnt` times, drop empty heavy list. -/
@[expose]
def heavyStage (p : HeavyStageIn) : List FormulaNode :=
  (heavyBranchPass^[p.hCnt] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).map fun h =>
    ⟨h.lightVars, h.toks⟩

/-- Parameter bundle for Stages B–D (`fixStage`) of `shrinkRound`. -/
structure FixParam where
  /-- Round-invariant environment `(n, table)`. -/
  env : RoundEnv
  /-- Expected leaf-size budget `B_X`. -/
  bX : ℕ
  /-- Minimum surviving free-variable count `mLo`. -/
  mLo : ℕ
  /-- Number of fixed variables `fCnt` to branch on. -/
  fCnt : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `FixParam` (unary `mLo`/`fCnt`, binary `bX`, `encRoundEnv` `env`). -/
enc_structure encFixParam : FixParam where
  env : encRoundEnv,
  bX : encNat,
  mLo : encUnary,
  fCnt : encUnary

/-- Input bundle for `fixStage`. -/
structure FixStageIn where
  /-- Stage B–D parameters. -/
  param : FixParam
  /-- Light-variable formula nodes entering Stage B. -/
  nodes : List FormulaNode
  deriving DecidableEq

/-- Binary-tape encoding of `FixStageIn` (`encFixParam` with unary `n`/`mLo`/`fCnt`, node list). -/
enc_structure encFixStageIn : FixStageIn where
  param : encFixParam,
  nodes : (encList encFormulaNode)

/-- Stages B–D of `shrinkRound`: decompose, branch over `fixVars`, and reassemble. -/
@[expose]
def fixStage (p : FixStageIn) : List FormulaNode :=
  let fix0 := p.nodes.map (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)
  let fixDone := fixBranchPass^[p.param.fCnt] fix0
  fixDone.map fun fn =>
    ⟨fn.freeVars,
      reassembleMacroTree (2 * talK p.param.env.n) p.param.env.table fn.rho fn.macroToks⟩

/-- Round header passed to parameter and stopping computations. -/
structure RoundHdr where
  /-- Round-invariant environment `(n, table)`. -/
  env : RoundEnv
  /-- Current active variable count. -/
  nCur : ℕ
  /-- Current leaf-size budget. -/
  lCur : ℕ
  deriving DecidableEq

/-- Binary-tape encoding of `RoundHdr` (unary `nCur`/`lCur`, `encRoundEnv` `env`). -/
enc_structure encRoundHdr : RoundHdr where
  env : encRoundEnv,
  nCur : encUnary,
  lCur : encUnary

/-- Extract the `RoundHdr` from a `RoundState`. -/
@[expose]
def roundHdr (st : RoundState) : RoundHdr := ⟨st.env, st.nCur, st.lCur⟩

/-- Boolean stopping predicate for `shrinkRound`. -/
@[expose]
def roundStopFlag (q : ℕ) (h : RoundHdr) : Bool :=
  decide (h.nCur < 8 * 2 ^ talA h.env.n * talStop q h.env.n) || decide (h.nCur < 20)

/-- Expected post-restriction leaf-size threshold `bX` for an active `shrinkRound` step. -/
@[expose]
def roundBX (q C_nat : ℕ) (h : RoundHdr) : ℕ :=
  let a := talA h.env.n
  (3 * C_nat * h.lCur) / 2 ^ (2 * a - (a / (2 * q) + 1)) + 16

/-- Active-round reassembled node list produced by `heavyStage` followed by `fixStage`. -/
@[expose]
def roundReassembled (q C_nat : ℕ) (st : RoundState) : List FormulaNode :=
  let a := talA st.env.n
  let hCnt := st.nCur / 10
  let n' := st.nCur - hCnt
  let mLo := n' / (2 * 2 ^ a)
  let fCnt := n' - mLo
  let dMax := 10 * st.lCur / st.nCur
  let bX := roundBX q C_nat (roundHdr st)
  fixStage ⟨⟨st.env, bX, mLo, fCnt⟩, heavyStage ⟨hCnt, dMax, st.good⟩⟩

/-- Bad nodes produced in one active step of `shrinkRound`. -/
@[expose]
def roundBadNext (q C_nat : ℕ) (st : RoundState) : List FormulaNode :=
  if roundStopFlag q (roundHdr st) then []
  else
    let lNext := 2 * roundBX q C_nat (roundHdr st)
    (roundReassembled q C_nat st).filter fun p => decide (lNext < leafCountToks p.toks)

/-- Work-budget parameter measuring branching volume in one `shrinkRound` call. -/
@[expose]
def roundWork (q C_nat : ℕ) (st : RoundState) : ℕ :=
  if roundStopFlag q (roundHdr st) then 0
  else
    let mLo := (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n)
    st.good.length * 2 ^ (st.nCur - mLo) + (roundBadNext q C_nat st).length * 2 ^ mLo

/-- Active (non-halting) branch body of `shrinkRound`. -/
@[expose]
def shrinkRoundElse (q C_nat : ℕ) (st : RoundState) : RoundState :=
  let mLo := (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n)
  let lNext := 2 * roundBX q C_nat (roundHdr st)
  let reassembled := roundReassembled q C_nat st
  let goodNext := reassembled.filter fun p => decide (leafCountToks p.toks ≤ lNext)
  let badNext := reassembled.filter fun p => decide (lNext < leafCountToks p.toks)
  let badSat := bruteForceWeighted mLo (badNext.map fun p => ⟨p.vars, p.toks, 1⟩)
  ⟨st.env, mLo, lNext, goodNext, st.bad + badSat⟩

/-- One shrinkage round of Tal's algorithm on `RoundState`. -/
@[expose]
def shrinkRound (q C_nat : ℕ) (st : RoundState) : RoundState :=
  if roundStopFlag q (roundHdr st) then st else shrinkRoundElse q C_nat st

/-- Deduplicated `(renamedToks, multiplicity)` list produced by the final stage on
`(m, bKey, stT)`. -/
@[expose]
def talFinalUniq (m bKey : ℕ) (stT : RoundState) : List (List NnfTok × ℕ) :=
  let leaves := branchWeightedPass^[stT.nCur - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  let keyed := leaves.map fun q =>
    let rt := renameNnfToks q.vars q.toks
    (toksKey rt, rt)
  let sorted := radixSortLSB bKey keyed
  dedupSorted sorted

/-- Final stage of `talSharpSAT`: branch surviving nodes down to `m` variables, rename to `Fin m`,
sort by `radixSortLSB bKey`, deduplicate multiplicities, count unique formulas on `{0, 1} ^ m`,
and add accumulated bad-branch models. -/
@[expose]
def talFinalStage (m bKey : ℕ) (stT : RoundState) : ℕ :=
  let uniq := talFinalUniq m bKey stT
  let finalSat := bruteForceWeighted m (uniq.map fun p => ⟨List.range m, p.1, p.2⟩)
  stT.bad + finalSat

/-- Input bundle for `talFinalStage`. -/
structure FinalIn where
  /-- Surviving variable target `m`. -/
  m : ℕ
  /-- Radix-sort bit-key width `bKey`. -/
  bKey : ℕ
  /-- Round state after shrinkage rounds. -/
  state : RoundState
  deriving DecidableEq

/-- Binary-tape encoding of `FinalIn` (unary `m`/`bKey`, `encRoundState` `state`). -/
enc_structure encFinalIn : FinalIn where
  m : encUnary,
  bKey : encUnary,
  state : encRoundState

/-- Initial round state built from a De Morgan formula `x`. -/
@[expose]
def talInitState (x : Σ n, Formula signature n) : RoundState :=
  let initToks := simplifyNnfToks (formulaTokensToNnf x.2.tokens)
  ⟨⟨x.1, buildMinNnfTable (2 * talK x.1) (x.1 + 64)⟩,
    x.1, leafCountToks initToks, [⟨List.range x.1, initToks⟩], 0⟩

/-- Deterministic subexponential-savings exact `#FormulaSAT` algorithm on
`(Σ n, Formula signature n)`. Returns `0` when the guarded subcubic leaf-size promise checked by
`talGuardBool q x` (`17 ≤ q ∧ x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)`) fails; runs direct
brute-force for `n < N₀`; otherwise executes `Nat.log 2 (n + 4)` iterations of `shrinkRound`
followed by `talFinalStage`. -/
@[expose]
def talSharpSAT (q C_nat N₀ : ℕ) (x : Σ n, Formula signature n) : ℕ :=
  if !(talGuardBool q x) then 0
  else
    let n := x.1
    let initToks := simplifyNnfToks (formulaTokensToNnf x.2.tokens)
    if n < N₀ then
      bruteForceWeighted n [⟨List.range n, initToks, 1⟩]
    else
      let st0 := talInitState x
      let stT := (shrinkRound q C_nat)^[Nat.log 2 (n + 4)] st0
      let m := talM q n
      let bKey := (2 * (st0.lCur + 64) + 1) * (2 * (n.size + 11) + 1) + 2
      talFinalStage m bKey stT

/-! ### Concrete guard-boundary and executability checks -/

private example : talGuardBool 16 ⟨1, .input 0⟩ = false := by decide
private example : talGuardBool 17 ⟨1, .input 0⟩ = true := by decide
private example : formulaTokensToNnf (Formula.input (0 : Fin 1)).tokens = [⟨1, 0⟩] := rfl
private example : talSharpSAT 16 1 10 ⟨1, .input 0⟩ = 0 := by decide
private example : talSharpSAT 17 1 10 ⟨1, .input 0⟩ = 1 := by decide

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
