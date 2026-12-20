/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Schoening
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Probabilistic.ExponentialIterate
public import CslibFrontier.Algorithms.WordRAM.Schoening.TrialCount
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PPT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Schöning's `k`-SAT algorithm on fair-coin multitape Turing machines

`Cslib.Complexity.Schoening` proves the `((k - 1) / k) ^ (k - 3) (k / (2 (k - 1))) ^ n / (3 n + 1)`
single-trial success bound for Schöning's local search under exact uniform clause-literal sampling,
and `Cslib.Algorithms.WordRAM.Schoening` realizes the amplified algorithm on the randomized word
RAM [Schoening1999].

A strict fair-coin multitape Turing machine (`Turing.MultiTapePTM`) implements literal selection
by reducing `w` fair bits modulo the clause length `m ≤ k` (`Cslib.ProbComp.sampleModNat w m`).
Every residue `i < m` has at least `⌊2 ^ w / m⌋` preimages, so each transition dominates
`(1 - k / 2 ^ w)` times the ideal uniform transition. At `w = 2 n + k + 3`, the `3 n`-step
probability factor `(1 - k / 2 ^ w) ^ (3 n)` is at least `1 / 2`. For fixed `k` this costs
`O(n)` fair bits per step and `O(n ^ 2)` per trial. There are no rejection loops.

The binary countdown allows up to `2 * schoeningTrials k φ.numVars c` independent trials.
Each iteration runs a fresh trial until the first success, after which it keeps the successful
result. The compiler `Cslib.Probability.IsPPTOn.exists_multiTapePTM_repeatAnyBool_binary` gives one
finite-control fair-coin `MultiTapePTM` on `encCNF` that:

* halts on every branch within `O(((2 (k - 1)) / k) ^ n * (L + 1) ^ E)` steps
  (`n = φ.numVars`, `L = (encCNF φ).length`),
* uses polynomial workspace `O((L + 1) ^ E)` (`machine.toNTM.RunsInSpace`),
* has zero false positives (`PMF.pure [false]` whenever `φ ∉ KSAT k`),
* accepts every `φ ∈ KSAT k` with probability at least `1 - exp (-c)` (and at least `2 / 3` at
  `c = 2`, yielding `DecidesWithBoundedErrorInTime encCNF (KSAT k) T`).

## Main definitions

* `Cslib.Complexity.Schoening.fairFlipStep`, `Cslib.Complexity.Schoening.fairWalk`,
  `Cslib.Complexity.Schoening.fairTrial`: fair-coin Schöning walk and trial via `sampleModNat`.
* `Cslib.Complexity.Schoening.schoeningTrialProg`: strict PPT single-trial program on `CNF ℕ`.

## Main results

* `Cslib.Complexity.Schoening.half_mul_succeedProb_trial_le_fairTrial`: if every clause has length
  at most `k`, using `w = 2 |V| + k + 3` fair bits per step preserves at least half of the ideal
  single-trial success probability.
* `Cslib.Complexity.Schoening.isPPTOn_schoeningTrialProg`: the single-trial program on `encCNF` is
  strict PPT.
* `Cslib.Complexity.Schoening.computableInPolyTime_two_mul_schoeningTrials`: the binary trial count
  `2 * schoeningTrials k φ.numVars c` is computable in polynomial time into `encNat`.
* `Cslib.Complexity.Schoening.exists_multiTapePTM_KSAT`: every branch halts within the stated
  exponential bound with polynomial input overhead, uses polynomial workspace, and rejects
  outside `KSAT k` with probability one. On `KSAT k` it accepts with probability at least
  `1 - exp (-c)`.
* `Cslib.Complexity.Schoening.exists_decidesWithBoundedErrorInTime_KSAT`,
  `Cslib.Complexity.Schoening.exists_decidesWithBoundedErrorInTime_ThreeSAT`: bounded-error
  multitape `k`-SAT and `3`-SAT deciders with exponential bases `2 (k - 1) / k` and `4 / 3`,
  respectively, both with polynomial encoded-input overhead.

## References

* [U. Schöning, *A probabilistic algorithm for k-SAT and constraint satisfaction
  problems*][Schoening1999]
-/

public section

namespace Cslib.Complexity.Schoening

open scoped ENNReal
open Cslib.BitString Cslib.Logic.PL Cslib.Probability Cslib.Algorithms.WordRAM.Schoening
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Fair-coin domination of the ideal Schöning walk -/

section FairWalk

variable {V : Type*} [DecidableEq V]

/-- Flip the variable at index `r ← sampleModNat w c.length` of `c` (leaving `σ` unchanged if `c`
is empty). -/
noncomputable def fairFlipStep (w : ℕ) (c : Clause V) (σ : V → Bool) : PMF (V → Bool) :=
  if h : c.length = 0 then PMF.pure σ else
    (ProbComp.eval (ProbComp.sampleModNat w c.length)).map fun r =>
      flipOn {(c.get ⟨r % c.length, Nat.mod_lt r (Nat.pos_of_ne_zero h)⟩).1} σ

/-- `t` steps of the fair-coin Schöning walk with bit width `w` per step. -/
noncomputable def fairWalk (w : ℕ) (φ : CNF V) : ℕ → (V → Bool) → PMF (V → Bool)
  | 0, σ => PMF.pure σ
  | t + 1, σ =>
    match firstUnsat φ σ with
    | none => PMF.pure σ
    | some c => (fairFlipStep w c σ).bind (fairWalk w φ t)

/-- One trial of the fair-coin Schöning walk: uniform initial assignment followed by `3 |V|` steps
of `fairWalk w`. -/
noncomputable def fairTrial [Fintype V] (w : ℕ) (φ : CNF V) : PMF (V → Bool) :=
  (PMF.uniformOfFintype (V → Bool)).bind (fairWalk w φ (3 * Fintype.card V))

/-- Pointwise domination of one transition when `c.length ≤ k`. -/
theorem le_fairFlipStep_toReal {w k : ℕ} {c : Clause V} (hclen : c.length ≤ k)
    (σ τ : V → Bool) :
    (1 - (k : ℝ) / (2 : ℝ) ^ w) * (flipStep c σ τ).toReal ≤ (fairFlipStep w c σ τ).toReal := by
  classical
  by_cases hc0 : c.length = 0
  · simp only [flipStep, fairFlipStep, hc0, ↓reduceDIte]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (sub_le_self _ (by positivity))
  · have : NeZero c.length := ⟨hc0⟩
    let g (i : Fin c.length) := flipOn {(c.get i).1} σ
    let p := ProbComp.eval (ProbComp.sampleModNat w c.length)
    have hsum : (∑ i : Fin c.length, if τ = g i then p i.val else 0) ≤ fairFlipStep w c σ τ := by
      simp only [fairFlipStep, hc0, ↓reduceDIte, PMF.map_apply]
      refine le_trans ?_ (sum_le_tsum (Finset.range c.length))
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum fun i _ => by simp [g, p, Nat.mod_eq_of_lt i.isLt]
    ennreal_to_real at hsum
    simp only [flipStep, hc0, ↓reduceDIte, Cslib.Probability.PMF.map_apply_toReal,
      PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hsum
    split_ifs
    · exact (mul_le_mul_of_nonneg_right (by gcongr : _ ≤ 1 - (c.length : ℝ) / 2 ^ w)
        (by positivity)).trans (ProbComp.le_eval_sampleModNat_toReal i.isLt)
    · simp

/-- Pointwise domination across `t` steps of the walk. -/
theorem le_fairWalk_toReal [Finite V] {w k : ℕ} {φ : CNF V} (hlen : ∀ c ∈ φ, c.length ≤ k)
    (hkw : (k : ℝ) ≤ (2 : ℝ) ^ w) (t : ℕ) (σ τ : V → Bool) :
    (1 - (k : ℝ) / (2 : ℝ) ^ w) ^ t * (walk φ t σ τ).toReal ≤ (fairWalk w φ t σ τ).toReal := by
  cases nonempty_fintype V
  have hα0 : 0 ≤ 1 - (k : ℝ) / (2 : ℝ) ^ w :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hkw)
  induction t generalizing σ with
  | zero => simp [walk, fairWalk]
  | succ t ih =>
    simp only [walk, fairWalk]
    cases hfind : firstUnsat φ σ with
    | none =>
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        (pow_le_one₀ hα0 (sub_le_self _ (by positivity)))
    | some c =>
      rw [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
        pow_succ', Finset.mul_sum]
      refine Finset.sum_le_sum fun σ' _ => ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul (le_fairFlipStep_toReal (hlen c (List.mem_of_find?_eq_some hfind)) σ σ')
        (ih σ') (by positivity) (by positivity)

private theorem half_le_bernoulli_factor (n k : ℕ) :
    (1 / 2 : ℝ) ≤ (1 - (k : ℝ) / (2 : ℝ) ^ (2 * n + k + 3)) ^ (3 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · set δ : ℝ := (k : ℝ) / (2 : ℝ) ^ (2 * n + k + 3)
    have hprod_le : (3 * n) * k ≤ 2 ^ (2 * n + k + 2) := by nat_log
    have hprod_half : (3 * n : ℝ) * δ ≤ 1 / 2 := by
      rw [show δ = (k : ℝ) / (2 * (2 : ℝ) ^ (2 * n + k + 2)) by simp [δ, pow_succ'],
        mul_div_assoc', div_le_iff₀ (by positivity)]
      cast_linarith [hprod_le]
    rw [sub_eq_add_neg]
    cast_nlinarith [one_add_mul_le_pow (a := -δ) (by cast_nlinarith) (3 * n)]

/-- **Fair-coin Schöning trial domination.** If every clause has length at most `k`, using
`w = 2 |V| + k + 3` fair bits per step preserves at least half of the ideal single-trial success
probability. -/
theorem half_mul_succeedProb_trial_le_fairTrial [Fintype V] {k : ℕ} {φ : CNF V}
    (hlen : ∀ c ∈ φ, c.length ≤ k) :
    (1 / 2 : ℝ) * succeedProb φ (trial φ) ≤
      succeedProb φ (fairTrial (2 * Fintype.card V + k + 3) φ) := by
  set n := Fintype.card V
  set w := 2 * n + k + 3
  have hkw : (k : ℝ) ≤ (2 : ℝ) ^ w := by
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (mul_le_mul_of_nonneg_right (half_le_bernoulli_factor n k)
    (succeedProb_nonneg φ _)).trans ?_
  simp only [trial, fairTrial, succeedProb, Cslib.Probability.PMF.toOuterMeasure_bind_toReal,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← mul_left_comm, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
  gcongr with τ
  split_ifs
  · exact le_fairWalk_toReal hlen hkw (3 * n) σ τ
  · simp

end FairWalk

/-! ### Strict PPT single-trial realization on `CNF ℕ` (`encCNF`) -/

section TrialProgram

/-- Boolean guard checking that every clause of `φ` is nonempty and has length at most `k`. -/
def guardKSAT (k : ℕ) (φ : CNF ℕ) : Bool :=
  φ.all fun c => !c.isEmpty && decide (c.length ≤ k)

/-- Read an assignment `ℕ → Bool` from a bit list by index (`false` out of bounds). -/
def bitsAssign (bits : List Bool) (v : ℕ) : Bool :=
  bits.getD v false

/-- Flip bit `v` of `bits`, preserving `bits.length`. -/
def flipBitAt (bits : List Bool) (v : ℕ) : List Bool :=
  (List.range bits.length).map fun i =>
    if i == v then !(bits.getD i false) else bits.getD i false

@[simp]
theorem length_flipBitAt (bits : List Bool) (v : ℕ) :
    (flipBitAt bits v).length = bits.length := by
  simp only [flipBitAt, List.length_map, List.length_range]

/-- First unsatisfied clause of `ψ` under `bitsAssign bits`, returning `[]` when none exists. -/
def firstUnsatClauseBits (ψ : CNF ℕ) (bits : List Bool) : Clause ℕ :=
  (ψ.filter fun c => !Clause.eval (bitsAssign bits) c).headD []

/-- One fair-coin walk step on a densely relabeled formula `ψ` with bit width `w`. -/
noncomputable def walkStepBits (ψ : CNF ℕ) (w : ℕ) (bits : List Bool) : ProbComp (List Bool) :=
  let c := firstUnsatClauseBits ψ bits
  if c.isEmpty then
    pure bits
  else do
    let r ← ProbComp.sampleModNat w c.length
    let idx := min c.length r
    let v := (c.getD idx (0, false)).1
    pure (flipBitAt bits v)

/-- Unchecked body of one Schöning trial on `φ : CNF ℕ`: densely relabel `φ`, sample `n = φ.numVars`
fair bits, run `3 n` steps of `walkStepBits` with width `2 n + k + 3`, and evaluate `ψ`. -/
noncomputable def schoeningBodyProg (k : ℕ) (φ : CNF ℕ) : ProbComp Bool := do
  let ψ := φ.denseRelabel
  let n := φ.numVars
  let w := 2 * n + k + 3
  let bits₀ ← BitString.sampleList n
  let bitsFinal ← OracleComp.iterate (3 * n) (walkStepBits ψ w) bits₀
  pure (CNF.eval (bitsAssign bitsFinal) ψ)

/-- **Certified single-trial Schöning program on `CNF ℕ`.** Rejects immediately with `false` if any
clause of `φ` is empty or longer than `k`; otherwise runs `schoeningBodyProg k φ`. -/
noncomputable def schoeningTrialProg (k : ℕ) (φ : CNF ℕ) : ProbComp Bool :=
  if guardKSAT k φ then schoeningBodyProg k φ else pure false

@[local fun_prop]
private theorem computableInPolyTime_firstUnsatClauseBits :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => firstUnsatClauseBits p.1 p.2)
      (encProd (encCNFOver encUnary) encBits) (encClause encUnary) := by
  polytime [firstUnsatClauseBits, bitsAssign]

private theorem computableInPolyTime_flipBitAt :
    ComputableInPolyTime (fun p : List Bool × ℕ => flipBitAt p.1 p.2)
      (encProd encBits encUnary) encBits := by
  unfold flipBitAt
  exact ComputableInPolyTime.listToBits.comp (by polytime)

private theorem isPPTOn_walkStepBits :
    IsPPTOn (encProd (encProd (encCNFOver encUnary) encUnary) encBits) encBits
      (fun p : (CNF ℕ × ℕ) × List Bool => walkStepBits p.1.1 p.1.2 p.2) := by
  refine IsPPTOn.cond (by polytime) (by ppt) ?_
  simp only [bind_pure_comp]
  refine IsPPTOn.map_with (left := encNat) ?_ ?_
  · exact isPPTOn_sampleModNat (by polytime)
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  · exact computableInPolyTime_flipBitAt.comp <| ComputableInPolyTime.prod (by polytime)
      (ComputableInPolyTime.listGetDWithInput (by polytime)
        (ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)) (0, false)).fst'

private theorem length_eq_of_mem_support_walkStepBits {ψ : CNF ℕ} {w : ℕ} {bits next : List Bool}
    (hnext : next ∈ (ProbComp.eval (walkStepBits ψ w bits)).support) :
    next.length = bits.length := by
  dsimp only [walkStepBits] at hnext
  split_ifs at hnext
  · simp_all
  · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hnext
    obtain ⟨_, _, rfl⟩ := hnext
    exact length_flipBitAt bits _

private theorem isPPTOn_walkLoopPair (k : ℕ) :
    IsPPTOn (encProd encCNF encBits) encBits
      (fun p : CNF ℕ × List Bool =>
        OracleComp.iterate (3 * p.1.numVars)
          (walkStepBits p.1.denseRelabel (2 * p.1.numVars + k + 3)) p.2) := by
  have := CNF.computableInPolyTime_denseRelabel_unary encNat
  refine IsPPTOn.iterateWith_of_bounded_growth (by polytime) (by polytime)
    (isPPTOn_walkStepBits.preprocess
      (prepare := fun q : (CNF ℕ × List Bool) × List Bool =>
        ((q.1.1.denseRelabel, 2 * q.1.1.numVars + k + 3), q.2)) (by polytime))
    (growth := fun _ => 0) (PolyBounded.const 0) fun _ _ _ hnext => by
      simp only [encBits_apply, Nat.add_zero, length_eq_of_mem_support_walkStepBits hnext, le_rfl]

/-- **Strict PPT certificate for one Schöning trial on `CNF ℕ` (`encCNF`).** -/
theorem isPPTOn_schoeningTrialProg (k : ℕ) :
    IsPPTOn encCNF encBool (schoeningTrialProg k) := by
  have := isPPTOn_walkLoopPair k
  have := CNF.computableInPolyTime_denseRelabel_unary encNat
  have : ComputableInPolyTime
      (fun q : CNF ℕ × List Bool => CNF.eval (bitsAssign q.2) q.1.denseRelabel)
      (encProd encCNF encBits) encBool :=
    CNF.computableInPolyTime_eval (by polytime) (by polytime [bitsAssign])
  ppt [schoeningTrialProg, schoeningBodyProg, guardKSAT]

/-! ### Connecting `schoeningTrialProg` to `fairTrial` on `CNF (Fin φ.numVars)` -/

private def toFinClause {n : ℕ} (c : Clause ℕ) (hc : ∀ l ∈ c, l.1 < n) : Clause (Fin n) :=
  c.attach.map fun ⟨l, hl⟩ => (⟨l.1, hc l hl⟩, l.2)

private def toFinCNF {n : ℕ} (ψ : CNF ℕ) (hvars : ∀ v ∈ ψ.vars, v < n) : CNF (Fin n) :=
  ψ.attach.map fun ⟨c, hc⟩ =>
    toFinClause c fun l hl => hvars l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)

private theorem eval_toFinClause {n : ℕ} (c : Clause ℕ) (hc : ∀ l ∈ c, l.1 < n)
    (σ : Fin n → Bool) :
    Clause.eval σ (toFinClause c hc) = Clause.eval (bitsAssign (List.ofFn σ)) c :=
  Bool.eq_iff_iff.mpr <| by
    simp only [Clause.eval_eq_true_iff, toFinClause, List.mem_map, List.mem_attach, true_and,
      Subtype.exists]
    exact ⟨fun ⟨_, ⟨l, hl, rfl⟩, h⟩ => ⟨l, hl, by simpa [bitsAssign, hc l hl] using h⟩,
      fun ⟨l, hl, h⟩ => ⟨_, ⟨l, hl, rfl⟩, by simpa [bitsAssign, hc l hl] using h⟩⟩

private theorem eval_toFinCNF {n : ℕ} (ψ : CNF ℕ) (hvars : ∀ v ∈ ψ.vars, v < n)
    (σ : Fin n → Bool) :
    CNF.eval σ (toFinCNF ψ hvars) = CNF.eval (bitsAssign (List.ofFn σ)) ψ :=
  Bool.eq_iff_iff.mpr <| by
    simp [CNF.eval_eq_true_iff, toFinCNF, eval_toFinClause]

private theorem satisfiable_toFinCNF {n : ℕ} (ψ : CNF ℕ) (hvars : ∀ v ∈ ψ.vars, v < n) :
    (toFinCNF ψ hvars).Satisfiable ↔ ψ.Satisfiable :=
  ⟨fun ⟨σ, hσ⟩ => ⟨bitsAssign (List.ofFn σ), by rwa [← eval_toFinCNF ψ hvars σ]⟩,
   fun ⟨τ, hτ⟩ => ⟨fun i => τ i.val, by
     rw [eval_toFinCNF]
     exact (CNF.eval_congr fun v hv => by simp [bitsAssign, hvars v hv]).trans hτ⟩⟩

private theorem flipBitAt_ofFn {n : ℕ} (σ : Fin n → Bool) {v : ℕ} (hv : v < n) :
    flipBitAt (List.ofFn σ) v = List.ofFn (flipOn {⟨v, hv⟩} σ) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < n := by simpa using h₂
  simp only [flipBitAt, List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some,
    flipOn, Finset.mem_singleton, Fin.ext_iff]
  by_cases hiv : i = v <;> simp [hiv]

private theorem eval_walkStepBits_ofFn {n : ℕ} (ψ : CNF ℕ) (hvars : ∀ v ∈ ψ.vars, v < n)
    (hne : ∀ c ∈ ψ, c ≠ []) (w : ℕ) (σ : Fin n → Bool) :
    ProbComp.eval (walkStepBits ψ w (List.ofFn σ)) =
      (match firstUnsat (toFinCNF ψ hvars) σ with
        | none => PMF.pure σ
        | some c => fairFlipStep w c σ).map List.ofFn := by
  let p (c : Clause ℕ) : Bool := !Clause.eval (bitsAssign (List.ofFn σ)) c
  have hfind_eq : firstUnsat (toFinCNF ψ hvars) σ =
      (ψ.attach.find? fun x => p x.val).map fun x =>
        toFinClause x.val fun l hl =>
          hvars l.1 (CNF.mem_vars.mpr ⟨x.val, x.property, l.2, hl⟩) := by
    simp only [firstUnsat, toFinCNF, List.find?_map, Function.comp_def, eval_toFinClause, p]
  have hhead : firstUnsatClauseBits ψ (List.ofFn σ) =
      ((ψ.attach.find? fun x => p x.val).map Subtype.val).getD [] := by
    rw [firstUnsatClauseBits, List.headD_eq_head?_getD, List.head?_filter]
    conv_lhs => rw [← List.attach_map_subtype_val ψ, List.find?_map]
    rfl
  rw [hfind_eq]
  rcases hfa : ψ.attach.find? fun x => p x.val with _ | ⟨c, hc_mem⟩
  · simp [walkStepBits, hhead, hfa]
  · have hc_pos : 0 < c.length := List.length_pos_iff.mpr (hne c hc_mem)
    let hc_vars : ∀ l ∈ c, l.1 < n := fun l hl => hvars l.1 (CNF.mem_vars.mpr ⟨c, hc_mem, l.2, hl⟩)
    have hfin_len : (toFinClause c hc_vars).length = c.length := by simp [toFinClause]
    simp only [walkStepBits, hhead, hfa, Option.map_some, Option.getD_some,
      List.isEmpty_eq_false_iff.mpr (hne c hc_mem), Bool.false_eq_true, ↓reduceIte, fairFlipStep,
      show (toFinClause c hc_vars).length ≠ 0 from hfin_len ▸ hc_pos.ne', ↓reduceDIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp]
    rw [PMF.map]
    simp only [hfin_len]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hr_lt : r < c.length := ProbComp.lt_of_mem_support_sampleModNat hc_pos hr
    simp only [Nat.min_eq_right hr_lt.le, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hr_lt, Option.getD_some,
      flipBitAt_ofFn σ (hc_vars c[r] (List.getElem_mem hr_lt)),
      Function.comp_apply, toFinClause, List.get_eq_getElem, List.getElem_map, List.getElem_attach,
      Nat.mod_eq_of_lt hr_lt]

private theorem eval_iterate_walkStepBits_ofFn {n : ℕ} (ψ : CNF ℕ) (hvars : ∀ v ∈ ψ.vars, v < n)
    (hne : ∀ c ∈ ψ, c ≠ []) (w t : ℕ) (σ : Fin n → Bool) :
    ProbComp.eval (OracleComp.iterate t (walkStepBits ψ w) (List.ofFn σ)) =
      (fairWalk w (toFinCNF ψ hvars) t σ).map List.ofFn := by
  induction t generalizing σ with
  | zero => simp [fairWalk]
  | succ t ih =>
    rw [OracleComp.iterate_succ_bind, ProbComp.eval_bind,
      eval_walkStepBits_ofFn ψ hvars hne w σ, PMF.bind_map]
    simp only [fairWalk]
    cases hfu : firstUnsat (toFinCNF ψ hvars) σ with
    | none => cases t <;> simp [ih, fairWalk, hfu]
    | some c =>
      exact (PMF.map_bind ..).symm ▸
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun σ' _ => ih σ'

private theorem eval_schoeningBodyProg_eq_map_fairTrial (k : ℕ) (φ : CNF ℕ)
    (hne : ∀ c ∈ φ.denseRelabel, c ≠ []) :
    let n := φ.numVars
    let w := 2 * n + k + 3
    let ψFin := toFinCNF φ.denseRelabel (fun _ hv => CNF.mem_vars_denseRelabel_lt φ hv)
    ProbComp.eval (schoeningBodyProg k φ) =
      (fairTrial w ψFin).map (fun σ => CNF.eval σ ψFin) := by
  intro n w ψFin
  simp only [schoeningBodyProg, fairTrial, ProbComp.eval_bind, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_map, Fintype.card_fin, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
  rw [Function.comp_apply, eval_iterate_walkStepBits_ofFn _ _ hne w (3 * n) σ, PMF.bind_map,
    PMF.map]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun τ _ => by
    simp [ψFin, eval_toFinCNF]

/-- **Zero false positives for `schoeningTrialProg`.** If `φ ∉ KSAT k`, one trial returns `true`
with probability `0`. -/
theorem eval_schoeningTrialProg_true_eq_zero_of_not_mem_KSAT {k : ℕ} {φ : CNF ℕ}
    (hnot : φ ∉ KSAT k) :
    ProbComp.eval (schoeningTrialProg k φ) true = 0 := by
  dsimp only [schoeningTrialProg]
  split_ifs with hg
  · simp only [guardKSAT, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    by_contra hpos
    have hmem : true ∈ (ProbComp.eval (schoeningBodyProg k φ)).support :=
      (PMF.mem_support_iff _ _).mpr hpos
    simp only [schoeningBodyProg, ProbComp.eval_bind, PMF.mem_support_bind_iff,
      ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, bitsF, _, hev⟩ := hmem
    exact hnot ⟨fun c hc => (hg c hc).2,
      (CNF.satisfiable_denseRelabel φ).mp ⟨bitsAssign bitsF, hev.symm⟩⟩
  · simp

/-- **Single-trial success lower bound on `KSAT k`.** For `k ≥ 3` and `φ ∈ KSAT k`, one execution
of `schoeningTrialProg k φ` returns `true` with probability at least half of Schöning's bound. -/
theorem succeedProb_le_schoeningTrialProg {k : ℕ} (hk : 3 ≤ k) {φ : CNF ℕ} (hφ : φ ∈ KSAT k) :
    (1 / 2 : ℝ) * ((((k : ℝ) - 1) / k) ^ (k - 3) *
        ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ φ.numVars / (3 * φ.numVars + 1)) ≤
      (ProbComp.eval (schoeningTrialProg k φ) true).toReal := by
  obtain ⟨hlen, hsat⟩ := hφ
  have ne_nil : ∀ (ψ : CNF ℕ), ψ.Satisfiable → ∀ c ∈ ψ, c ≠ [] :=
    fun _ ⟨σ, hσ⟩ c hc hnil => by simpa [hnil] using (CNF.eval_eq_true_iff σ _).mp hσ c hc
  have hg : guardKSAT k φ = true := by
    simpa [guardKSAT] using fun c hc => ⟨ne_nil φ hsat c hc, hlen c hc⟩
  let ψFin := toFinCNF φ.denseRelabel (fun _ hv => CNF.mem_vars_denseRelabel_lt φ hv)
  have hsat_dense := (CNF.satisfiable_denseRelabel φ).mpr hsat
  have hlen_fin : ∀ c ∈ ψFin, c.length ≤ k := by
    simpa [ψFin, toFinCNF, toFinClause] using (CNF.all_length_le_denseRelabel φ).mpr hlen
  rw [schoeningTrialProg, ite_eq_left hg,
    eval_schoeningBodyProg_eq_map_fairTrial k φ (ne_nil φ.denseRelabel hsat_dense)]
  refine le_trans (mul_le_mul_of_nonneg_left (by
      simpa using
        trial_success_of_length_le hk ((satisfiable_toFinCNF _ _).mpr hsat_dense) hlen_fin)
    (by positivity)) <| le_of_le_of_eq
      (by simpa using half_mul_succeedProb_trial_le_fairTrial hlen_fin) ?_
  rw [succeedProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

end TrialProgram

/-! ### Polynomial-time binary trial count and multitape Schöning decider -/

section MachineDecider

/-- **Polynomial-time binary trial count.** For fixed `k ≥ 3` and confidence `c : ℕ`, computing
`2 * schoeningTrials k φ.numVars c` from `encCNF φ` into binary (`encNat`) runs in polynomial
time. -/
theorem computableInPolyTime_two_mul_schoeningTrials {k : ℕ} (hk : 3 ≤ k) (c : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ => 2 * schoeningTrials k φ.numVars c) encCNF encNat := by
  simp_rw [schoeningTrials_eq hk]
  polytime

private theorem schoening_clock_le {k : ℕ} (hk : 3 ≤ k) (c C₀ E₀ : ℕ) (φ : CNF ℕ) :
    (C₀ * ((2 * schoeningTrials k φ.numVars c + 1) * ((encCNF φ).length + 1) ^ E₀) : ℝ) ≤
      ((C₀ * (18 * c + 1) : ℕ) : ℝ) *
        (((2 * ((k : ℝ) - 1)) / k) ^ φ.numVars *
          ((encCNF φ).length + 1 : ℝ) ^ (E₀ + 1)) := by
  set n := φ.numVars
  set L := (encCNF φ).length
  set base := (2 * ((k : ℝ) - 1)) / k
  have hr1 : 1 ≤ base := (le_div_iff₀ (by cast_linarith [hk])).mpr (by cast_linarith [hk])
  have h1_le : (1 : ℝ) ≤ base ^ n * (L + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (by cast_linarith)
  have h9 : (9 * (n : ℝ) + 4) * base ^ n * c ≤ 9 * ((L : ℝ) + 1) * base ^ n * c := by
    have : (0 : ℝ) ≤ base ^ n := pow_nonneg (zero_le_one.trans hr1) _
    gcongr
    cast_linarith [φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)]
  push_cast
  rw [pow_succ']
  nlinarith [schoeningTrials_le hk n c, show (0 : ℝ) ≤ (C₀ : ℝ) * ((L : ℝ) + 1) ^ E₀ by positivity]

private theorem schoening_soundness_le {k c : ℕ} (hk : 3 ≤ k) {φ : CNF ℕ} (hφ : φ ∈ KSAT k) :
    1 - Real.exp (-(c : ℝ)) ≤
      ((ProbComp.eval (OracleComp.iterate (2 * schoeningTrials k φ.numVars c)
        (repeatAnyStep (schoeningTrialProg k φ)) false)).map encBool [true]).toReal := by
  let μ := ProbComp.eval (OracleComp.iterate (2 * schoeningTrials k φ.numVars c)
    (repeatAnyStep (schoeningTrialProg k φ)) false)
  rw [show (μ.map encBool) [true] = μ true by simp [PMF.map_apply, encBool_apply],
    Cslib.Probability.PMF.toReal_true_eq_one_sub, eval_iterate_repeatAnyStep_false_toReal]
  set p := (ProbComp.eval (schoeningTrialProg k φ) true).toReal
  set n := φ.numVars
  set P₀ := (((k : ℝ) - 1) / k) ^ (k - 3) * ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ n / (3 * n + 1)
  have hk0 : (0 : ℝ) < k := by cast_linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hP₀pos : 0 < P₀ := by positivity
  have hinv : (3 * n + 1 : ℝ) * (2 * ((k : ℝ) - 1) / k) ^ n *
      ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 3) = P₀⁻¹ := by
    simp only [P₀, inv_div, div_pow]
    field_simp
  refine sub_le_sub_left
    (Real.one_sub_pow_le_exp (Cslib.Probability.PMF.toReal_apply_le_one _ _) ?_) 1
  rw [schoeningTrials, hinv]
  push_cast
  calc (c : ℝ) = 2 * (P₀⁻¹ * c) * ((1 / 2 : ℝ) * P₀) := by field_simp
    _ ≤ 2 * (⌈P₀⁻¹⌉₊ * c) * p := by
      gcongr
      · exact Nat.le_ceil _
      · exact succeedProb_le_schoeningTrialProg hk hφ

/-- **Schöning's `k`-SAT algorithm on a fair-coin multitape Turing machine.** For every `k ≥ 3`
and confidence parameter `c : ℕ`, there exist a finite-control fair-coin `MultiTapePTM`, a clock
`T : CNF ℕ → ℕ`, and polynomial constants `C E : ℕ` such that for every `φ : CNF ℕ`
(`n = φ.numVars`, `L = (encCNF φ).length`):

1. **Deterministic worst-case halting:** every branch halts within `T φ` steps
   (`machine.toNTM.RunsInTime (encCNF φ) (T φ)`),
2. **Exponential running time with polynomial encoded-input overhead:**
   `(T φ : ℝ) ≤ C * (((2 * (k - 1)) / k) ^ n * (L + 1) ^ E)`,
3. **Polynomial workspace:** `machine.toNTM.RunsInSpace (encCNF φ) (C * (L + 1) ^ E)`,
4. **Zero false positives:** if `φ ∉ KSAT k`, `ProbComp.eval (machine.runClosed (T φ) (encCNF φ)) =
   PMF.pure [false]`,
5. **Amplified soundness:** if `φ ∈ KSAT k`, the acceptance probability `[true]` is at least
   `1 - exp (-c)`. -/
theorem exists_multiTapePTM_KSAT {k : ℕ} (hk : 3 ≤ k) (c : ℕ) :
    ∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (T : CNF ℕ → ℕ) (C E : ℕ),
      ∀ φ : CNF ℕ,
        (∀ final ∈ (ProbComp.eval
            (machine.runClosedConfigFrom (T φ) (machine.initialConfig (encCNF φ)))).support,
            final.tapes.state = none) ∧
          machine.toNTM.RunsInTime (encCNF φ) (T φ) ∧
          ((T φ : ℝ) ≤
            (C : ℝ) * (((2 * ((k : ℝ) - 1)) / k) ^ φ.numVars *
              ((encCNF φ).length + 1 : ℝ) ^ E)) ∧
          machine.toNTM.RunsInSpace (encCNF φ) (C * ((encCNF φ).length + 1) ^ E) ∧
          (φ ∉ KSAT k →
            ProbComp.eval (machine.runClosed (T φ) (encCNF φ)) = PMF.pure [false]) ∧
          (φ ∈ KSAT k →
            1 - Real.exp (-(c : ℝ)) ≤
              (ProbComp.eval (machine.runClosed (T φ) (encCNF φ)) [true]).toReal) := by
  obtain ⟨K, Control, hfin, machine, C₀, E₀, hM⟩ :=
    IsPPTOn.exists_multiTapePTM_repeatAnyBool_binary
      (isPPTOn_schoeningTrialProg k)
      (computableInPolyTime_two_mul_schoeningTrials hk c)
  refine ⟨K, Control, hfin, machine,
    fun φ => C₀ * ((2 * schoeningTrials k φ.numVars c + 1) * ((encCNF φ).length + 1) ^ E₀),
    C₀ * (18 * c + 1), E₀ + 1, fun φ => ?_⟩
  obtain ⟨hhalt, heval, hspace₀⟩ := hM φ
  refine ⟨hhalt, machine.runsInTime_toNTM_iff.mpr hhalt,
    by simpa using schoening_clock_le hk c C₀ E₀ φ,
    fun p => (hspace₀ p).trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))),
    fun hnot => by rw [heval, eval_iterate_repeatAnyStep_eq_pure_false _ _
      (eval_schoeningTrialProg_true_eq_zero_of_not_mem_KSAT hnot), PMF.pure_map, encBool_apply],
    fun hmem => heval ▸ schoening_soundness_le hk hmem⟩

/-- **Bounded-error multitape `k`-SAT decider (`DecidesWithBoundedErrorInTime`).** Specializing
`exists_multiTapePTM_KSAT` to confidence `c = 2` (`exp (-2) ≤ 1 / 3`) yields a fair-coin
`MultiTapePTM` deciding `KSAT k` (`k ≥ 3`) with bounded error, zero false positives, polynomial
workspace, and `O(((2 (k - 1)) / k) ^ n * (L + 1) ^ E)` worst-case halting time. -/
theorem exists_decidesWithBoundedErrorInTime_KSAT {k : ℕ} (hk : 3 ≤ k) :
    ∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (T : CNF ℕ → ℕ) (C E : ℕ),
      machine.DecidesWithBoundedErrorInTime encCNF (KSAT k) T ∧
      (∀ φ : CNF ℕ,
        ((T φ : ℝ) ≤
          (C : ℝ) * (((2 * ((k : ℝ) - 1)) / k) ^ φ.numVars *
            ((encCNF φ).length + 1 : ℝ) ^ E)) ∧
        machine.toNTM.RunsInSpace (encCNF φ) (C * ((encCNF φ).length + 1) ^ E) ∧
        (φ ∉ KSAT k →
          ProbComp.eval (machine.runClosed (T φ) (encCNF φ)) = PMF.pure [false])) := by
  obtain ⟨K, Control, hfin, machine, T, C, E, hspec⟩ := exists_multiTapePTM_KSAT hk 2
  refine ⟨K, Control, hfin, machine, T, C, E, fun φ => ?_,
    fun φ => ⟨(hspec φ).2.2.1, (hspec φ).2.2.2.1, (hspec φ).2.2.2.2.1⟩⟩
  obtain ⟨hhalt, -, -, -, hno, hyes⟩ := hspec φ
  refine ⟨hhalt, ?_⟩
  by_cases hmem : φ ∈ KSAT k
  · rw [show indicator (KSAT k) φ = true by simp [indicator, hmem]]
    ennreal_to_real
    cast_linarith [hyes hmem, Real.exp_neg_two_le_one_third]
  · rw [show indicator (KSAT k) φ = false by simp [indicator, hmem], hno hmem, PMF.pure_apply_self]
    ennreal_to_real
    norm_num

/-- Schöning's bounded-error multitape `3`-SAT decider has running time bounded by
`(4 / 3) ^ n` times a polynomial in the encoded input length. -/
theorem exists_decidesWithBoundedErrorInTime_ThreeSAT :
    ∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (T : CNF ℕ → ℕ) (C E : ℕ),
      machine.DecidesWithBoundedErrorInTime encCNF ThreeSAT T ∧
      (∀ φ : CNF ℕ,
        ((T φ : ℝ) ≤
          (C : ℝ) * ((4 / 3 : ℝ) ^ φ.numVars * ((encCNF φ).length + 1 : ℝ) ^ E)) ∧
        machine.toNTM.RunsInSpace (encCNF φ) (C * ((encCNF φ).length + 1) ^ E) ∧
        (φ ∉ ThreeSAT →
          ProbComp.eval (machine.runClosed (T φ) (encCNF φ)) = PMF.pure [false])) := by
  obtain ⟨K, Control, hfin, machine, T, C, E, hdec, hbounds⟩ :=
    exists_decidesWithBoundedErrorInTime_KSAT (le_refl 3)
  refine ⟨K, Control, hfin, machine, T, C, E, hdec, fun φ => ?_⟩
  obtain ⟨hT, hspace, hno⟩ := hbounds φ
  exact ⟨by convert hT using 4; norm_num, hspace, hno⟩

end MachineDecider

end Cslib.Complexity.Schoening
