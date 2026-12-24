/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simon's (1998) Collision-Finding Oracle and OWF-to-CRHF Separation Core

This module formalizes Simon's (1998) collision-finding oracle `(f, Coll)` ([Simon1998]) over
finite random functions `f : Fin N → Fin M_out` and proves both quantitative halves of the
separation between one-way functions (OWF) and collision-resistant hash functions (CRHF):

1. **1-Query CRHF Attack (`simon_coll_exact_prob`, `simon_coll_breaks_crhf`,
   `simon_coll_breaks_crhf_half`)**: for any deterministic `f`-oracle circuit `C : Fin D → Fin R`,
   a single call to `Coll(C)` outputs a valid collision `(x, x')` (`x ≠ x' ∧ C^f(x) = C^f(x')`)
   with exact probability `1 - |image(C^f)| / D ≥ 1 - R / D`, hence at least `1 / 2` whenever
   `2 * R ≤ D`.
2. **OWF Security Relative to `(f, Coll)` (`simon_owf_exact_secure_against_coll`,
   `simon_owf_secure_against_coll`)**: any adaptive adversary making at most `q_f` direct queries
   to `f` and `q_C` calls to `Coll` on oracle circuits of depth at most `d` recovers the exact
   challenge preimage `x*` with probability at most `(q_f + 3 * q_C * d + 1) / N`, and for a
   length-doubling random function `f : Fin N → Fin (N * N)` finds *any* preimage `f(x') = f(x*)`
   with probability at most `(q_f + 3 * q_C * d + 2) / N`.

All public probabilities are stated as `Pr[e] : ℝ` and advantages/success probabilities in `ℝ≥0`
via `Game.succProbability` / `Game.advantage`; internal `ℝ≥0∞` statistical-distance (`CloseTo`)
manipulations remain private.

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.OracleCircuit`: deterministic `d`-query oracle circuit
  `Fin domSize → Fin codSize` with oracle `f : Fin N → Fin M_out`, reusing `OracleComp.evalPure`
  and `OracleComp.queriesWith`.
* `Cslib.Crypto.BlackBoxSeparation.SimonOp`, `Cslib.Crypto.BlackBoxSeparation.SimonSpec`,
  `Cslib.Crypto.BlackBoxSeparation.simonWeight`,
  `Cslib.Crypto.BlackBoxSeparation.IsSimonQueryBounded`: Simon's combined `(f, Coll)` oracle
  interface and query budgets.
* `Cslib.Crypto.BlackBoxSeparation.simonCollComp`, `Cslib.Crypto.BlackBoxSeparation.simonOracle`:
  Simon's randomized fiber-collision oracle `Coll^f(C)` and combined oracle handler `(f, Coll)`.
* `Cslib.Crypto.BlackBoxSeparation.simonCollisionGame`,
  `Cslib.Crypto.BlackBoxSeparation.simonAvgCollisionGame`,
  `Cslib.Crypto.BlackBoxSeparation.simonCollBreaker`,
  `Cslib.Crypto.BlackBoxSeparation.simonExactInversionGameFor`,
  `Cslib.Crypto.BlackBoxSeparation.simonExactInversionGame`,
  `Cslib.Crypto.BlackBoxSeparation.simonInversionGameFor`,
  `Cslib.Crypto.BlackBoxSeparation.simonInversionGame`: collision and one-wayness experiments
  relative to `(f, Coll)`.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.simon_coll_exact_prob`,
  `Cslib.Crypto.BlackBoxSeparation.simon_coll_breaks_crhf`,
  `Cslib.Crypto.BlackBoxSeparation.simon_coll_breaks_crhf_half`,
  `Cslib.Crypto.BlackBoxSeparation.simon_coll_breaks_crhf_avg`: exact and lower-bounded 1-query
  CRHF breaks against every shrinking circuit.
* `Cslib.Crypto.BlackBoxSeparation.simonCollComp_reprogram_advantage_le`,
  `Cslib.Crypto.BlackBoxSeparation.simon_reprogram_advantage_le`: single-call and adaptive
  reprogramming advantage bounds.
* `Cslib.Crypto.BlackBoxSeparation.simon_owf_exact_secure_of_weight`,
  `Cslib.Crypto.BlackBoxSeparation.simon_owf_exact_secure_against_coll`,
  `Cslib.Crypto.BlackBoxSeparation.simon_owf_secure_of_weight`,
  `Cslib.Crypto.BlackBoxSeparation.simon_owf_secure_against_coll`,
  `Cslib.Crypto.BlackBoxSeparation.rom_owf_secure_of_simon`: adaptive OWF inversion bounds
  relative to `(f, Coll)` and plain random-oracle specialization.

## References

Citations use bibliographic metadata only (`references.bib`); paywalled proceedings text was not
locally inspected and no paper-internal numbering is claimed:

* [D. R. Simon, *Finding Collisions on a One-Way Street: Can Secure Hash Functions Be Based on
  General Assumptions?*][Simon1998], EUROCRYPT '98, LNCS 1403, 334–345.
-/

public section

namespace Cslib.Crypto.BlackBoxSeparation

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Deterministic `f`-Oracle Circuits -/

/-- A deterministic `f`-only oracle circuit (query-bounded decision tree with no gate-size or
computability restriction, querying `f` only and not `Coll`) mapping `Fin domSize` to
`Fin codSize` while making at most `depth` queries to `f : Fin N → Fin M_out` on every input. -/
structure OracleCircuit (N M_out : ℕ) where
  /-- Input domain cardinality `D > 0`. -/
  domSize : ℕ
  /-- Positivity proof ensuring `Fin domSize` is nonempty. -/
  domPos : 0 < domSize
  /-- Output codomain cardinality `R`. -/
  codSize : ℕ
  /-- Per-input `f`-query depth bound `d`. -/
  depth : ℕ
  /-- Deterministic `f`-oracle program computing the hash on each input `x : Fin domSize`. -/
  eval : Fin domSize → OracleComp (fun _ : Fin N => Fin M_out) (Fin codSize)
  /-- Query bound `≤ depth` on every input. -/
  queryBounded : ∀ x, (eval x).IsQueryBounded depth

namespace OracleCircuit

/-- Deterministic evaluation `C^f(x)` of circuit `C` against oracle `f`. -/
@[expose] def evalAt {N M_out : ℕ} (C : OracleCircuit N M_out)
    (f : Fin N → Fin M_out) (x : Fin C.domSize) : Fin C.codSize :=
  OracleComp.evalPure f (C.eval x)

/-- Set of distinct `f`-queries made by `C^f(x)`. -/
@[expose] def queriesAt {N M_out : ℕ} (C : OracleCircuit N M_out)
    (f : Fin N → Fin M_out) (x : Fin C.domSize) : Finset (Fin N) :=
  (OracleComp.queriesWith f (C.eval x)).toFinset

/-- Set of inputs `z : Fin C.domSize` on which `C^f(z)` queries `xStar`. -/
@[expose] def badSet {N M_out : ℕ} (C : OracleCircuit N M_out)
    (f : Fin N → Fin M_out) (xStar : Fin N) : Finset (Fin C.domSize) :=
  Finset.univ.filter fun z => xStar ∈ C.queriesAt f z

/-- Fiber `(C^f)⁻¹(y)` of inputs hashing to digest `y`. -/
@[expose] def fiber {N M_out : ℕ} (C : OracleCircuit N M_out)
    (f : Fin N → Fin M_out) (y : Fin C.codSize) : Finset (Fin C.domSize) :=
  Finset.univ.filter fun z => C.evalAt f z = y

/-- Reprogramming `f` solely at `xStar` leaves `C.badSet _ xStar` unchanged. -/
theorem badSet_eq_of_agree_ne {N M_out : ℕ} (C : OracleCircuit N M_out)
    {f f' : Fin N → Fin M_out} {xStar : Fin N} (hagree : ∀ z, z ≠ xStar → f z = f' z) :
    C.badSet f xStar = C.badSet f' xStar := by
  have hnot {g₁ g₂ : Fin N → Fin M_out} (hg : ∀ z, z ≠ xStar → g₂ z = g₁ z) (z : Fin C.domSize)
      (h : xStar ∉ OracleComp.queriesWith g₁ (C.eval z)) :
      xStar ∉ OracleComp.queriesWith g₂ (C.eval z) := by
    have hq := (OracleComp.interpret_id_congr g₁ g₂ (C.eval z) fun q hq =>
      hg q fun hEq => h (hEq ▸ hq)).2
    rwa [hq]
  ext z
  simp only [badSet, queriesAt, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact not_iff_not.mp ⟨hnot (fun w hw => (hagree w hw).symm) z, hnot hagree z⟩

/-- Outside `C.badSet f' xStar`, `C^f` and `C^{f'}` agree whenever `f` and `f'` agree off
`xStar`. -/
theorem evalAt_eq_of_not_mem_badSet {N M_out : ℕ} (C : OracleCircuit N M_out)
    {f f' : Fin N → Fin M_out} {xStar : Fin N} (hagree : ∀ z, z ≠ xStar → f z = f' z)
    {z : Fin C.domSize} (hz : z ∉ C.badSet f' xStar) :
    C.evalAt f z = C.evalAt f' z := by
  have hnot : xStar ∉ OracleComp.queriesWith f' (C.eval z) := by
    simpa [badSet, queriesAt] using hz
  exact (OracleComp.interpret_id_congr f' f (C.eval z) fun q hq =>
    hagree q fun hEq => hnot (hEq ▸ hq)).1

/-- Double-counting bound: summing `|Bad(f, x*)|` over all `x* : Fin N` is at most
`C.domSize * C.depth`. -/
theorem sum_card_badSet_le {N M_out : ℕ} (C : OracleCircuit N M_out) (f : Fin N → Fin M_out) :
    (∑ xStar : Fin N, (C.badSet f xStar).card) ≤ C.domSize * C.depth := by
  have hswap : (∑ xStar : Fin N, (C.badSet f xStar).card) =
      ∑ z : Fin C.domSize, (C.queriesAt f z).card := by
    simp only [badSet, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hswap]
  calc
    ∑ z : Fin C.domSize, (C.queriesAt f z).card
      ≤ ∑ _z : Fin C.domSize, C.depth := Finset.sum_le_sum fun z _ =>
        (List.toFinset_card_le _).trans ((C.queryBounded z).length_queriesWith_le f)
    _ = C.domSize * C.depth := by
        simp [Finset.sum_const, Finset.card_univ]

end OracleCircuit

/-! ### Simon's Combined Oracle `(f, Coll)` and Query Budgets -/

/-- Query operations supported by Simon's oracle `(f, Coll)`: direct evaluations of
`f : Fin N → Fin M_out` and randomized fiber-collision queries `Coll(C)`. -/
inductive SimonOp (N M_out : ℕ) : Type
  /-- Direct query to `f` at `x : Fin N`. -/
  | evalF (x : Fin N)
  /-- Randomized collision query to `Coll` on an `f`-oracle circuit `C`. -/
  | coll (C : OracleCircuit N M_out)

/-- Reply types for Simon's oracle `(f, Coll)`. -/
abbrev SimonSpec (N M_out : ℕ) : SimonOp N M_out → Type
  | .evalF _ => Fin M_out
  | .coll C => Fin C.domSize × Fin C.domSize

/-- Weighted query cost charging `1` for each `f`-query and `3 * C.depth` for each `Coll(C)` call.
This single additive cost controls the adaptive reprogramming distance directly. -/
@[expose] def simonWeight {N M_out : ℕ} : SimonOp N M_out → ℕ
  | .evalF _ => 1
  | .coll C => 3 * C.depth

/-- Unit cost counting only direct `f`-queries. -/
@[expose] def evalFCost {N M_out : ℕ} : SimonOp N M_out → ℕ
  | .evalF _ => 1
  | .coll _ => 0

/-- Unit cost counting only `Coll`-queries. -/
@[expose] def collCost {N M_out : ℕ} : SimonOp N M_out → ℕ
  | .evalF _ => 0
  | .coll _ => 1

/-- Resource budget for an adversary querying Simon's oracle `(f, Coll)`: at most `q_f` direct
queries to `f`, at most `q_C` calls to `Coll`, and every circuit passed to `Coll` has depth at most
`d`. -/
structure IsSimonQueryBounded {N M_out : ℕ} {α : Type} (q_f q_C d : ℕ)
    (prog : ProbOracleComp (SimonSpec N M_out) α) : Prop where
  /-- At most `q_f` direct queries to `f` on every execution path. -/
  evalF_bounded : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) evalFCost) prog q_f
  /-- At most `q_C` calls to `Coll` on every execution path. -/
  coll_bounded : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) collCost) prog q_C
  /-- Every `Coll(C)` call submits a circuit of depth at most `d`. -/
  depth_bounded : prog.QueriesSatisfy fun op =>
    match op with
    | .evalF _ => True
    | .coll C => C.depth ≤ d

/-- A `(q_f, q_C, d)`-bounded Simon oracle program has total `simonWeight` at most
`q_f + 3 * q_C * d`. -/
theorem IsSimonQueryBounded.weight_bounded {N M_out q_f q_C d : ℕ} {α : Type}
    {prog : ProbOracleComp (SimonSpec N M_out) α}
    (h : IsSimonQueryBounded q_f q_C d prog) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) prog (q_f + 3 * q_C * d) := by
  have haux : ∀ {p : ProbOracleComp (SimonSpec N M_out) α} {qf qc : ℕ},
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) evalFCost) p qf →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) collCost) p qc →
      p.QueriesSatisfy (fun op => match op with | .evalF _ => True | .coll C => C.depth ≤ d) →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) p (qf + 3 * qc * d) := by
    intro p
    induction p with
    | pure a =>
      intro qf qc _ _ _
      exact .pure a _
    | liftBind q cont ih =>
      intro qf qc hqf hqc hdep
      obtain ⟨h1f, hcf⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hqf
      obtain ⟨h1c, hcc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hqc
      obtain ⟨h1d, hcd⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hdep
      refine OracleComp.IsCostBounded.liftBind_iff.mpr ?_
      cases q with
      | inl m =>
        simp only [Sum.elim_inl, Nat.sub_zero] at hcf hcc ⊢
        have hcd' : ∀ a, ProbOracleComp.QueriesSatisfy
            (fun op => match op with | .evalF _ => True | .coll C => C.depth ≤ d) (cont a) :=
          fun a => by simpa [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy] using hcd a
        exact ⟨Nat.zero_le _, fun a => ih a (hcf a) (hcc a) (hcd' a)⟩
      | inr op =>
        cases op with
        | evalF x =>
          simp only [Sum.elim_inr, evalFCost, collCost, simonWeight, Nat.sub_zero] at h1f hcf hcc ⊢
          have hcd' : ∀ a, ProbOracleComp.QueriesSatisfy
              (fun op => match op with | .evalF _ => True | .coll C => C.depth ≤ d) (cont a) :=
            fun a => by simpa [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy] using hcd a
          refine ⟨by omega, fun a => (ih a (hcf a) (hcc a) (hcd' a)).mono (by omega)⟩
        | coll C =>
          have hCd : C.depth ≤ d := by
            by_contra hlt
            simp [hlt] at h1d
          simp only [Sum.elim_inr, evalFCost, collCost, simonWeight, Nat.sub_zero] at h1c hcf hcc ⊢
          have hcd' : ∀ a, ProbOracleComp.QueriesSatisfy
              (fun op => match op with | .evalF _ => True | .coll C => C.depth ≤ d) (cont a) :=
            fun a => by
              simpa [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy, hCd] using hcd a
          have hsub : 3 * C.depth ≤ qf + 3 * qc * d := by nlinarith
          refine ⟨hsub, fun a => (ih a (hcf a) (hcc a) (hcd' a)).mono ?_⟩
          have hmul : 3 * (qc - 1) * d + 3 * d = 3 * qc * d := by
            cases qc with
            | zero => omega
            | succ k => simp [Nat.mul_add, Nat.add_mul]
          omega
  exact haux h.evalF_bounded h.coll_bounded h.depth_bounded

/-- Simon's stateless freshly randomized collision channel `Coll^f(C)`: on every call, sample a
fresh uniform input `x ← $ᵗ Fin C.domSize`, then sample `x'` uniformly from the fiber
`(C^f)⁻¹(C^f(x))`, and return `(x, x')` (resampling independent randomness on repeated queries
rather than fixing a deterministic oracle). -/
@[expose] noncomputable def simonCollComp {N M_out : ℕ} (f : Fin N → Fin M_out)
    (C : OracleCircuit N M_out) : ProbComp (Fin C.domSize × Fin C.domSize) :=
  letI : Nonempty (Fin C.domSize) := ⟨⟨0, C.domPos⟩⟩
  do
    let x ← $ᵗ (Fin C.domSize)
    let x' ← @ProbComp.uniform {z : Fin C.domSize // C.evalAt f z = C.evalAt f x} _ ⟨⟨x, rfl⟩⟩
    return (x, x'.val)

/-- Combined handler pairing deterministic `f` with Simon's stateless freshly randomized
collision channel `Coll`. -/
@[expose] noncomputable def simonOracle {N M_out : ℕ} (f : Fin N → Fin M_out) :
    (op : SimonOp N M_out) → ProbComp (SimonSpec N M_out op)
  | .evalF x => pure (f x)
  | .coll C => simonCollComp f C

/-- Evaluating Simon's oracle on `.evalF x` returns `pure (f x)`. -/
@[simp, scoped grind =]
theorem simonOracle_evalF {N M_out : ℕ} (f : Fin N → Fin M_out) (x : Fin N) :
    simonOracle f (.evalF x) = pure (f x) := rfl

/-- Evaluating Simon's oracle on `.coll C` invokes `simonCollComp f C`. -/
@[simp, scoped grind =]
theorem simonOracle_coll {N M_out : ℕ} (f : Fin N → Fin M_out) (C : OracleCircuit N M_out) :
    simonOracle f (.coll C) = simonCollComp f C := rfl

private theorem eval_simonCollComp_apply {N M_out : ℕ} (f : Fin N → Fin M_out)
    (C : OracleCircuit N M_out) (x x' : Fin C.domSize) :
    ProbComp.eval (simonCollComp f C) (x, x') =
      if C.evalAt f x' = C.evalAt f x then
        ((C.domSize : ℝ≥0∞) * ((C.fiber f (C.evalAt f x)).card : ℝ≥0∞))⁻¹
      else 0 := by
  let _ : Nonempty (Fin C.domSize) := ⟨⟨0, C.domPos⟩⟩
  simp only [simonCollComp, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · let _ : Nonempty {z : Fin C.domSize // C.evalAt f z = C.evalAt f x} := ⟨⟨x, rfl⟩⟩
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply, Prod.mk.injEq,
      true_and]
    by_cases heq : C.evalAt f x' = C.evalAt f x
    · simp only [heq, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨x', heq⟩ : {z : Fin C.domSize // C.evalAt f z = C.evalAt f x})]
      · simp only [↓reduceIte, mul_one, Fintype.card_subtype, OracleCircuit.fiber]
        rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr C.domPos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
      · intro z _ hne
        have hval : x' ≠ z.val := fun h => hne (Subtype.ext h.symm)
        simp [hval]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [heq, ↓reduceIte]
      have hzero : (∑ z : {z : Fin C.domSize // C.evalAt f z = C.evalAt f x},
          ((Fintype.card {z : Fin C.domSize // C.evalAt f z = C.evalAt f x} : ℝ≥0∞)⁻¹ *
            if x' = z.val then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun z _ => by
          have hne : x' ≠ z.val := fun h => heq (h ▸ z.property)
          simp [hne]
      rw [hzero, mul_zero]
  · intro x0 _ hne
    let _ : Nonempty {z : Fin C.domSize // C.evalAt f z = C.evalAt f x0} := ⟨⟨x0, rfl⟩⟩
    simp only [PMF.pure_apply, Prod.mk.injEq]
    have hzero : (∑ z : {z : Fin C.domSize // C.evalAt f z = C.evalAt f x0},
        (PMF.uniformOfFintype {z : Fin C.domSize // C.evalAt f z = C.evalAt f x0}) z *
          if x = x0 ∧ x' = z.val then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
    rw [hzero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem eval_simonCollComp_symm {N M_out : ℕ} (f : Fin N → Fin M_out)
    (C : OracleCircuit N M_out) (x x' : Fin C.domSize) :
    ProbComp.eval (simonCollComp f C) (x, x') = ProbComp.eval (simonCollComp f C) (x', x) := by
  rw [eval_simonCollComp_apply, eval_simonCollComp_apply]
  by_cases h : C.evalAt f x' = C.evalAt f x
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · have h' : C.evalAt f x ≠ C.evalAt f x' := fun h1 => h h1.symm
    rw [ite_eq_right h, ite_eq_right h']

private theorem eval_simonCollComp_sum_snd {N M_out : ℕ} (f : Fin N → Fin M_out)
    (C : OracleCircuit N M_out) (x : Fin C.domSize) :
    (∑ x' : Fin C.domSize, ProbComp.eval (simonCollComp f C) (x, x')) = (C.domSize : ℝ≥0∞)⁻¹ := by
  simp_rw [eval_simonCollComp_apply]
  rw [← Finset.sum_filter]
  have hmem : x ∈ C.fiber f (C.evalAt f x) := by simp [OracleCircuit.fiber]
  have hpos : 0 < (C.fiber f (C.evalAt f x)).card := Finset.card_pos.mpr ⟨x, hmem⟩
  change ∑ _ ∈ C.fiber f (C.evalAt f x), _ = _
  rw [Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr C.domPos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne')
      (ENNReal.natCast_ne_top _), mul_one]

/-! ### Half 1: 1-Query Collision Attack Against Every Shrinking Hash Circuit -/

/-- Collision-finding game for circuit `C` relative to fixed `f` and freshly randomized `Coll`. -/
@[expose] noncomputable def simonCollisionGame {N M_out : ℕ}
    (f : Fin N → Fin M_out) (C : OracleCircuit N M_out)
    (A : ProbOracleComp (SimonSpec N M_out) (Fin C.domSize × Fin C.domSize)) : Game :=
  ProbComp.eval do
    let p ← A.run (simonOracle f)
    return decide (p.1 ≠ p.2 ∧ C.evalAt f p.1 = C.evalAt f p.2)

/-- Collision-finding game for circuit `C` averaged over a uniform random function
`f : Fin N → Fin M_out`. -/
@[expose] noncomputable def simonAvgCollisionGame (N M_out : ℕ) [NeZero M_out]
    (C : OracleCircuit N M_out)
    (A : ProbOracleComp (SimonSpec N M_out) (Fin C.domSize × Fin C.domSize)) : Game :=
  (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f => simonCollisionGame f C A

/-- Simon's 1-query collision finder: calls `Coll(C)` once and returns the output pair. -/
@[expose] def simonCollBreaker {N M_out : ℕ} (C : OracleCircuit N M_out) :
    ProbOracleComp (SimonSpec N M_out) (Fin C.domSize × Fin C.domSize) :=
  ProbOracleComp.query (SimonOp.coll C)

/-- `simonCollBreaker C` makes `0` direct `f`-queries and `1` `Coll`-query of depth `C.depth`. -/
theorem isSimonQueryBounded_simonCollBreaker {N M_out : ℕ} (C : OracleCircuit N M_out) :
    IsSimonQueryBounded 0 1 C.depth (simonCollBreaker C) where
  evalF_bounded := by
    simpa only [simonCollBreaker, evalFCost] using
      ProbOracleComp.isCostBounded_query (spec := SimonSpec N M_out) evalFCost (SimonOp.coll C)
  coll_bounded := by
    simpa only [simonCollBreaker, collCost] using
      ProbOracleComp.isCostBounded_query (spec := SimonSpec N M_out) collCost (SimonOp.coll C)
  depth_bounded := ProbOracleComp.QueriesSatisfy.query (spec := SimonSpec N M_out)
    (p := fun op => match op with | .evalF _ => True | .coll C' => C'.depth ≤ C.depth)
    (q := SimonOp.coll C) le_rfl

/-- `simonCollBreaker C` has total `simonWeight` equal to `3 * C.depth`. -/
theorem weight_bounded_simonCollBreaker {N M_out : ℕ} (C : OracleCircuit N M_out) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (simonCollBreaker C)
      (3 * C.depth) := by
  simpa only [simonCollBreaker, simonWeight] using
    ProbOracleComp.isCostBounded_query (spec := SimonSpec N M_out) simonWeight (SimonOp.coll C)

/-- **Exact 1-Query Collision Probability**: a single call to `Coll^f(C)` returns a valid collision
`(x, x')` with exact probability `1 - |image(C^f)| / |D|`. -/
theorem simon_coll_exact_prob {N M_out : ℕ} (f : Fin N → Fin M_out)
    (C : OracleCircuit N M_out) :
    Pr[simonCollisionGame f C (simonCollBreaker C)] =
      1 - ((Finset.univ.image (C.evalAt f)).card : ℝ) / (C.domSize : ℝ) := by
  have hdiag : (∑ x : Fin C.domSize, (ProbComp.eval (simonCollComp f C) (x, x)).toReal) =
      ((Finset.univ.image (C.evalAt f)).card : ℝ) / (C.domSize : ℝ) := by
    have hpt (x : Fin C.domSize) :
        (ProbComp.eval (simonCollComp f C) (x, x)).toReal =
          ((C.domSize : ℝ) * ((C.fiber f (C.evalAt f x)).card : ℝ))⁻¹ := by
      rw [eval_simonCollComp_apply, ite_eq_left rfl]
      ennreal_to_real
    simp_rw [hpt, mul_inv, ← Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image (C.evalAt f))
      (g := C.evalAt f) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    have hfib (y : Fin C.codSize) (hy : y ∈ Finset.univ.image (C.evalAt f)) :
        (∑ x ∈ Finset.univ.filter (fun x => C.evalAt f x = y),
          ((C.fiber f (C.evalAt f x)).card : ℝ)⁻¹) = 1 := by
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
      have hpos : 0 < (C.fiber f (C.evalAt f x₀)).card :=
        Finset.card_pos.mpr ⟨x₀, by simp [OracleCircuit.fiber]⟩
      have hcongr : (∑ x ∈ Finset.univ.filter (fun x => C.evalAt f x = C.evalAt f x₀),
            ((C.fiber f (C.evalAt f x)).card : ℝ)⁻¹) =
          ∑ _x ∈ C.fiber f (C.evalAt f x₀), ((C.fiber f (C.evalAt f x₀)).card : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun x hx => by
          have hx' : C.evalAt f x = C.evalAt f x₀ := (Finset.mem_filter.mp hx).2
          rw [hx']
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_eq_inv_mul]
  have hfalse : (simonCollisionGame f C (simonCollBreaker C) false).toReal =
      ((Finset.univ.image (C.evalAt f)).card : ℝ) / (C.domSize : ℝ) := by
    have hval : simonCollisionGame f C (simonCollBreaker C) false =
        ∑ x : Fin C.domSize, ProbComp.eval (simonCollComp f C) (x, x) := by
      simp only [simonCollisionGame, simonCollBreaker, ProbOracleComp.run_query, simonOracle,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, tsum_fintype,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne
        by_cases heq : C.evalAt f x' = C.evalAt f x
        · simp [hne.symm, heq]
        · rw [eval_simonCollComp_apply, ite_eq_right heq, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hval, ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _), hdiag]
  have hsum := Game.succProbability_add_failProbability
    (simonCollisionGame f C (simonCollBreaker C))
  have hsumR := congrArg (fun r : ℝ≥0 => (r : ℝ)) hsum
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability,
    Game.coe_failProbability, hfalse] at hsumR
  linarith

/-- **Simon (1998) Half 1 — 1-Query CRHF Attack**: for every circuit `C : Fin D → Fin R`, a single
query to `Coll^f(C)` finds a valid collision with probability at least `1 - R / D`. -/
theorem simon_coll_breaks_crhf {N M_out : ℕ} (f : Fin N → Fin M_out)
    (C : OracleCircuit N M_out) :
    1 - (C.codSize : ℝ) / (C.domSize : ℝ) ≤
      Pr[simonCollisionGame f C (simonCollBreaker C)] := by
  rw [simon_coll_exact_prob]
  have hcard : (Finset.univ.image (C.evalAt f)).card ≤ C.codSize := by
    calc
      (Finset.univ.image (C.evalAt f)).card
        ≤ (Finset.univ : Finset (Fin C.codSize)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = C.codSize := by simp
  have hdiv : ((Finset.univ.image (C.evalAt f)).card : ℝ) / (C.domSize : ℝ) ≤
      (C.codSize : ℝ) / (C.domSize : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
  linarith

/-- For any `2:1`-shrinking circuit (`2 * codSize ≤ domSize`), `simonCollBreaker C` finds a valid
collision with `Game.succProbability ≥ 1 / 2`. -/
theorem simon_coll_breaks_crhf_half {N M_out : ℕ} (f : Fin N → Fin M_out)
    (C : OracleCircuit N M_out) (hshrink : 2 * C.codSize ≤ C.domSize) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability (simonCollisionGame f C (simonCollBreaker C)) := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  have hdom : (0 : ℝ) < C.domSize := Nat.cast_pos.mpr C.domPos
  have hratio : (C.codSize : ℝ) / (C.domSize : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hdom (by norm_num : (0 : ℝ) < 2)]
    cast_linarith [hshrink]
  have hbreak := simon_coll_breaks_crhf f C
  cast_linarith [hbreak, hratio]

/-- Averaged over a uniform random function `f : Fin N → Fin M_out`, `simonCollBreaker C` breaks
any `2:1`-shrinking circuit with `Game.succProbability ≥ 1 / 2`. -/
theorem simon_coll_breaks_crhf_avg (N M_out : ℕ) [NeZero M_out]
    (C : OracleCircuit N M_out) (hshrink : 2 * C.codSize ≤ C.domSize) :
    (1 / 2 : ℝ≥0) ≤
      Game.succProbability (simonAvgCollisionGame N M_out C (simonCollBreaker C)) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, simonAvgCollisionGame, PMF.bind_apply]
  calc
    ((1 / 2 : ℝ≥0) : ℝ≥0∞)
      = ∑' f : Fin N → Fin M_out, (PMF.uniformOfFintype (Fin N → Fin M_out)) f *
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' f : Fin N → Fin M_out, (PMF.uniformOfFintype (Fin N → Fin M_out)) f *
          simonCollisionGame f C (simonCollBreaker C) true := by
        refine tsum_le_tsum fun f => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← Game.coe_succProbability_ennreal, ENNReal.coe_le_coe]
        exact simon_coll_breaks_crhf_half f C hshrink

/-! ### Half 2: Single-Call Reprogramming TV Bound and Adaptive OWF Security -/

/-- Elementary fiber-difference inequality: if `c ≤ a`, `c ≤ b`, and `b ≤ c + d`, then
`c ^ 2 * (a⁻¹ - b⁻¹)₊ ≤ d`. -/
private theorem fiber_tsub_bound {a b c d : ℕ} (hca : c ≤ a) (hcb : c ≤ b) (hbd : b ≤ c + d) :
    ((c : ℝ≥0∞) * (c : ℝ≥0∞)) * ((a : ℝ≥0∞)⁻¹ - (b : ℝ≥0∞)⁻¹) ≤ (d : ℝ≥0∞) := by
  rcases le_or_gt b a with hba | hab
  · simp [tsub_eq_zero_of_le (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hba))]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have ha0 : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hle_inv : (b : ℝ≥0∞)⁻¹ ≤ (a : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hab.le)
  ennreal_to_real
  have hinv : (0 : ℝ) ≤ (a : ℝ)⁻¹ - (b : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ (by positivity) (by gcongr))
  have hmul : (c : ℝ) * c ≤ (a : ℝ) * b := by gcongr
  have heq : ((a : ℝ) * b) * ((a : ℝ)⁻¹ - (b : ℝ)⁻¹) = (b : ℝ) - a := by field_simp
  cast_linarith [mul_le_mul_of_nonneg_right hmul hinv, hca, hbd]

/-- Summing `(μ(x, x') - ν(x, x'))₊` over good pairs `x ∉ B, x' ∉ B` is at most `|B| / |D|`. -/
private theorem simonCollComp_good_pairs_tsub_le {N M_out : ℕ}
    {f f' : Fin N → Fin M_out} {xStar : Fin N}
    (hagree : ∀ z, z ≠ xStar → f z = f' z) (C : OracleCircuit N M_out) :
    let B := C.badSet f' xStar
    (∑ x ∈ Finset.univ \ B, ∑ x' ∈ Finset.univ \ B,
      (ProbComp.eval (simonCollComp f C) (x, x') - ProbComp.eval (simonCollComp f' C) (x, x'))) ≤
      (B.card : ℝ≥0∞) / (C.domSize : ℝ≥0∞) := by
  intro B
  let Gy y := C.fiber f' y \ B
  let G := Finset.univ \ B
  let diff y : ℝ≥0∞ := ((C.fiber f y).card : ℝ≥0∞)⁻¹ - ((C.fiber f' y).card : ℝ≥0∞)⁻¹
  have hD0 : (C.domSize : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr C.domPos.ne'
  have hfilt y : G.filter (fun z => C.evalAt f' z = y) = Gy y :=
    Finset.ext fun z => by simp [G, Gy, OracleCircuit.fiber, and_comm]
  have hrow x (hx : x ∈ G) : (∑ x' ∈ G, (ProbComp.eval (simonCollComp f C) (x, x') -
      ProbComp.eval (simonCollComp f' C) (x, x'))) =
      ((Gy (C.evalAt f' x)).card : ℝ≥0∞) * ((C.domSize : ℝ≥0∞)⁻¹ * diff (C.evalAt f' x)) := by
    have hfx := C.evalAt_eq_of_not_mem_badSet hagree (Finset.mem_sdiff.mp hx).2
    trans ∑ x' ∈ G, if C.evalAt f' x' = C.evalAt f' x then
        (C.domSize : ℝ≥0∞)⁻¹ * diff (C.evalAt f' x) else 0
    · refine Finset.sum_congr rfl fun x' hx' => ?_
      simp only [eval_simonCollComp_apply, hfx,
        C.evalAt_eq_of_not_mem_badSet hagree (Finset.mem_sdiff.mp hx').2]
      split_ifs
      · simp only [diff, ENNReal.mul_inv (Or.inl hD0) (Or.inl (ENNReal.natCast_ne_top _)),
          ENNReal.mul_sub fun _ _ => ENNReal.inv_ne_top.mpr hD0]
      · simp
    · rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_fiberwise_of_maps_to (g := C.evalAt f')
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine (Finset.sum_le_sum (g := fun y => (C.domSize : ℝ≥0∞)⁻¹ * ((C.fiber f' y ∩ B).card : ℝ≥0∞))
      fun y _ => ?_).trans_eq ?_
  · rw [hfilt, Finset.sum_congr rfl fun x hx => by
        rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2], Finset.sum_const, nsmul_eq_mul,
      show ((Gy y).card : ℝ≥0∞) * (((Gy y).card : ℝ≥0∞) * ((C.domSize : ℝ≥0∞)⁻¹ * diff y)) =
        (C.domSize : ℝ≥0∞)⁻¹ * (((Gy y).card : ℝ≥0∞) * (Gy y).card * diff y) by ring]
    exact mul_le_mul_of_nonneg_left (fiber_tsub_bound (Finset.card_le_card fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (C.evalAt_eq_of_not_mem_badSet hagree (Finset.mem_sdiff.mp hz).2).trans
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2⟩)
      (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_sdiff_add_card_inter (C.fiber f' y) B).ge) zero_le
  · have hpart : (∑ y : Fin C.codSize, (C.fiber f' y ∩ B).card) = B.card := by
      simpa [show ∀ y : Fin C.codSize, C.fiber f' y ∩ B = B.filter (fun z => C.evalAt f' z = y)
          from fun y => Finset.ext fun z => by simp [OracleCircuit.fiber, and_comm]] using
        Finset.sum_card_fiberwise_eq_card_filter B Finset.univ (C.evalAt f')
    rw [← Finset.mul_sum, ← Nat.cast_sum, hpart, ENNReal.div_eq_inv_mul]

/-- **Single-Call Reprogramming Statistical Distance (`CloseTo`)**: reprogramming `f` at a single
point `xStar` shifts `Coll^f(C)` by total variation distance at most `3 * |Bad(f', xStar)| / D`. -/
private theorem closeTo_simonCollComp_of_agree_ne {N M_out : ℕ}
    {f f' : Fin N → Fin M_out} {xStar : Fin N}
    (hagree : ∀ z, z ≠ xStar → f z = f' z) (C : OracleCircuit N M_out) :
    CloseTo (ProbComp.eval (simonCollComp f C)) (ProbComp.eval (simonCollComp f' C))
      ((3 * (C.badSet f' xStar).card : ℝ≥0∞) / (C.domSize : ℝ≥0∞)) := by
  let B := C.badSet f' xStar
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_prod_type]
  have hpart : (∑ x ∈ B, ∑ x' : Fin C.domSize, ProbComp.eval (simonCollComp f C) (x, x')) =
      (B.card : ℝ≥0∞) / C.domSize := by
    simp only [eval_simonCollComp_sum_snd, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [← Finset.sum_sdiff (Finset.subset_univ B),
    Finset.sum_congr rfl fun x _ => (Finset.sum_sdiff (Finset.subset_univ B)).symm,
    Finset.sum_add_distrib]
  have hB2 : (∑ x ∈ Finset.univ \ B, ∑ x' ∈ B,
      (ProbComp.eval (simonCollComp f C) (x, x') - ProbComp.eval (simonCollComp f' C) (x, x'))) ≤
      (B.card : ℝ≥0∞) / C.domSize := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun x' _ => (Finset.sum_le_sum_of_subset
      (Finset.subset_univ _)).trans (Finset.sum_le_sum fun x _ =>
        tsub_le_self.trans_eq (eval_simonCollComp_symm f C x x'))).trans_eq hpart
  refine (add_le_add (add_le_add (simonCollComp_good_pairs_tsub_le hagree C) hB2)
    ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => tsub_le_self).trans_eq
      hpart)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

/-- **Single-Call Reprogramming Advantage Bound (Public `ℝ≥0` Form)**: reprogramming `f` at a single
point `xStar` changes the acceptance probability of any Boolean test on `Coll^f(C)` by at most
`3 * |Bad(f', xStar)| / D`. -/
theorem simonCollComp_reprogram_advantage_le {N M_out : ℕ}
    {f f' : Fin N → Fin M_out} {xStar : Fin N}
    (hagree : ∀ z, z ≠ xStar → f z = f' z) (C : OracleCircuit N M_out)
    (test : Fin C.domSize × Fin C.domSize → Bool) :
    Game.advantage ((ProbComp.eval (simonCollComp f C)).map test)
        ((ProbComp.eval (simonCollComp f' C)).map test) ≤
      (3 * ((C.badSet f' xStar).card : ℝ≥0)) / (C.domSize : ℝ≥0) := by
  refine Game.advantage_map_le_of_closeTo ?_ test
  simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr C.domPos.ne'), ENNReal.coe_mul,
    ENNReal.coe_ofNat, ENNReal.coe_natCast] using closeTo_simonCollComp_of_agree_ne hagree C

/-- **Adaptive Reprogramming Statistical Distance (`CloseTo`)**: averaging over a hidden uniform
`xStar : Fin N`, reprogramming `f'` at `xStar` to `yStar` shifts the joint distribution
`(xStar, out)` of any `simonWeight`-bounded program by total variation distance at most `W / N`. -/
private theorem closeTo_simon_reprogram {N M_out : ℕ} [NeZero N] {α : Type}
    (f' : Fin N → Fin M_out) (yStar : Fin M_out)
    {prog : ProbOracleComp (SimonSpec N M_out) α} {W : ℕ}
    (hW : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) prog W) :
    CloseTo
      ((PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval (prog.run (simonOracle (Function.update f' xStar yStar)))).map
          (fun a => (xStar, a)))
      ((PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval (prog.run (simonOracle f'))).map (fun a => (xStar, a)))
      ((W : ℝ≥0∞) / (N : ℝ≥0∞)) := by
  induction hW with
  | pure a n =>
    simpa only [ProbOracleComp.run_pure, ProbComp.eval_pure] using (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      have hrun (O) : ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) O =
          ProbComp.unifFin m >>= fun coin => ProbOracleComp.run (cont coin) O := by
        rw [show OracleComp.query (Sum.inl m) = ProbOracleComp.sample (ProbComp.unifFin m) from rfl,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample]
      simp_rw [hrun, ProbComp.eval_bind, PMF.map_bind]
      rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (Fin N))]
      simpa only [Sum.elim_inl, Nat.add_zero] using CloseTo.bind_right _ fun coin _ => ih coin
    | inr op =>
      have hrun (O : (op : SimonOp N M_out) → ProbComp (SimonSpec N M_out op)) :
          ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inr op) >>= cont) O) =
          (ProbComp.eval (O op)).bind fun a => ProbComp.eval (ProbOracleComp.run (cont a) O) := by
        rw [show OracleComp.query (Sum.inr op) = ProbOracleComp.query op from rfl,
          ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind]
      simp_rw [hrun, PMF.map_bind]
      refine (CloseTo.trans (ν := (PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval (simonOracle f' op)).bind fun ans =>
          (ProbComp.eval (ProbOracleComp.run (cont ans)
            (simonOracle (Function.update f' xStar yStar)))).map (fun a => (xStar, a)))
        (ε := ((simonWeight op : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) (δ := (n : ℝ≥0∞) / (N : ℝ≥0∞)) ?_
        (by rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (Fin N))]
            exact CloseTo.bind_right _ fun ans _ => ih ans)).mono
        (by simp only [Sum.elim_inr, Nat.cast_add, ENNReal.add_div, add_comm, le_rfl])
      cases op with
      | evalF x =>
        refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype (Fin N))
          (err := fun xStar => if x = xStar then (1 : ℝ≥0∞) else 0) fun xStar _ => ?_).mono
          (by simp [tsum_fintype, PMF.uniformOfFintype_apply, simonWeight, div_eq_mul_inv])
        by_cases hxx : x = xStar
        · rw [ite_eq_left hxx]
          exact fun e => (PMF.toOuterMeasure_le_one _ e).trans le_add_self
        · simp [hxx, simonOracle]
      | coll C =>
        refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype (Fin N))
          (err := fun xStar => (3 * (C.badSet f' xStar).card : ℝ≥0∞) / (C.domSize : ℝ≥0∞))
          fun xStar _ => (closeTo_simonCollComp_of_agree_ne
            (fun z hz => Function.update_of_ne hz yStar f') C).bind_left _).mono ?_
        simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, simonWeight,
          Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
        have hsum : (∑ xStar : Fin N, (N : ℝ≥0∞)⁻¹ *
            (3 * (C.badSet f' xStar).card * (C.domSize : ℝ≥0∞)⁻¹)) =
            (3 * (N : ℝ≥0∞)⁻¹) * ((C.domSize : ℝ≥0∞)⁻¹ *
              ((∑ xStar : Fin N, (C.badSet f' xStar).card : ℕ) : ℝ≥0∞)) := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (C.sum_card_badSet_le f')) zero_le) zero_le).trans_eq ?_
        rw [Nat.cast_mul, ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr C.domPos.ne')
          (ENNReal.natCast_ne_top _)]
        ring

/-- **Adaptive Reprogramming Advantage Bound (Public `ℝ≥0` Form)**: averaging over a hidden uniform
`xStar : Fin N`, reprogramming `f'` at `xStar` to `yStar` shifts any Boolean test on `(xStar, out)`
for a `simonWeight`-bounded program by at most `W / N`. -/
theorem simon_reprogram_advantage_le {N M_out W : ℕ} [NeZero N] {α : Type}
    (f' : Fin N → Fin M_out) (yStar : Fin M_out)
    {prog : ProbOracleComp (SimonSpec N M_out) α}
    (hW : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) prog W)
    (test : Fin N × α → Bool) :
    Game.advantage
      (((PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval (prog.run (simonOracle (Function.update f' xStar yStar)))).map
          (fun a => (xStar, a))).map test)
      (((PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval (prog.run (simonOracle f'))).map (fun a => (xStar, a))).map test) ≤
      (W : ℝ≥0) / (N : ℝ≥0) := by
  refine Game.advantage_map_le_of_closeTo ?_ test
  simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne N)), ENNReal.coe_natCast] using
    closeTo_simon_reprogram f' yStar hW

/-! ### One-Way Function Games and Security Bounds Relative to `(f, Coll)` -/

/-- Exact-preimage inversion game for a fixed function `f : Fin N → Fin M_out` relative to
fixed `f` and freshly randomized `Coll`: sample `xStar ← $ᵗ Fin N`, run `A (f xStar)` against
`simonOracle f`, and accept iff `x' = xStar`. -/
@[expose] noncomputable def simonExactInversionGameFor {N M_out : ℕ} [NeZero N]
    (f : Fin N → Fin M_out)
    (A : Fin M_out → ProbOracleComp (SimonSpec N M_out) (Fin N)) : Game :=
  ProbComp.eval do
    let xStar ← $ᵗ (Fin N)
    let x' ← (A (f xStar)).run (simonOracle f)
    return decide (x' = xStar)

/-- Exact-preimage inversion game averaged over a uniform random function
`f : Fin N → Fin M_out`. -/
@[expose] noncomputable def simonExactInversionGame (N M_out : ℕ) [NeZero N] [NeZero M_out]
    (A : Fin M_out → ProbOracleComp (SimonSpec N M_out) (Fin N)) : Game :=
  (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f => simonExactInversionGameFor f A

/-- Standard any-preimage OWF inversion game for a fixed function `f : Fin N → Fin M_out` relative
to fixed `f` and freshly randomized `Coll`: accept iff `f x' = f xStar`. -/
@[expose] noncomputable def simonInversionGameFor {N M_out : ℕ} [NeZero N]
    (f : Fin N → Fin M_out)
    (A : Fin M_out → ProbOracleComp (SimonSpec N M_out) (Fin N)) : Game :=
  ProbComp.eval do
    let xStar ← $ᵗ (Fin N)
    let x' ← (A (f xStar)).run (simonOracle f)
    return decide (f x' = f xStar)

/-- Standard any-preimage OWF inversion game averaged over a uniform random function
`f : Fin N → Fin M_out`. -/
@[expose] noncomputable def simonInversionGame (N M_out : ℕ) [NeZero N] [NeZero M_out]
    (A : Fin M_out → ProbOracleComp (SimonSpec N M_out) (Fin N)) : Game :=
  (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f => simonInversionGameFor f A

/-- **Exact-Preimage OWF Security Relative to `(f, Coll)` (by `simonWeight`)**: any adversary
making total `simonWeight` at most `W` recovers `xStar` with probability at most `(W + 1) / N`. -/
theorem simon_owf_exact_secure_of_weight {N M_out W : ℕ} [NeZero N] [NeZero M_out]
    (A : Fin M_out → ProbOracleComp (SimonSpec N M_out) (Fin N))
    (hW : ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A y) W) :
    Game.succProbability (simonExactInversionGame N M_out A) ≤ ((W + 1 : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
  let test : Fin N × Fin N → Bool := fun p => decide (p.2 = p.1)
  have hrewrite : simonExactInversionGame N M_out A =
      (PMF.uniformOfFintype (Fin M_out)).bind fun yStar =>
        (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f' =>
          ((PMF.uniformOfFintype (Fin N)).bind fun xStar =>
            (ProbComp.eval ((A yStar).run
              (simonOracle (Function.update f' xStar yStar)))).map
                (fun x' => (xStar, x'))).map test := by
    simp only [simonExactInversionGame, simonExactInversionGameFor, test, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.map_comp, Function.comp_def]
    trans (PMF.uniformOfFintype (Fin N)).bind fun xStar =>
      (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f =>
        (ProbComp.eval ((A (f xStar)).run (simonOracle f))).map fun x' => decide (x' = xStar)
    · pmf_swap
    conv_lhs =>
      arg 2
      ext xStar
      rw [Probability.PMF.bind_uniformOfFintype_update xStar]
    simp only [Function.update_self]
    pmf_swap
  rw [hrewrite, ← Game.advantage_pure_false,
    ← PMF.bind_const (PMF.uniformOfFintype (Fin M_out)) (PMF.pure false)]
  peel_binds yStar
  rw [← PMF.bind_const (PMF.uniformOfFintype (Fin N → Fin M_out)) (PMF.pure false)]
  peel_binds f'
  rw [Game.advantage_pure_false]
  have hideal : Game.succProbability
      (((PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval ((A yStar).run (simonOracle f'))).map (fun x' => (xStar, x'))).map test) =
      (N : ℝ≥0)⁻¹ := by
    have heq : (((PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval ((A yStar).run (simonOracle f'))).map (fun x' => (xStar, x'))).map test) =
        (ProbComp.eval ((A yStar).run (simonOracle f'))).bind fun x' =>
          (PMF.uniformOfFintype (Fin N)).bind fun xStar =>
            (PMF.pure x').map fun a => decide (a = xStar) := by
      simp only [test, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      pmf_swap
    simpa only [Fintype.card_fin, ← heq] using Game.succProbability_bind_uniformOfFintype_decide_eq
      (ProbComp.eval ((A yStar).run (simonOracle f'))) (fun x' => PMF.pure x')
  refine (Game.succProbability_le_add_of_advantage_le
    (simon_reprogram_advantage_le f' yStar (hW yStar) test)).trans_eq ?_
  rw [hideal, Nat.cast_add, Nat.cast_one, add_div, one_div, add_comm]

/-- **Exact-Preimage OWF Security Relative to `(f, Coll)`**: any adaptive `(q_f, q_C, d)`-bounded
adversary recovers `xStar` with `Game.succProbability ≤ (q_f + 3 * q_C * d + 1) / N`. -/
theorem simon_owf_exact_secure_against_coll {N M_out q_f q_C d : ℕ} [NeZero N] [NeZero M_out]
    (A : Fin M_out → ProbOracleComp (SimonSpec N M_out) (Fin N))
    (hA : ∀ y, IsSimonQueryBounded q_f q_C d (A y)) :
    Game.succProbability (simonExactInversionGame N M_out A) ≤
      ((q_f + 3 * q_C * d + 1 : ℕ) : ℝ≥0) / (N : ℝ≥0) :=
  simon_owf_exact_secure_of_weight A fun y => (hA y).weight_bounded

/-- For a uniform random function `f : Fin N → Fin M_out` and any fixed `xStar`, the probability
that some `z ≠ xStar` collides with `f xStar` is at most `(N - 1) / M_out`. -/
private theorem prob_exists_collision_with_point_le (N M_out : ℕ) [NeZero M_out]
    (xStar : Fin N) :
    (PMF.uniformOfFintype (Fin N → Fin M_out)).toOuterMeasure
        {f | ∃ z : Fin N, z ≠ xStar ∧ f z = f xStar} ≤
      ((N - 1 : ℕ) : ℝ≥0∞) / (M_out : ℝ≥0∞) := by
  rw [show {f : Fin N → Fin M_out | ∃ z : Fin N, z ≠ xStar ∧ f z = f xStar} =
      ⋃ z ∈ (Finset.univ.erase xStar : Finset (Fin N)), {f | f z = f xStar} by
    ext f
    simp [and_comm]]
  have hsingle (z : Fin N) (hz : z ≠ xStar) :
      (PMF.uniformOfFintype (Fin N → Fin M_out)).toOuterMeasure {f | f z = f xStar} =
        (M_out : ℝ≥0∞)⁻¹ := by
    rw [← Probability.PMF.bind_pure_decide_apply_true,
      Probability.PMF.bind_uniformOfFintype_update z]
    rw [show ((PMF.uniformOfFintype (Fin M_out)).bind fun y =>
        (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f =>
          PMF.pure (decide (Function.update f z y z = Function.update f z y xStar))) =
        (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f =>
          (PMF.uniformOfFintype (Fin M_out)).bind fun y => PMF.pure (decide (f xStar = y)) by
      simp only [Function.update_self, Function.update_of_ne hz.symm, eq_comm]
      pmf_swap, PMF.bind_apply]
    simp_rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, Fintype.card_fin,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine (MeasureTheory.measure_biUnion_finset_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun z hz => hsingle z (Finset.ne_of_mem_erase hz), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_eq_mul_inv]

/-- **General Any-Preimage OWF Security Relative to `(f, Coll)`**: for arbitrary `N, M_out`, any
adversary of total `simonWeight` at most `W` finds a preimage `f x' = f xStar` with probability at
most `(W + 1) / N + (N - 1) / M_out`. -/
theorem simon_owf_secure_of_weight_general {N M_out W : ℕ} [NeZero N] [NeZero M_out]
    (A : Fin M_out → ProbOracleComp (SimonSpec N M_out) (Fin N))
    (hW : ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A y) W) :
    Game.succProbability (simonInversionGame N M_out A) ≤
      ((W + 1 : ℕ) : ℝ≥0) / (N : ℝ≥0) + ((N - 1 : ℕ) : ℝ≥0) / (M_out : ℝ≥0) := by
  let joint : PMF ((Fin N → Fin M_out) × Fin N × Fin N) :=
    (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f =>
      (PMF.uniformOfFintype (Fin N)).bind fun xStar =>
        (ProbComp.eval ((A (f xStar)).run (simonOracle f))).map fun x' => (f, xStar, x')
  have hinv : simonInversionGame N M_out A =
      joint.bind fun t => PMF.pure (decide (t.1 t.2.2 = t.1 t.2.1)) := by
    simp only [joint, simonInversionGame, simonInversionGameFor, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind]
  have hex : simonExactInversionGame N M_out A =
      joint.bind fun t => PMF.pure (decide (t.2.2 = t.2.1)) := by
    simp only [joint, simonExactInversionGame, simonExactInversionGameFor, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind]
  have hcol : Game.succProbability (joint.bind fun t =>
      PMF.pure (decide (∃ z : Fin N, z ≠ t.2.1 ∧ t.1 z = t.1 t.2.1))) ≤
      ((N - 1 : ℕ) : ℝ≥0) / (M_out : ℝ≥0) := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne M_out)), ENNReal.coe_natCast,
      ENNReal.coe_natCast, show (joint.bind fun t =>
          PMF.pure (decide (∃ z : Fin N, z ≠ t.2.1 ∧ t.1 z = t.1 t.2.1))) =
        (PMF.uniformOfFintype (Fin N)).bind fun xStar =>
          (PMF.uniformOfFintype (Fin N → Fin M_out)).bind fun f =>
            PMF.pure (decide (∃ z : Fin N, z ≠ xStar ∧ f z = f xStar)) by
        simp only [joint, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        pmf_swap, PMF.bind_apply]
    refine (tsum_le_tsum (g := fun xStar : Fin N => PMF.uniformOfFintype (Fin N) xStar *
        (((N - 1 : ℕ) : ℝ≥0∞) / (M_out : ℝ≥0∞))) fun xStar =>
      mul_le_mul_of_nonneg_left (by
        rw [Probability.PMF.bind_pure_decide_apply_true]
        exact prob_exists_collision_with_point_le N M_out xStar) zero_le).trans_eq ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hinv]
  refine (Game.succProbability_bind_pure_le_add joint fun ⟨f, xStar, x'⟩ _ h => ?_).trans
    (add_le_add (hex ▸ simon_owf_exact_secure_of_weight A hW) hcol)
  simp only [decide_eq_true_eq] at h ⊢
  exact (eq_or_ne x' xStar).imp id fun hx => ⟨x', hx, h⟩

/-- **Simon (1998) Half 2 — Length-Doubling OWF Security by `simonWeight`**: relative to `(f, Coll)`
with a uniform random function `f : Fin N → Fin (N * N)`, any adversary of total `simonWeight` at
most `W` finds any preimage `f x' = f xStar` with `Game.succProbability ≤ (W + 2) / N`. -/
theorem simon_owf_secure_of_weight {N W : ℕ} [NeZero N]
    (A : Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    (hW : ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A y) W) :
    Game.succProbability (simonInversionGame N (N * N) A) ≤ ((W + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
  have hgen := simon_owf_secure_of_weight_general A hW
  have hNpos : (0 : ℝ≥0) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcol : ((N - 1 : ℕ) : ℝ≥0) / ((N * N : ℕ) : ℝ≥0) ≤ 1 / (N : ℝ≥0) := by
    rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hNpos hNpos) hNpos, one_mul]
    have hle : ((N - 1 : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) := Nat.cast_le.mpr (Nat.sub_le N 1)
    exact mul_le_mul_of_nonneg_right hle zero_le
  calc
    Game.succProbability (simonInversionGame N (N * N) A)
      ≤ ((W + 1 : ℕ) : ℝ≥0) / (N : ℝ≥0) + 1 / (N : ℝ≥0) := hgen.trans (add_le_add le_rfl hcol)
    _ = ((W + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
        rw [← add_div]
        norm_cast

/-- **Simon (1998) Half 2 — OWF Security Relative to `(f, Coll)`**: any adaptive
`(q_f, q_C, d)`-bounded adversary inverts a length-doubling random function
`f : Fin N → Fin (N * N)` relative to `(f, Coll)` with
`Game.succProbability ≤ (q_f + 3 * q_C * d + 2) / N`. -/
theorem simon_owf_secure_against_coll {N q_f q_C d : ℕ} [NeZero N]
    (A : Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    (hA : ∀ y, IsSimonQueryBounded q_f q_C d (A y)) :
    Game.succProbability (simonInversionGame N (N * N) A) ≤
      ((q_f + 3 * q_C * d + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0) :=
  simon_owf_secure_of_weight A fun y => (hA y).weight_bounded

/-- **Plain Random-Oracle OWF Security (`q_C = 0` Specialization)**: any `q_f`-query adversary
without `Coll` calls inverts a random function `f : Fin N → Fin (N * N)` with probability at most
`(q_f + 2) / N`. -/
theorem rom_owf_secure_of_simon {N q_f : ℕ} [NeZero N]
    (A : Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    (hA : ∀ y, IsSimonQueryBounded q_f 0 0 (A y)) :
    Game.succProbability (simonInversionGame N (N * N) A) ≤
      ((q_f + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
  simpa only [Nat.mul_zero, Nat.add_zero] using simon_owf_secure_against_coll A hA

end Cslib.Crypto.BlackBoxSeparation
