/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF

import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Ring

/-!
# Explicit-Extractor Strong–Weak Composition and Coordinate-Wise Extraction

Formalizes the finite-query interactive-reduction composition framework and idealized
coordinate-wise extractor used as building blocks toward Nguyen & Setty (CRYPTO 2026),
*Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over Small Fields*
([NguyenSetty2026], IACR ePrint 2026/242, Sections 4, 6, and Appendices B.1–B.2).

## Scope

1. **Finite-query oracle trees and explicit-extractor composition (steps toward Section 4 Lemma 4,
   Section 6 Definitions 16–18 & Theorem 12, and Appendices B.1–B.2, pp. 22, 27–28, 40–48)**:
   models adaptive randomized oracle adversaries via finite `OracleTree`s with explicit query
   bounds (`OracleTree.QueryBounded`) and exact `PMF` history/certificate semantics
   (`OracleTree.evalHist`, `OracleTree.evalCert`). All extraction bounds are stated directly on
   **explicit** extractors `E : In → PMF (Option W₁)` (avoiding existential `∃ E` collapse to
   plain soundness) and **explicit** finite retry budgets `N ≥ 1` (`retryUniquenessTree N`,
   certified `QueryBounded (N + 1)` via `retryUniquenessTree_queryBounded`). Proves sequential
   composition (`extract_seq_comp`), explicit-extractor strong–weak composition
   (`strong_weak_composition_fin`), and a finite-`N` truncation (`retryUniqueness_bound_fin`, with
   additive `1 / N` tail) of Appendix B.2's unbounded-until-success EPT uniqueness loop
   (`S_uniq`, pp. 46–48).
2. **Special sets `SS(C, ℓ)` and Coordinate-Wise Extraction (step toward Section 4 Definition 12
   and Theorem 7, p. 22)**:
   defines coordinate-differing challenge tuples (`DiffersAt`, `IsSpecialSet`), constructs the
   idealized conditional coordinate-wise extractor `coordWiseExtractor` via `PMF.filter` and
   `Cslib.Probability.PMF.piFin` over any finite nonempty challenge set `C`, and proves
   `coordWiseExtractor_sound` with exact additive loss `ℓ / |C|`. Note that `coordWiseExtractor`
   uses noncomputable exact conditional sampling (`PMF.filter`) rather than an expected-PPT Turing
   machine; certifying expected-PPT extraction remains open on `#18398`.

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-Quantum Folding with Pay-per-Bit Costs over
  Small Fields*][NguyenSetty2026], IACR ePrint 2026/242 (CRYPTO 2026), Sections 4, 6, and
  Appendices B.1–B.2.
-/

public section

namespace Cslib.Crypto.Protocols.Neo

open Cslib Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Finite-Query Oracle Trees and Explicit-Extractor Composition -/

section StrongWeakComposition

/-- Finite-depth adaptive randomized oracle decision tree querying an oracle of answer type `Ans`
and terminating with output in `Out` ([NguyenSetty2026], Definition 16, p. 27). -/
inductive OracleTree (Ans : Type*) (Out : Type*) where
  /-- Return a deterministic output without further oracle queries. -/
  | pure (x : Out)
  /-- Sample internal randomness from `d : PMF α` and branch. -/
  | rand {α : Type} (d : PMF α) (k : α → OracleTree Ans Out)
  /-- Query the oracle once (with fresh independent randomness) and branch on the answer. -/
  | query (k : Ans → OracleTree Ans Out)

/-- Query-depth bound on an `OracleTree`: every execution path issues at most `q` oracle queries. -/
inductive OracleTree.QueryBounded {Ans Out : Type*} : ℕ → OracleTree Ans Out → Prop where
  /-- A leaf issues `0 ≤ q` queries. -/
  | pure {q : ℕ} (x : Out) : QueryBounded q (.pure x)
  /-- Internal randomness preserves the query bound. -/
  | rand {q : ℕ} {α : Type} (d : PMF α) {k : α → OracleTree Ans Out}
      (hk : ∀ a, QueryBounded q (k a)) : QueryBounded q (.rand d k)
  /-- An oracle query consumes one query from the budget `q + 1`. -/
  | query {q : ℕ} {k : Ans → OracleTree Ans Out}
      (hk : ∀ a, QueryBounded q (k a)) : QueryBounded (q + 1) (.query k)

/-- Evaluate an `OracleTree` that selects a pair of oracle-call indices `Option (ℕ × ℕ)` against a
certified oracle `O : PMF (Ans × Cert)`, exposing only `Ans` to the adversary while recording the
full `(Ans × Cert)` call history ([NguyenSetty2026], Definition 16, p. 27 & Appendix B.3, p. 53). -/
@[expose] noncomputable def OracleTree.evalCert {Ans Cert : Type*} :
    OracleTree Ans (Option (ℕ × ℕ)) → PMF (Ans × Cert) → List (Ans × Cert) →
      PMF (Option ((Ans × Cert) × (Ans × Cert)))
  | .pure none, _, _ => PMF.pure none
  | .pure (some (i, j)), _, hist =>
      PMF.pure (match hist[i]?, hist[j]? with
        | some a₁, some a₂ => some (a₁, a₂)
        | _, _ => none)
  | .rand d k, O, hist => d.bind fun a => (k a).evalCert O hist
  | .query k, O, hist => O.bind fun ac => (k ac.1).evalCert O (hist ++ [ac])

/-- Evaluate a history-indexed `OracleTree` against a plain oracle `O : PMF Ans`. -/
@[expose] noncomputable def OracleTree.evalHist {Ans : Type*} :
    OracleTree Ans (Option (ℕ × ℕ)) → PMF Ans → List Ans → PMF (Option (Ans × Ans))
  | .pure none, _, _ => PMF.pure none
  | .pure (some (i, j)), _, hist =>
      PMF.pure (match hist[i]?, hist[j]? with
        | some a₁, some a₂ => some (a₁, a₂)
        | _, _ => none)
  | .rand d k, O, hist => d.bind fun a => (k a).evalHist O hist
  | .query k, O, hist => O.bind fun a => (k a).evalHist O (hist ++ [a])

/-- Projecting certificates out of `OracleTree.evalCert` yields `OracleTree.evalHist` on the
projected oracle `O.map Prod.fst`. -/
theorem OracleTree.map_evalCert_eq_evalHist {Ans Cert : Type*} :
    ∀ (t : OracleTree Ans (Option (ℕ × ℕ))) (O : PMF (Ans × Cert)) (hist : List (Ans × Cert)),
      (t.evalCert O hist).map (Option.map (Prod.map Prod.fst Prod.fst)) =
        t.evalHist (O.map Prod.fst) (hist.map Prod.fst)
  | .pure none, _, _ => by simp [OracleTree.evalCert, OracleTree.evalHist]
  | .pure (some (i, j)), _, hist => by
    simp only [OracleTree.evalCert, OracleTree.evalHist, PMF.pure_map, List.getElem?_map]
    cases hist[i]? <;> cases hist[j]? <;> rfl
  | .rand d k, O, hist => by
    simp only [OracleTree.evalCert, OracleTree.evalHist, PMF.map_bind]
    exact congrArg (d.bind ·) (funext fun a => map_evalCert_eq_evalHist (k a) O hist)
  | .query k, O, hist => by
    simp only [OracleTree.evalCert, OracleTree.evalHist, PMF.map_bind, PMF.bind_map]
    refine congrArg (O.bind ·) (funext fun ac => ?_)
    simpa [List.map_append] using map_evalCert_eq_evalHist (k ac.1) O (hist ++ [ac])

/-- Every pair `some (p₁, p₂)` in the support of `t.evalCert O hist` (when `hist` contains only
elements of `O.support`) consists of two genuine responses `p₁, p₂ ∈ O.support`. -/
theorem OracleTree.mem_support_evalCert {Ans Cert : Type*} :
    ∀ (t : OracleTree Ans (Option (ℕ × ℕ))) (O : PMF (Ans × Cert)) (hist : List (Ans × Cert)),
      (∀ e ∈ hist, e ∈ O.support) → ∀ {p₁ p₂ : Ans × Cert},
      some (p₁, p₂) ∈ (t.evalCert O hist).support → p₁ ∈ O.support ∧ p₂ ∈ O.support
  | .pure none, _, _, _, _, _, hm => by simp [OracleTree.evalCert] at hm
  | .pure (some (i, j)), _, hist, hhist, _, _, hm => by
    simp only [OracleTree.evalCert, PMF.mem_support_pure_iff] at hm
    cases h1 : hist[i]? with
    | none => simp only [h1] at hm; cases hm
    | some a₁ =>
      cases h2 : hist[j]? with
      | none => simp only [h1, h2] at hm; cases hm
      | some a₂ =>
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨hhist _ (List.mem_of_getElem? h1), hhist _ (List.mem_of_getElem? h2)⟩
  | .rand d k, O, hist, hhist, _, _, hm => by
    simp only [OracleTree.evalCert, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨a, _, hm'⟩
    exact mem_support_evalCert (k a) O hist hhist hm'
  | .query k, O, hist, hhist, _, _, hm => by
    simp only [OracleTree.evalCert, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨ac, hac, hm'⟩
    refine mem_support_evalCert (k ac.1) O (hist ++ [ac]) (fun e he => ?_) hm'
    simp only [List.mem_append, List.mem_singleton] at he
    exact he.elim (hhist e) (fun h => h ▸ hac)

/-- Uniqueness-breaking event ([NguyenSetty2026], Definitions 16–18, pp. 27–28): two non-`⊥`
extracted witnesses differ (`w ≠ w'`). -/
@[expose] def UniquenessEvent (U W : Type*) :
    Set (Option ((Option U × Option W) × (Option U × Option W))) :=
  {o | ∃ u₁ w₁ u₂ w₂, o = some ((u₁, some w₁), (u₂, some w₂)) ∧ w₁ ≠ w₂}

/-- Probability that an execution `run : In → PMF (Option U × Option W)` outputs a valid pair
`(some u, some w)` satisfying `rel x u w` under input distribution `inDist`. -/
@[expose] noncomputable def validProb {In U W : Type*} (inDist : PMF In)
    (run : In → PMF (Option U × Option W)) (rel : In → U → W → Prop) : ℝ≥0∞ :=
  (inDist.bind fun x => (run x).map fun o => (x, o)).toOuterMeasure
    {p | ∃ u w, p.2 = (some u, some w) ∧ rel p.1 u w}

/-- Probability that an explicit extractor `E : In → PMF (Option W)` produces a valid witness
`some w` satisfying `rel x w` under input distribution `inDist`. -/
@[expose] noncomputable def extractProb {In W : Type*} (inDist : PMF In)
    (E : In → PMF (Option W)) (rel : In → W → Prop) : ℝ≥0∞ :=
  (inDist.bind fun x => (E x).map fun o => (x, o)).toOuterMeasure
    {p | ∃ w, p.2 = some w ∧ rel p.1 w}

/-- Sequential composition of stage-1 `(B' : In → PMF (Option U₂ × St₂))` and stage-2
`(P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))`. -/
@[expose] noncomputable def seqRun {In U₂ St₂ U₃ W₃ : Type*}
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃)) :
    In → PMF (Option U₃ × Option W₃) := fun x =>
  (B' x).bind fun o =>
    match o.1 with
    | none => PMF.pure (none, none)
    | some u₂ => P₂ x u₂ o.2

/-- Compose stage-1 `B'` with a stage-2 extractor `E₂`, forming the oracle `Oweak`/`Ostr`
([NguyenSetty2026], Appendix B.1, p. 41). -/
@[expose] noncomputable def extractOracle {In U₂ St₂ W₂ : Type*}
    (B' : In → PMF (Option U₂ × St₂))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂)) :
    In → PMF (Option U₂ × Option W₂) := fun x =>
  (B' x).bind fun o =>
    match o.1 with
    | none => PMF.pure (none, none)
    | some u₂ => (E₂ x u₂ o.2).map fun ow => (some u₂, ow)

/-- The instance marginal of `extractOracle B' E₂` equals the instance marginal of `B'`. -/
@[simp, scoped grind =]
theorem extractOracle_map_fst {In U₂ St₂ W₂ : Type*}
    (B' : In → PMF (Option U₂ × St₂))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂)) (x : In) :
    (extractOracle B' E₂ x).map Prod.fst = (B' x).map Prod.fst := by
  simp only [extractOracle, PMF.map_bind]
  congr 1
  funext ⟨ou, st⟩
  cases ou with
  | none => simp
  | some u₂ =>
    simp only [PMF.map_comp, Function.comp_def]
    exact PMF.map_const (E₂ x u₂ st) (some u₂)

/-- Pointwise stage-2 extraction bound lifts to `validProb (seqRun B' P₂) ≤ validProb
(extractOracle B' E₂) + ε`. -/
theorem validProb_seqRun_le_extractOracle {In U₂ St₂ U₃ W₂ W₃ : Type*} (inDist : PMF In)
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂))
    (rel₂ : In → U₂ → W₂ → Prop) (rel₃ : In → U₃ → W₃ → Prop) (ε : ℝ≥0∞)
    (hpt : ∀ x ∈ inDist.support, ∀ u st, (some u, st) ∈ (B' x).support →
      (P₂ x u st).toOuterMeasure {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃} ≤
        ((E₂ x u st).map fun ow => (some u, ow)).toOuterMeasure
          {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε) :
    validProb inDist (seqRun B' P₂) rel₃ ≤ validProb inDist (extractOracle B' E₂) rel₂ + ε := by
  have hstep : ∀ x ∈ inDist.support,
      (seqRun B' P₂ x).toOuterMeasure {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃} ≤
        (extractOracle B' E₂ x).toOuterMeasure
          {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε := by
    intro x hx
    simp only [seqRun, extractOracle, PMF.toOuterMeasure_bind_apply]
    calc ∑' o, B' x o * (match o.1 with
            | none => PMF.pure (none, none)
            | some u => P₂ x u o.2).toOuterMeasure
              {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃}
        ≤ ∑' o, B' x o * ((match o.1 with
            | none => PMF.pure (none, none)
            | some u => (E₂ x u o.2).map fun ow => (some u, ow)).toOuterMeasure
              {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε) := by
          refine tsum_le_tsum fun ⟨ou, st⟩ => ?_
          by_cases ho : (ou, st) ∈ (B' x).support
          · cases ou with
            | none => simp
            | some u => exact mul_le_mul_right (hpt x hx u st ho) _
          · have h0 : B' x (ou, st) = 0 := by simpa [PMF.mem_support_iff] using ho
            simp [h0]
      _ = _ := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, (B' x).tsum_coe, one_mul]
  simp only [validProb, PMF.toOuterMeasure_bind_apply]
  calc ∑' x, inDist x * ((seqRun B' P₂ x).map fun o => (x, o)).toOuterMeasure
          {p | ∃ u₃ w₃, p.2 = (some u₃, some w₃) ∧ rel₃ p.1 u₃ w₃}
      = ∑' x, inDist x * (seqRun B' P₂ x).toOuterMeasure
          {o | ∃ u₃ w₃, o = (some u₃, some w₃) ∧ rel₃ x u₃ w₃} :=
        tsum_congr fun x => congrArg (inDist x * ·) (by rw [PMF.toOuterMeasure_map_apply]; rfl)
    _ ≤ ∑' x, inDist x * ((extractOracle B' E₂ x).toOuterMeasure
          {o | ∃ u₂ w₂, o = (some u₂, some w₂) ∧ rel₂ x u₂ w₂} + ε) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ inDist.support
        · exact mul_le_mul_right (hstep x hx) _
        · have h0 : inDist x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [h0]
    _ = _ := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, inDist.tsum_coe, one_mul]
        congr 1
        exact tsum_congr fun x =>
          congrArg (inDist x * ·) (by rw [PMF.toOuterMeasure_map_apply]; rfl)

/-- **Sequential composition of explicit-extractor bounds** (step toward [NguyenSetty2026],
Section 4 Lemma 4, p. 22): composing an explicit stage-2 extractor `E₂` (error `ε₂`) with an
explicit stage-1 extractor `E₁` (error `ε₁`) yields `validProb ≤ extractProb E₁ + (ε₁ + ε₂)`. -/
theorem extract_seq_comp {In U₂ St₂ U₃ W₁ W₂ W₃ : Type*} (inDist : PMF In)
    (rel₁ : In → W₁ → Prop) (rel₂ : In → U₂ → W₂ → Prop) (rel₃ : In → U₃ → W₃ → Prop)
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂))
    (E₁ : In → PMF (Option W₁)) (ε₁ ε₂ : ℝ≥0∞)
    (hStage₂ : validProb inDist (seqRun B' P₂) rel₃ ≤
      validProb inDist (extractOracle B' E₂) rel₂ + ε₂)
    (hStage₁ : validProb inDist (extractOracle B' E₂) rel₂ ≤
      extractProb inDist E₁ rel₁ + ε₁) :
    validProb inDist (seqRun B' P₂) rel₃ ≤ extractProb inDist E₁ rel₁ + (ε₁ + ε₂) := by
  calc validProb inDist (seqRun B' P₂) rel₃
      ≤ validProb inDist (extractOracle B' E₂) rel₂ + ε₂ := hStage₂
    _ ≤ (extractProb inDist E₁ rel₁ + ε₁) + ε₂ := by gcongr
    _ = extractProb inDist E₁ rel₁ + (ε₁ + ε₂) := add_assoc _ _ _

/-- **Explicit-extractor Strong–Weak Composition** (step toward [NguyenSetty2026], Section 6
Theorem 12 & Appendix B.1, pp. 28, 40–42): composes an explicit stage-2 extractor `E₂` (error
`ε_ext`) and uniqueness bound for a specific adversary `adv` (`≤ ε_uniq`) with an explicit stage-1
extractor `E₁` (error `ε_str + ε_tail + Pr[adv breaks uniqueness]`). -/
theorem strong_weak_composition_fin {In U₂ St₂ U₃ W₁ W₂ W₃ : Type*} (inDist : PMF In)
    (rel₁ : In → W₁ → Prop) (rel₂' : In → U₂ → W₂ → Prop) (rel₃ : In → U₃ → W₃ → Prop)
    (B' : In → PMF (Option U₂ × St₂))
    (P₂ : In → U₂ → St₂ → PMF (Option U₃ × Option W₃))
    (E₂ : In → U₂ → St₂ → PMF (Option W₂))
    (E₁ : In → PMF (Option W₁))
    (adv : In → OracleTree (Option U₂ × Option W₂) (Option (ℕ × ℕ)))
    (ε_str ε_ext ε_tail ε_uniq : ℝ≥0∞)
    (hStage₂ : validProb inDist (seqRun B' P₂) rel₃ ≤
      validProb inDist (extractOracle B' E₂) rel₂' + ε_ext)
    (hStage₁ : validProb inDist (extractOracle B' E₂) rel₂' ≤
      extractProb inDist E₁ rel₁ + ε_str + ε_tail +
        (inDist.bind fun x =>
          (adv x).evalHist (extractOracle B' E₂ x) []).toOuterMeasure (UniquenessEvent U₂ W₂))
    (hUniq : (inDist.bind fun x =>
        (adv x).evalHist (extractOracle B' E₂ x) []).toOuterMeasure (UniquenessEvent U₂ W₂) ≤
      ε_uniq) :
    validProb inDist (seqRun B' P₂) rel₃ ≤
      extractProb inDist E₁ rel₁ + ε_str + ε_ext + ε_tail + ε_uniq := by
  calc validProb inDist (seqRun B' P₂) rel₃
      ≤ validProb inDist (extractOracle B' E₂) rel₂' + ε_ext := hStage₂
    _ ≤ (extractProb inDist E₁ rel₁ + ε_str + ε_tail + ε_uniq) + ε_ext := by
        have h1 : validProb inDist (extractOracle B' E₂) rel₂' ≤
            extractProb inDist E₁ rel₁ + ε_str + ε_tail + ε_uniq :=
          hStage₁.trans (by gcongr)
        gcongr
    _ = extractProb inDist E₁ rel₁ + ε_str + ε_ext + ε_tail + ε_uniq := by
        ac_rfl

/-! #### Bounded-Retry Uniqueness Reduction (Appendix B.2 Core) -/

private theorem mul_one_sub_pow_le_inv (p : ℝ) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    p * (1 - p) ^ n ≤ 1 / (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := Real.one_sub_pow_mul_one_add_mul_le_one hp1 n
  rw [le_div_iff₀ hnPos]
  nlinarith [pow_nonneg (show 0 ≤ 1 - p by linarith) n]

private def retryStep {α : Type*} (P : α → Bool) : ℕ → ℕ → OracleTree α (Option (ℕ × ℕ))
  | _, 0 => .pure none
  | idx, n + 1 => .query fun a₂ => if P a₂ then .pure (some (0, idx)) else retryStep P (idx + 1) n

private theorem retryStep_queryBounded {α : Type*} (P : α → Bool) :
    ∀ (idx n : ℕ), (retryStep P idx n).QueryBounded n
  | _, 0 => .pure none
  | idx, n + 1 => .query fun a₂ => by
    split_ifs
    · exact .pure _
    · exact retryStep_queryBounded P (idx + 1) n

/-- Finite-`N` truncation of the unbounded-until-success EPT uniqueness adversary `S_uniq` from
[NguyenSetty2026], Appendix B.2 (pp. 46–48): draws `a₁ ← O` (index `0`); if `E a₁` holds, retries
`O` up to `N` times (rather than unboundedly until success) until `P a₂` holds and selects the
call-index pair `(0, k)`. -/
def retryUniquenessTree {α : Type*} (N : ℕ) (P E : α → Bool) :
    OracleTree α (Option (ℕ × ℕ)) :=
  .query fun a₁ => if E a₁ then retryStep P 1 N else .pure none

/-- `retryUniquenessTree N P E` issues at most `N + 1` oracle queries on every branch. -/
theorem retryUniquenessTree_queryBounded {α : Type*} (N : ℕ) (P E : α → Bool) :
    (retryUniquenessTree N P E).QueryBounded (N + 1) :=
  .query fun a₁ => by
    split_ifs
    · exact retryStep_queryBounded P 1 N
    · exact .pure none

private theorem retryStep_hist_congr {α : Type*} (O : PMF α) (P : α → Bool) :
    ∀ (N : ℕ) (h₁ h₂ : List α), h₁[0]? = h₂[0]? →
      (retryStep P h₁.length N).evalHist O h₁ = (retryStep P h₂.length N).evalHist O h₂
  | 0, _, _, _ => rfl
  | N + 1, h₁, h₂, h0 => by
    simp only [retryStep, OracleTree.evalHist]
    congr 1; funext a₂
    cases hP : P a₂ with
    | true =>
      have h0' : (h₁ ++ [a₂])[0]? = (h₂ ++ [a₂])[0]? := by
        cases h₁ <;> cases h₂ <;> simp_all
      simp only [↓reduceIte, OracleTree.evalHist, h0', List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    | false =>
      have h0' : (h₁ ++ [a₂])[0]? = (h₂ ++ [a₂])[0]? := by
        cases h₁ <;> cases h₂ <;> simp_all
      simpa only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton] using
        retryStep_hist_congr O P N (h₁ ++ [a₂]) (h₂ ++ [a₂]) h0'

private theorem toOuterMeasure_retryStep_eq {α : Type*} (O : PMF α) (P : α → Bool) (a₁ : α)
    (Q : α → Prop) (hQP : ∀ a, Q a → P a = true) :
    ∀ (N : ℕ) (hist : List α), hist[0]? = some a₁ →
      (((retryStep P hist.length N).evalHist O hist).toOuterMeasure
          {o | ∃ a₂, o = some (a₁, a₂) ∧ Q a₂}).toReal =
        (O.toOuterMeasure {a | Q a}).toReal *
          ∑ k ∈ Finset.range N, (1 - (O.toOuterMeasure {a | P a = true}).toReal) ^ k
  | 0, _, _ => by simp [retryStep, OracleTree.evalHist]
  | N + 1, hist, h0 => by
    have hpos : 0 < hist.length := by cases hist with | nil => simp at h0 | cons _ _ => simp
    have h0app : ∀ b, (hist ++ [b])[0]? = some a₁ := fun b => by
      rw [List.getElem?_append_left hpos]; exact h0
    have hbind : ((retryStep P hist.length (N + 1)).evalHist O hist).toOuterMeasure
        {o | ∃ a₂, o = some (a₁, a₂) ∧ Q a₂} =
        O.toOuterMeasure {a | Q a} +
          O.toOuterMeasure {a | P a = false} *
            ((retryStep P (hist.length + 1) N).evalHist O (hist ++ [a₁])).toOuterMeasure
              {o | ∃ a₂, o = some (a₁, a₂) ∧ Q a₂} := by
      rw [retryStep, OracleTree.evalHist, PMF.toOuterMeasure_bind_apply,
        PMF.toOuterMeasure_apply (s := {a | Q a}),
        PMF.toOuterMeasure_apply (s := {a | P a = false}),
        ← ENNReal.tsum_mul_right, ← tsum_add]
      refine tsum_congr fun a₂ => ?_
      cases hP : P a₂ with
      | true =>
        simp only [↓reduceIte, OracleTree.evalHist, h0app a₂,
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq,
          true_and, exists_eq_left']
        rw [Set.indicator_of_notMem (by simp [hP] : a₂ ∉ {a | P a = false}), zero_mul, add_zero]
        by_cases hQ : Q a₂ <;> simp [Set.indicator, hQ]
      | false =>
        have hnotQ : a₂ ∉ {a | Q a} := fun hq => by simpa [hP] using hQP a₂ hq
        have hcongr := retryStep_hist_congr O P N (hist ++ [a₂]) (hist ++ [a₁])
          ((h0app a₂).trans (h0app a₁).symm)
        simp only [List.length_append, List.length_singleton] at hcongr
        simp only [Bool.false_eq_true, ↓reduceIte, hcongr,
          Set.indicator_of_notMem hnotQ, zero_add,
          Set.indicator_of_mem (show a₂ ∈ {a | P a = false} from hP)]
    have hcomp : (O.toOuterMeasure {a | P a = false}).toReal =
        1 - (O.toOuterMeasure {a | P a = true}).toReal := by
      have hcompl : {a : α | P a = false} = {a : α | P a = true}ᶜ := by ext a; cases P a <;> simp
      rw [hcompl]
      linarith [Probability.PMF.toOuterMeasure_toReal_add_compl O {a : α | P a = true}]
    have ih := toOuterMeasure_retryStep_eq O P a₁ Q hQP N (hist ++ [a₁]) (h0app a₁)
    simp only [List.length_append, List.length_singleton] at ih
    rw [hbind]
    ennreal_to_real
    rw [hcomp, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring

private theorem retryStep_pointwise_le {U W : Type*} (O : PMF (Option U × Option W))
    (P E : (Option U × Option W) → Bool) (ε_test : ℝ≥0∞) (htestTop : ε_test ≠ ⊤)
    (hErrSub : ∀ a, E a = true → P a = true) (hSuccSome : ∀ a, P a = true → a.2.isSome)
    (hAgree : ∀ a₁ ∈ O.support, E a₁ = true →
      O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2} ≤ ε_test)
    {N : ℕ} {a₁ : Option U × Option W} (hsup : a₁ ∈ O.support) (hE : E a₁ = true) :
    let p : ℝ := (O.toOuterMeasure {a | P a = true}).toReal
    let g : ℝ := ∑ k ∈ Finset.range N, (1 - p) ^ k
    (1 : ℝ) ≤ (1 - p) ^ N + ε_test.toReal * g +
      (((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure (UniquenessEvent U W)).toReal := by
  intro p g
  have hp1 : p ≤ 1 := Probability.PMF.toOuterMeasure_toReal_le_one O {a | P a = true}
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) k
  have hq2 := toOuterMeasure_retryStep_eq O P a₁ (fun a₂ => P a₂ = true ∧ a₂.2 ≠ a₁.2)
    (fun _ h => h.1) N [a₁] rfl
  have heq : O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2} +
      O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 ≠ a₁.2} = O.toOuterMeasure {a | P a = true} := by
    simp only [PMF.toOuterMeasure_apply, ← tsum_add]
    exact tsum_congr fun a₂ => by
      by_cases hS : P a₂ = true <;> by_cases he : a₂.2 = a₁.2 <;> simp [Set.indicator, hS, he]
  have hqsum : (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2}).toReal +
      (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 ≠ a₁.2}).toReal = p := by
    rw [← ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
      (Probability.PMF.toOuterMeasure_ne_top _ _), heq]
  have hq1_le : (O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2}).toReal ≤ ε_test.toReal :=
    ENNReal.toReal_mono htestTop (hAgree a₁ hsup hE)
  have hq2_le : (((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure
      {o | ∃ a₂, o = some (a₁, a₂) ∧ P a₂ = true ∧ a₂.2 ≠ a₁.2}).toReal ≤
      (((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure (UniquenessEvent U W)).toReal := by
    refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun o ho => ?_)
    rcases ho with ⟨a₂, rfl, hS₂, hne⟩
    rcases Option.isSome_iff_exists.mp (hSuccSome a₁ (hErrSub a₁ hE)) with ⟨w₁, hw₁⟩
    rcases Option.isSome_iff_exists.mp (hSuccSome a₂ hS₂) with ⟨w₂, hw₂⟩
    exact ⟨a₁.1, w₁, a₂.1, w₂, by cases a₁; cases a₂; simp_all, fun h => hne (by rw [hw₁, hw₂, h])⟩
  rw [show [a₁].length = 1 from rfl] at hq2
  rw [hq2] at hq2_le
  nlinarith [mul_neg_geom_sum (1 - p) N, mul_le_mul_of_nonneg_right hq1_le hg0]

private theorem retryUniqueness_pointwise {U W : Type*} (O : PMF (Option U × Option W))
    (P E : (Option U × Option W) → Bool) (ε_test : ℝ≥0∞) (htestTop : ε_test ≠ ⊤)
    (hErrSub : ∀ a, E a = true → P a = true) (hSuccSome : ∀ a, P a = true → a.2.isSome)
    (hAgree : ∀ a₁ ∈ O.support, E a₁ = true →
      O.toOuterMeasure {a₂ | P a₂ = true ∧ a₂.2 = a₁.2} ≤ ε_test)
    {N : ℕ} (hN : 1 ≤ N) :
    O.toOuterMeasure {a | E a = true} ≤
      ε_test + (N : ℝ≥0∞)⁻¹ +
        ((retryUniquenessTree N P E).evalHist O []).toOuterMeasure (UniquenessEvent U W) := by
  let p : ℝ := (O.toOuterMeasure {a | P a = true}).toReal
  let g : ℝ := ∑ k ∈ Finset.range N, (1 - p) ^ k
  let c : ℝ := (1 - p) ^ N + ε_test.toReal * g
  have hp1 : p ≤ 1 := Probability.PMF.toOuterMeasure_toReal_le_one O {a | P a = true}
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) k
  have hc0 : 0 ≤ c := add_nonneg (pow_nonneg (by linarith) N) (mul_nonneg ENNReal.toReal_nonneg hg0)
  have hsum : O.toOuterMeasure {a | E a = true} ≤
      O.toOuterMeasure {a | E a = true} * ENNReal.ofReal c +
        ((retryUniquenessTree N P E).evalHist O []).toOuterMeasure (UniquenessEvent U W) := by
    rw [PMF.toOuterMeasure_apply]
    refine (tsum_le_tsum (g := fun a₁ => Set.indicator {a | E a = true} (⇑O) a₁ * ENNReal.ofReal c +
        O a₁ * (if E a₁ = true then
          ((retryStep P 1 N).evalHist O [a₁]).toOuterMeasure (UniquenessEvent U W) else 0))
        fun a₁ => ?_).trans_eq ?_
    · by_cases hE : E a₁ = true
      · by_cases hsup : a₁ ∈ O.support
        · dsimp only
          rw [Set.indicator_of_mem hE, ite_eq_left hE, ← mul_add]
          refine le_mul_of_one_le_right zero_le ?_
          have hstep := retryStep_pointwise_le (N := N) O P E ε_test htestTop hErrSub hSuccSome
            hAgree hsup hE
          ennreal_to_real
          exact hstep
        · simp [Set.indicator, hE, show O a₁ = 0 by simpa [PMF.mem_support_iff] using hsup]
      · simp [Set.indicator, hE]
    · rw [tsum_add, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]
      congr 1
      simp only [retryUniquenessTree, OracleTree.evalHist, List.nil_append,
        PMF.toOuterMeasure_bind_apply]
      exact tsum_congr fun a₁ => by
        by_cases h : E a₁ = true <;> simp [h, OracleTree.evalHist, UniquenessEvent]
  have hNinvTop : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  have ha_le_p : (O.toOuterMeasure {a | E a = true}).toReal ≤ p :=
    ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun a ha => hErrSub a ha)
  have hterm1 := (mul_le_mul_of_nonneg_right ha_le_p (pow_nonneg (by linarith) N)).trans
    (mul_one_sub_pow_le_inv p hp1 hN)
  have hR : (O.toOuterMeasure {a | E a = true}).toReal ≤
      (O.toOuterMeasure {a | E a = true}).toReal * c +
        (((retryUniquenessTree N P E).evalHist O []).toOuterMeasure
          (UniquenessEvent U W)).toReal := by
    simpa [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0,
      Probability.PMF.toOuterMeasure_ne_top, ENNReal.ofReal_ne_top, ENNReal.mul_ne_top] using
      ENNReal.toReal_mono (by finiteness) hsum
  ennreal_to_real
  rw [← one_div]
  nlinarith [mul_neg_geom_sum (1 - p) N, mul_le_mul_of_nonneg_right ha_le_p hg0,
    pow_nonneg (show 0 ≤ 1 - p by linarith) N, ENNReal.toReal_nonneg (a := ε_test)]

/-- **Finite-retry uniqueness bound** (finite-`N` truncation of [NguyenSetty2026], Appendix B.2,
pp. 46–48, where the paper's unbounded-until-success EPT loop `S_uniq` incurs zero truncation tail):
for any oracle `O : In → PMF (Option U × Option W)` and any finite retry cap `N ≥ 1`, if every
erroneous execution `a₁` (`Err x a₁ = true`, with `Err ⊆ Succ` and `a₁.2.isSome`) has pairwise
agreement probability `≤ ε_test`, then `Pr[Err] ≤ ε_test + 1 / N + Pr[retryUniquenessTree N breaks
uniqueness]`, where `retryUniquenessTree N` makes at most `N + 1` queries and the additive `1 / N`
tail is introduced by the finite-`N` cutoff (`1 / poly(λ)` rather than `negl(λ)` for polynomial
`N`). -/
theorem retryUniqueness_bound_fin {In U W : Type*} (inDist : PMF In)
    (O : In → PMF (Option U × Option W))
    (Succ Err : In → (Option U × Option W) → Bool)
    (ε_test : ℝ≥0∞)
    (hErrSub : ∀ x a, Err x a = true → Succ x a = true)
    (hSuccSome : ∀ x a, Succ x a = true → a.2.isSome)
    (hAgree : ∀ x ∈ inDist.support, ∀ a₁ ∈ (O x).support, Err x a₁ = true →
      (O x).toOuterMeasure {a₂ | Succ x a₂ = true ∧ a₂.2 = a₁.2} ≤ ε_test)
    {N : ℕ} (hN : 1 ≤ N) :
    (inDist.bind fun x => (O x).map fun a => (x, a)).toOuterMeasure {p | Err p.1 p.2 = true} ≤
      ε_test + (N : ℝ≥0∞)⁻¹ +
        (inDist.bind fun x =>
          (retryUniquenessTree N (Succ x) (Err x)).evalHist (O x) []).toOuterMeasure
            (UniquenessEvent U W) := by
  rcases eq_or_ne ε_test ⊤ with rfl | htestTop
  · simp
  calc (inDist.bind fun x => (O x).map fun a => (x, a)).toOuterMeasure {p | Err p.1 p.2 = true}
      = ∑' x, inDist x * (O x).toOuterMeasure {a | Err x a = true} := by
        rw [PMF.toOuterMeasure_bind_apply]
        exact tsum_congr fun x =>
          congrArg (inDist x * ·) (by rw [PMF.toOuterMeasure_map_apply]; rfl)
    _ ≤ ∑' x, inDist x * (ε_test + (N : ℝ≥0∞)⁻¹ +
          ((retryUniquenessTree N (Succ x) (Err x)).evalHist (O x) []).toOuterMeasure
            (UniquenessEvent U W)) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ inDist.support
        · exact mul_le_mul_right (retryUniqueness_pointwise (O x) (Succ x) (Err x) ε_test htestTop
            (hErrSub x) (hSuccSome x) (hAgree x hx) hN) _
        · have h0 : inDist x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [h0]
    _ = ε_test + (N : ℝ≥0∞)⁻¹ +
          (inDist.bind fun x =>
            (retryUniquenessTree N (Succ x) (Err x)).evalHist (O x) []).toOuterMeasure
              (UniquenessEvent U W) := by
        simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, inDist.tsum_coe, one_mul,
          PMF.toOuterMeasure_bind_apply]

end StrongWeakComposition

/-! ### Section 2: Special Sets `SS(C, ℓ)` and Coordinate-Wise Extraction (Theorem 7) -/

section CoordinateWiseExtraction

/-- Coordinate-`i` equivalence relation `x ≡_i y` ([NguyenSetty2026], Definition 12, p. 22):
`x` and `y` differ on coordinate `i` and agree on every other coordinate `j ≠ i`. -/
@[expose] def DiffersAt {C : Type*} {ℓ : ℕ} (i : Fin ℓ) (x y : Fin ℓ → C) : Prop :=
  x i ≠ y i ∧ ∀ j : Fin ℓ, j ≠ i → x j = y j

/-- Special set membership `(c, c_1, ..., c_ℓ) ∈ SS(C, ℓ)` ([NguyenSetty2026], Definition 12,
p. 22): for every `i : Fin ℓ`, `c ≡_i c_i`. -/
@[expose] def IsSpecialSet {C : Type*} {ℓ : ℕ} (c : Fin ℓ → C) (cs : Fin ℓ → Fin ℓ → C) : Prop :=
  ∀ i : Fin ℓ, DiffersAt i c (cs i)

/-- Output tuple of the coordinate-wise extractor ([NguyenSetty2026], Theorem 7, p. 22). -/
structure CoordWiseOutput (C W : Type*) (ℓ : ℕ) where
  /-- Base challenge vector `c ∈ C^ℓ`. -/
  baseChal : Fin ℓ → C
  /-- Base accepting witness `w`. -/
  baseWit : W
  /-- Forked challenge vectors `c^{(i)} ∈ C^ℓ` for each `i : Fin ℓ`. -/
  forkChal : Fin ℓ → Fin ℓ → C
  /-- Forked accepting witnesses `w^{(i)}` for each `i : Fin ℓ`. -/
  forkWit : Fin ℓ → W

private noncomputable def lineDist {C W : Type*} [Fintype C] [Nonempty C] {ℓ : ℕ}
    (A : (Fin ℓ → C) → PMF W) (c : Fin ℓ → C) (i : Fin ℓ) : PMF (C × W) :=
  (PMF.uniformOfFintype C).bind fun x => (A (Function.update c i x)).map fun w => (x, w)

open Classical in
private noncomputable def coordWiseBody {C W : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) (c : Fin ℓ → C) (w : W) :
    PMF (Option (CoordWiseOutput C W ℓ)) :=
  if _hV : V c w then
    if hpos : ∀ i : Fin ℓ, ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
        cw ∈ (lineDist A c i).support then
      (Probability.PMF.piFin fun i : Fin ℓ =>
        (lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} (hpos i)).map
        fun forks =>
          if ∀ i : Fin ℓ, (forks i).1 ≠ c i then
            some ⟨c, w, fun i => Function.update c i (forks i).1, fun i => (forks i).2⟩
          else none
    else PMF.pure none
  else PMF.pure none

private noncomputable def coordWiseExtractorAt {C W : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop)
    (c : Fin ℓ → C) : PMF (Option (CoordWiseOutput C W ℓ)) :=
  (A c).bind (coordWiseBody A V c)

/-- **Idealized coordinate-wise extractor** (step toward [NguyenSetty2026], Theorem 7, p. 22):
samples a base pair `(c, w)` uniformly, and upon acceptance `V c w`, draws an independent accepting
pair `(x_i, w_i)` via `PMF.filter` and `Cslib.Probability.PMF.piFin` along each coordinate line
`i : Fin ℓ`; outputs `some` iff every coordinate forks (`x_i ≠ c i`). -/
noncomputable def coordWiseExtractor {C W : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) :
    PMF (Option (CoordWiseOutput C W ℓ)) :=
  (PMF.uniformOfFintype (Fin ℓ → C)).bind (coordWiseExtractorAt A V)

/-- Every `some` output of `coordWiseExtractor` satisfies base acceptance, all `ℓ` forked
acceptances, and special-set membership `IsSpecialSet`. -/
theorem coordWiseExtractor_valid_of_mem_support {C W : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop)
    {out : CoordWiseOutput C W ℓ}
    (hmem : some out ∈ (coordWiseExtractor A V).support) :
    V out.baseChal out.baseWit ∧
    (∀ i : Fin ℓ, V (out.forkChal i) (out.forkWit i)) ∧
    IsSpecialSet out.baseChal out.forkChal := by
  classical
  simp only [coordWiseExtractor, coordWiseExtractorAt, coordWiseBody,
    PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨c, _, w, _, hinner⟩
  by_cases hV : V c w
  · rw [dite_eq_left hV] at hinner
    by_cases hpos : ∀ i : Fin ℓ, ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
        cw ∈ (lineDist A c i).support
    · rw [dite_eq_left hpos, PMF.mem_support_map_iff] at hinner
      rcases hinner with ⟨forks, hforksMem, hEq⟩
      split_ifs at hEq with hdiff
      · injection hEq with hOut
        subst hOut
        refine ⟨hV, fun i => ?_, fun i => ⟨by simpa [Function.update_self] using (hdiff i).symm,
          fun j hj => by simp [Function.update_of_ne hj]⟩⟩
        have hmem_i := (Probability.PMF.mem_support_piFin_iff _ forks).mp hforksMem i
        exact ((PMF.mem_support_filter_iff _).mp hmem_i).1
    · rw [dite_eq_right hpos] at hinner; simp at hinner
  · rw [dite_eq_right hV] at hinner; simp at hinner

private theorem lineDist_exists_accept {C W : Type*} [Fintype C] [Nonempty C]
    {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) {c : Fin ℓ → C} {w : W}
    (hw : w ∈ (A c).support) (hV : V c w) (i : Fin ℓ) :
    ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2}, cw ∈ (lineDist A c i).support := by
  refine ⟨(c i, w), by simpa [Function.update_eq_self] using hV, ?_⟩
  simp only [lineDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  exact ⟨c i, by simp, w, by simpa [Function.update_eq_self] using hw, rfl⟩

private theorem lineAvg_sum_div_le {C : Type*} [Fintype C] [Nonempty C] {ℓ : ℕ}
    (p : (Fin ℓ → C) → ℝ≥0∞) (hp : ∀ c, p c ≤ 1) (i : Fin ℓ) :
    (∑ c : Fin ℓ → C, (Fintype.card C : ℝ≥0∞)⁻¹ ^ ℓ *
      (p c * (p c / ∑ x : C, p (Function.update c i x)))) ≤ (Fintype.card C : ℝ≥0∞)⁻¹ := by
  classical
  cases ℓ with
  | zero => exact i.elim0
  | succ m =>
    let q : ℝ≥0∞ := (Fintype.card C : ℝ≥0∞)⁻¹
    let e := Equiv.piSplitAt i (fun _ : Fin (m + 1) => C)
    let term : (Fin (m + 1) → C) → ℝ≥0∞ := fun c => p c * (p c / ∑ x : C, p (Function.update c i x))
    rw [Fintype.sum_equiv e _ (fun z => q ^ (m + 1) * term (e.symm z))
        (fun c => by simp only [term, q, Equiv.symm_apply_apply]),
      Fintype.sum_prod_type_right]
    refine (Finset.sum_le_sum (g := fun _ => q ^ (m + 1)) fun rest _ => by
      have hupd : ∀ x₀ x : C, Function.update (e.symm (x₀, rest)) i x = e.symm (x, rest) :=
        fun _ x => e.injective (Prod.ext (by simp [e, Equiv.piSplitAt])
          (funext fun j => by simp [e, Equiv.piSplitAt, j.property]))
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right zero_le ((Finset.sum_le_sum fun x₀ _ => by
        simpa only [term, hupd] using mul_le_of_le_one_left zero_le (hp _)).trans ?_)
      rw [← ENNReal.sum_div]
      exact ENNReal.div_self_le_one).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ, ← mul_assoc, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel,
      Nat.cast_pow, ← mul_pow, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_pow, one_mul]

private theorem filter_lineDist_hit_eq {C W : Type*} [Fintype C] [Nonempty C] {ℓ : ℕ}
    (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) (c : Fin ℓ → C) (i : Fin ℓ)
    (hpos : ∃ cw ∈ {cw : C × W | V (Function.update c i cw.1) cw.2},
      cw ∈ (lineDist A c i).support) :
    ((lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} hpos).toOuterMeasure
        {cw | cw.1 = c i} =
      (A c).toOuterMeasure {w | V c w} /
        (∑ x : C, (A (Function.update c i x)).toOuterMeasure
          {w | V (Function.update c i x) w}) := by
  classical
  have hlineEq : (lineDist A c i).toOuterMeasure {cw | V (Function.update c i cw.1) cw.2} =
      (Fintype.card C : ℝ≥0∞)⁻¹ *
        ∑ x : C, (A (Function.update c i x)).toOuterMeasure {w | V (Function.update c i x) w} := by
    rw [lineDist, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      simp [PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply]
  have hinter : (lineDist A c i).toOuterMeasure
      ({cw | V (Function.update c i cw.1) cw.2} ∩ {cw | cw.1 = c i}) =
      (Fintype.card C : ℝ≥0∞)⁻¹ * (A c).toOuterMeasure {w | V c w} := by
    rw [lineDist, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.sum_eq_single (c i)]
    · rw [PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply, Function.update_eq_self]
      congr 2; ext w; simp [Function.update_eq_self]
    · exact fun x _ hx => by
        simp [PMF.toOuterMeasure_map_apply, show (fun w => (x, w)) ⁻¹'
          ({cw | V (Function.update c i cw.1) cw.2} ∩ {cw | cw.1 = c i}) = ∅ by ext w; simp [hx]]
    · exact fun hm => absurd (Finset.mem_univ _) hm
  rw [← ENNReal.mul_div_mul_left _ _
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card C)))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := C)))),
    ← hinter, ← hlineEq,
    ← Probability.PMF.toOuterMeasure_filter_mul_eq_inter (lineDist A c i) _ _ hpos,
    ENNReal.mul_div_cancel_right (let ⟨cw, hcwV, hcwS⟩ := hpos
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).not.mpr
        (Set.not_disjoint_iff.mpr ⟨cw, hcwS, hcwV⟩))
      (Probability.PMF.toOuterMeasure_ne_top _ _)]

private theorem coordWiseExtractor_pointwise {C W : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] {ℓ : ℕ} (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop)
    (c : Fin ℓ → C) :
    let p : (Fin ℓ → C) → ℝ≥0∞ := fun c' => (A c').toOuterMeasure {w | V c' w}
    p c ≤ (coordWiseExtractorAt A V c).toOuterMeasure {o | o.isSome} +
      p c * ∑ i : Fin ℓ, (p c / ∑ x : C, p (Function.update c i x)) := by
  classical
  intro p
  let err : ℝ≥0∞ := ∑ i : Fin ℓ, (p c / ∑ x : C, p (Function.update c i x))
  rw [coordWiseExtractorAt, PMF.toOuterMeasure_bind_apply]
  refine (PMF.toOuterMeasure_apply _ _).trans_le
    ((tsum_le_tsum (g := fun w => A c w * (coordWiseBody A V c w).toOuterMeasure {o | o.isSome} +
        Set.indicator {w | V c w} (⇑(A c)) w * err) fun w => ?_).trans_eq
      (by rw [tsum_add, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]))
  by_cases hV : V c w
  · by_cases hw : w ∈ (A c).support
    · have hpos := fun i => lineDist_exists_accept A V hw hV i
      simp only [Set.indicator_of_mem (s := {w | V c w}) hV, ← mul_add]
      refine le_mul_of_one_le_right zero_le ?_
      let ds := fun i : Fin ℓ =>
        (lineDist A c i).filter {cw | V (Function.update c i cw.1) cw.2} (hpos i)
      have hmap : (coordWiseBody A V c w).toOuterMeasure {o | o.isSome} =
          (Probability.PMF.piFin ds).toOuterMeasure {f | ∀ i, (f i).1 ≠ c i} := by
        simp only [coordWiseBody, dite_eq_left hV, dite_eq_left hpos, PMF.toOuterMeasure_map_apply]
        congr 1; ext f; by_cases h : ∀ i, (f i).1 ≠ c i <;> simp [h]
      exact ((Eq.trans_le (by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe])
          (MeasureTheory.measure_mono fun f _ =>
            (em (∀ i, (f i).1 ≠ c i)).imp_right not_forall_not.mp)).trans
        (MeasureTheory.measure_union_le _ _)).trans (add_le_add (le_of_eq hmap.symm)
          ((Probability.PMF.toOuterMeasure_piFin_exists_le ds fun i => {cw | cw.1 = c i}).trans_eq
            (Finset.sum_congr rfl fun i _ => filter_lineDist_hit_eq A V c i (hpos i))))
    · simp [Set.indicator, hV, show A c w = 0 by simpa [PMF.mem_support_iff] using hw]
  · simp [Set.indicator, hV]

/-- **Idealized Coordinate-Wise Extraction Bound** (step toward [NguyenSetty2026], Section 4
Theorem 7, p. 22): for any finite nonempty challenge set `C`, length `ℓ`, prover
`A : (Fin ℓ → C) → PMF W`, and acceptance predicate `V : (Fin ℓ → C) → W → Prop`, the acceptance
probability of `A` on a uniform challenge `c ← C^ℓ` is bounded by the success probability of
`coordWiseExtractor A V` plus `ℓ / |C|`. -/
theorem coordWiseExtractor_sound {C W : Type*} [Fintype C] [Nonempty C] [DecidableEq C] {ℓ : ℕ}
    (A : (Fin ℓ → C) → PMF W) (V : (Fin ℓ → C) → W → Prop) :
    ((PMF.uniformOfFintype (Fin ℓ → C)).bind fun c =>
        (A c).map fun w => (c, w)).toOuterMeasure {cw | V cw.1 cw.2} ≤
      (coordWiseExtractor A V).toOuterMeasure {o | o.isSome} +
        (ℓ : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  classical
  let q : ℝ≥0∞ := (Fintype.card C : ℝ≥0∞)⁻¹
  let p : (Fin ℓ → C) → ℝ≥0∞ := fun c => (A c).toOuterMeasure {w | V c w}
  have hunif : ∀ c : Fin ℓ → C, PMF.uniformOfFintype (Fin ℓ → C) c = q ^ ℓ := fun _ => by
    simp [q, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  calc ∑ c : Fin ℓ → C, PMF.uniformOfFintype (Fin ℓ → C) c *
          ((A c).map fun w => (c, w)).toOuterMeasure {cw | V cw.1 cw.2}
      = ∑ c : Fin ℓ → C, q ^ ℓ * p c :=
        Finset.sum_congr rfl fun c _ => by rw [hunif, PMF.toOuterMeasure_map_apply]; rfl
    _ ≤ (coordWiseExtractor A V).toOuterMeasure {o | o.isSome} +
          ∑ i : Fin ℓ, ∑ c : Fin ℓ → C, q ^ ℓ *
            (p c * (p c / ∑ x : C, p (Function.update c i x))) := by
        refine (Finset.sum_le_sum fun c _ =>
          mul_le_mul_right (coordWiseExtractor_pointwise A V c) _).trans_eq ?_
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [coordWiseExtractor, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.sum_comm]
        exact congrArg (· + _) (Finset.sum_congr rfl fun c _ => by rw [hunif])
    _ ≤ (coordWiseExtractor A V).toOuterMeasure {o | o.isSome} +
          (ℓ : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) :=
        (add_le_add_right (Finset.sum_le_sum fun i _ =>
          lineAvg_sum_div_le p (fun c => Probability.PMF.toOuterMeasure_le_one (A c) _) i)
          _).trans_eq (by simp [div_eq_mul_inv])

end CoordinateWiseExtraction

end Cslib.Crypto.Protocols.Neo
