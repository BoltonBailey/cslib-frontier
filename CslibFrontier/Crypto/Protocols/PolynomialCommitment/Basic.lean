/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.LinearCombination
public import CslibFrontier.Computability.Interactive.Plain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Polynomial commitment schemes, evaluation batching, and the Ligero matrix-code IOP core

A polynomial commitment scheme (`Cslib.Crypto.Protocols.PolyCommitScheme`) commits to a polynomial
from an admissible class `ValidPoly` and opens evaluations `eval p z = y` with short proofs
[Kate, Zaverucha and Goldberg][KateZaveruchaGoldberg2010]. Its core security properties are
evaluation completeness (`PolyCommitScheme.EvalComplete`, requiring both that the returned
`Opening.value` equals `eval p z` and that `verifyEval` accepts `(op.value, op.proof)`), perfect
commitment binding (`PolyCommitScheme.CommitmentBinding`), and perfect evaluation binding at each
query point (`PolyCommitScheme.EvaluationBinding`). For keyed scheme families whose binding is
computational rather than perfect, `PolyCommitScheme.CommitmentCollision`,
`PolyCommitScheme.EvalEquivocation`, `PolyCommitScheme.commitmentBindingGame`, and
`PolyCommitScheme.evalBindingGame` package the single-instance binding games over
`Cslib.Crypto.Game` against an adversary that receives only the public parameters `pub k`.
Pointwise dominance lemmas (`succProbability_commitmentBindingGame_le`,
`succProbability_evalBindingGame_le`) reduce binding success probability to
`PolyCommitScheme.witnessGame` via an explicit public-key extractor `extract`, and asymptotic
binding reductions (`commitmentBindingGame_indistinguishable_of_witnessGame`,
`evalBindingGame_indistinguishable_of_witnessGame`) transfer `Game.Indistinguishable` only when the
caller certifies that composing `extract` preserves adversary admissibility.

When a prover claims `k` evaluations `eval (p i) z = y i` at a point `z`, random-linear-combination
batching (`Cslib.Crypto.Protocols.batchEvalReduction`) samples a uniform challenge vector
`r : Fin k → F` and reduces the `k` claims to the single linear combination
`∑ i, r i * eval (p i) z = ∑ i, r i * y i` [Chiesa and Yogev][ChiesaYogev2024]. When any single
claimed evaluation is false (`eval (p i₀) z ≠ y i₀`), the discrepancy
`∑ i, r i * (eval (p i) z - y i)` is a surjective additive homomorphism of `r : Fin k → F` onto `F`,
so it is uniformly distributed on `F` (`uniformOfFintype_map_linearComb`) and vanishes with
probability *exactly* `1 / |F|` (`toOuterMeasure_batchEval_sub_eq_zero`,
`toOuterMeasure_batchEval_eq`, `batchEvalReduction_sound`).

In the Ligero matrix-code interactive oracle proof [Ames, Hazay, Ishai and
Venkitasubramaniam][AmesHazayIshaiVenkitasubramaniam2017], [Chiesa and Yogev][ChiesaYogev2024], a
witness vector is reshaped into an `m × l` matrix `U : Matrix (Fin m) (Fin l) F` and encoded
row-wise by a linear generator matrix `G : Matrix (Fin l) (Fin n) F` into `M = U * G`. To check
proximity and row-wise consistency, the verifier sends a random challenge `r : Fin m → F`, the
prover replies with the row combination `v = ligeroRowComb r U = r ᵥ* U : Fin l → F`, and the
verifier checks `(v ᵥ* G) j = (r ᵥ* M) j` at queried columns `j` (`ligeroColumnCheck`,
`ligeroEvalCheck`). Associativity of vector-matrix multiplication (`Matrix.vecMul_vecMul`) gives
perfect completeness (`ligeroRowComb_mul`). If some row `i₀` has `M i₀ j ≠ ((U i₀) ᵥ* G) j`, the
honest row combination `r ᵥ* U` passes the check at column `j` with probability exactly `1 / |F|`
(`toOuterMeasure_ligeroRowComb_eq`), and against every prover the verifier accepts a response
equal to `r ᵥ* U` with probability at most `1 / |F|`
(`LigeroMatrixIOP.columnReduction_honestResponse_sound`).

This module formalizes one column check as an interactive reduction
(`LigeroMatrixIOP.columnReduction`): the column `j` is the input statement, `M` is a parameter of
the verifier rather than an oracle, the response `v` is read in full, and the output relation
`LigeroMatrixIOP.relOut` directly fixes `v = ligeroRowComb r L.U` against the witness matrix `L.U`.
Consequently, `LigeroMatrixIOP.columnReduction_honestResponse_rbrSound` and
`LigeroMatrixIOP.columnReduction_honestResponse_sound` bound only the probability of an accepted
*honest-response* output `(r, r ᵥ* L.U)` — a cheating prover sending `v ≠ r ᵥ* L.U` can pass
`ligeroColumnCheck` at a single column with probability `1`. Full cheating-prover interleaved
proximity and linear-evaluation soundness against arbitrary responses `v` are formalized in
`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroProximity`.

## Main definitions

* `Cslib.Crypto.Protocols.PolyCommitScheme`: syntax of a polynomial commitment scheme.
* `Cslib.Crypto.Protocols.PolyCommitScheme.Opening`: an evaluation opening, a claimed value and
  its proof.
* `Cslib.Crypto.Protocols.PolyCommitScheme.EvalComplete`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.OpenValueCorrect`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.CommitmentBinding`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.EvaluationBinding`: completeness and perfect binding
  predicates.
* `Cslib.Crypto.Protocols.PolyCommitScheme.CommitmentCollision`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.EvalEquivocation`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.IsCommitmentCollision`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.isCommitmentCollision`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.IsEvalEquivocation`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.isEvalEquivocation`: structured binding-break records
  and winning predicates.
* `Cslib.Crypto.Protocols.PolyCommitScheme.commitmentBindingGame`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.evalBindingGame`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.witnessGame`: public-keyed binding and witness-search
  `Cslib.Crypto.Game` experiments.
* `Cslib.Crypto.Protocols.PolyCommitScheme.direct`: canonical degree-bounded polynomial commitment.
* `Cslib.Crypto.Protocols.batchEvalReduction`: public-coin interactive reduction batching `k`
  evaluation claims into a single random linear combination.
* `Cslib.Crypto.Protocols.ligeroRowComb`, `Cslib.Crypto.Protocols.ligeroEval`,
  `Cslib.Crypto.Protocols.ligeroColumnCheck`, `Cslib.Crypto.Protocols.ligeroEvalCheck`,
  `Cslib.Crypto.Protocols.LigeroMatrixIOP`: Ligero matrix-code operations, column/evaluation
  checks, and interactive reduction.

## Main results

* `Cslib.Crypto.Protocols.PolyCommitScheme.EvaluationBinding.eq_eval_of_verifyEval`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.EvaluationBinding.commitmentBinding_of_eval_inj`:
  evaluation binding forces any valid opening of an honest commitment to equal `eval p z` and
  implies commitment binding when evaluations separate valid polynomials.
* `Cslib.Crypto.Protocols.PolyCommitScheme.succProbability_commitmentBindingGame_eq_zero`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.succProbability_evalBindingGame_eq_zero`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.succProbability_commitmentBindingGame_le`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.succProbability_evalBindingGame_le`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.commitmentBindingGame_indistinguishable_of_witnessGame`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.evalBindingGame_indistinguishable_of_witnessGame`:
  zero-advantage perfect binding, concrete extractor advantage dominance, and
  admissibility-certified asymptotic binding reductions.
* `Cslib.Probability.uniformOfFintype_map_linearComb`,
  `Cslib.Probability.toOuterMeasure_uniform_linearComb_eq_zero`: a random linear combination
  of a nonzero vector over a finite field is uniform and vanishes with exact probability `1 / |F|`.
* `Cslib.Crypto.Protocols.batchEvalReduction_complete`,
  `Cslib.Crypto.Protocols.batchEvalReduction_rbrSound`,
  `Cslib.Crypto.Protocols.batchEvalReduction_sound`: completeness and `1 / |F|` soundness of random
  linear combination evaluation batching.
* `Cslib.Crypto.Protocols.ligeroRowComb_mul`,
  `Cslib.Crypto.Protocols.toOuterMeasure_ligeroRowComb_eq`,
  `Cslib.Crypto.Protocols.LigeroMatrixIOP.columnReduction_complete`,
  `Cslib.Crypto.Protocols.LigeroMatrixIOP.columnReduction_honestResponse_rbrSound`,
  `Cslib.Crypto.Protocols.LigeroMatrixIOP.columnReduction_honestResponse_sound`: Ligero matrix-code
  completeness, and honest-response-only soundness for `LigeroMatrixIOP.relOut`.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010]
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
open scoped BigOperators ENNReal NNReal Matrix

universe u

/-! ### Polynomial commitment scheme interface -/

/-- An evaluation opening: the claimed value of a committed polynomial at a query point, with the
proof that the verifier checks against the commitment. -/
structure PolyCommitScheme.Opening (F Proof : Type u) where
  /-- The claimed evaluation. -/
  value : F
  /-- The opening proof. -/
  proof : Proof

/-- A polynomial commitment scheme over polynomial representation `Poly`, commitment randomness
`Randomness`, evaluation point type `Point`, value type `F`, commitment type `Commit`, and opening
proof type `Proof` [Kate, Zaverucha and Goldberg][KateZaveruchaGoldberg2010]. -/
structure PolyCommitScheme (Poly Randomness Point F Commit Proof : Type u) where
  /-- Evaluate a polynomial at a query point. -/
  eval : Poly → Point → F
  /-- Admissibility / degree-bound predicate on committed polynomials. -/
  ValidPoly : Poly → Prop
  /-- Commit to a polynomial using explicit randomness. -/
  commit : Poly → Randomness → Commit
  /-- Open a committed polynomial at a point, returning the claimed value and an opening proof. -/
  openEval : Poly → Randomness → Point → PolyCommitScheme.Opening F Proof
  /-- Deterministic verification of a claimed evaluation `(y, π)` at point `z` against `c`. -/
  verifyEval : Commit → Point → F → Proof → Bool

namespace PolyCommitScheme

variable {Poly Randomness Point F Commit Proof : Type u}
  (S : PolyCommitScheme Poly Randomness Point F Commit Proof)

/-- The proposition that the verifier accepts opening `(y, π)` for commitment `c` at point `z`. -/
@[expose] def AcceptsEval (c : Commit) (z : Point) (y : F) (π : Proof) : Prop :=
  S.verifyEval c z y π = true

@[simp, scoped grind =]
theorem acceptsEval_iff (c : Commit) (z : Point) (y : F) (π : Proof) :
    S.AcceptsEval c z y π ↔ S.verifyEval c z y π = true :=
  Iff.rfl

instance (c : Commit) (z : Point) (y : F) (π : Proof) : Decidable (S.AcceptsEval c z y π) :=
  inferInstanceAs (Decidable (S.verifyEval c z y π = true))

/-- Evaluation completeness: for every valid polynomial `p`, commitment randomness `r`, and query
point `z`, the honest opening `op := openEval p r z` returns the true evaluation
`op.value = eval p z` and is accepted by `verifyEval (commit p r) z op.value op.proof`. -/
@[expose] def EvalComplete : Prop :=
  ∀ p r z, S.ValidPoly p →
    (S.openEval p r z).value = S.eval p z ∧
    S.verifyEval (S.commit p r) z (S.openEval p r z).value (S.openEval p r z).proof = true

/-- Honest opening value correctness: the value of `openEval p r z` is `eval p z`. -/
@[expose] def OpenValueCorrect : Prop :=
  ∀ p r z, S.ValidPoly p → (S.openEval p r z).value = S.eval p z

/-- Perfect commitment binding: no two distinct valid polynomials produce the same commitment. -/
@[expose] def CommitmentBinding : Prop :=
  ∀ p₁ r₁ p₂ r₂, S.ValidPoly p₁ → S.ValidPoly p₂ →
    S.commit p₁ r₁ = S.commit p₂ r₂ → p₁ = p₂

/-- Perfect evaluation binding: at any query point `z`, no commitment `c` has two accepting openings
`(y₁, π₁)` and `(y₂, π₂)` for distinct values `y₁ ≠ y₂`. -/
@[expose] def EvaluationBinding : Prop :=
  ∀ c z y₁ π₁ y₂ π₂,
    S.verifyEval c z y₁ π₁ = true → S.verifyEval c z y₂ π₂ = true → y₁ = y₂

/-- A commitment-binding collision candidate for a `PolyCommitScheme`: two polynomials paired with
their commitment randomness. -/
@[ext] structure CommitmentCollision (Poly Randomness : Type u) where
  /-- First polynomial. -/
  poly₁ : Poly
  /-- Commitment randomness for `poly₁`. -/
  rand₁ : Randomness
  /-- Second polynomial. -/
  poly₂ : Poly
  /-- Commitment randomness for `poly₂`. -/
  rand₂ : Randomness

/-- An evaluation-binding equivocation candidate for a `PolyCommitScheme`: a commitment, a query
point, and two claimed openings `(value₁, proof₁)` and `(value₂, proof₂)`. -/
@[ext] structure EvalEquivocation (Point F Commit Proof : Type u) where
  /-- Target commitment. -/
  commitment : Commit
  /-- Query point. -/
  point : Point
  /-- First claimed evaluation value. -/
  value₁ : F
  /-- Opening proof for `value₁`. -/
  proof₁ : Proof
  /-- Second claimed evaluation value. -/
  value₂ : F
  /-- Opening proof for `value₂`. -/
  proof₂ : Proof

/-- Predicate that `col` is a valid commitment-binding collision for `S`: both polynomials are
valid, distinct, and yield the same commitment. -/
@[expose] def IsCommitmentCollision (col : CommitmentCollision Poly Randomness) : Prop :=
  S.ValidPoly col.poly₁ ∧ S.ValidPoly col.poly₂ ∧ col.poly₁ ≠ col.poly₂ ∧
    S.commit col.poly₁ col.rand₁ = S.commit col.poly₂ col.rand₂

instance [DecidableEq Poly] [DecidableEq Commit] [DecidablePred S.ValidPoly]
    (col : CommitmentCollision Poly Randomness) : Decidable (S.IsCommitmentCollision col) :=
  inferInstanceAs
    (Decidable (S.ValidPoly col.poly₁ ∧ S.ValidPoly col.poly₂ ∧ col.poly₁ ≠ col.poly₂ ∧
      S.commit col.poly₁ col.rand₁ = S.commit col.poly₂ col.rand₂))

/-- Boolean test for `IsCommitmentCollision`. -/
@[expose] def isCommitmentCollision [DecidableEq Poly] [DecidableEq Commit]
    [DecidablePred S.ValidPoly] (col : CommitmentCollision Poly Randomness) : Bool :=
  decide (S.IsCommitmentCollision col)

/-- `isCommitmentCollision` accepts iff `IsCommitmentCollision` holds. -/
@[simp, scoped grind =]
theorem isCommitmentCollision_eq_true [DecidableEq Poly] [DecidableEq Commit]
    [DecidablePred S.ValidPoly] (col : CommitmentCollision Poly Randomness) :
    S.isCommitmentCollision col = true ↔ S.IsCommitmentCollision col :=
  decide_eq_true_iff

/-- Predicate that `eqv` is a valid evaluation-binding equivocation for `S`: the two claimed
values differ and both openings are accepted for `eqv.commitment` at `eqv.point`. -/
@[expose] def IsEvalEquivocation (eqv : EvalEquivocation Point F Commit Proof) : Prop :=
  eqv.value₁ ≠ eqv.value₂ ∧
    S.verifyEval eqv.commitment eqv.point eqv.value₁ eqv.proof₁ = true ∧
    S.verifyEval eqv.commitment eqv.point eqv.value₂ eqv.proof₂ = true

instance [DecidableEq F] (eqv : EvalEquivocation Point F Commit Proof) :
    Decidable (S.IsEvalEquivocation eqv) :=
  inferInstanceAs
    (Decidable (eqv.value₁ ≠ eqv.value₂ ∧
      S.verifyEval eqv.commitment eqv.point eqv.value₁ eqv.proof₁ = true ∧
      S.verifyEval eqv.commitment eqv.point eqv.value₂ eqv.proof₂ = true))

/-- Boolean test for `IsEvalEquivocation`. -/
@[expose] def isEvalEquivocation [DecidableEq F]
    (eqv : EvalEquivocation Point F Commit Proof) : Bool :=
  decide (S.IsEvalEquivocation eqv)

/-- `isEvalEquivocation` accepts iff `IsEvalEquivocation` holds. -/
@[simp, scoped grind =]
theorem isEvalEquivocation_eq_true [DecidableEq F]
    (eqv : EvalEquivocation Point F Commit Proof) :
    S.isEvalEquivocation eqv = true ↔ S.IsEvalEquivocation eqv :=
  decide_eq_true_iff

variable {S}

/-- Perfect commitment binding is equivalent to the absence of any `CommitmentCollision`. -/
theorem commitmentBinding_iff_not_isCommitmentCollision :
    S.CommitmentBinding ↔ ∀ col, ¬ S.IsCommitmentCollision col := by
  constructor
  · intro hbind col ⟨hp₁, hp₂, hne, hcomm⟩
    exact hne (hbind col.poly₁ col.rand₁ col.poly₂ col.rand₂ hp₁ hp₂ hcomm)
  · intro hno p₁ r₁ p₂ r₂ hp₁ hp₂ hcomm
    by_contra hne
    exact hno ⟨p₁, r₁, p₂, r₂⟩ ⟨hp₁, hp₂, hne, hcomm⟩

/-- Perfect evaluation binding is equivalent to the absence of any `EvalEquivocation`. -/
theorem evaluationBinding_iff_not_isEvalEquivocation :
    S.EvaluationBinding ↔ ∀ eqv, ¬ S.IsEvalEquivocation eqv := by
  constructor
  · intro hbind eqv ⟨hne, hv₁, hv₂⟩
    exact hne (hbind eqv.commitment eqv.point eqv.value₁ eqv.proof₁ eqv.value₂ eqv.proof₂ hv₁ hv₂)
  · intro hno c z y₁ π₁ y₂ π₂ hv₁ hv₂
    by_contra hne
    exact hno ⟨c, z, y₁, π₁, y₂, π₂⟩ ⟨hne, hv₁, hv₂⟩

/-- Evaluation completeness implies honest opening value correctness. -/
theorem EvalComplete.openValueCorrect (hcomp : S.EvalComplete) : S.OpenValueCorrect :=
  fun p r z hp => (hcomp p r z hp).1

/-- Under `EvalComplete`, both components of `openEval p r z` verify. -/
theorem EvalComplete.verifyEval_openEval (hcomp : S.EvalComplete)
    {p : Poly} (hp : S.ValidPoly p) (r : Randomness) (z : Point) :
    S.verifyEval (S.commit p r) z (S.openEval p r z).value (S.openEval p r z).proof = true :=
  (hcomp p r z hp).2

/-- Under `EvalComplete`, the honest opening proof verifies for `eval p z`. -/
theorem EvalComplete.verifyEval_eval (hcomp : S.EvalComplete)
    {p : Poly} (hp : S.ValidPoly p) (r : Randomness) (z : Point) :
    S.verifyEval (S.commit p r) z (S.eval p z) (S.openEval p r z).proof = true := by
  rw [← (hcomp p r z hp).1]
  exact (hcomp p r z hp).2

/-- Under `EvalComplete` and `EvaluationBinding`, any accepting opening `(y, π)` for an honest
commitment `commit p r` to a valid polynomial `p` must satisfy `y = eval p z`. -/
theorem EvaluationBinding.eq_eval_of_verifyEval (hbind : S.EvaluationBinding)
    (hcomp : S.EvalComplete) {p : Poly} (hp : S.ValidPoly p) (r : Randomness) (z : Point)
    {y : F} {π : Proof} (hver : S.verifyEval (S.commit p r) z y π = true) :
    y = S.eval p z :=
  hbind (S.commit p r) z y π (S.eval p z) (S.openEval p r z).proof hver
    (hcomp.verifyEval_eval hp r z)

/-- If evaluation completeness and evaluation binding hold, and valid polynomials are determined by
their evaluations, then commitment binding holds. -/
theorem EvaluationBinding.commitmentBinding_of_eval_inj (hbind : S.EvaluationBinding)
    (hcomp : S.EvalComplete)
    (hinj : ∀ p₁ p₂, S.ValidPoly p₁ → S.ValidPoly p₂ →
      (∀ z, S.eval p₁ z = S.eval p₂ z) → p₁ = p₂) :
    S.CommitmentBinding :=
  fun p₁ r₁ p₂ r₂ hp₁ hp₂ hcomm => hinj p₁ p₂ hp₁ hp₂ fun z =>
    hbind.eq_eval_of_verifyEval hcomp hp₂ r₂ z (hcomm ▸ hcomp.verifyEval_eval hp₁ r₁ z)

/-! #### Keyed binding games and admissibility-certified reductions -/

/-- Single-instance commitment-binding experiment for a public-keyed polynomial commitment family:
draws setup state `k ← setup`, gives only the public parameters `pub k` to `adversary`, and accepts
iff `adversary` outputs a valid commitment-binding collision for `scheme (pub k)`. -/
@[expose] noncomputable def commitmentBindingGame
    {Key PubKey Poly Randomness Point F Commit Proof : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof)
    [DecidableEq Poly] [DecidableEq Commit] [∀ pk, DecidablePred (scheme pk).ValidPoly]
    (adversary : PubKey → ProbComp (CommitmentCollision Poly Randomness)) : Game := do
  let k ← setup
  let col ← ProbComp.eval (adversary (pub k))
  return (scheme (pub k)).isCommitmentCollision col

/-- Single-instance evaluation-binding experiment for a public-keyed polynomial commitment family:
draws setup state `k ← setup`, gives only the public parameters `pub k` to `adversary`, and accepts
iff `adversary` outputs a valid evaluation-binding equivocation for `scheme (pub k)`. -/
@[expose] noncomputable def evalBindingGame
    {Key PubKey Poly Randomness Point F Commit Proof : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof)
    [DecidableEq F]
    (adversary : PubKey → ProbComp (EvalEquivocation Point F Commit Proof)) : Game := do
  let k ← setup
  let eqv ← ProbComp.eval (adversary (pub k))
  return (scheme (pub k)).isEvalEquivocation eqv

/-- Single-instance witness-search experiment: draws setup state `k ← setup`, gives public
parameters `pub k` to `solver`, and accepts iff `Hard k w = true` for the returned witness `w`. -/
@[expose] noncomputable def witnessGame
    {Key PubKey Witness : Type}
    (setup : PMF Key) (pub : Key → PubKey) (Hard : Key → Witness → Bool)
    (solver : PubKey → ProbComp Witness) : Game := do
  let k ← setup
  let w ← ProbComp.eval (solver (pub k))
  return Hard k w

private theorem succProbability_bind_eq_zero_of_false {Key α : Type}
    (setup : PMF Key) (f : Key → PMF α) (p : Key → α → Bool)
    (hfalse : ∀ k ∈ setup.support, ∀ a, p k a = false) :
    Game.succProbability (setup.bind fun k => (f k).bind fun a => PMF.pure (p k a)) = 0 := by
  have hzero : (setup.bind fun k => (f k).bind fun a => PMF.pure (p k a)) true = 0 := by
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro k
    by_cases hk : k ∈ setup.support
    · rw [PMF.bind_apply]
      have hinner : (∑' a, f k a * PMF.pure (p k a) true) = 0 := by
        rw [tsum_eq_zero_iff]
        intro a
        simp [hfalse k hk a]
      rw [hinner, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hk
      rw [hk, zero_mul]
  simp [Game.succProbability, hzero]

private theorem succProbability_bind_le_map {Key α Witness : Type}
    (setup : PMF Key) (f : Key → PMF α) (p : Key → α → Bool) (q : Key → Witness → Bool)
    (g : Key → α → Witness)
    (himp : ∀ k ∈ setup.support, ∀ a, p k a = true → q k (g k a) = true) :
    Game.succProbability (setup.bind fun k => (f k).bind fun a => PMF.pure (p k a)) ≤
      Game.succProbability
        (setup.bind fun k => ((f k).map (g k)).bind fun w => PMF.pure (q k w)) := by
  have hle : (setup.bind fun k => (f k).bind fun a => PMF.pure (p k a)) true ≤
      (setup.bind fun k => ((f k).map (g k)).bind fun w => PMF.pure (q k w)) true := by
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : k ∈ setup.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun a => ?_
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases hp : p k a
      · simp
      · simp [himp k hk a hp]
    · rw [PMF.mem_support_iff, not_not] at hk
      simp [hk]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) hle

/-- Perfect commitment binding on `setup.support` forces zero success probability in
`commitmentBindingGame` against every (even unbounded) adversary. -/
theorem succProbability_commitmentBindingGame_eq_zero
    {Key PubKey Poly Randomness Point F Commit Proof : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof)
    [DecidableEq Poly] [DecidableEq Commit] [∀ pk, DecidablePred (scheme pk).ValidPoly]
    (hbind : ∀ k ∈ setup.support, (scheme (pub k)).CommitmentBinding)
    (adversary : PubKey → ProbComp (CommitmentCollision Poly Randomness)) :
    (commitmentBindingGame setup pub scheme adversary).succProbability = 0 := by
  refine succProbability_bind_eq_zero_of_false setup
    (fun k => ProbComp.eval (adversary (pub k)))
    (fun k col => (scheme (pub k)).isCommitmentCollision col)
    fun k hk col => ?_
  rw [Bool.eq_false_iff]
  intro htrue
  exact (commitmentBinding_iff_not_isCommitmentCollision.mp (hbind k hk) col)
    ((scheme (pub k)).isCommitmentCollision_eq_true col |>.mp htrue)

/-- Perfect evaluation binding on `setup.support` forces zero success probability in
`evalBindingGame` against every (even unbounded) adversary. -/
theorem succProbability_evalBindingGame_eq_zero
    {Key PubKey Poly Randomness Point F Commit Proof : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof)
    [DecidableEq F]
    (hbind : ∀ k ∈ setup.support, (scheme (pub k)).EvaluationBinding)
    (adversary : PubKey → ProbComp (EvalEquivocation Point F Commit Proof)) :
    (evalBindingGame setup pub scheme adversary).succProbability = 0 := by
  refine succProbability_bind_eq_zero_of_false setup
    (fun k => ProbComp.eval (adversary (pub k)))
    (fun k eqv => (scheme (pub k)).isEvalEquivocation eqv)
    fun k hk eqv => ?_
  rw [Bool.eq_false_iff]
  intro htrue
  exact (evaluationBinding_iff_not_isEvalEquivocation.mp (hbind k hk) eqv)
    ((scheme (pub k)).isEvalEquivocation_eq_true eqv |>.mp htrue)

/-- Concrete commitment-binding advantage bound from an explicit public-key extractor `extract`:
if for every `k ∈ setup.support`, every valid commitment collision for `scheme (pub k)` maps via
`extract (pub k)` to a witness satisfying `Hard k`, then every adversary's success probability in
`commitmentBindingGame` is at most the witness-search success probability of
`fun pk => extract pk <$> adversary pk`. Applying a computational hardness assumption requires
additionally proving that this composed solver belongs to the assumed adversary class. -/
theorem succProbability_commitmentBindingGame_le
    {Key PubKey Poly Randomness Point F Commit Proof Witness : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof)
    [DecidableEq Poly] [DecidableEq Commit] [∀ pk, DecidablePred (scheme pk).ValidPoly]
    (Hard : Key → Witness → Bool)
    (extract : PubKey → CommitmentCollision Poly Randomness → Witness)
    (hextract : ∀ k ∈ setup.support, ∀ col,
      (scheme (pub k)).IsCommitmentCollision col → Hard k (extract (pub k) col) = true)
    (adversary : PubKey → ProbComp (CommitmentCollision Poly Randomness)) :
    (commitmentBindingGame setup pub scheme adversary).succProbability ≤
      (witnessGame setup pub Hard (fun pk => extract pk <$> adversary pk)).succProbability := by
  simpa only [commitmentBindingGame, witnessGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_map] using
    succProbability_bind_le_map setup (fun k => ProbComp.eval (adversary (pub k)))
      (fun k col => (scheme (pub k)).isCommitmentCollision col) Hard (fun k => extract (pub k))
      fun k hk col hcol => hextract k hk col
        (((scheme (pub k)).isCommitmentCollision_eq_true col).mp hcol)

/-- Concrete evaluation-binding advantage bound from an explicit public-key extractor `extract`:
if for every `k ∈ setup.support`, every valid evaluation equivocation for `scheme (pub k)` maps via
`extract (pub k)` to a witness satisfying `Hard k`, then every adversary's success probability in
`evalBindingGame` is at most the witness-search success probability of
`fun pk => extract pk <$> adversary pk`. Applying a computational hardness assumption requires
additionally proving that this composed solver belongs to the assumed adversary class. -/
theorem succProbability_evalBindingGame_le
    {Key PubKey Poly Randomness Point F Commit Proof Witness : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof)
    [DecidableEq F]
    (Hard : Key → Witness → Bool)
    (extract : PubKey → EvalEquivocation Point F Commit Proof → Witness)
    (hextract : ∀ k ∈ setup.support, ∀ eqv,
      (scheme (pub k)).IsEvalEquivocation eqv → Hard k (extract (pub k) eqv) = true)
    (adversary : PubKey → ProbComp (EvalEquivocation Point F Commit Proof)) :
    (evalBindingGame setup pub scheme adversary).succProbability ≤
      (witnessGame setup pub Hard (fun pk => extract pk <$> adversary pk)).succProbability := by
  simpa only [evalBindingGame, witnessGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_map] using
    succProbability_bind_le_map setup (fun k => ProbComp.eval (adversary (pub k)))
      (fun k eqv => (scheme (pub k)).isEvalEquivocation eqv) Hard (fun k => extract (pub k))
      fun k hk eqv heqv => hextract k hk eqv
        (((scheme (pub k)).isEvalEquivocation_eq_true eqv).mp heqv)

/-- Asymptotic commitment-binding reduction via `Game.Indistinguishable`: if `witnessGame` is hard
for `SourceAdmissible` solvers, `extract` maps every valid commitment collision (in the support of
`setup n`) to a `Hard n k`-witness using only public parameters `pub n k`, and composing `extract`
preserves admissibility (`hadmissible`), then `commitmentBindingGame` is indistinguishable from
`PMF.pure false` for `TargetAdmissible` adversaries. -/
theorem commitmentBindingGame_indistinguishable_of_witnessGame
    {Key PubKey Poly Randomness Point F Commit Proof Witness : Type}
    {setup : ℕ → PMF Key} {pub : ℕ → Key → PubKey}
    {scheme : ℕ → PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof}
    [DecidableEq Poly] [DecidableEq Commit] [∀ n pk, DecidablePred (scheme n pk).ValidPoly]
    {Hard : ℕ → Key → Witness → Bool}
    {SourceAdmissible : (ℕ → PubKey → ProbComp Witness) → Prop}
    {TargetAdmissible : (ℕ → PubKey → ProbComp (CommitmentCollision Poly Randomness)) → Prop}
    (hHard : Game.Indistinguishable
      (fun solver n => witnessGame (setup n) (pub n) (Hard n) (solver n))
      (fun _ _ => PMF.pure false) SourceAdmissible)
    (extract : ℕ → PubKey → CommitmentCollision Poly Randomness → Witness)
    (hadmissible : ∀ adversary, TargetAdmissible adversary →
      SourceAdmissible (fun n pk => extract n pk <$> adversary n pk))
    (hextract : ∀ n, ∀ k ∈ (setup n).support, ∀ col,
      (scheme n (pub n k)).IsCommitmentCollision col →
      Hard n k (extract n (pub n k) col) = true) :
    Game.Indistinguishable
      (fun adversary n => commitmentBindingGame (setup n) (pub n) (scheme n) (adversary n))
      (fun _ _ => PMF.pure false) TargetAdmissible :=
  hHard.of_succProbability_reduction
    (fun adversary n pk => extract n pk <$> adversary n pk) hadmissible
    fun adversary _ n =>
      succProbability_commitmentBindingGame_le (setup n) (pub n) (scheme n) (Hard n) (extract n)
        (hextract n) (adversary n)

/-- Asymptotic evaluation-binding reduction via `Game.Indistinguishable`: if `witnessGame` is hard
for `SourceAdmissible` solvers, `extract` maps every valid evaluation equivocation (in the support
of `setup n`) to a `Hard n k`-witness using only public parameters `pub n k`, and composing
`extract` preserves admissibility (`hadmissible`), then `evalBindingGame` is indistinguishable from
`PMF.pure false` for `TargetAdmissible` adversaries. -/
theorem evalBindingGame_indistinguishable_of_witnessGame
    {Key PubKey Poly Randomness Point F Commit Proof Witness : Type}
    {setup : ℕ → PMF Key} {pub : ℕ → Key → PubKey}
    {scheme : ℕ → PubKey → PolyCommitScheme Poly Randomness Point F Commit Proof}
    [DecidableEq F]
    {Hard : ℕ → Key → Witness → Bool}
    {SourceAdmissible : (ℕ → PubKey → ProbComp Witness) → Prop}
    {TargetAdmissible : (ℕ → PubKey → ProbComp (EvalEquivocation Point F Commit Proof)) → Prop}
    (hHard : Game.Indistinguishable
      (fun solver n => witnessGame (setup n) (pub n) (Hard n) (solver n))
      (fun _ _ => PMF.pure false) SourceAdmissible)
    (extract : ℕ → PubKey → EvalEquivocation Point F Commit Proof → Witness)
    (hadmissible : ∀ adversary, TargetAdmissible adversary →
      SourceAdmissible (fun n pk => extract n pk <$> adversary n pk))
    (hextract : ∀ n, ∀ k ∈ (setup n).support, ∀ eqv,
      (scheme n (pub n k)).IsEvalEquivocation eqv →
      Hard n k (extract n (pub n k) eqv) = true) :
    Game.Indistinguishable
      (fun adversary n => evalBindingGame (setup n) (pub n) (scheme n) (adversary n))
      (fun _ _ => PMF.pure false) TargetAdmissible :=
  hHard.of_succProbability_reduction
    (fun adversary n pk => extract n pk <$> adversary n pk) hadmissible
    fun adversary _ n =>
      succProbability_evalBindingGame_le (setup n) (pub n) (scheme n) (Hard n) (extract n)
        (hextract n) (adversary n)

/-- The canonical transparent degree-bounded polynomial commitment scheme over `Polynomial F`, in
which the commitment is the polynomial itself and verification checks the degree bound and direct
evaluation. -/
@[expose] def direct (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    PolyCommitScheme (Polynomial F) Unit F F (Polynomial F) Unit where
  eval p z := p.eval z
  ValidPoly p := p.natDegree ≤ d
  commit p _ := p
  openEval p _ z := { value := p.eval z, proof := () }
  verifyEval c z y _ := decide (c.natDegree ≤ d ∧ c.eval z = y)

instance (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    DecidablePred (direct F d).ValidPoly :=
  fun p => inferInstanceAs (Decidable (p.natDegree ≤ d))

/-- `PolyCommitScheme.direct` satisfies `EvalComplete` (both honest value correctness and
verification). -/
theorem direct_evalComplete (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    (direct F d).EvalComplete :=
  fun _ _ _ hp => ⟨rfl, by simpa [direct] using hp⟩

/-- `PolyCommitScheme.direct` satisfies `OpenValueCorrect`. -/
theorem direct_openValueCorrect (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    (direct F d).OpenValueCorrect :=
  fun _ _ _ _ => rfl

/-- `PolyCommitScheme.direct` satisfies perfect `CommitmentBinding`. -/
theorem direct_commitmentBinding (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    (direct F d).CommitmentBinding :=
  fun _ _ _ _ _ _ h => h

/-- `PolyCommitScheme.direct` satisfies perfect `EvaluationBinding`. -/
theorem direct_evaluationBinding (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    (direct F d).EvaluationBinding := fun _ _ _ _ _ _ hv₁ hv₂ => by
  simp only [direct, decide_eq_true_eq] at hv₁ hv₂
  exact hv₁.2.symm.trans hv₂.2

end PolyCommitScheme

/-! ### Random linear combination evaluation-batching reduction -/

section BatchEval

variable {Poly Point F : Type} {k : ℕ}

/-- The single verifier-challenge round for batching `k` polynomial evaluation claims. -/
abbrev batchEvalSpec (k : ℕ) (F : Type) : Spec := [.verifier (Fin k → F)]

/-- A batched evaluation claim: the challenge vector `r : Fin k → F` and the claimed linear
combination `v : F`. -/
abbrev BatchEvalClaim (k : ℕ) (F : Type) : Type := (Fin k → F) × F

/-- The input relation for batching `k` evaluation claims at `z`: all `k` claimed values `y i` match
`eval (p i) z`. -/
@[expose] def batchEvalRelIn (eval : Poly → Point → F) (p : Fin k → Poly) (z : Point) :
    (Fin k → F) → Unit → Prop :=
  fun y _ => ∀ i, eval (p i) z = y i

/-- The output relation after sampling the batching weights `r : Fin k → F`: the single linear
combination `∑ i, r i * eval (p i) z` equals the batched value. -/
@[expose] def batchEvalRelOut [Semiring F] (eval : Poly → Point → F) (p : Fin k → Poly)
    (z : Point) : BatchEvalClaim k F → Unit → Prop :=
  fun c _ => (∑ i, c.1 i * eval (p i) z) = c.2

/-- If `eval (p i₀) z ≠ y i₀` for some `i₀ : Fin k`, then over uniform `r : Fin k → F`, the
probability that `∑ i, r i * (eval (p i) z - y i) = 0` is *exactly* `1 / |F|`. -/
theorem toOuterMeasure_batchEval_sub_eq_zero [Field F] [Fintype F] (eval : Poly → Point → F)
    (p : Fin k → Poly) (z : Point) (y : Fin k → F) {i₀ : Fin k} (hne : eval (p i₀) z ≠ y i₀) :
    (PMF.uniformOfFintype (Fin k → F)).toOuterMeasure
        {r | ∑ i, r i * (eval (p i) z - y i) = 0} =
      1 / (Fintype.card F : ℝ≥0∞) :=
  toOuterMeasure_uniform_linearComb_eq_zero (sub_ne_zero.mpr hne)

/-- If `eval (p i₀) z ≠ y i₀` for some `i₀ : Fin k`, then over uniform `r : Fin k → F`, the
probability that the batched linear combinations agree (`∑ i, r i * eval (p i) z = ∑ i, r i * y i`)
is *exactly* `1 / |F|`. -/
theorem toOuterMeasure_batchEval_eq [Field F] [Fintype F] (eval : Poly → Point → F)
    (p : Fin k → Poly) (z : Point) (y : Fin k → F) {i₀ : Fin k} (hne : eval (p i₀) z ≠ y i₀) :
    (PMF.uniformOfFintype (Fin k → F)).toOuterMeasure
        {r | ∑ i, r i * eval (p i) z = ∑ i, r i * y i} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hset : {r : Fin k → F | ∑ i, r i * eval (p i) z = ∑ i, r i * y i} =
      {r : Fin k → F | ∑ i, r i * (eval (p i) z - y i) = 0} := by
    ext r
    simp only [Set.mem_ofPred_eq, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rw [hset]
  exact toOuterMeasure_batchEval_sub_eq_zero eval p z y hne

/-- **Random linear combination evaluation-batching reduction** [Chiesa and Yogev][ChiesaYogev2024]:
given a vector of `k` claimed evaluations `y : Fin k → F` for `(p i)` at `z`, the verifier samples
a uniform challenge vector `r : Fin k → F` and outputs the single linear-combination claim
`(r, ∑ i, r i * y i)`. -/
noncomputable def batchEvalReduction [Field F] [Fintype F] (_eval : Poly → Point → F)
    (_p : Fin k → Poly) (_z : Point) :
    Reduction OracleSpec.empty OracleSpec.empty (batchEvalSpec k F)
      (Fin k → F) Unit (BatchEvalClaim k F) Unit where
  prover y _ :=
    pure (show (Fin k → F) → ProbOracleComp OracleSpec.empty (BatchEvalClaim k F × Unit) from
      fun r => pure ((r, ∑ i, r i * y i), ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin k → F), ())
      decide := fun y c => pure (some (c.1, ∑ i, c.1 i * y i)) }

theorem batchEvalReduction_outputOn [Field F] [Fintype F] (eval : Poly → Point → F)
    (p : Fin k → Poly) (z : Point) (y : Fin k → F) (τ : Transcript (batchEvalSpec k F)) :
    (batchEvalReduction eval p z).verifier.outputOn y τ = some (τ.1, ∑ i, τ.1 i * y i) := by
  rfl

/-- **Completeness of random linear combination batching**: when all `k` claimed evaluations are
correct (`∀ i, eval (p i) z = y i`), the batched claim holds with probability `1` (error `0`). -/
theorem batchEvalReduction_complete [Field F] [Fintype F] (eval : Poly → Point → F)
    (p : Fin k → Poly) (z : Point) :
    (batchEvalReduction eval p z).Complete World.plain
      (batchEvalRelIn eval p z) (batchEvalRelOut eval p z) 0 := by
  intro y _ hy
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [batchEvalReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq
    ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ⟨rfl, ?_⟩))
  exact Finset.sum_congr rfl fun i _ => by rw [hy i]

/-- **Round-by-round soundness of random linear combination batching**: a false multi-evaluation
claim survives with probability at most `1 / |F|`. -/
theorem batchEvalReduction_rbrSound [Field F] [Fintype F] (eval : Poly → Point → F)
    (p : Fin k → Poly) (z : Point) :
    (batchEvalReduction eval p z).verifier.RbrSound
      (language (batchEvalRelIn eval p z)) (language (batchEvalRelOut eval p z))
      (1 / (Fintype.card F : ℝ≥0∞), ()) := by
  refine ⟨fun y pfx => match pfx with
    | none => ∀ i, eval (p i) z = y i
    | some (r, _) => ∑ i, r i * eval (p i) z = ∑ i, r i * y i,
    fun y hy h => hy ⟨(), h⟩, fun y => ⟨fun hS => ?_, fun r hS ⟨c, ⟨_, hc⟩, hout⟩ => ?_⟩⟩
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hS
    change (ProbComp.eval (ProbComp.uniform (Fin k → F))).toOuterMeasure
      {r | ∑ i, r i * eval (p i) z = ∑ i, r i * y i} ≤ 1 / (Fintype.card F : ℝ≥0∞)
    rw [ProbComp.eval_uniform, toOuterMeasure_batchEval_eq eval p z y hi₀]
  · obtain rfl := Option.some.inj ((batchEvalReduction_outputOn eval p z y _).symm.trans hout)
    exact hS hc

/-- **Soundness of random linear combination batching**: against any prover strategy, a false
multi-evaluation claim produces a valid batched claim with probability at most `1 / |F|`. -/
theorem batchEvalReduction_sound [Field F] [Fintype F] (eval : Poly → Point → F)
    (p : Fin k → Poly) (z : Point) :
    (batchEvalReduction eval p z).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (batchEvalRelIn eval p z)) (language (batchEvalRelOut eval p z))
      (1 / (Fintype.card F : ℝ≥0∞)) := by
  simpa only [PerChallenge.sum, add_zero] using (batchEvalReduction_rbrSound eval p z).sound

end BatchEval

/-! ### Ligero matrix-code IOP core -/

section Ligero

variable {F : Type} {m l n : ℕ}

/-- The Ligero prover's row linear combination `v = r ᵥ* U : Fin l → F` for challenge vector
`r : Fin m → F` and witness matrix `U : Matrix (Fin m) (Fin l) F` [Ames, Hazay, Ishai and
Venkitasubramaniam][AmesHazayIshaiVenkitasubramaniam2017]. -/
@[expose] def ligeroRowComb [Semiring F] (r : Fin m → F) (U : Matrix (Fin m) (Fin l) F) :
    Fin l → F :=
  r ᵥ* U

/-- **Ligero row-combination completeness identity**: encoding the row linear combination
`ligeroRowComb r U` by `G` equals taking the same linear combination of the encoded matrix
`U * G`. -/
theorem ligeroRowComb_mul [Semiring F] (r : Fin m → F) (U : Matrix (Fin m) (Fin l) F)
    (G : Matrix (Fin l) (Fin n) F) :
    ligeroRowComb r U ᵥ* G = r ᵥ* (U * G) :=
  Matrix.vecMul_vecMul r U G

/-- Expanding `((ligeroRowComb r U) ᵥ* G) j` as a linear combination of the encoded witness rows
`((U i) ᵥ* G) j`. -/
theorem ligeroRowComb_mul_eq_sum [CommSemiring F] (r : Fin m → F) (U : Matrix (Fin m) (Fin l) F)
    (G : Matrix (Fin l) (Fin n) F) (j : Fin n) :
    (ligeroRowComb r U ᵥ* G) j = ∑ i : Fin m, r i * ((U i) ᵥ* G) j :=
  congrFun (ligeroRowComb_mul r U G) j

/-- Target bilinear evaluation `(b ᵥ* U) ⬝ᵥ c` of a witness matrix `U : Matrix (Fin m) (Fin l) F` at
outer-product query vectors `b : Fin m → F` and `c : Fin l → F`. -/
@[expose] def ligeroEval [Semiring F] (U : Matrix (Fin m) (Fin l) F) (b : Fin m → F)
    (c : Fin l → F) : F :=
  ligeroRowComb b U ⬝ᵥ c

/-- The Ligero verifier's column check at column `j : Fin n`: the `j`-th coordinate of the encoded
response `v ᵥ* G` matches the `r`-linear combination of column `j` of the oracle matrix `M`. -/
@[expose] def ligeroColumnCheck [Semiring F] [DecidableEq F] (G : Matrix (Fin l) (Fin n) F)
    (M : Matrix (Fin m) (Fin n) F) (r : Fin m → F) (v : Fin l → F) (j : Fin n) : Bool :=
  decide ((v ᵥ* G) j = (r ᵥ* M) j)

/-- The Ligero verifier's combined evaluation and column check at column `j : Fin n` for a linear
evaluation claim `(b, c, w)`: checks both `v ⬝ᵥ c = w` and `(v ᵥ* G) j = (b ᵥ* M) j`. -/
@[expose] def ligeroEvalCheck [Semiring F] [DecidableEq F] (G : Matrix (Fin l) (Fin n) F)
    (M : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (c : Fin l → F) (w : F) (v : Fin l → F)
    (j : Fin n) : Bool :=
  decide (v ⬝ᵥ c = w ∧ (v ᵥ* G) j = (b ᵥ* M) j)

/-- **Completeness of the Ligero column check**: when `M = U * G` and `v = ligeroRowComb r U`, the
column check passes at every column `j`. -/
theorem ligeroColumnCheck_honest [Semiring F] [DecidableEq F] (G : Matrix (Fin l) (Fin n) F)
    (U : Matrix (Fin m) (Fin l) F) (r : Fin m → F) (j : Fin n) :
    ligeroColumnCheck G (U * G) r (ligeroRowComb r U) j = true := by
  simp [ligeroColumnCheck, ligeroRowComb_mul]

/-- **Completeness of the Ligero evaluation check**: when `M = U * G`, `w = ligeroEval U b c`, and
`v = ligeroRowComb b U`, the evaluation check passes at every column `j`. -/
theorem ligeroEvalCheck_honest [Semiring F] [DecidableEq F] (G : Matrix (Fin l) (Fin n) F)
    (U : Matrix (Fin m) (Fin l) F) (b : Fin m → F) (c : Fin l → F) (j : Fin n) :
    ligeroEvalCheck G (U * G) b c (ligeroEval U b c) (ligeroRowComb b U) j = true := by
  simp [ligeroEvalCheck, ligeroEval, ligeroRowComb_mul]

/-- **Ligero row-consistency soundness (exact probability)**: if some row `i₀` of `M` disagrees with
the encoded witness row `(U i₀) ᵥ* G` at column `j`, then over a uniform challenge `r : Fin m → F`,
`(r ᵥ* M) j = ((ligeroRowComb r U) ᵥ* G) j` holds with probability *exactly* `1 / |F|`. -/
theorem toOuterMeasure_ligeroRowComb_eq [Field F] [Fintype F] (G : Matrix (Fin l) (Fin n) F)
    (M : Matrix (Fin m) (Fin n) F) (U : Matrix (Fin m) (Fin l) F) {i₀ : Fin m} {j : Fin n}
    (hne : M i₀ j ≠ ((U i₀) ᵥ* G) j) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {r | (r ᵥ* M) j = (ligeroRowComb r U ᵥ* G) j} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hset : {r : Fin m → F | (r ᵥ* M) j = (ligeroRowComb r U ᵥ* G) j} =
      {r : Fin m → F | ∑ i : Fin m, r i * (M i j - ((U i) ᵥ* G) j) = 0} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    rw [ligeroRowComb_mul_eq_sum, Matrix.vecMul_apply_eq_sum r M j, ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [hset]
  exact toOuterMeasure_uniform_linearComb_eq_zero (sub_ne_zero.mpr hne)

/-- **Ligero row-consistency soundness bound**: if `M i₀ j ≠ ((U i₀) ᵥ* G) j` for some row `i₀`,
then over uniform `r : Fin m → F`, `(r ᵥ* M) j = ((ligeroRowComb r U) ᵥ* G) j` holds with
probability at most `1 / |F|`. -/
theorem toOuterMeasure_ligeroRowComb_le [Field F] [Fintype F] (G : Matrix (Fin l) (Fin n) F)
    (M : Matrix (Fin m) (Fin n) F) (U : Matrix (Fin m) (Fin l) F) {i₀ : Fin m} {j : Fin n}
    (hne : M i₀ j ≠ ((U i₀) ᵥ* G) j) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {r | (r ᵥ* M) j = (ligeroRowComb r U ᵥ* G) j} ≤
      1 / (Fintype.card F : ℝ≥0∞) :=
  le_of_eq (toOuterMeasure_ligeroRowComb_eq G M U hne)

/-- If `M i₀ j ≠ ((U i₀) ᵥ* G) j` for some row `i₀`, then `ligeroEvalCheck` on the honest row
combination `ligeroRowComb b U` accepts at column `j` with probability at most `1 / |F|` over
uniform `b : Fin m → F`. -/
theorem toOuterMeasure_ligeroEvalCheck_le [Field F] [Fintype F] [DecidableEq F]
    (G : Matrix (Fin l) (Fin n) F) (M : Matrix (Fin m) (Fin n) F) (U : Matrix (Fin m) (Fin l) F)
    (c : Fin l → F) {i₀ : Fin m} {j : Fin n} (hne : M i₀ j ≠ ((U i₀) ᵥ* G) j) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {b | ligeroEvalCheck G M b c (ligeroEval U b c) (ligeroRowComb b U) j = true} ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  refine ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure.mono fun b hb => ?_).trans
    (toOuterMeasure_ligeroRowComb_le G M U hne)
  simp only [Set.mem_ofPred_eq, ligeroEvalCheck, decide_eq_true_eq] at hb
  exact hb.2.symm

/-- Bundle of a Ligero matrix-code IOP instance over an `m × l` witness matrix `U`, an `l × n`
generator matrix `G`, and an `m × n` purported codeword matrix `M` [Ames, Hazay, Ishai and
Venkitasubramaniam][AmesHazayIshaiVenkitasubramaniam2017]. -/
structure LigeroMatrixIOP (F : Type) (m l n : ℕ) where
  /-- Linear code generator matrix `G : l × n`. -/
  G : Matrix (Fin l) (Fin n) F
  /-- Witness matrix `U : m × l`. -/
  U : Matrix (Fin m) (Fin l) F
  /-- Purported codeword matrix `M : m × n`. -/
  M : Matrix (Fin m) (Fin n) F

namespace LigeroMatrixIOP

/-- All rows of `M` at column `j` equal the encoded rows of `U`. -/
@[expose] def RowConsistentAt [Semiring F] (L : LigeroMatrixIOP F m l n) (j : Fin n) : Prop :=
  ∀ i : Fin m, L.M i j = ((L.U i) ᵥ* L.G) j

/-- The round specification of a Ligero row-consistency check: the verifier sends a uniform
challenge `r : Fin m → F` and the prover responds with a vector `v : Fin l → F` read in full. -/
abbrev spec (m l : ℕ) (F : Type) : Spec :=
  [.verifier (Fin m → F), .prover (Fin l → F) (OracleInterface.full (Fin l → F))]

/-- The input relation at column `j`: the purported matrix `M` is row-consistent with `U * G` at
column `j`. -/
@[expose] def relIn [Semiring F] (L : LigeroMatrixIOP F m l n) : Fin n → Unit → Prop :=
  fun j _ => L.RowConsistentAt j

/-- The honest-response output relation of the Ligero column reduction: the prover's response `v`
equals the true row combination `ligeroRowComb r L.U`. Note that this relation references the
witness matrix `L.U` directly and therefore excludes cheating responses `v ≠ ligeroRowComb r L.U`
that still pass `ligeroColumnCheck`. For full cheating-prover proximity and evaluation soundness
without restricting to `v = ligeroRowComb r L.U`, see
`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroProximity`. -/
@[expose] def relOut [Semiring F] (L : LigeroMatrixIOP F m l n) :
    ((Fin m → F) × (Fin l → F)) → Unit → Prop :=
  fun rv _ => rv.2 = ligeroRowComb rv.1 L.U

/-- **Public-coin interactive reduction for the Ligero column check**: on input column `j : Fin n`,
the verifier samples a uniform row challenge `r : Fin m → F`, the prover sends
`v = ligeroRowComb r L.U`, and the verifier checks `(v ᵥ* L.G) j = (r ᵥ* L.M) j`, outputting the
claim `(r, v)`. -/
noncomputable def columnReduction [Field F] [Fintype F] [DecidableEq F]
    (L : LigeroMatrixIOP F m l n) :
    Reduction OracleSpec.empty OracleSpec.empty (spec m l F)
      (Fin n) Unit ((Fin m → F) × (Fin l → F)) Unit where
  prover _ _ :=
    pure (show (Fin m → F) → ProbOracleComp OracleSpec.empty
        (ProbOracleComp OracleSpec.empty
          ((Fin l → F) × (((Fin m → F) × (Fin l → F)) × Unit))) from
      fun r =>
        let v := ligeroRowComb r L.U
        pure (pure (v, ((r, v), ()))))
  verifier :=
    { samplers := (ProbComp.uniform (Fin m → F), ())
      decide := fun j c => do
        let v ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (spec m l F))
          (.inr (.inl ()))
        return if ligeroColumnCheck L.G L.M c.1 v j then some (c.1, v) else none }

/-- The verifier decision of `LigeroMatrixIOP.columnReduction` on transcript `(r, v, ())`. -/
theorem columnReduction_outputOn [Field F] [Fintype F] [DecidableEq F]
    (L : LigeroMatrixIOP F m l n) (j : Fin n) (r : Fin m → F) (v : Fin l → F) :
    L.columnReduction.verifier.outputOn j (r, v, ()) =
      if ligeroColumnCheck L.G L.M r v j then some (r, v) else none := by
  rfl

/-- The challenge sampler of `LigeroMatrixIOP.columnReduction` is uniform over `Fin m → F`. -/
theorem columnReduction_samplers [Field F] [Fintype F] [DecidableEq F]
    (L : LigeroMatrixIOP F m l n) :
    L.columnReduction.verifier.samplers = (ProbComp.uniform (Fin m → F), ()) := by
  rfl

/-- **Completeness of the Ligero column reduction**: if `L.M` is row-consistent with `L.U * L.G` at
column `j`, the honest prover convinces the verifier with probability `1` (error `0`). -/
theorem columnReduction_complete [Field F] [Fintype F] [DecidableEq F]
    (L : LigeroMatrixIOP F m l n) :
    L.columnReduction.Complete World.plain L.relIn L.relOut 0 := by
  intro j _ hj
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [columnReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq
    ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ⟨?_, rfl⟩))
  refine (L.columnReduction_outputOn j r _).trans (ite_eq_left ?_)
  simp only [ligeroColumnCheck, decide_eq_true_eq, ligeroRowComb_mul_eq_sum,
    Matrix.vecMul_apply_eq_sum r L.M j]
  exact (Finset.sum_congr rfl fun i _ => by rw [hj i]).symm

/-- Round-by-round honest-response soundness step for the Ligero column reduction: if column `j`
has any inconsistent row `L.M i₀ j ≠ ((L.U i₀) ᵥ* L.G) j`, then any prover produces an accepted
transcript whose output lies in the honest-response relation `language L.relOut` (i.e.,
`v = ligeroRowComb r L.U`) with probability at most `1 / |F|`. This does not bound cheating
responses `v ≠ ligeroRowComb r L.U`, which can pass `ligeroColumnCheck` at column `j` with
probability `1`; for full cheating-prover proximity soundness see
`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroProximity`. -/
theorem columnReduction_honestResponse_rbrSound [Field F] [Fintype F] [DecidableEq F]
    (L : LigeroMatrixIOP F m l n) :
    L.columnReduction.verifier.RbrSound (language L.relIn) (language L.relOut)
      (1 / (Fintype.card F : ℝ≥0∞), ()) := by
  refine ⟨fun j pfx => match pfx with
    | none => L.RowConsistentAt j
    | some (r, none) | some (r, some _) => (r ᵥ* L.M) j = (ligeroRowComb r L.U ᵥ* L.G) j,
    fun j hj h => hj ⟨(), h⟩,
    fun j => ⟨fun hS => ?_, fun r => ⟨fun hS _ => hS, fun v hS ⟨rv, ⟨_, hrv⟩, hout⟩ => ?_⟩⟩⟩
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hS
    change (ProbComp.eval (ProbComp.uniform (Fin m → F))).toOuterMeasure
      {r | (r ᵥ* L.M) j = (ligeroRowComb r L.U ᵥ* L.G) j} ≤ 1 / (Fintype.card F : ℝ≥0∞)
    rw [ProbComp.eval_uniform]
    exact toOuterMeasure_ligeroRowComb_le L.G L.M L.U hi₀
  · rw [columnReduction_outputOn] at hout
    split_ifs at hout with hchk
    obtain rfl := Option.some.inj hout
    change v = ligeroRowComb r L.U at hrv
    subst hrv
    exact hS (of_decide_eq_true hchk).symm

/-- Honest-response soundness step for the Ligero column reduction: if column `j` is not
row-consistent with `L.U * L.G`, then against every prover the verifier accepts and outputs a claim
in the honest-response relation `L.relOut` (that is, `(r, v)` with `v = ligeroRowComb r L.U`) with
probability at most `1 / |F|`. The probability that the verifier accepts a cheating response
`v ≠ ligeroRowComb r L.U` is not bounded here (and can equal `1`); for full cheating-prover
proximity and evaluation soundness see
`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroProximity`. -/
theorem columnReduction_honestResponse_sound [Field F] [Fintype F] [DecidableEq F]
    (L : LigeroMatrixIOP F m l n) :
    L.columnReduction.verifier.Sound (oP := OracleSpec.empty) World.plain
      (language L.relIn) (language L.relOut) (1 / (Fintype.card F : ℝ≥0∞)) := by
  simpa only [PerChallenge.sum, add_zero] using L.columnReduction_honestResponse_rbrSound.sound

end LigeroMatrixIOP

end Ligero

end Cslib.Crypto.Protocols
