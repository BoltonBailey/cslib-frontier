/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge.Basic
public import CslibFrontier.Crypto.Protocols.Spartan.Spark
public import CslibFrontier.Crypto.Protocols.SpartanSumcheck
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Interactive.ProverOracle
import CslibFrontier.Computability.Interactive.RbrKnowledge
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Sparse Affine Public-Input Spartan+Spark Polynomial IOP with Straight-Line Extraction

This module composes the shared 4-stage R1CS-to-Sumcheck core reduction `spartanCore` from
`CslibFrontier.Crypto.Protocols.SpartanSumcheck` (bundled over affine public-input instances via
`Interactive.Reduction.bundle`) with three instances of `Cslib.Crypto.Protocols.Spartan.sparkIOP`
(from `CslibFrontier.Crypto.Protocols.Spartan.Spark`) and a single-query multilinear witness
polynomial oracle (`mleOracleInterface`), obtaining a full round-by-round knowledge-sound
polynomial IOP (`spartanSparkIOP`) for sparse affine R1CS satisfiability
(`SparseAffineInstance.Sat`), motivated by Setty ([Setty2020], CRYPTO 2020; **not** the full
Spartan zkSNARK/NIZK and **not** a primary-source checked `register_result` theorem — see
`https://github.com/cslib-community/cslib-frontier/issues/13571`).

## Protocol overview

For hypercube dimension `s`, sparsity parameter `k`, and finite field `F`, a sparse affine R1CS
instance `x : SparseAffineInstance F s k` consists of three sparse `2^(s+1) × 2^(s+1)` matrices
`A, B, C : SparseMatrix F (s + 1) k` (each storing `2^k` entries) together with a public input
vector `io : PubInput F s` indexed by `PubIdx s = {b : Fin s → Bool // b ≠ fun _ => false}`. A
secret witness `w : (Fin s → Bool) → F` determines the affine assignment `Z = affineAssign io w`
on `{0, 1}^{s+1}`:
* on the public half (`b 0 = false`), `Z (Fin.cons false (fun _ => false)) = 1` (the constrained
  constant wire) and `Z (Fin.cons false b) = io b` for `b ≠ 0`;
* on the witness half (`b 0 = true`), `Z (Fin.cons true b) = w b`.

Because `Z (fun _ => false) = 1 ≠ 0` (`affineAssign_ne_zero`), the homogeneous `Z = 0` triviality
of `SpartanR1CS.Sat` is ruled out, and the multilinear extension splits cleanly via
`eval_multilinearExtension_affineAssign`:
`Z̃(r_y) = (1 - r_y 0) * pub̃(Fin.tail r_y) + r_y 0 * w̃(Fin.tail r_y)`.

The composed polynomial IOP `spartanSparkIOP` proceeds as follows:
0. **Witness polynomial oracle**: the prover sends `w : (Fin s → Bool) → F` behind
   `mleOracleInterface F s`, restricting verifier access to evaluation queries `w̃(r)`.
1. **Stages 1–4 (`spartanCore` bundled via `Reduction.bundle`)**: outer `τ`-sampling, degree-3
   outer sumcheck, inner linear fold, and degree-2 inner sumcheck from `SpartanSumcheck` reduce
   `x.Sat w` to `spartanInnerMatrixCoeff x.r1cs.toDense r_x r r_y * Z̃(r_y) = e_y` with error
   `(6 * (s + 1) + 1) / |F|`.
2. **Stage 5 (`affineEvalSplitStep`)**: prover sends `(valA, valB, valC, valW)`; verifier computes
   `pub̃(Fin.tail r_y)` directly from `x.io`, checks
   `e_y = (r 0 * valA + r 1 * valB + r 2 * valC) * zEval` where
   `zEval = (1 - r_y 0) * pub̃(Fin.tail r_y) + r_y 0 * valW`, and emits three `SparkStatement`s for
   `A, B, C` paired with the witness evaluation claim `(Fin.tail r_y, valW)`.
3. **Stage 6 (three-way `sparkIOP` bundled via `Reduction.bundle`)**: three sequential `sparkIOP`
   instances from `CslibFrontier.Crypto.Protocols.Spartan.Spark` verify `A.evalMLE r_x r_y = valA`,
   `B.evalMLE r_x r_y = valB`, and `C.evalMLE r_x r_y = valC` with combined error
   `3 * (2 * (2^(s+1) + 2^k) + 3 * k) / |F|` whenever `2^k < ringChar F`.
4. **Single witness oracle query**: the verifier makes one query to `mleOracleInterface F s` at
   `Fin.tail r_y` and checks `w̃(Fin.tail r_y) = valW`.

## Scope and model boundary

* **Witness oracle vs. cryptographic PCS**: the witness `w` is sent as an ideal multilinear
  polynomial oracle (`mleOracleInterface F s`, queried once at `Fin.tail r_y`), so straight-line
  extraction (`spartanSparkExtractor`) reads `w` directly from the PIOP transcript (`τ.1`).
  Compiling the witness oracle and Spark memory tables with a succinct cryptographic polynomial
  commitment scheme (e.g. Hyrax/DLOG or Ligero/BCS) to obtain a succinct argument with
  computational knowledge soundness remains tracked in
  `https://github.com/cslib-community/cslib-frontier/issues/13571`.
* **Spark subprotocol scope**: inherits `sparkIOP`'s `OracleInterface.full` memory-trace messages
  and the `2^k < ringChar F` characteristic condition from
  `CslibFrontier.Crypto.Protocols.Spartan.Spark`.
* **Not yet formalized**: zero-knowledge blinding (`HVZK`), Fiat–Shamir ROM compilation to a
  non-interactive SNARK, concrete prover/verifier asymptotic runtime bounds
  (`https://github.com/cslib-community/cslib-frontier/issues/5293`), and primary-source
  `register_result` registration (`#13571`).
* **Bibliography**: `[Setty2020]` metadata was checked via `references.bib` and the Springer LNCS
  DOI record; the full proceedings PDF was not locally inspected, so internal section or theorem
  numbers are not claimed.

## Main definitions

* `PubIdx`, `PubInput`, `pubVec`, `affineAssign`: constant-`1` public-input and witness assignment
  on `{0, 1}^{s+1}`.
* `SparseAffineR1CS`, `SparseAffineR1CS.toDense`, `SparseAffineR1CS.Sat`,
  `SparseAffineInstance`, `SparseAffineInstance.Sat`: sparse affine R1CS instances and relation.
* `mleOracleInterface`, `EvalSplitMsg`: multilinear witness polynomial oracle interface and
  evaluation-split message.
* `evalSplitSpec`, `sparkTripleSpec`, `sparkTripleRbrError`, `spartanSparkBodySpec`,
  `spartanSparkSpec`, `spartanSparkIOP`, `spartanSparkVerifier`, `spartanSparkExtractor`,
  `spartanSparkRbrError`: the composed sparse affine Spartan+Spark polynomial IOP, verifier,
  straight-line extractor, and per-challenge error profile.

## Main results

* `eval_multilinearExtension_affineAssign`: exact public/witness split of `Z̃(r_y)`.
* `spartanSparkIOP_complete`: perfect completeness (`0` error) for `SparseAffineInstance.Sat`.
* `spartanSparkIOP_rbrKnowledgeSound`: round-by-round straight-line knowledge soundness
  (`Verifier.RbrKnowledgeSound`) under `2^k < ringChar F`.
* `spartanSparkIOP_knowledgeSound`, `spartanSparkIOP_knowledgeSound_le`: `ℝ≥0∞` and real-valued
  straight-line knowledge soundness bounds `(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`.
* `spartanSparkIOP_rbrSound`, `spartanSparkIOP_sound_le`: round-by-round and real-valued language
  soundness consequences for unsatisfiable affine instances.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Affine Public-Input Assignment and Sparse Affine R1CS -/

section AffineR1CS

/-- Nonzero hypercube indices on `{0, 1}^s` carrying public inputs (index `0` is reserved for the
constant wire `1`). -/
abbrev PubIdx (s : ℕ) : Type := {b : Fin s → Bool // b ≠ fun _ => false}

/-- Public input vector for a dimension-`s` affine R1CS instance (assigning all `2^s - 1` public
wires other than the constant-`1` wire). -/
abbrev PubInput (F : Type) (s : ℕ) : Type := PubIdx s → F

/-- Public half of the affine assignment on `{0, 1}^s`: `1` at the all-`false` index and `io b`
elsewhere. -/
@[expose] def pubVec {F : Type} [One F] {s : ℕ} (io : PubInput F s) (b : Fin s → Bool) : F :=
  if h : b = fun _ => false then 1 else io ⟨b, h⟩

@[simp] theorem pubVec_false {F : Type} [One F] {s : ℕ} (io : PubInput F s) :
    pubVec io (fun _ => false) = 1 := by
  simp [pubVec]

@[simp] theorem pubVec_of_ne {F : Type} [One F] {s : ℕ} (io : PubInput F s) {b : Fin s → Bool}
    (hb : b ≠ fun _ => false) : pubVec io b = io ⟨b, hb⟩ := by
  simp [pubVec, hb]

/-- Full affine R1CS assignment `Z = (1, io, w)` on `{0, 1}^{s+1}`: leading bit `false` selects
`pubVec io` and leading bit `true` selects the secret witness `w`. -/
@[expose] def affineAssign {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) (b : Fin (s + 1) → Bool) : F :=
  if b 0 then w (Fin.tail b) else pubVec io (Fin.tail b)

@[simp] theorem affineAssign_cons_false {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) (b : Fin s → Bool) :
    affineAssign io w (Fin.cons false b) = pubVec io b := by
  simp [affineAssign]

@[simp] theorem affineAssign_cons_true {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) (b : Fin s → Bool) :
    affineAssign io w (Fin.cons true b) = w b := by
  simp [affineAssign]

@[simp] theorem affineAssign_zero_eq_one {F : Type} [One F] {s : ℕ} (io : PubInput F s)
    (w : (Fin s → Bool) → F) :
    affineAssign io w (fun _ => false) = 1 := by
  change pubVec io (fun _ => false) = 1
  exact pubVec_false io

/-- Because the constant wire at `0` is fixed to `1`, `affineAssign io w` is never identically
zero over a nontrivial semiring. -/
theorem affineAssign_ne_zero {F : Type} [Semiring F] [Nontrivial F] {s : ℕ}
    (io : PubInput F s) (w : (Fin s → Bool) → F) :
    affineAssign io w ≠ 0 := by
  intro h0
  have h1 : affineAssign io w (fun _ => false) = 0 := congrFun h0 (fun _ => false)
  rw [affineAssign_zero_eq_one] at h1
  exact one_ne_zero h1

/-- Public/witness multilinear split: evaluating the multilinear extension of
`affineAssign io w` at `ry` combines the verifier-computable public MLE `pubVec io` and the
single witness oracle evaluation `w̃(Fin.tail ry)`. -/
theorem eval_multilinearExtension_affineAssign {F : Type} [CommRing F] {s : ℕ}
    (io : PubInput F s) (w : (Fin s → Bool) → F) (ry : Fin (s + 1) → F) :
    MvPolynomial.eval ry (multilinearExtension (affineAssign io w)) =
      (1 - ry 0) * MvPolynomial.eval (Fin.tail ry) (multilinearExtension (pubVec io)) +
        ry 0 * MvPolynomial.eval (Fin.tail ry) (multilinearExtension w) := by
  rw [eval_multilinearExtension_fin_succ]
  simp only [affineAssign_cons_false, affineAssign_cons_true]

/-- Sparse affine R1CS constraint system over `F`: three sparse `2^(s+1) × 2^(s+1)` matrices
`A, B, C` each with `2^k` stored entries. -/
structure SparseAffineR1CS (F : Type) (s k : ℕ) where
  /-- Left sparse constraint matrix `A`. -/
  A : SparseMatrix F (s + 1) k
  /-- Right sparse constraint matrix `B`. -/
  B : SparseMatrix F (s + 1) k
  /-- Output sparse constraint matrix `C`. -/
  C : SparseMatrix F (s + 1) k

/-- Dense `SpartanR1CS F (s + 1)` realized by a `SparseAffineR1CS F s k`. -/
@[expose] def SparseAffineR1CS.toDense {F : Type} [AddCommMonoid F] {s k : ℕ}
    (r1cs : SparseAffineR1CS F s k) : SpartanR1CS F (s + 1) where
  A := r1cs.A.toDense
  B := r1cs.B.toDense
  C := r1cs.C.toDense

/-- Affine R1CS satisfiability: `affineAssign io w` satisfies the dense R1CS realized by `r1cs`. -/
@[expose] def SparseAffineR1CS.Sat {F : Type} [CommRing F] {s k : ℕ}
    (r1cs : SparseAffineR1CS F s k) (io : PubInput F s) (w : (Fin s → Bool) → F) : Prop :=
  r1cs.toDense.Sat (affineAssign io w)

/-- Public statement for the sparse affine Spartan+Spark IOP: sparse R1CS matrices together with
public input `io`. -/
structure SparseAffineInstance (F : Type) (s k : ℕ) where
  /-- Sparse R1CS matrices `(A, B, C)`. -/
  r1cs : SparseAffineR1CS F s k
  /-- Public input assignment on nonzero public wires. -/
  io : PubInput F s

/-- Satisfiability relation of `SparseAffineInstance`: witness `w` satisfies `x.r1cs` on `x.io`. -/
@[expose] def SparseAffineInstance.Sat {F : Type} [CommRing F] {s k : ℕ}
    (x : SparseAffineInstance F s k) (w : (Fin s → Bool) → F) : Prop :=
  x.r1cs.Sat x.io w

end AffineR1CS

/-! ### Section 2: Multilinear Witness Oracle Wrapper and Straight-Line Extraction -/

section WitnessOracle

/-- Polynomial evaluation oracle interface for a multilinear polynomial `w̃` represented by its
Boolean-hypercube table `w : (Fin s → Bool) → F`. The verifier can only query evaluations
`eval r (multilinearExtension w)` at points `r : Fin s → F`. -/
@[expose] noncomputable def mleOracleInterface (F : Type) [CommRing F] (s : ℕ) :
    OracleInterface ((Fin s → Bool) → F) where
  Query := Fin s → F
  Response _ := F
  answer w r := MvPolynomial.eval r (multilinearExtension w)

private structure WitnessEvalClaim (F : Type) (s : ℕ) where
  point : Fin s → F
  val : F

private lemma mleRespEq (F : Type) [CommRing F] (s : ℕ)
    (q : (mleOracleInterface F s).Query) :
    (mleOracleInterface F s).Response q = F :=
  rfl

private def mkMleQuery {F : Type} [CommRing F] {s : ℕ} (pt : Fin s → F) :
    (mleOracleInterface F s).Query :=
  pt

end WitnessOracle

/-! ### Section 3: Stage 5 Affine Split, Stage 6 Bundled Spark, and Full Spartan+Spark IOP -/

section SpartanSparkIOP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

/-- Stage-5 prover message: claimed sparse matrix MLE evaluations `(valA, valB, valC)` at
`(r_x, r_y)` and claimed witness MLE evaluation `valW = w̃(Fin.tail r_y)`. -/
structure EvalSplitMsg (F : Type) where
  /-- Claimed value `A.evalMLE r_x r_y`. -/
  valA : F
  /-- Claimed value `B.evalMLE r_x r_y`. -/
  valB : F
  /-- Claimed value `C.evalMLE r_x r_y`. -/
  valC : F
  /-- Claimed witness evaluation `w̃(Fin.tail r_y)`. -/
  valW : F

/-- Round specification for Stage 5: prover sends `EvalSplitMsg F`. -/
abbrev evalSplitSpec (F : Type) : Spec :=
  [.prover (EvalSplitMsg F) (OracleInterface.full (EvalSplitMsg F))]

private abbrev AffineCoreOut (F : Type) (s k : ℕ) : Type :=
  Σ _ : SparseAffineInstance F s k, SpartanInnerEnd F (s + 1)

private abbrev SparkTripleStmt (F : Type) (s k : ℕ) : Type :=
  SparkStatement F (s + 1) k × (SparkStatement F (s + 1) k × SparkStatement F (s + 1) k)

private abbrev SplitOut (F : Type) (s k : ℕ) : Type :=
  Σ _ : WitnessEvalClaim F s, SparkTripleStmt F s k

private def coreOutRel (w : (Fin s → Bool) → F) (x : AffineCoreOut F s k) : Prop :=
  let ⟨inst, ⟨⟨rx, r⟩, claim⟩⟩ := x
  spartanInnerMatrixCoeff inst.r1cs.toDense rx r claim.challenges *
    MvPolynomial.eval claim.challenges (multilinearExtension (affineAssign inst.io w)) =
    claim.value

private def splitOutRel (w : (Fin s → Bool) → F) (out : SplitOut F s k) : Prop :=
  let ⟨cl, ⟨stA, stB, stC⟩⟩ := out
  MvPolynomial.eval cl.point (multilinearExtension w) = cl.val ∧
    stA.Holds ∧ stB.Holds ∧ stC.Holds

private noncomputable abbrev evalSplitCheck (x : AffineCoreOut F s k)
    (msg : EvalSplitMsg F) : Prop :=
  let ⟨inst, ⟨⟨_, r⟩, claim⟩⟩ := x
  let ry := claim.challenges
  let pubEval := MvPolynomial.eval (Fin.tail ry) (multilinearExtension (pubVec inst.io))
  let zEval := (1 - ry 0) * pubEval + ry 0 * msg.valW
  claim.value = (r 0 * msg.valA + r 1 * msg.valB + r 2 * msg.valC) * zEval

private noncomputable def mkSplitOut (x : AffineCoreOut F s k) (msg : EvalSplitMsg F) :
    SplitOut F s k :=
  let ⟨inst, ⟨⟨rx, _⟩, claim⟩⟩ := x
  ⟨⟨Fin.tail claim.challenges, msg.valW⟩,
    (⟨inst.r1cs.A, rx, claim.challenges, msg.valA⟩,
     ⟨inst.r1cs.B, rx, claim.challenges, msg.valB⟩,
     ⟨inst.r1cs.C, rx, claim.challenges, msg.valC⟩)⟩

private noncomputable def affineEvalSplitVerifier (F : Type) [Field F] [DecidableEq F] (s k : ℕ) :
    Verifier OracleSpec.empty (evalSplitSpec F) (AffineCoreOut F s k) (SplitOut F s k) where
  samplers := ()
  decide x _ := do
    let msg ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (evalSplitSpec F))
      (.inr (.inl ()))
    return if evalSplitCheck x msg then some (mkSplitOut x msg) else none

private noncomputable def affineEvalSplitStep (w : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (evalSplitSpec F)
      (AffineCoreOut F s k) Unit (SplitOut F s k) (Unit × (Unit × Unit)) where
  prover x _ :=
    let ⟨inst, ⟨⟨rx, _⟩, claim⟩⟩ := x
    let ry := claim.challenges
    let msg : EvalSplitMsg F :=
      { valA := inst.r1cs.A.evalMLE rx ry
        valB := inst.r1cs.B.evalMLE rx ry
        valC := inst.r1cs.C.evalMLE rx ry
        valW := MvPolynomial.eval (Fin.tail ry) (multilinearExtension w) }
    pure (show ProbOracleComp OracleSpec.empty
        (EvalSplitMsg F × (SplitOut F s k × (Unit × (Unit × Unit)))) from
      pure (msg, (mkSplitOut x msg, ((), ((), ())))))
  verifier := affineEvalSplitVerifier F s k

omit [Fintype F] in
private theorem affineEvalSplitStep_complete (w : (Fin s → Bool) → F) :
    (affineEvalSplitStep (F := F) (s := s) (k := k) w).Complete World.plain
      (fun x _ => coreOutRel w x) (fun y _ => splitOutRel w y) 0 := by
  rintro ⟨inst, ⟨⟨rx, r⟩, claim⟩⟩ _ hrel
  have hchk : evalSplitCheck ⟨inst, ⟨⟨rx, r⟩, claim⟩⟩
      ⟨inst.r1cs.A.evalMLE rx claim.challenges, inst.r1cs.B.evalMLE rx claim.challenges,
        inst.r1cs.C.evalMLE rx claim.challenges,
        MvPolynomial.eval (Fin.tail claim.challenges) (multilinearExtension w)⟩ := by
    rw [evalSplitCheck, ← hrel]
    simp only [spartanInnerMatrixCoeff, SparseAffineR1CS.toDense,
      eval_multilinearExtension_affineAssign]
    rfl
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [affineEvalSplitStep, affineEvalSplitVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hchk, ⟨rfl, rfl, rfl, rfl⟩⟩

omit [Fintype F] in
private theorem affineEvalSplitStep_rbrSound (w : (Fin s → Bool) → F) :
    (affineEvalSplitVerifier F s k).RbrSound
      {x | coreOutRel w x} {y | splitOutRel w y} () := by
  refine ⟨fun x _ => coreOutRel w x, fun _ hx h => hx h,
    fun x => ⟨fun hS _ h => hS h, fun msg hS ⟨y, hy, hout⟩ => ?_⟩⟩
  rcases x with ⟨inst, ⟨⟨rx, r⟩, claim⟩⟩
  change (if evalSplitCheck ⟨inst, ⟨⟨rx, r⟩, claim⟩⟩ msg
      then some (mkSplitOut ⟨inst, ⟨⟨rx, r⟩, claim⟩⟩ msg) else none) = some y at hout
  split_ifs at hout with hchk
  obtain rfl := Option.some.inj hout
  obtain ⟨hW, hA, hB, hC⟩ := hy
  simp only [SparkStatement.Holds, SparseMatrix.evalMLE] at hA hB hC
  exact hS (by
    simpa only [coreOutRel, spartanInnerMatrixCoeff, SparseAffineR1CS.toDense,
      eval_multilinearExtension_affineAssign, hA, hB, hC, hW]
      using hchk.symm)

/-! #### Stage 6: Three-Way Bundled Spark Subprotocol -/

/-- Round specification for three sequential Spark sparse multilinear evaluation checks (one each
for `A`, `B`, and `C`). -/
abbrev sparkTripleSpec (F : Type) [Semiring F] (s k : ℕ) : Spec :=
  sparkSpec F (s + 1) k ++ (sparkSpec F (s + 1) k ++ sparkSpec F (s + 1) k)

/-- Per-challenge round-by-round soundness error profile of the three-way Spark stage. -/
@[expose] noncomputable def sparkTripleRbrError (F : Type) [Field F] [Fintype F] (s k : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (sparkTripleSpec F s k) :=
  PerChallenge.append _ _ (sparkRbrError F (s + 1) k)
    (PerChallenge.append _ _ (sparkRbrError F (s + 1) k) (sparkRbrError F (s + 1) k))

private noncomputable def sparkTripleIOP (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (sparkTripleSpec F s k)
      (SparkTripleStmt F s k) (Unit × (Unit × Unit))
      (Unit × (Unit × Unit)) (Unit × (Unit × Unit)) :=
  (sparkIOP k addrEnc).seqProd ((sparkIOP k addrEnc).seqProd (sparkIOP k addrEnc))

private noncomputable def sparkTripleBundled (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (sparkTripleSpec F s k)
      (SplitOut F s k) (Unit × (Unit × Unit))
      (Σ _ : WitnessEvalClaim F s, Unit × (Unit × Unit)) (Unit × (Unit × Unit)) :=
  Reduction.bundle (sparkTripleIOP k addrEnc).verifier.samplers fun _ => sparkTripleIOP k addrEnc

/-! #### End-to-End Composed Sparse Affine Spartan+Spark Polynomial IOP -/

/-- Round specification for the body reduction (Stages 1–6) after the witness oracle is sent in
Round 0. -/
abbrev spartanSparkBodySpec (F : Type) [Semiring F] (s k : ℕ) : Spec :=
  spartanCoreSpec F (s + 1) ++ (evalSplitSpec F ++ sparkTripleSpec F s k)

/-- Complete round specification of `spartanSparkIOP`: Round 0 sends the witness polynomial `w`
behind `mleOracleInterface F s`, followed by the Spartan+Spark body. -/
noncomputable abbrev spartanSparkSpec (F : Type) [CommRing F] (s k : ℕ) : Spec :=
  .prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: spartanSparkBodySpec F s k

private noncomputable def spartanSparkBody (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (w : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanSparkBodySpec F s k)
      (Σ _ : SparseAffineInstance F s k, Unit) Unit
      (Σ _ : WitnessEvalClaim F s, Unit × (Unit × Unit)) (Unit × (Unit × Unit)) :=
  (Reduction.bundle (spartanCoreVerifier F (s + 1)).samplers fun x : SparseAffineInstance F s k =>
      spartanCore x.r1cs.toDense (affineAssign x.io w)).append
    ((affineEvalSplitStep w).append (sparkTripleBundled k addrEnc))

private noncomputable def spartanSparkBodyVerifier (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Verifier OracleSpec.empty (spartanSparkBodySpec F s k)
      (Σ _ : SparseAffineInstance F s k, Unit)
      (Σ _ : WitnessEvalClaim F s, Unit × (Unit × Unit)) :=
  (Verifier.bundle (spartanCoreVerifier F (s + 1)).samplers fun _ : SparseAffineInstance F s k =>
      spartanCoreVerifier F (s + 1)).append
    ((affineEvalSplitVerifier F s k).append (sparkTripleBundled k addrEnc).verifier)

private theorem spartanSparkBody_verifier_eq (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (w : (Fin s → Bool) → F) :
    (spartanSparkBody k addrEnc w).verifier = spartanSparkBodyVerifier k addrEnc := by
  simp only [spartanSparkBody, spartanSparkBodyVerifier, Reduction.append, Reduction.bundle,
    spartanCore_verifier_eq, affineEvalSplitStep]

private noncomputable def spartanWitnessCheck
    (out : Σ _ : WitnessEvalClaim F s, Unit × (Unit × Unit)) :
    OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) ::
        spartanSparkBodySpec F s k)) Bool := do
  let evalW ← OracleComp.query
    (spec := OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) ::
        spartanSparkBodySpec F s k))
    (.inr (.inl (mkMleQuery out.1.point)))
  return decide (cast (mleRespEq F s (mkMleQuery out.1.point)) evalW = out.1.val)

omit [Fintype F] in
private theorem interpret_spartanWitnessCheck_iff (w : (Fin s → Bool) → F)
    (τ : Transcript (spartanSparkBodySpec F s k))
    (out : Σ _ : WitnessEvalClaim F s, Unit × (Unit × Unit)) :
    (OracleComp.interpret (m := Id)
        (answerProverOracle (mleOracleInterface F s) w τ)
        (spartanWitnessCheck (F := F) (s := s) (k := k) out)).run = true ↔
      MvPolynomial.eval out.1.point (multilinearExtension w) = out.1.val := by
  unfold spartanWitnessCheck
  rw [OracleComp.interpret_bind (m := Id), interpret_answerProverOracle_query,
    Id.run_bind, OracleComp.interpret_pure (m := Id), Id.run_pure]
  exact decide_eq_true_iff

private def liftAffineStmt {F : Type} {s k : ℕ} (x : SparseAffineInstance F s k) :
    Σ _ : SparseAffineInstance F s k, Unit :=
  ⟨x, ()⟩

/-- Sparse affine Spartan+Spark polynomial IOP (motivated by [Setty2020]): prover sends the
secret witness `w` behind the single-query multilinear oracle `mleOracleInterface F s`, runs the
bundled 4-stage `spartanCore` on `affineAssign x.io w`, splits the evaluation claim with
verifier-computed `pubVec x.io`, proves all three sparse matrix MLE evaluations `(A, B, C)` via
bundled `sparkIOP`, and answers one final witness oracle query at `Fin.tail r_y`. -/
noncomputable def spartanSparkIOP (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanSparkSpec F s k)
      (SparseAffineInstance F s k) ((Fin s → Bool) → F) Unit Unit :=
  withProverOracle (mleOracleInterface F s) (fun _ w => w)
    (liftAffineStmt (F := F) (s := s) (k := k))
    (spartanSparkBody k addrEnc) (spartanSparkBodyVerifier k addrEnc)
    (spartanWitnessCheck (F := F) (s := s) (k := k))

/-- Universal verifier of `spartanSparkIOP`: accesses the Round-0 witness oracle exclusively via
a single evaluation query at `Fin.tail r_y`. -/
@[expose] noncomputable def spartanSparkVerifier (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    Verifier OracleSpec.empty (spartanSparkSpec F s k) (SparseAffineInstance F s k) Unit :=
  (spartanSparkIOP k addrEnc).verifier

/-- Challenge samplers of `spartanSparkVerifier k addrEnc`. -/
@[simp] theorem spartanSparkVerifier_samplers (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    (spartanSparkVerifier k addrEnc).samplers =
      PerChallenge.append _ _
        (spartanCoreVerifier F (s + 1)).samplers
        (PerChallenge.append _ _ ()
          (PerChallenge.append _ _ (sparkVerifier (F := F) (s := s + 1) k addrEnc).samplers
            (PerChallenge.append _ _ (sparkVerifier (F := F) (s := s + 1) k addrEnc).samplers
              (sparkVerifier (F := F) (s := s + 1) k addrEnc).samplers))) := by
  rw [spartanSparkVerifier, spartanSparkIOP, withProverOracle_verifier_eq,
    withProverOracleVerifier_samplers]
  rfl

/-- Straight-line knowledge extractor for `spartanSparkIOP`: reads the Round-0 multilinear witness
oracle directly from the PIOP transcript. -/
@[expose] noncomputable def spartanSparkExtractor {F : Type} [CommRing F] {s k : ℕ} :
    SparseAffineInstance F s k → Transcript (spartanSparkSpec F s k) → Unit →
      ((Fin s → Bool) → F) :=
  fun _ τ _ => τ.1

/-- Per-challenge round-by-round knowledge soundness error profile of `spartanSparkIOP`. -/
@[expose] noncomputable def spartanSparkRbrError (F : Type) [Field F] [Fintype F] (s k : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (spartanSparkSpec F s k) :=
  PerChallenge.append _ _
    (spartanCoreRbrError F (s + 1))
    (PerChallenge.append _ _ () (sparkTripleRbrError F s k))

omit [DecidableEq F] in
private lemma sum_spartanSparkRbrError :
    PerChallenge.sum (spartanSparkSpec F s k) (spartanSparkRbrError F s k) =
      ((6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
  change PerChallenge.sum (spartanSparkBodySpec F s k) (spartanSparkRbrError F s k) = _
  simp only [spartanSparkRbrError, sparkTripleRbrError, PerChallenge.sum_append, PerChallenge.sum,
    sum_spartanCoreRbrError, sum_sparkRbrError, zero_add]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Perfect completeness of `spartanSparkIOP`: for every sparse affine R1CS instance `x` and
witness `w` with `x.Sat w`, the honest prover convinces `spartanSparkVerifier k addrEnc` with
probability `1` (failure probability `0`). -/
theorem spartanSparkIOP_complete (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    (spartanSparkIOP k addrEnc).Complete World.plain SparseAffineInstance.Sat Accept 0 := by
  refine withProverOracle_complete (mleOracleInterface F s) (fun _ w => w)
    (liftAffineStmt (F := F) (s := s) (k := k))
    (spartanSparkBody k addrEnc) (spartanSparkBodyVerifier k addrEnc)
    (spartanSparkBody_verifier_eq k addrEnc) (spartanWitnessCheck (F := F) (s := s) (k := k))
    (SparseAffineInstance.Sat (F := F) (s := s) (k := k)) (fun w x => x.1.Sat w)
    (fun w out => MvPolynomial.eval out.1.point (multilinearExtension w) = out.1.val)
    (fun _ _ h => h) (fun w τ out h => (interpret_spartanWitnessCheck_iff (k := k) w τ out).mpr h)
    fun w => ?_
  have hCore := Reduction.Complete.bundle
    (fun x : SparseAffineInstance F s k => by rw [spartanCore_verifier_eq])
    (fun x : SparseAffineInstance F s k =>
      spartanCore_complete x.r1cs.toDense (affineAssign x.io w))
  have h1 := sparkIOP_complete (F := F) (s := s + 1) k addrEnc
  have h3 := h1.seqProd (h1.seqProd h1)
  have hSpark := Reduction.Complete.bundle
    (R := fun _ : WitnessEvalClaim F s => sparkTripleIOP k addrEnc)
    (rel₁ := fun cl st _ => splitOutRel w ⟨cl, st⟩)
    (rel₂ := fun cl _ _ => MvPolynomial.eval cl.point (multilinearExtension w) = cl.val)
    (fun _ => rfl) fun cl => by
      rintro ⟨stA, stB, stC⟩ ⟨uA, uB, uC⟩ ⟨hW, hA, hB, hC⟩
      have h0 := h3 (stA, (stB, stC)) (uA, (uB, uC)) ⟨hA, hB, hC⟩
      simp only [add_zero] at h0
      refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) h0
      rintro r hr ⟨hout, _⟩
      exact hr ⟨hout, hW⟩
  unfold spartanSparkBody sparkTripleBundled
  simpa only [SparseAffineInstance.Sat, SparseAffineR1CS.Sat, add_zero] using
    hCore.append ((affineEvalSplitStep_complete w).append hSpark)

/-- Round-by-round knowledge soundness of `spartanSparkVerifier`: whenever
`2^k < ringChar F`, `spartanSparkVerifier k addrEnc` is round-by-round knowledge sound for
`SparseAffineInstance.Sat` with straight-line extractor `spartanSparkExtractor` and per-challenge
errors `spartanSparkRbrError F s k`. -/
theorem spartanSparkIOP_rbrKnowledgeSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) :
    (spartanSparkVerifier k addrEnc).RbrKnowledgeSound
      SparseAffineInstance.Sat Accept spartanSparkExtractor (spartanSparkRbrError F s k) := by
  rw [spartanSparkVerifier, spartanSparkIOP, withProverOracle_verifier_eq]
  refine withProverOracle_rbrKnowledgeSound (mleOracleInterface F s)
    (liftAffineStmt (F := F) (s := s) (k := k)) (spartanSparkBodyVerifier k addrEnc)
    (spartanWitnessCheck (F := F) (s := s) (k := k))
    (SparseAffineInstance.Sat (F := F) (s := s) (k := k)) (fun w x => x.1.Sat w)
    (fun w out => MvPolynomial.eval out.1.point (multilinearExtension w) = out.1.val) id
    (fun _ _ h => h) (fun w τ out h => (interpret_spartanWitnessCheck_iff (k := k) w τ out).mp h)
    fun w => ?_
  have hCore := Verifier.RbrSound.bundle
    (V := fun _ : SparseAffineInstance F s k => spartanCoreVerifier F (s + 1))
    (fun _ => rfl) fun x => spartanCore_rbrSound x.r1cs.toDense (affineAssign x.io w)
  have h1 := sparkIOP_rbrSound (F := F) (s := s + 1) k addrEnc hk
  have h3 := h1.seqProd (h1.seqProd h1)
  simp only [Set.univ_prod_univ] at h3
  have hSpark := Verifier.RbrSound.bundle
    (V := fun _ : WitnessEvalClaim F s => (sparkTripleIOP k addrEnc).verifier)
    (L₁ := fun cl => {st | splitOutRel w ⟨cl, st⟩})
    (L₂ := fun cl => { _u | MvPolynomial.eval cl.point (multilinearExtension w) = cl.val })
    (fun _ => rfl) fun cl => by
      by_cases hW : MvPolynomial.eval cl.point (multilinearExtension w) = cl.val
      · have hL1 : {st : SparkTripleStmt F s k | splitOutRel w ⟨cl, st⟩} =
            {st | st.Holds} ×ˢ ({st | st.Holds} ×ˢ {st | st.Holds}) :=
          Set.ext fun ⟨_, _, _⟩ => by simp [splitOutRel, hW]
        simpa only [sparkTripleIOP, Reduction.verifier_seqProd, sparkVerifier, hW,
          Set.ofPred_true, hL1] using h3
      · refine ⟨fun _ _ => False, fun _ _ h => h, fun _ => RbrFrom.congr (fun _ => Iff.rfl)
          (fun _ => by simp [hW]) (rbrFrom_false _ _ _)⟩
  simpa only [spartanSparkBodyVerifier, sparkTripleBundled, Reduction.bundle,
    spartanSparkRbrError, sparkTripleRbrError, Set.mem_ofPred_eq,
    SparseAffineInstance.Sat, SparseAffineR1CS.Sat] using
    hCore.append ((affineEvalSplitStep_rbrSound w).append hSpark)

/-- Unconditional `ℝ≥0∞` straight-line knowledge soundness of `spartanSparkVerifier`: whenever
`2^k < ringChar F`, every plain-model prover strategy convinces `spartanSparkVerifier k addrEnc`
without `spartanSparkExtractor` recovering a valid witness with probability at most
`(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`. -/
theorem spartanSparkIOP_knowledgeSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) :
    (spartanSparkVerifier k addrEnc).KnowledgeSound
      SparseAffineInstance.Sat Accept spartanSparkExtractor
      (((6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℕ) : ℝ≥0∞) /
        Fintype.card F) := by
  rw [← sum_spartanSparkRbrError (F := F) (s := s) (k := k)]
  exact (spartanSparkIOP_rbrKnowledgeSound k addrEnc hk).toKnowledgeSound

/-- Real-valued straight-line knowledge soundness bound for `spartanSparkVerifier`: whenever
`2^k < ringChar F`, for every sparse affine instance `x` and every plain-model prover strategy
`P`, the probability that the verifier accepts while the straight-line extracted witness
`spartanSparkExtractor x r.transcript ()` fails `x.Sat` is at most
`(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`. -/
theorem spartanSparkIOP_knowledgeSound_le (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) (x : SparseAffineInstance F s k)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSparkSpec F s k) Unit)) :
    ((World.plain.eval ((spartanSparkVerifier k addrEnc).execute x P)).toOuterMeasure
        {r | r.output = some () ∧ ¬ x.Sat (spartanSparkExtractor x r.transcript ())}).toReal ≤
      (6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℝ) / Fintype.card F := by
  have hks := spartanSparkIOP_knowledgeSound k addrEnc hk x P
  have hset :
      {r : Execution (spartanSparkSpec F s k) Unit Unit |
        r.output = some () ∧ ¬ x.Sat (spartanSparkExtractor x r.transcript ())} =
      {r | (∃ x', r.output = some x' ∧ Accept x' r.result) ∧
        ¬ x.Sat (spartanSparkExtractor x r.transcript r.result)} := by
    ext r
    exact ⟨fun ⟨ho, hn⟩ => ⟨⟨(), ho, trivial⟩, hn⟩, fun ⟨⟨⟨⟩, ho, _⟩, hn⟩ => ⟨ho, hn⟩⟩
  rw [hset]
  ennreal_to_real at hks
  refine hks.trans_eq ?_
  push_cast
  rfl

/-- Round-by-round language soundness of `spartanSparkVerifier`, directly deduced from
`spartanSparkIOP_rbrKnowledgeSound`. -/
theorem spartanSparkIOP_rbrSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) :
    (spartanSparkVerifier k addrEnc).RbrSound
      (language (SparseAffineInstance.Sat (F := F) (s := s) (k := k))) Set.univ
      (spartanSparkRbrError F s k) := by
  have h := (spartanSparkIOP_rbrKnowledgeSound k addrEnc hk).toRbrSound
  have huniv : language Accept = (Set.univ : Set Unit) := Set.ext fun _ => ⟨fun _ => trivial,
    fun _ => ⟨(), trivial⟩⟩
  rwa [huniv] at h

/-- Real-valued language soundness bound for `spartanSparkVerifier`: whenever
`2^k < ringChar F` and an affine instance `x` has no satisfying witness (`∀ w, ¬ x.Sat w`), every
plain-model prover strategy is accepted with probability at most
`(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|`. -/
theorem spartanSparkIOP_sound_le (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (hk : 2 ^ k < ringChar F) {x : SparseAffineInstance F s k}
    (hUnsat : ∀ w, ¬ x.Sat w) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSparkSpec F s k) α)) :
    ((World.plain.eval ((spartanSparkVerifier k addrEnc).execute x P)).toOuterMeasure
        {r | r.output = some ()}).toReal ≤
      (6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℝ) / Fintype.card F := by
  have hsnd := (spartanSparkIOP_rbrSound k addrEnc hk).sound x (fun ⟨w, hw⟩ => hUnsat w hw) α P
  rw [sum_spartanSparkRbrError] at hsnd
  have hset : {r : Execution (spartanSparkSpec F s k) Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
    ext r
    exact ⟨fun h => ⟨(), trivial, h⟩, fun ⟨⟨⟩, _, h⟩ => h⟩
  rw [hset]
  ennreal_to_real at hsnd
  refine hsnd.trans_eq ?_
  push_cast
  rfl

end SpartanSparkIOP

/-! ### Section 4: Concrete Non-Vacuity and Affine Unsatisfiability Witness (`ZMod 101`) -/

/- Concrete `4 × 4` sparse affine R1CS (`s = 1`, `k = 1`) over `ZMod 101` encoding the affine
quadratic equation `w_0^2 = 1 + io`:
* At `io = 3` (`w_0^2 = 4`), `w = fun _ => 2` satisfies `Sat` while the zero witness `w = 0` fails
  (refuting the homogeneous `Z = 0` triviality).
* At `io = 1` (`w_0^2 = 2`), no witness exists (`2` is a quadratic non-residue mod `101`).
* Both `spartanSparkIOP_complete`, `spartanSparkIOP_knowledgeSound_le`, and
  `spartanSparkIOP_sound_le` hold with explicit non-trivial error `58 / 101 < 1`. -/
private example :
    have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
    let hs : ringChar (ZMod 101) = 0 ∨ 2 ^ (1 + 1) ≤ ringChar (ZMod 101) :=
      Or.inr (by
        rw [ZMod.ringChar_zmod_n]
        norm_num)
    let addrEnc := addrEncBits (s := 1 + 1) (F := ZMod 101) hs
    let zeroRow : Fin 2 → Bool := ![false, false]
    let mA : SparseMatrix (ZMod 101) 2 1 :=
      { row := fun _ => zeroRow
        col := fun _ => ![true, false]
        val := fun j => if j 0 then 0 else 1 }
    let mC : SparseMatrix (ZMod 101) 2 1 :=
      { row := fun _ => zeroRow
        col := fun j => if j 0 then ![false, true] else ![false, false]
        val := fun _ => 1 }
    let r1cs : SparseAffineR1CS (ZMod 101) 1 1 := ⟨mA, mA, mC⟩
    let instSat : SparseAffineInstance (ZMod 101) 1 1 := ⟨r1cs, fun _ => 3⟩
    let instUnsat : SparseAffineInstance (ZMod 101) 1 1 := ⟨r1cs, fun _ => 1⟩
    instSat.Sat (fun _ => 2) ∧ ¬ instSat.Sat (fun _ => 0) ∧ (∀ w, ¬ instUnsat.Sat w) ∧
      (spartanSparkIOP 1 addrEnc).Complete World.plain SparseAffineInstance.Sat Accept 0 ∧
      (∀ P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty)
            (spartanSparkSpec (ZMod 101) 1 1) Unit),
        ((World.plain.eval
          ((spartanSparkVerifier 1 addrEnc).execute instSat P)).toOuterMeasure
          {r | r.output = some () ∧
            ¬ instSat.Sat (spartanSparkExtractor instSat r.transcript ())}).toReal ≤
        (58 : ℝ) / 101) ∧
      (∀ {α : Type} (P : ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSparkSpec (ZMod 101) 1 1) α)),
        ((World.plain.eval ((spartanSparkVerifier 1 addrEnc).execute instUnsat P)).toOuterMeasure
          {r | r.output = some ()}).toReal ≤ (58 : ℝ) / 101) ∧
      ((58 : ℝ) / 101 < 1) := by
  intro _ hs addrEnc zeroRow mA mC r1cs instSat instUnsat
  have hk : 2 ^ 1 < ringChar (ZMod 101) := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hSat : instSat.Sat (fun _ => 2) := by
    intro x
    fin_cases x <;> decide
  have hZeroFails : ¬ instSat.Sat (fun _ => 0) := by
    intro h
    have h0 := h zeroRow
    revert h0
    decide
  have hUnsat : ∀ w, ¬ instUnsat.Sat w := by
    have hmA : ∀ y : Fin 2 → Bool,
        mA.toDense zeroRow y = if y = ![true, false] then 1 else 0 := by
      intro y
      fin_cases y <;> decide
    have hmC : ∀ y : Fin 2 → Bool,
        mC.toDense zeroRow y = if y = ![false, false] ∨ y = ![false, true] then 1 else 0 := by
      intro y
      fin_cases y <;> decide
    intro w h
    have hA : matVec mA.toDense (affineAssign instUnsat.io w) zeroRow = w ![false] := by
      simp only [matVec, hmA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rfl
    have hC : matVec mC.toDense (affineAssign instUnsat.io w) zeroRow = 2 := by
      rw [matVec, Finset.sum_congr rfl fun y _ => by rw [hmC y]]
      rw [Finset.sum_eq_add (![false, false] : Fin 2 → Bool) (![false, true] : Fin 2 → Bool)
        (by decide) (fun y _ ⟨hy1, hy2⟩ => by simp [hy1, hy2])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      have h1 : affineAssign instUnsat.io w ![false, false] = 1 :=
        affineAssign_zero_eq_one instUnsat.io w
      have h2 : affineAssign instUnsat.io w ![false, true] = 1 := by
        simp only [affineAssign, instUnsat, pubVec, Matrix.cons_val_zero, Bool.false_eq_true,
          ite_false]
        split_ifs <;> rfl
      simp only [true_or, or_true, ite_true, one_mul, h1, h2]
      norm_num
    have h0 := h zeroRow
    change matVec mA.toDense (affineAssign instUnsat.io w) zeroRow *
        matVec mA.toDense (affineAssign instUnsat.io w) zeroRow =
      matVec mC.toDense (affineAssign instUnsat.io w) zeroRow at h0
    rw [hA, hC] at h0
    have hno : ∀ a : ZMod 101, a * a ≠ 2 := by decide
    exact hno (w ![false]) h0
  refine ⟨hSat, hZeroFails, hUnsat, spartanSparkIOP_complete 1 addrEnc, fun P => ?_,
    fun P => ?_, by norm_num⟩
  · have h := spartanSparkIOP_knowledgeSound_le 1 addrEnc hk instSat P
    refine h.trans_eq ?_
    rw [ZMod.card 101]
    norm_num
  · have h := spartanSparkIOP_sound_le 1 addrEnc hk hUnsat P
    refine h.trans_eq ?_
    rw [ZMod.card 101]
    norm_num

end Cslib.Crypto.Protocols.Spartan
