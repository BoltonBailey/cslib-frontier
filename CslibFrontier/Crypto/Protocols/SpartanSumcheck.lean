/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Ring

/-!
# Committed-Witness Dense R1CS-to-Sumcheck Polynomial IOP (`SpartanSumcheck`)

This module formalizes an algebraic **5-stage dense hypercube-indexed R1CS-to-Sumcheck polynomial
interactive oracle proof (IOP) step** against a **pre-fixed honest polynomial commitment**
`c_Z = PCS.commit (multilinearExtension Z) rand` under perfect
`PolyCommitScheme.EvaluationBinding` and homogeneous `SpartanR1CS.Sat` (motivated by Setty
([Setty2020], CRYPTO 2020); **not** the full Spartan zkSNARK/NIZK and **not** a primary-source
checked `register_result` theorem — see
`https://github.com/cslib-community/cslib-frontier/issues/13571` for sparse `Spark`, public-input
wiring, extraction/knowledge soundness, zero knowledge, and Fiat–Shamir). It builds over
`Cslib.Interactive.Sumcheck` and `Cslib.Crypto.Protocols.PolyCommitScheme`, reusing
`Cslib.BitString.multilinearExtension`, `Cslib.BitString.eqPoly`,
`Cslib.Interactive.Sumcheck.bundleRounds`, and
`Cslib.Interactive.Sumcheck.toOuterMeasure_eval_eq_zero_le`.

For a finite field `F` and hypercube dimension `s`, a dense hypercube-indexed R1CS instance
`inst : SpartanR1CS F s` consists of three matrices `A, B, C : (Fin s → Bool) → (Fin s → Bool) → F`,
and a witness vector `Z : (Fin s → Bool) → F` satisfies `inst` (`inst.Sat Z`) iff
`(A Z)(x) * (B Z)(x) = (C Z)(x)` for every `x ∈ {0, 1}^s`. Spartan reduces R1CS satisfiability of
the fixed committed multilinear extension `Z̃ = multilinearExtension Z` to a single polynomial
commitment evaluation `Z̃(r_y)` in five composed stages:

1. **Outer zero-check (`tauStep`)**: the verifier samples `τ ← F^s`, reducing `inst.Sat Z` to
   `∑_{x ∈ {0,1}^s} spartanOuterPoly inst Z τ (x) = 0`, where
   `spartanOuterPoly inst Z τ = eqPoly τ * (Ã_Z * B̃_Z - C̃_Z)` has individual degree `≤ 3`.
   By Schwartz–Zippel, an unsatisfying `Z` survives with probability at most `s / |F|`.
2. **Outer sumcheck (`outerSumcheckStage`)**: `s` rounds of `Sumcheck.round 3` reduce the sum
   claim to an evaluation claim at `r_x ∈ F^s`, with soundness error `3 * s / |F|`.
3. **Inner linear fold (`innerFoldStep`)**: the prover sends `(v_A, v_B, v_C)` claiming
   `(Ã_Z(r_x), B̃_Z(r_x), C̃_Z(r_x))`; the verifier checks
   `e_x = eqPoly τ (r_x) * (v_A * v_B - v_C)` and samples `(r_A, r_B, r_C) ← F^3` to batch the
   three claims into `r_A * v_A + r_B * v_B + r_C * v_C`, with soundness error `1 / |F|`.
4. **Inner sumcheck (`innerSumcheckStage`)**: `s` rounds of `Sumcheck.round 2` on
   `spartanInnerPoly inst Z r_x r_A r_B r_C`, whose value at `Y` is
   `(r_A * Ã(r_x, Y) + r_B * B̃(r_x, Y) + r_C * C̃(r_x, Y)) * Z̃(Y)` (individual degree `≤ 2`),
   reducing the batched claim to an evaluation claim at `r_y ∈ F^s`, with soundness error
   `2 * s / |F|`.
5. **Polynomial commitment opening (`pcsEvalStep`)**: the prover opens `Z̃(r_y)` via a single
   `PolyCommitScheme` evaluation against `c_Z = PCS.commit (multilinearExtension Z) rand`;
   evaluation binding enforces exact verification with error `0`.

The composed verifier `spartanVerifier` depends only on `PCS`, `inst`, and `c_Z` (never on `Z` or
`rand`), achieves perfect completeness (`spartanIOP_complete`), and satisfies the total
soundness bound `(6 * s + 1 : ℝ) / Fintype.card F` (`spartanIOP_sound_le`).

## Scope and model boundary

* Dense hypercube-indexed `SpartanR1CS F s` (`2^s × 2^s` matrices) is modeled directly; sparse
  matrix `Spark` encoding and sublinear prover arithmetic are out of scope.
* `SpartanR1CS.Sat` expresses the homogeneous matrix relation `(A Z)(x) * (B Z)(x) = (C Z)(x)`,
  which is unconditionally satisfied by `Z = 0`; affine instances / public inputs must be
  encoded via a constrained constant wire (outside this kernel predicate).
* Formalizes the intermediate polynomial IOP (`OracleSpec.empty`) against a pre-fixed honest
  commitment `c_Z = PCS.commit (multilinearExtension Z) rand` using an abstract
  `PolyCommitScheme` under `EvalComplete`, `OpenValueCorrect`, perfect unconditional
  `EvaluationBinding`, and `ValidPoly (multilinearExtension Z)`; commitment extraction / knowledge
  soundness, zero-knowledge blinding, Fiat–Shamir ROM compilation, concrete DLOG/lattice
  instantiations, and full `[Setty2020]` protocol integration are tracked in
  `https://github.com/cslib-community/cslib-frontier/issues/13571`.

## Main definitions

* `SpartanR1CS`, `matVec`, `SpartanR1CS.Sat`: hypercube-indexed R1CS instances and homogeneous
  satisfiability relation.
* `tauSpec`, `sumcheckIterSpec`, `innerFoldSpec`, `spartanCoreSpec`, `SpartanInnerEnd`,
  `spartanInnerMatrixCoeff`, `spartanCoreVerifier`, `spartanCore`, `spartanCoreRbrError`:
  shared witness-independent 4-stage R1CS-to-Sumcheck core reduction.
* `pcsEvalSpec`, `spartanSpec`, `spartanVerifier`, `spartanIOP`, `spartanRbrError`:
  Stage-5 PCS opening, full 5-stage Spartan IOP, and round-by-round soundness profile.

## Main results

* `spartanCore_verifier_eq`, `sum_spartanCoreRbrError`, `spartanCore_complete`,
  `spartanCore_rbrSound`: witness independence, completeness, and round-by-round soundness of the
  shared 4-stage R1CS-to-Sumcheck core reduction.
* `spartanIOP_verifier_eq`, `spartanIOP_complete`, `spartanIOP_rbrSound`, `spartanIOP_sound`,
  `spartanIOP_sound_le`: end-to-end witness independence, exact completeness, and
  `(6 * s + 1) / |F|` soundness against an unsatisfying committed witness `Z`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Multilinear Extension Helpers -/

section Multilinear

variable {F : Type} [CommRing F] {s : ℕ}

private lemma eval_multilinearExtension_eq_sum_eqPoly (f : (Fin s → Bool) → F) (r : Fin s → F) :
    eval r (multilinearExtension f) =
      ∑ b : Fin s → Bool, f b * eval (bitPoint (R := F) b) (eqPoly r) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_eqPoly_bitPoint]

private lemma multilinearExtension_eq_zero_iff (f : (Fin s → Bool) → F) :
    multilinearExtension f = 0 ↔ ∀ b : Fin s → Bool, f b = 0 := by
  constructor
  · intro h b
    have := congrArg (eval (bitPoint (R := F) b)) h
    simpa only [eval_multilinearExtension, map_zero] using this
  · intro h
    simp only [multilinearExtension, h, map_zero, zero_mul, Finset.sum_const_zero]

end Multilinear

/-! ### Section 2: Spartan R1CS, Matrix Partial MLEs, and Outer/Inner Sumcheck Polynomials -/

section SpartanR1CS

/-- A hypercube-indexed R1CS instance over `F` of dimension `s` (`2^s` constraints and variables),
given by matrices `A, B, C : {0, 1}^s × {0, 1}^s → F`. -/
structure SpartanR1CS (F : Type) (s : ℕ) where
  /-- Left linear combination matrix `A`. -/
  A : (Fin s → Bool) → (Fin s → Bool) → F
  /-- Right linear combination matrix `B`. -/
  B : (Fin s → Bool) → (Fin s → Bool) → F
  /-- Output linear combination matrix `C`. -/
  C : (Fin s → Bool) → (Fin s → Bool) → F

variable {F : Type} [CommRing F] {s : ℕ}

private def SpartanR1CS.mat (inst : SpartanR1CS F s) :
    Fin 3 → (Fin s → Bool) → (Fin s → Bool) → F
  | ⟨0, _⟩ => inst.A
  | ⟨1, _⟩ => inst.B
  | ⟨2, _⟩ => inst.C

/-- Matrix-vector product `(M * Z)(x) = ∑_{y ∈ {0,1}^s} M(x, y) * Z(y)` over `{0, 1}^s`. -/
@[expose] def matVec (M : (Fin s → Bool) → (Fin s → Bool) → F)
    (Z : (Fin s → Bool) → F) (x : Fin s → Bool) : F :=
  ∑ y : Fin s → Bool, M x y * Z y

/-- Homogeneous R1CS satisfiability: `(A Z)(x) * (B Z)(x) = (C Z)(x)` for every constraint
`x ∈ {0, 1}^s`. Note that homogeneous satisfiability always holds for `Z = 0`; affine instances
are modeled outside this predicate by fixing a public-input constant wire (e.g. `Z(0) = 1`). -/
@[expose] def SpartanR1CS.Sat (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) : Prop :=
  ∀ x : Fin s → Bool, matVec inst.A Z x * matVec inst.B Z x = matVec inst.C Z x

private def r1csResid (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (x : Fin s → Bool) : F :=
  matVec inst.A Z x * matVec inst.B Z x - matVec inst.C Z x

private lemma sat_iff_r1csResid_eq_zero (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    inst.Sat Z ↔ ∀ x : Fin s → Bool, r1csResid inst Z x = 0 := by
  simp only [SpartanR1CS.Sat, r1csResid, sub_eq_zero]

private noncomputable def matPartialMLE (M : (Fin s → Bool) → (Fin s → Bool) → F)
    (rx : Fin s → F) : MvPolynomial (Fin s) F :=
  multilinearExtension fun y => eval rx (multilinearExtension fun x => M x y)

private lemma sum_matPartialMLE_mul_multilinearExtension (M : (Fin s → Bool) → (Fin s → Bool) → F)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) :
    ∑ y : Fin s → Bool,
        eval (bitPoint (R := F) y) (matPartialMLE M rx * multilinearExtension Z) =
      eval rx (multilinearExtension (matVec M Z)) := by
  simp only [map_mul, matPartialMLE, eval_multilinearExtension]
  simp only [eval_multilinearExtension_eq_sum_eqPoly, matVec]
  calc ∑ y : Fin s → Bool,
        (∑ x : Fin s → Bool, M x y * eval (bitPoint (R := F) x) (eqPoly rx)) * Z y
      = ∑ y : Fin s → Bool, ∑ x : Fin s → Bool,
          M x y * Z y * eval (bitPoint (R := F) x) (eqPoly rx) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x : Fin s → Bool, ∑ y : Fin s → Bool,
          M x y * Z y * eval (bitPoint (R := F) x) (eqPoly rx) := Finset.sum_comm
    _ = ∑ x : Fin s → Bool,
          (∑ y : Fin s → Bool, M x y * Z y) * eval (bitPoint (R := F) x) (eqPoly rx) := by
        refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm

private noncomputable def spartanOuterPoly (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) : MvPolynomial (Fin s) F :=
  eqPoly τ *
    (multilinearExtension (matVec inst.A Z) * multilinearExtension (matVec inst.B Z) -
      multilinearExtension (matVec inst.C Z))

private lemma degreeOf_spartanOuterPoly_le (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) (i : Fin s) :
    (spartanOuterPoly inst Z τ).degreeOf i ≤ 3 := by
  have heq := degreeOf_eqPoly_le_one τ i
  have hA := degreeOf_multilinearExtension_le_one (matVec inst.A Z) i
  have hB := degreeOf_multilinearExtension_le_one (matVec inst.B Z) i
  have hC := degreeOf_multilinearExtension_le_one (matVec inst.C Z) i
  have hAB :
      (multilinearExtension (matVec inst.A Z) *
        multilinearExtension (matVec inst.B Z)).degreeOf i ≤ 2 :=
    (degreeOf_mul_le i _ _).trans (by omega)
  have hsub :
      (multilinearExtension (matVec inst.A Z) * multilinearExtension (matVec inst.B Z) -
        multilinearExtension (matVec inst.C Z)).degreeOf i ≤ 2 :=
    (degreeOf_sub_le i _ _).trans (max_le hAB (by omega))
  exact (degreeOf_mul_le i _ _).trans (by omega)

private lemma sum_eval_spartanOuterPoly (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) :
    ∑ x : Fin s → Bool, eval (bitPoint (R := F) x) (spartanOuterPoly inst Z τ) =
      eval τ (multilinearExtension (r1csResid inst Z)) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [spartanOuterPoly, map_mul, map_sub, eval_multilinearExtension, r1csResid, mul_comm]

private noncomputable def spartanInnerPoly (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) (rA rB rC : F) : MvPolynomial (Fin s) F :=
  (C rA * matPartialMLE inst.A rx + C rB * matPartialMLE inst.B rx +
    C rC * matPartialMLE inst.C rx) * multilinearExtension Z

private lemma degreeOf_spartanInnerPoly_le (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (rA rB rC : F) (i : Fin s) :
    (spartanInnerPoly inst Z rx rA rB rC).degreeOf i ≤ 2 := by
  have hA : (C rA * matPartialMLE inst.A rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hB : (C rB * matPartialMLE inst.B rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hC : (C rC * matPartialMLE inst.C rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hlin :
      (C rA * matPartialMLE inst.A rx + C rB * matPartialMLE inst.B rx +
        C rC * matPartialMLE inst.C rx).degreeOf i ≤ 1 :=
    (degreeOf_add_le i _ _).trans (max_le ((degreeOf_add_le i _ _).trans (max_le hA hB)) hC)
  have hZ := degreeOf_multilinearExtension_le_one Z i
  exact (degreeOf_mul_le i _ _).trans (by omega)

private lemma sum_eval_spartanInnerPoly (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (rA rB rC : F) :
    ∑ y : Fin s → Bool, eval (bitPoint (R := F) y) (spartanInnerPoly inst Z rx rA rB rC) =
      rA * eval rx (multilinearExtension (matVec inst.A Z)) +
      rB * eval rx (multilinearExtension (matVec inst.B Z)) +
      rC * eval rx (multilinearExtension (matVec inst.C Z)) := by
  have hexp : ∀ y : Fin s → Bool,
      eval (bitPoint (R := F) y) (spartanInnerPoly inst Z rx rA rB rC) =
        rA * eval (bitPoint (R := F) y) (matPartialMLE inst.A rx * multilinearExtension Z) +
        rB * eval (bitPoint (R := F) y) (matPartialMLE inst.B rx * multilinearExtension Z) +
        rC * eval (bitPoint (R := F) y) (matPartialMLE inst.C rx * multilinearExtension Z) := by
    intro y
    simp only [spartanInnerPoly, map_mul, map_add, eval_C]
    ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_matPartialMLE_mul_multilinearExtension]

end SpartanR1CS

/-! ### Section 3: Stage Sumcheck Identities and Outer Schwartz–Zippel Bound -/

section StageHelpers

variable {F : Type} [Field F] {s : ℕ}

private lemma partialSum_spartanOuterPoly_zero (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) (r : Fin 0 → F) :
    Sumcheck.partialSum (spartanOuterPoly inst Z τ) r =
      eval τ (multilinearExtension (r1csResid inst Z)) := by
  rw [Subsingleton.elim r Fin.elim0, Sumcheck.partialSum_zero_eq_sum]
  exact sum_eval_spartanOuterPoly inst Z τ

private lemma partialSum_spartanInnerPoly_zero (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) (r : Fin 3 → F) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) r0 =
      ∑ i : Fin 3, r i * eval rx (multilinearExtension (matVec (inst.mat i) Z)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum, sum_eval_spartanInnerPoly,
    Fin.sum_univ_three]
  rfl

variable [Fintype F]

private lemma spartanOuter_schwartzZippel_le (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (hUnsat : ¬ inst.Sat Z) :
    (ProbComp.eval (ProbComp.uniform (Fin s → F))).toOuterMeasure
        {τ | Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0} ≤
      (s : ℝ≥0∞) / Fintype.card F := by
  have hne : multilinearExtension (r1csResid inst Z) ≠ 0 := by
    intro h0
    exact hUnsat ((sat_iff_r1csResid_eq_zero inst Z).mpr
      ((multilinearExtension_eq_zero_iff _).mp h0))
  have hset : {τ : Fin s → F | Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0} =
      {τ : Fin s → F | eval τ (multilinearExtension (r1csResid inst Z)) = 0} := by
    ext τ
    simp only [Set.mem_ofPred_eq, partialSum_spartanOuterPoly_zero]
  rw [hset]
  exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
    ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin s))

end StageHelpers

/-! ### Section 4: The Composed 5-Stage Spartan Polynomial IOP -/

section SpartanIOP

variable {F Rand Commit Proof : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-! #### Stage 1: Outer `τ`-sampling reduction -/

/-- Round specification for Stage 1: the verifier samples `τ : Fin s → F`. -/
abbrev tauSpec (F : Type) (s : ℕ) : Spec := [.verifier (Fin s → F)]

private abbrev OuterStart (F : Type) (s : ℕ) : Type := Σ _ : Fin s → F, Sumcheck.Claim F 0

private abbrev OuterEnd (F : Type) (s : ℕ) : Type := Σ _ : Fin s → F, Sumcheck.Claim F s

private def outerStartLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (OuterStart F s) :=
  {x | x.2 ∈ language (Sumcheck.rel (spartanOuterPoly inst Z x.1) 0)}

private def outerEndLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (OuterEnd F s) :=
  {x | x.2 ∈ language (Sumcheck.rel (spartanOuterPoly inst Z x.1) s)}

private noncomputable def tauStep (F : Type) [Field F] [Fintype F] (s : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (tauSpec F s) Unit Unit (OuterStart F s) Unit where
  prover _ _ :=
    pure (show (Fin s → F) → ProbOracleComp OracleSpec.empty (OuterStart F s × Unit) from
      fun τ => pure (⟨τ, ⟨Fin.elim0, 0⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin s → F), ())
      decide := fun _ c => pure (some ⟨c.1, ⟨Fin.elim0, 0⟩⟩) }

omit [DecidableEq F] in
/-- Stage 1 (`tauStep`) is perfectly complete whenever `inst.Sat Z`. -/
private theorem tauStep_complete (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (tauStep F s).Complete World.plain (fun _ _ => inst.Sat Z)
      (fun x _ => x ∈ outerStartLang inst Z) 0 := by
  intro _ _ hSat
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [tauStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind,
    PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun τ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0
  rw [partialSum_spartanOuterPoly_zero,
    (multilinearExtension_eq_zero_iff _).mpr ((sat_iff_r1csResid_eq_zero inst Z).mp hSat), map_zero]

omit [DecidableEq F] in
/-- Stage 1 (`tauStep`) is round-by-round sound with error `s / |F|` by Schwartz–Zippel. -/
private theorem tauStep_rbrSound (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (tauStep F s).verifier.RbrSound {_u : Unit | inst.Sat Z} (outerStartLang inst Z)
      ((s : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun _ p => match p with
    | none => inst.Sat Z
    | some (τ, _) => Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0,
    fun _ hnsat h => hnsat h, fun _ => ⟨fun hnsat => ?_, fun τ hS ⟨y, hy, hout⟩ => ?_⟩⟩
  · exact spartanOuter_schwartzZippel_le inst Z hnsat
  · obtain rfl := Option.some.inj hout
    obtain ⟨_, hrel⟩ := hy
    exact hS hrel

/-! #### Stage 2: Outer Sumcheck (`d = 3`, `s` rounds) -/

/-- Round specification for `s` rounds of sumcheck. -/
abbrev sumcheckIterSpec (F : Type) [Semiring F] (s : ℕ) : Spec :=
  iterSpec (fun _ => Sumcheck.roundSpec F) s

private noncomputable def outerSumcheckStage (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (sumcheckIterSpec F s)
      (OuterStart F s) Unit (OuterEnd F s) Unit :=
  Sumcheck.bundleRounds 3 (spartanOuterPoly inst Z) s

private noncomputable def outerSumcheckVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (s : ℕ) :
    Verifier OracleSpec.empty (sumcheckIterSpec F s) (OuterStart F s) (OuterEnd F s) :=
  Sumcheck.bundleVerifier F (Fin s → F) 3 s

/-! #### Stage 3: Outer-to-inner claim check and random linear fold -/

/-- Round specification for Stage 3: prover sends `(v_A, v_B, v_C) : Fin 3 → F`, verifier samples
linear-combination weights `(r_A, r_B, r_C) : Fin 3 → F`. -/
abbrev innerFoldSpec (F : Type) : Spec :=
  [.prover (Fin 3 → F) (OracleInterface.full (Fin 3 → F)), .verifier (Fin 3 → F)]

private abbrev InnerStart (F : Type) (s : ℕ) : Type :=
  Σ _ : (Fin s → F) × (Fin 3 → F), Sumcheck.Claim F 0

/-- Output statement of the 4-stage Spartan R1CS-to-Sumcheck core: outer evaluation point `r_x`,
inner linear-combination weights `r : Fin 3 → F`, and inner sumcheck evaluation claim at `r_y`. -/
abbrev SpartanInnerEnd (F : Type) (s : ℕ) : Type :=
  Σ _ : (Fin s → F) × (Fin 3 → F), Sumcheck.Claim F s

private def innerStartLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (InnerStart F s) :=
  {x | let (rx, r) := x.1
    x.2 ∈ language (Sumcheck.rel (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) 0)}

private def innerEndLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (SpartanInnerEnd F s) :=
  {x | let (rx, r) := x.1
    x.2 ∈ language (Sumcheck.rel (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) s)}

private abbrev innerFoldAccepts (x : OuterEnd F s) (v : Fin 3 → F) : Prop :=
  x.2.value = eval x.2.challenges (eqPoly x.1) * (v 0 * v 1 - v 2)

private noncomputable def honestMatEvals (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (i : Fin 3) : F :=
  eval rx (multilinearExtension (matVec (inst.mat i) Z))

private noncomputable def innerFoldVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (s : ℕ) :
    Verifier OracleSpec.empty (innerFoldSpec F) (OuterEnd F s) (InnerStart F s) where
  samplers := (ProbComp.uniform (Fin 3 → F), ())
  decide x c := do
    let v ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (innerFoldSpec F))
      (.inr (.inl ()))
    return if innerFoldAccepts x v
      then some ⟨(x.2.challenges, c.1), ⟨Fin.elim0, ∑ i : Fin 3, c.1 i * v i⟩⟩
      else none

private noncomputable def innerFoldStep (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (innerFoldSpec F)
      (OuterEnd F s) Unit (InnerStart F s) Unit where
  prover x _ :=
    let v := honestMatEvals inst Z x.2.challenges
    pure (show ProbOracleComp OracleSpec.empty
        ((Fin 3 → F) × ((Fin 3 → F) → ProbOracleComp OracleSpec.empty _)) from
      pure (v, fun r => pure (⟨(x.2.challenges, r), ⟨Fin.elim0, ∑ i : Fin 3, r i * v i⟩⟩, ())))
  verifier := innerFoldVerifier F s

omit [Fintype F] [DecidableEq F] in
private lemma mem_outerEndLang_iff (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (x : OuterEnd F s) :
    x ∈ outerEndLang inst Z ↔ eval x.2.challenges (spartanOuterPoly inst Z x.1) = x.2.value := by
  simp only [outerEndLang, Set.mem_ofPred_eq, language, Sumcheck.rel, Sumcheck.partialSum_self,
    exists_const]

private theorem innerFoldStep_complete (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerFoldStep inst Z).Complete World.plain
      (fun x _ => x ∈ outerEndLang inst Z) (fun y _ => y ∈ innerStartLang inst Z) 0 := by
  intro x _ hx
  have hx' : eval x.2.challenges (spartanOuterPoly inst Z x.1) = x.2.value :=
    (mem_outerEndLang_iff inst Z x).mp hx
  have hacc : innerFoldAccepts x (honestMatEvals inst Z x.2.challenges) := by
    rw [innerFoldAccepts, ← hx']
    simp only [spartanOuterPoly, honestMatEvals, SpartanR1CS.mat, map_mul, map_sub]
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [innerFoldStep, innerFoldVerifier, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨ite_eq_left hacc, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum
      (spartanInnerPoly inst Z x.2.challenges (r 0) (r 1) (r 2)) Fin.elim0 =
    ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i
  exact partialSum_spartanInnerPoly_zero inst Z x.2.challenges r Fin.elim0

private theorem innerFoldStep_rbrSound (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerFoldStep inst Z).verifier.RbrSound (outerEndLang inst Z) (innerStartLang inst Z)
      (1 / (Fintype.card F : ℝ≥0∞), ()) := by
  refine ⟨fun x p => match p with
    | none => x ∈ outerEndLang inst Z
    | some (v, none) =>
        innerFoldAccepts x v ∧ ∀ i : Fin 3, honestMatEvals inst Z x.2.challenges i = v i
    | some (v, some (r, _)) => innerFoldAccepts x v ∧
        ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i,
    fun _ hx h => hx h, fun x => ⟨fun hS v ⟨hacc, hveq⟩ => ?_, fun v => ⟨fun hS => ?_,
      fun r hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩⟩
  · apply hS
    rw [mem_outerEndLang_iff, hacc]
    simp only [spartanOuterPoly, map_mul, map_sub, ← hveq 0, ← hveq 1, ← hveq 2,
      honestMatEvals, SpartanR1CS.mat]
  · change (ProbComp.eval (ProbComp.uniform (Fin 3 → F))).toOuterMeasure
        {r | innerFoldAccepts x v ∧
          ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i} ≤
      1 / (Fintype.card F : ℝ≥0∞)
    by_cases hacc : innerFoldAccepts x v
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hall => hS ⟨hacc, hall⟩
      have hset : {r : Fin 3 → F | innerFoldAccepts x v ∧
            ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i} =
          {r : Fin 3 → F |
            ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i} :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hacc, h⟩⟩
      rw [hset, ProbComp.eval_uniform]
      exact le_of_eq (toOuterMeasure_batchEval_eq
        (eval := fun (p : MvPolynomial (Fin s) F) z => MvPolynomial.eval z p)
        (fun i : Fin 3 => multilinearExtension (matVec (inst.mat i) Z)) x.2.challenges v hi₀)
    · have hset : {r : Fin 3 → F | innerFoldAccepts x v ∧
            ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i} =
          ∅ := Set.ext fun _ => ⟨fun h => hacc h.1, False.elim⟩
      simp [hset]
  · change (if innerFoldAccepts x v then some ⟨(x.2.challenges, r),
        ⟨Fin.elim0, ∑ i : Fin 3, r i * v i⟩⟩ else none) = some y at hout
    split_ifs at hout with hacc
    obtain rfl := Option.some.inj hout
    change Sumcheck.partialSum (spartanInnerPoly inst Z x.2.challenges (r 0) (r 1) (r 2))
      Fin.elim0 = ∑ i : Fin 3, r i * v i at hy
    rw [partialSum_spartanInnerPoly_zero] at hy
    exact hS ⟨hacc, hy⟩

/-! #### Stage 4: Inner Sumcheck (`d = 2`, `s` rounds) -/

private noncomputable def innerSumcheckStage (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (sumcheckIterSpec F s)
      (InnerStart F s) Unit (SpartanInnerEnd F s) Unit :=
  Sumcheck.bundleRounds 2
    (fun θ : (Fin s → F) × (Fin 3 → F) => spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) s

private noncomputable def innerSumcheckVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (s : ℕ) :
    Verifier OracleSpec.empty (sumcheckIterSpec F s) (InnerStart F s) (SpartanInnerEnd F s) :=
  Sumcheck.bundleVerifier F ((Fin s → F) × (Fin 3 → F)) 2 s

/-! #### Shared 4-Stage R1CS-to-Sumcheck Core Reduction -/

/-- Round specification of the shared 4-stage Spartan R1CS-to-Sumcheck core reduction
(outer `τ`-sampling, degree-3 outer sumcheck, inner linear fold, degree-2 inner sumcheck). -/
abbrev spartanCoreSpec (F : Type) [Semiring F] (s : ℕ) : Spec :=
  (tauSpec F s ++ sumcheckIterSpec F s) ++ (innerFoldSpec F ++ sumcheckIterSpec F s)

/-- Linearly combined bivariate matrix multilinear coefficient
`r 0 * Ã(rx, ry) + r 1 * B̃(rx, ry) + r 2 * C̃(rx, ry)`. -/
@[expose] noncomputable def spartanInnerMatrixCoeff (inst : SpartanR1CS F s)
    (rx : Fin s → F) (r : Fin 3 → F) (ry : Fin s → F) : F :=
  r 0 * eval ry (multilinearExtension fun y =>
      eval rx (multilinearExtension fun x => inst.A x y)) +
  r 1 * eval ry (multilinearExtension fun y =>
      eval rx (multilinearExtension fun x => inst.B x y)) +
  r 2 * eval ry (multilinearExtension fun y =>
      eval rx (multilinearExtension fun x => inst.C x y))

omit [Fintype F] [DecidableEq F] in
private lemma eval_spartanInnerPoly_eq (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (r : Fin 3 → F) (ry : Fin s → F) :
    eval ry (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) =
      spartanInnerMatrixCoeff inst rx r ry * eval ry (multilinearExtension Z) := by
  simp only [spartanInnerPoly, spartanInnerMatrixCoeff, matPartialMLE, map_mul, map_add, eval_C]

omit [Fintype F] [DecidableEq F] in
private lemma mem_innerEndLang_iff (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (x : SpartanInnerEnd F s) :
    x ∈ innerEndLang inst Z ↔
      let ⟨⟨rx, r⟩, claim⟩ := x
      spartanInnerMatrixCoeff inst rx r claim.challenges *
        eval claim.challenges (multilinearExtension Z) = claim.value := by
  rcases x with ⟨⟨rx, r⟩, claim⟩
  simp only [innerEndLang, Set.mem_ofPred_eq, language, Sumcheck.rel, Sumcheck.partialSum_self,
    eval_spartanInnerPoly_eq, exists_const]

/-- Instance- and witness-independent verifier for the shared 4-stage Spartan core reduction. -/
noncomputable def spartanCoreVerifier (F : Type) [Field F] [Fintype F] [DecidableEq F] (s : ℕ) :
    Verifier OracleSpec.empty (spartanCoreSpec F s) Unit (SpartanInnerEnd F s) :=
  ((tauStep F s).verifier.append (outerSumcheckVerifier F s)).append
    ((innerFoldVerifier F s).append (innerSumcheckVerifier F s))

/-- Shared 4-stage R1CS-to-Sumcheck reduction from `inst.Sat Z` to an inner multilinear evaluation
claim `spartanInnerMatrixCoeff inst rx r ry * Z̃(ry) = claim.value`. -/
noncomputable def spartanCore (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanCoreSpec F s)
      Unit Unit (SpartanInnerEnd F s) Unit :=
  ((tauStep F s).append (outerSumcheckStage inst Z)).append
    ((innerFoldStep inst Z).append (innerSumcheckStage inst Z))

/-- The verifier of `spartanCore inst Z` is identically `spartanCoreVerifier F s`, independent of
both `inst` and `Z`. -/
theorem spartanCore_verifier_eq (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (spartanCore inst Z).verifier = spartanCoreVerifier F s := by
  simp only [spartanCore, spartanCoreVerifier, Reduction.append, outerSumcheckStage,
    outerSumcheckVerifier, innerFoldStep, innerSumcheckStage, innerSumcheckVerifier,
    Sumcheck.bundleRounds_verifier]

/-- Per-challenge round-by-round soundness error profile of `spartanCore`. -/
@[expose] noncomputable def spartanCoreRbrError (F : Type) [Field F] [Fintype F] (s : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (spartanCoreSpec F s) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      ((s : ℝ≥0∞) / Fintype.card F, ())
      (PerChallenge.iterate (fun _ => ((3 : ℝ≥0∞) / Fintype.card F, ())) s))
    (PerChallenge.append _ _
      (1 / (Fintype.card F : ℝ≥0∞), ())
      (PerChallenge.iterate (fun _ => ((2 : ℝ≥0∞) / Fintype.card F, ())) s))

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `spartanCore`: `(6 * s + 1) / |F|`. -/
theorem sum_spartanCoreRbrError :
    PerChallenge.sum (spartanCoreSpec F s) (spartanCoreRbrError F s) =
      ((6 * s + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [spartanCoreRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Perfect completeness of the shared 4-stage R1CS-to-Sumcheck reduction `spartanCore`. -/
theorem spartanCore_complete (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (spartanCore inst Z).Complete World.plain (fun _ _ => inst.Sat Z)
      (fun x _ => let ⟨⟨rx, r⟩, claim⟩ := x
        spartanInnerMatrixCoeff inst rx r claim.challenges *
          eval claim.challenges (multilinearExtension Z) = claim.value) 0 := by
  have h2 := Sumcheck.bundleRounds_complete 3 (le_rfl (a := s)) (spartanOuterPoly inst Z)
    (degreeOf_spartanOuterPoly_le inst Z)
  have h4 := Sumcheck.bundleRounds_complete 2 (le_rfl (a := s))
    (fun θ : (Fin s → F) × (Fin 3 → F) => spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2))
    fun θ => degreeOf_spartanInnerPoly_le inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)
  have hAll : (spartanCore inst Z).Complete World.plain (fun _ _ => inst.Sat Z)
      (fun x _ => x ∈ innerEndLang inst Z) 0 := by
    unfold spartanCore outerSumcheckStage innerSumcheckStage
    simpa only [innerEndLang, Set.mem_ofPred_eq, add_zero] using
      ((tauStep_complete inst Z).append h2).append ((innerFoldStep_complete inst Z).append h4)
  simpa only [mem_innerEndLang_iff] using hAll

/-- Round-by-round soundness of `spartanCoreVerifier F s` for any R1CS instance `inst` and
assignment `Z`. -/
theorem spartanCore_rbrSound (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (spartanCoreVerifier F s).RbrSound {_u : Unit | inst.Sat Z}
      {x | let ⟨⟨rx, r⟩, claim⟩ := x
        spartanInnerMatrixCoeff inst rx r claim.challenges *
          eval claim.challenges (multilinearExtension Z) = claim.value}
      (spartanCoreRbrError F s) := by
  have h2 := Sumcheck.bundleRounds_rbrSound 3 (le_rfl (a := s)) (spartanOuterPoly inst Z)
    (degreeOf_spartanOuterPoly_le inst Z)
  have h4 := Sumcheck.bundleRounds_rbrSound 2 (le_rfl (a := s))
    (fun θ : (Fin s → F) × (Fin 3 → F) => spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2))
    fun θ => degreeOf_spartanInnerPoly_le inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)
  have hAll : (spartanCoreVerifier F s).RbrSound {_u : Unit | inst.Sat Z}
      (innerEndLang inst Z) (spartanCoreRbrError F s) := by
    rw [← spartanCore_verifier_eq inst Z]
    exact ((tauStep_rbrSound inst Z).append h2).append ((innerFoldStep_rbrSound inst Z).append h4)
  have hlang : innerEndLang inst Z = {x | let ⟨⟨rx, r⟩, claim⟩ := x
      spartanInnerMatrixCoeff inst rx r claim.challenges *
        eval claim.challenges (multilinearExtension Z) = claim.value} :=
    Set.ext (mem_innerEndLang_iff inst Z)
  rwa [← hlang]

/-! #### Stage 5: Single `PolyCommitScheme` evaluation of `Z̃(r_y)` -/

/-- Round specification for Stage 5: prover sends a single polynomial commitment opening for
`Z̃(r_y)`. -/
abbrev pcsEvalSpec (F Proof : Type) : Spec :=
  [.prover (PolyCommitScheme.Opening F Proof)
    (OracleInterface.full (PolyCommitScheme.Opening F Proof))]

private noncomputable def pcsEvalVerifier
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (cZ : Commit) :
    Verifier OracleSpec.empty (pcsEvalSpec F Proof) (SpartanInnerEnd F s) Unit where
  samplers := ()
  decide := fun ⟨⟨rx, r⟩, claim⟩ _ => do
    let op ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsEvalSpec F Proof))
      (.inr (.inl ()))
    return if PCS.verifyEval cZ claim.challenges op.value op.proof = true ∧
        claim.value = spartanInnerMatrixCoeff inst rx r claim.challenges * op.value
      then some ()
      else none

private noncomputable def pcsEvalStep
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (pcsEvalSpec F Proof)
      (SpartanInnerEnd F s) Unit Unit Unit where
  prover x _ :=
    pure (show ProbOracleComp OracleSpec.empty
        (PolyCommitScheme.Opening F Proof × (Unit × Unit)) from
      pure (PCS.openEval (multilinearExtension Z) rand x.2.challenges, ((), ())))
  verifier := pcsEvalVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)

omit [Fintype F] in
private theorem pcsEvalStep_complete
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hVal : PCS.OpenValueCorrect)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (pcsEvalStep PCS inst Z rand).Complete World.plain
      (fun x _ => let ⟨⟨rx, r⟩, claim⟩ := x
        spartanInnerMatrixCoeff inst rx r claim.challenges *
          eval claim.challenges (multilinearExtension Z) = claim.value) Accept 0 := by
  rintro ⟨⟨rx, r⟩, claim⟩ _ hrel
  have hvis : PCS.verifyEval (PCS.commit (multilinearExtension Z) rand) claim.challenges
      (PCS.openEval (multilinearExtension Z) rand claim.challenges).value
      (PCS.openEval (multilinearExtension Z) rand claim.challenges).proof = true :=
    hComp.verifyEval_openEval hValid rand claim.challenges
  have hvalEq : (PCS.openEval (multilinearExtension Z) rand claim.challenges).value =
      MvPolynomial.eval claim.challenges (multilinearExtension Z) :=
    (hVal (multilinearExtension Z) rand claim.challenges hValid).trans
      (hEval (multilinearExtension Z) claim.challenges)
  have hchk : PCS.verifyEval (PCS.commit (multilinearExtension Z) rand) claim.challenges
      (PCS.openEval (multilinearExtension Z) rand claim.challenges).value
      (PCS.openEval (multilinearExtension Z) rand claim.challenges).proof = true ∧
      claim.value = spartanInnerMatrixCoeff inst rx r claim.challenges *
        (PCS.openEval (multilinearExtension Z) rand claim.challenges).value :=
    ⟨hvis, by rw [hvalEq, hrel]⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [pcsEvalStep, pcsEvalVerifier, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hchk, trivial⟩

omit [Fintype F] in
private theorem pcsEvalStep_rbrSound
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (pcsEvalStep PCS inst Z rand).verifier.RbrSound
      {x | let ⟨⟨rx, r⟩, claim⟩ := x
        spartanInnerMatrixCoeff inst rx r claim.challenges *
          eval claim.challenges (multilinearExtension Z) = claim.value} Set.univ () := by
  refine ⟨fun x _ => let ⟨⟨rx, r⟩, claim⟩ := x
      spartanInnerMatrixCoeff inst rx r claim.challenges *
        eval claim.challenges (multilinearExtension Z) = claim.value,
    fun x hx h => hx h, fun x => ⟨fun hS _ h => hS h, fun op hS ⟨_, _, hout⟩ => ?_⟩⟩
  rcases x with ⟨⟨rx, r⟩, claim⟩
  change (if PCS.verifyEval (PCS.commit (multilinearExtension Z) rand) claim.challenges
        op.value op.proof = true ∧
      claim.value = spartanInnerMatrixCoeff inst rx r claim.challenges * op.value
    then some () else none) = some _ at hout
  split_ifs at hout with hchk
  have hvEq : op.value = MvPolynomial.eval claim.challenges (multilinearExtension Z) :=
    (hBind.eq_eval_of_verifyEval hComp hValid rand claim.challenges hchk.1).trans
      (hEval (multilinearExtension Z) claim.challenges)
  apply hS
  dsimp only
  rw [← hvEq, ← hchk.2]

/-! #### End-to-End Composed Spartan IOP -/

/-- Round specification of the complete 5-stage Spartan R1CS-to-Sumcheck Polynomial IOP. -/
abbrev spartanSpec (F Proof : Type) [Semiring F] (s : ℕ) : Spec :=
  spartanCoreSpec F s ++ pcsEvalSpec F Proof

/-- Witness-independent Spartan verifier against a committed witness `cZ`: checks the
intermediate R1CS-to-Sumcheck IOP transcript from `PCS.commit (multilinearExtension Z) rand`
without seeing `Z` or `rand` (omitting sparse `Spark` encoding and Fiat–Shamir compilation). -/
noncomputable def spartanVerifier
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (cZ : Commit) :
    Verifier OracleSpec.empty (spartanSpec F Proof s) Unit Unit :=
  (spartanCoreVerifier F s).append (pcsEvalVerifier PCS inst cZ)

/-- Five-stage dense R1CS-to-Sumcheck polynomial IOP step against a pre-fixed committed witness
`Z` (motivated by [Setty2020]): sequential composition of the shared 4-stage `spartanCore` and
single `PolyCommitScheme` opening of `Z̃(r_y)` against `PCS.commit (multilinearExtension Z)
rand`. -/
noncomputable def spartanIOP
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanSpec F Proof s) Unit Unit Unit Unit :=
  (spartanCore inst Z).append (pcsEvalStep PCS inst Z rand)

/-- The verifier of `spartanIOP PCS inst Z rand` is identically `spartanVerifier` on the commitment
`PCS.commit (multilinearExtension Z) rand`, independent of `Z` and `rand`. -/
theorem spartanIOP_verifier_eq
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand) :
    (spartanIOP PCS inst Z rand).verifier =
      spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand) := by
  simp only [spartanIOP, spartanVerifier, Reduction.append, spartanCore_verifier_eq, pcsEvalStep]

/-- Per-challenge round-by-round soundness error profile of `spartanIOP`. -/
@[expose] noncomputable def spartanRbrError (F Proof : Type) [Field F] [Fintype F] (s : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (spartanSpec F Proof s) :=
  PerChallenge.append _ _ (spartanCoreRbrError F s) ()

omit [DecidableEq F] in
private lemma sum_spartanRbrError :
    PerChallenge.sum (spartanSpec F Proof s) (spartanRbrError F Proof s) =
      ((6 * s + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [spartanRbrError, PerChallenge.sum_append, PerChallenge.sum, sum_spartanCoreRbrError,
    add_zero]

/-- Perfect completeness of `spartanIOP` against a pre-fixed committed witness `Z` satisfying
homogeneous `inst.Sat Z`: under `PCS.EvalComplete` and `PCS.OpenValueCorrect`, the honest prover
convinces `spartanVerifier` with probability `1` (failure probability `0`). -/
theorem spartanIOP_complete
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hVal : PCS.OpenValueCorrect)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (spartanIOP PCS inst Z rand).Complete World.plain (fun _ _ => inst.Sat Z) Accept 0 := by
  unfold spartanIOP
  simpa only [add_zero] using
    (spartanCore_complete inst Z).append
      (pcsEvalStep_complete PCS hEval hComp hVal inst Z rand hValid)

/-- Round-by-round soundness of `spartanVerifier` against a pre-fixed committed witness
`PCS.commit (multilinearExtension Z) rand` under perfect `PCS.EvaluationBinding` and
`PCS.EvalComplete`: per-challenge errors `s/|F|`, `3/|F|` (`s` times), `1/|F|`, and
`2/|F|` (`s` times). -/
theorem spartanIOP_rbrSound
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).RbrSound
      {_u : Unit | inst.Sat Z} Set.univ (spartanRbrError F Proof s) := by
  exact (spartanCore_rbrSound inst Z).append
    (pcsEvalStep_rbrSound PCS hEval hComp hBind inst Z rand hValid)

/-- Unconditional `ℝ≥0∞` soundness bound for `spartanVerifier` against a pre-fixed committed
witness `PCS.commit (multilinearExtension Z) rand` under perfect `PCS.EvaluationBinding` and
`PCS.EvalComplete`: against every plain-model prover strategy, an unsatisfying witness `Z` is
accepted with probability at most `(6 * s + 1) / |F|` (committed-witness dense R1CS-to-Sumcheck IOP
step, not full extraction-based zkSNARK soundness). -/
theorem spartanIOP_sound
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).Sound
      (oP := OracleSpec.empty) World.plain {_u : Unit | inst.Sat Z} Set.univ
      (((6 * s + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  rw [← sum_spartanRbrError (F := F) (Proof := Proof) (s := s)]
  exact (spartanIOP_rbrSound PCS hEval hComp hBind inst Z rand hValid).sound

/-- Real-valued soundness bound for `spartanVerifier` against a pre-fixed committed witness
`PCS.commit (multilinearExtension Z) rand` under perfect `PCS.EvaluationBinding` and
`PCS.EvalComplete`: if `¬ inst.Sat Z`, every plain-model prover strategy convinces `spartanVerifier`
with probability at most `(6 * s + 1 : ℝ) / Fintype.card F` (outer `τ` `s/|F|` + outer sumcheck
`3s/|F|` + inner linear fold `1/|F|` + inner sumcheck `2s/|F|`). -/
theorem spartanIOP_sound_le
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) (hUnsat : ¬ inst.Sat Z) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSpec F Proof s) α)) :
    ((World.plain.eval
        ((spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).execute
          () P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤
      (6 * s + 1 : ℝ) / Fintype.card F := by
  have hsnd := spartanIOP_sound PCS hEval hComp hBind inst Z rand hValid () hUnsat α P
  have hset : {r : Execution (spartanSpec F Proof s) Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
    ext r
    exact ⟨fun h => ⟨(), trivial, h⟩, fun ⟨⟨⟩, _, h⟩ => h⟩
  rw [hset]
  ennreal_to_real at hsnd
  exact hsnd.trans_eq (by push_cast; rfl)

end SpartanIOP

end Cslib.Crypto.Protocols.Spartan
