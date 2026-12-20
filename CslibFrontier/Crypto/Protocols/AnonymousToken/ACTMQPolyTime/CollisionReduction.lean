/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time `G`-collision reduction for VOLE-ACT-MQ

Certifies the uniform strict-PPT commitment-tail `G`-collision extractors
`gCollisionReductionWord` and `gCollisionFinderWord` (`#7068`) and equates their `PMF` laws with
`ACTMQ.gCollisionReduction` and `collisionExperiment` (`CollisionResistantFor`).

## Main results

* `Cslib.Crypto.AnonymousToken.ACTMQ.gCollisionReductionWord` and
  `isPPTOn_gCollisionReductionWord`: directly wraps `ACTMQ.gCollisionReduction` on `targetScheme`
  and certifies uniform strict PPT via `eval_gCollisionReductionWordImpl_eq`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.eval_gCollisionReductionWord_eq` and
  `eval_gCollisionExperiment_gCollisionReductionWord_eq`: exact `PMF` law equalities against
  `ACTMQ.gCollisionReduction` on `targetScheme S encT n`.
* `Cslib.Crypto.AnonymousToken.ACTMQ.gCollisionFinderWord`, `isPPTOn_gCollisionFinderWord`, and
  `eval_collisionExperiment_gCollisionFinderWord_eq`: `CollisionFinderFor Param` adapter bridging
  `gCollisionExperiment` into `CollisionResistantFor`.

## Implementation notes

`findBindingWitness_of_encTarget_eq` transfers `findBindingWitness` directly across an injective
target encoding `encT : Target ↪ List Bool`, avoiding functional-extensionality rewrites inside
`eval_gCollisionReductionWord_eq`. `eval_collisionExperiment_gCollisionFinderWord_eq` maps the
default fallback `none ↦ ([], [])` to a non-collision (`[] = []`), equating the `CollisionFinderFor`
experiment with `gCollisionExperiment`.
-/

namespace Cslib.Crypto.AnonymousToken.ACTMQ

open Probability Turing.MultiTapeTM

@[expose] public section

/-! ### Reduction 3: `gCollisionReductionWord` and `CollisionResistantFor` bridge -/

section GCollisionReduction

variable {Message : Type} {encM : Message ↪ List Bool} (S : WordSignatureScheme)

/-- Uniform word-level realization of `ACTMQ.gCollisionReduction`: directly instantiates
`ACTMQ.gCollisionReduction` on `targetScheme S id n`, `targetWord n paramWord`, and
`WordExtractedForgerOf.toTyped D (B.atKey paramWord) n`. -/
def gCollisionReductionWord (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (B : WordExtractedForgerOf Message) (n : ℕ) (paramWord : List Bool) :
    ProbComp (Option (List Bool × List Bool)) :=
  gCollisionReduction (targetScheme S id n) (targetWord n paramWord)
    (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n)

private theorem eval_runExtractedWord_eq {Target : Type}
    (encT : Target ↪ List Bool)
    (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (target : Message → List Bool → Target)
    (n : ℕ) (paramWord : List Bool)
    (htargetEq : ∀ m r, targetWord n paramWord m r = encT (target m r))
    (B : WordExtractedForgerOf Message) :
    ProbComp.eval (runExtractedWord S targetWord D B n paramWord) =
      ProbComp.eval (runExtracted (targetScheme S encT n) target
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n)) := by
  unfold runExtractedWord runExtracted WordExtractedForgerOf.toTyped WordExtractedForgerOf.atKey
    ProbOracleComp.runLog ProbOracleComp.runState
  simp only [targetScheme_keyGen, targetScheme_sign, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    ProbOracleComp.runWith_interpret_sumHandler]
  congr 2
  funext req acc
  rw [ProbOracleComp.runWith_query]
  simp only [htargetEq]

/-- `gCollisionReductionWord` is uniform strict PPT in `(n, paramWord)` whenever `targetWord`
and `B` are efficient. -/
@[program_certificate]
theorem isPPTOn_gCollisionReductionWord
    {targetWord : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => targetWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) {B : WordExtractedForgerOf Message} (hB : IsOraclePPT (encTokenOf encM) B) :
    IsPPTOn encParamInput (encSilentOption encWordPair)
      (fun p => gCollisionReductionWord S targetWord D B p.1 p.2) := by
  have himpl : IsPPTOn encParamInput (encSilentOption encWordPair)
      (fun p => (fun opt => opt.map fun w => (w.first.opening, w.second.opening)) <$>
        bindingReductionWord S targetWord D B p.1 p.2) := by
    have := isPPTOn_bindingReductionWord S htarget D hB
    realize_ppt
  refine himpl.congr fun ⟨n, paramWord⟩ => ?_
  unfold gCollisionReductionWord gCollisionReduction bindingReductionWord bindingReduction
  simp only [pmf_norm]
  exact congrArg (PMF.map _)
    (eval_runExtractedWord_eq S (Function.Embedding.refl (List Bool)) targetWord D
      (targetWord n paramWord) n paramWord (fun _ _ => rfl) B)

private theorem findBindingWitness_of_encTarget_eq {Target : Type} [DecidableEq Target]
    (encT : Target ↪ List Bool) (targetWord : Message → List Bool → List Bool)
    (target : Message → List Bool → Target)
    (htargetEq : ∀ m r, targetWord m r = encT (target m r))
    (payload : Payload Message (List Bool))
    (log : List (Payload Message (List Bool) × List Bool)) :
    findBindingWitness targetWord payload log = findBindingWitness target payload log := by
  simp only [findBindingWitness, htargetEq]
  congr 2
  funext entry
  exact decide_eq_decide.mpr encT.injective.eq_iff

/-- Exact `PMF` law equality between `gCollisionReductionWord` and `ACTMQ.gCollisionReduction` on
`targetScheme S encT n`. -/
theorem eval_gCollisionReductionWord_eq {Target : Type} [DecidableEq Target]
    (encT : Target ↪ List Bool)
    (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (target : Message → List Bool → Target)
    (n : ℕ) (paramWord : List Bool)
    (htargetEq : ∀ m r, targetWord n paramWord m r = encT (target m r))
    (B : WordExtractedForgerOf Message) :
    ProbComp.eval (gCollisionReductionWord S targetWord D B n paramWord) =
      ProbComp.eval (gCollisionReduction (targetScheme S encT n) target
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n)) := by
  unfold gCollisionReductionWord gCollisionReduction bindingReduction
  simp only [runExtracted, targetScheme_keyGen, targetScheme_sign, id_eq, htargetEq, pmf_norm]
  simp_rw [findBindingWitness_of_encTarget_eq encT _ target htargetEq]

/-- Exact `gCollisionExperiment` `PMF` law equality for `gCollisionReductionWord`. -/
theorem eval_gCollisionExperiment_gCollisionReductionWord_eq {Tail Target : Type}
    [DecidableEq Tail] [DecidableEq Target]
    (encT : Target ↪ List Bool) (G : List Bool → Tail)
    (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (target : Message → List Bool → Target)
    (n : ℕ) (paramWord : List Bool)
    (htargetEq : ∀ m r, targetWord n paramWord m r = encT (target m r))
    (B : WordExtractedForgerOf Message) :
    ProbComp.eval (gCollisionExperiment G (gCollisionReductionWord S targetWord D B n paramWord)) =
      ProbComp.eval (gCollisionExperiment G (gCollisionReduction (targetScheme S encT n) target
        (WordExtractedForgerOf.toTyped D (B.atKey paramWord) n))) := by
  simp only [gCollisionExperiment, ProbComp.eval_map,
    eval_gCollisionReductionWord_eq S encT targetWord D target n paramWord htargetEq B]

end GCollisionReduction

section GCollisionFinder

/-- Parameterized `CollisionFinderFor` adapter built from `gCollisionReductionWord` by mapping
`none` to `([], [])`. -/
def gCollisionFinderWord {Param : Type} (encParam : Param ↪ List Bool)
    {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme) (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (B : WordExtractedForgerOf Message) : CollisionFinderFor Param :=
  fun n d => (fun opt => opt.getD ([], [])) <$>
    gCollisionReductionWord S targetWord D B n (encParam d)

/-- `gCollisionFinderWord` is uniform strict PPT in `(n, encParam d)`. -/
@[program_certificate]
theorem isPPTOn_gCollisionFinderWord {Param : Type} {encParam : Param ↪ List Bool}
    (hencParam : ComputableInPolyTime encParam encParam encBits)
    {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme)
    {targetWord : ℕ → List Bool → Message → List Bool → List Bool}
    (htarget : ComputableInPolyTime
      (fun p : ℕ × List Bool × Message × List Bool => targetWord p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encTargetArgsOf encM) encBits)
    (D : Decoder encM) {B : WordExtractedForgerOf Message} (hB : IsOraclePPT (encTokenOf encM) B) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => gCollisionFinderWord encParam S targetWord D B p.1 p.2) := by
  have := isPPTOn_gCollisionReductionWord S htarget D hB
  realize_ppt [gCollisionFinderWord]

/-- Running `collisionExperiment` on `gCollisionFinderWord` has the exact `PMF` law of
`gCollisionExperiment` on `gCollisionReductionWord`: the `none ↦ ([], [])` fallback never forms a
collision. -/
theorem eval_collisionExperiment_gCollisionFinderWord_eq {Param : Type}
    (encParam : Param ↪ List Bool) {Tail : Param → Type} [∀ d, DecidableEq (Tail d)]
    (G : ∀ d, List Bool → Tail d) {Message : Type} {encM : Message ↪ List Bool}
    (S : WordSignatureScheme) (targetWord : ℕ → List Bool → Message → List Bool → List Bool)
    (D : Decoder encM) (B : WordExtractedForgerOf Message) (n : ℕ) (d : Param) :
    ProbComp.eval (collisionExperiment G (fun _ _ _ => true)
      (gCollisionFinderWord encParam S targetWord D B) n d) =
      ProbComp.eval (gCollisionExperiment (G d)
        (gCollisionReductionWord S targetWord D B n (encParam d))) := by
  unfold collisionExperiment gCollisionFinderWord gCollisionExperiment
  simp only [pmf_norm]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext opt
  cases opt with
  | none => simp [isCollisionFor, gCollisionAccept]
  | some p =>
    dsimp only [Function.comp_def, Option.getD_some]
    refine congrArg PMF.pure ?_
    rw [Bool.eq_iff_iff]
    simp [isCollisionFor_eq_true_iff, gCollisionAccept]

end GCollisionFinder

end

end Cslib.Crypto.AnonymousToken.ACTMQ
