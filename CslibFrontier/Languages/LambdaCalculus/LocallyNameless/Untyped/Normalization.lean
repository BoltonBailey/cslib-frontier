/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Termination
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.NodeCount

/-!
# Executable normalization of strongly normalizing lambda terms

`FullBeta.stepOrNormal` computes either a full beta step or a certificate that no such step
exists. It traverses beneath abstractions by opening their bodies with a fresh variable,
using the existing computable `HasFresh` interface. This works with the upstream locally
nameless syntax and reduction relation.

`FullBeta.normalize` iterates the certified selector using a strong-normalization proof as
the termination argument. Its output contains both the computed term and proofs of
reachability and normality. No arbitrary bound, partial function, or choice of an existential
witness enters the computation.

## Main definitions

* `FullBeta.stepOrNormal`: a computable decision with a reduction witness.
* `FullBeta.normalize`: a certified normalizer for locally closed, strongly normalizing terms.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta

universe u

variable {Var : Type u}

/-- The result of inspecting a term for a beta-redex, with a certificate in either case. -/
inductive StepOrNormal (M : Term Var) : Type u
  /-- A concrete full beta step. -/
  | step (N : Term Var) (reduction : FullBeta M N)
  /-- No full beta step is possible. -/
  | normal (normality : Relation.Normal FullBeta M)

/-- A computed beta-normal form with its reduction and normality certificates. -/
structure Normalization (M : Term Var) where
  /-- The computed term. -/
  term : Term Var
  /-- The input reaches the computed term by full beta reduction. -/
  reduces : Relation.ReflTransGen FullBeta M term
  /-- The computed term has no full beta successor. -/
  normal : Relation.Normal FullBeta term

private theorem normal_fvar (x : Var) : Relation.Normal FullBeta (.fvar x) := by
  rintro ⟨N, h⟩
  cases h with
  | base h => cases h

private theorem normal_app {M N : Term Var} (hna : ¬ IsAbs M)
    (hM : Relation.Normal FullBeta M) (hN : Relation.Normal FullBeta N) :
    Relation.Normal FullBeta (.app M N) := by
  rintro ⟨R, h⟩
  cases h with
  | base h => cases h; exact hna (.abs _)
  | appL _ h => exact hN ⟨_, h⟩
  | appR _ h => exact hM ⟨_, h⟩

variable [DecidableEq Var] [HasFresh Var]

omit [DecidableEq Var] in
private theorem normal_abs_of_open {M : Term Var} (x : Var)
    (hn : Relation.Normal FullBeta (M ^ fvar x)) :
    Relation.Normal FullBeta (.abs M) := by
  classical
  rintro ⟨N, h⟩
  cases h with
  | base h => cases h
  | abs xs h => exact hn ⟨_, step_open_cong_l _ _ _ xs h (.fvar x)⟩

private def appChoice {M N : Term Var} (hM : M.LC) (hN : N.LC) (hna : ¬ IsAbs M)
    (cM : StepOrNormal M) (cN : Unit → StepOrNormal N) : StepOrNormal (.app M N) :=
  match cM with
  | .step M' h => .step (.app M' N) (.appR hN h)
  | .normal hnM =>
    match cN () with
    | .step N' h => .step (.app M N') (.appL hM h)
    | .normal hnN => .normal (normal_app hna hnM hnN)

/-- Compute a full beta step, or certify that a locally closed term is normal. -/
def stepOrNormal : (M : Term Var) → M.LC → StepOrNormal M
  | .bvar _, lc => False.elim (by cases lc)
  | .fvar x, _ => .normal (normal_fvar x)
  | .abs M, lc =>
      let x := fresh M.fv
      match stepOrNormal (M ^ fvar x) (beta_lc lc (.fvar x)) with
      | .normal hn => .normal (normal_abs_of_open x hn)
      | .step N h =>
          .step (.abs (N ^* x))
            (open_close_var x M (fresh_notMem M.fv) ▸ step_abs_close h)
  | .app M N, lc =>
      have ⟨hM, hN⟩ : M.LC ∧ N.LC := by cases lc; exact ⟨‹_›, ‹_›⟩
      match M, hM with
      | .bvar _, hM => False.elim (by cases hM)
      | .abs M, hM => .step (M ^ N) (.base (.beta hM hN))
      | .fvar x, _ =>
          appChoice (.fvar x) hN (fun h => nomatch h)
            (.normal (normal_fvar x)) (fun _ => stepOrNormal N hN)
      | .app L R, hM =>
          appChoice hM hN (fun h => nomatch h)
            (stepOrNormal (.app L R) hM) (fun _ => stepOrNormal N hN)
termination_by M _ => nodeCount M
decreasing_by
  all_goals simp only [open', nodeCount_openRec_fvar, nodeCount]
  all_goals omega

/-- Normalize a locally closed term using its strong-normalization proof for termination.
The returned term is accompanied by a reduction sequence and a normality certificate. -/
def normalize (M : Term Var) (lc : M.LC) (hsn : Relation.SN FullBeta M) : Normalization M :=
  match stepOrNormal M lc with
  | .normal hn => ⟨M, .refl, hn⟩
  | .step N h =>
    let result := normalize N (step_lc_r h) (hsn.of_rel h)
    ⟨result.term, .head h result.reduces, result.normal⟩
termination_by Subtype.mk M hsn
decreasing_by exact h

end Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta
