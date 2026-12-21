/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Tactic.SumRing

/-!
# Repeated-squaring sumcheck for matrix powers

Let `M` be a `2 ^ m × 2 ^ m` matrix over a finite field `F`, with rows and columns indexed by bit
strings of length `m`. Its row-major table `MatrixPower.table M` is a function on `{0, 1}^{m + m}`,
and the multilinear extension `M̃` of this table satisfies the squaring identity
(`MatrixPower.eval_multilinearExtension_table_mul_self`)

`(M * M)~(u, v) = ∑ z ∈ {0, 1}^m, M̃(u, z) * M̃(z, v)` for all `u, v : Fin m → F`.

This gives an interactive proof for entries of `M ^ (2 ^ t)`. It is an original intermediate step
towards the interactive proofs for bounded-space computation of
[Goldwasser, Kalai, Rothblum][GoldwasserKalaiRothblum2015], whose matrix-powering protocol it
follows; that theorem is not stated here (see [Thaler, §4.6][Thaler2022] for the sumcheck and
line-reduction pattern). A claim about level
`r` is a claim `(M ^ 2 ^ r)~(u, v) = c` (`MatrixPower.levelLang`). One level
(`MatrixPower.step`) reduces a claim about `N * N` to a claim about `N`:

* the **sumcheck stage** (`MatrixPower.sumcheckStage`) runs `m` rounds of sumcheck on the product
  `M̃(u, z) * M̃(z, v)` in the variables `z` (`MatrixPower.summand`), whose individual degrees
  are at most `2`;
* the **line step** (`MatrixPower.lineStep`) receives the restriction `q` of `Ñ` to the line from
  `(u, z*)` to `(z*, v)`, checks `q 0 * q 1` against the last sumcheck claim, draws `t` and keeps
  the claim `Ñ(ℓ(t)) = q(t)`.

After `t` levels the verifier evaluates `M̃` once (`MatrixPower.inputStep`). The protocol
(`MatrixPower.protocol`) is perfectly complete (`MatrixPower.protocol_complete`) and sound with
error `4 * m * t / |F|` (`MatrixPower.protocol_sound`): `2 / |F|` for each of the `m` sumcheck
rounds of a level and `2 * m / |F|` for its line step. Both follow from the component theorems by
the composition theorems for completeness and round-by-round soundness. A claim about the entry
`(u₀, v₀)` of `M ^ 2 ^ t` is the claim at the Boolean point `(u₀, v₀)`
(`MatrixPower.ofEntry_mem_levelLang`).

The verifier here evaluates `M̃` directly; word-level verifier clocks and an efficient honest prover
are not addressed in this file.

## Main definitions

* `Cslib.Interactive.GKR.MatrixPower.table`: the row-major table of a matrix.
* `Cslib.Interactive.GKR.MatrixPower.summand`: the sumcheck polynomial `M̃(u, z) * M̃(z, v)`.
* `Cslib.Interactive.GKR.MatrixPower.sumcheckStage`, `Cslib.Interactive.GKR.MatrixPower.lineStep`,
  `Cslib.Interactive.GKR.MatrixPower.step`, `Cslib.Interactive.GKR.MatrixPower.inputStep`: the
  stages.
* `Cslib.Interactive.GKR.MatrixPower.protocol`: the protocol for claims about `M ^ 2 ^ t`.

## Main results

* `Cslib.Interactive.GKR.MatrixPower.eval_multilinearExtension_table_mul_self`: the squaring
  identity.
* `Cslib.Interactive.GKR.MatrixPower.protocol_complete`: perfect completeness.
* `Cslib.Interactive.GKR.MatrixPower.protocol_sound`: soundness with error `4 * m * t / |F|`, and
  `Cslib.Interactive.GKR.MatrixPower.protocol_sound_of_le_card`: error at most `1 / 3` once
  `12 * m * t ≤ |F|`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Section 4 (locator not re-verified against primary PDF)
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], Section 4.6
-/

@[expose] public section

namespace Cslib.Interactive.GKR.MatrixPower

open MvPolynomial Cslib.BitString Spec
open scoped ENNReal

/-! ### The squaring identity -/

section Algebra

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The row-major table of a matrix indexed by bit strings: its value at `Fin.append a b` is
`M a b`. -/
def table (M : Matrix (Fin m → Bool) (Fin m → Bool) R) : (Fin (m + m) → Bool) → R :=
  fun x => M (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd m)

omit [CommRing R] in
theorem table_append (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (a b : Fin m → Bool) :
    table M (Fin.append a b) = M a b :=
  congrArg₂ M (funext (Fin.append_left a b)) (funext (Fin.append_right a b))

/-- The indicator polynomial on `Fin (m + m)` at a concatenated point is the product of the
indicator polynomials of the two halves. -/
private theorem eval_indicatorPoly_append (a : Fin (m + m) → Bool) (u z : Fin m → R) :
    eval (Fin.append u z) (indicatorPoly a : MvPolynomial (Fin (m + m)) R) =
      eval u (indicatorPoly (a ∘ Fin.castAdd m)) * eval z (indicatorPoly (a ∘ Fin.natAdd m)) := by
  simp only [eval_indicatorPoly_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply]

/-- The multilinear extension of a table at a concatenated point, as a double sum over the two
halves of the cube. -/
private theorem eval_multilinearExtension_append (W : (Fin (m + m) → Bool) → R) (u z : Fin m → R) :
    eval (Fin.append u z) (multilinearExtension W) =
      ∑ a : Fin m → Bool, ∑ c : Fin m → Bool,
        W (Fin.append a c) * (eval u (indicatorPoly a) * eval z (indicatorPoly c)) := by
  rw [eval_multilinearExtension_eq_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitEquiv m) _ _ fun x => ?_
  rw [eval_indicatorPoly_append]
  exact congrArg (· * _) (congrArg W Fin.append_castAdd_natAdd.symm)

/-- `M̃(u, c)` at a Boolean column `c`: the indicator-weighted sum of the column `c` of `M`. -/
theorem eval_multilinearExtension_table_append_bitPoint_right
    (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (u : Fin m → R) (c : Fin m → Bool) :
    eval (Fin.append u (bitPoint c)) (multilinearExtension (table M)) =
      ∑ a : Fin m → Bool, M a c * eval u (indicatorPoly a) := by
  simp [eval_multilinearExtension_append, table_append, eval_indicatorPoly]

/-- `M̃(c, v)` at a Boolean row `c`: the indicator-weighted sum of the row `c` of `M`. -/
theorem eval_multilinearExtension_table_append_bitPoint_left
    (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (c : Fin m → Bool) (v : Fin m → R) :
    eval (Fin.append (bitPoint c) v) (multilinearExtension (table M)) =
      ∑ b : Fin m → Bool, M c b * eval v (indicatorPoly b) := by
  simp [eval_multilinearExtension_append, table_append, eval_indicatorPoly, ite_mul]

/-- **The squaring identity**: `(M * M)~(u, v) = ∑ z ∈ {0, 1}^m, M̃(u, z) * M̃(z, v)`. -/
theorem eval_multilinearExtension_table_mul_self (M : Matrix (Fin m → Bool) (Fin m → Bool) R)
    (u v : Fin m → R) :
    eval (Fin.append u v) (multilinearExtension (table (M * M))) =
      ∑ z : Fin m → Bool, eval (Fin.append u (bitPoint z)) (multilinearExtension (table M)) *
        eval (Fin.append (bitPoint z) v) (multilinearExtension (table M)) := by
  simp only [eval_multilinearExtension_table_append_bitPoint_right,
    eval_multilinearExtension_table_append_bitPoint_left]
  simp only [eval_multilinearExtension_append, table_append, Matrix.mul_apply]
  sum_ring

/-- The polynomial `M̃(u, z)` in the variables `z`, for a fixed row point `u`. -/
noncomputable def rowPoly (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (u : Fin m → R) :
    MvPolynomial (Fin m) R :=
  multilinearExtension fun c => eval (Fin.append u (bitPoint c)) (multilinearExtension (table M))

/-- The polynomial `M̃(z, v)` in the variables `z`, for a fixed column point `v`. -/
noncomputable def colPoly (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (v : Fin m → R) :
    MvPolynomial (Fin m) R :=
  multilinearExtension fun c => eval (Fin.append (bitPoint c) v) (multilinearExtension (table M))

theorem eval_rowPoly (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (u z : Fin m → R) :
    eval z (rowPoly M u) = eval (Fin.append u z) (multilinearExtension (table M)) := by
  simp only [rowPoly, eval_multilinearExtension_table_append_bitPoint_right]
  simp only [eval_multilinearExtension_eq_sum (z := z), eval_multilinearExtension_append,
    table_append]
  sum_ring

theorem eval_colPoly (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (v z : Fin m → R) :
    eval z (colPoly M v) = eval (Fin.append z v) (multilinearExtension (table M)) := by
  simp only [colPoly, eval_multilinearExtension_table_append_bitPoint_left]
  simp only [eval_multilinearExtension_eq_sum (z := z), eval_multilinearExtension_append,
    table_append]
  sum_ring

/-- **The sumcheck polynomial** `M̃(u, z) * M̃(z, v)` in the variables `z`. -/
noncomputable def summand (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (u v : Fin m → R) :
    MvPolynomial (Fin m) R :=
  rowPoly M u * colPoly M v

theorem eval_summand (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (u v z : Fin m → R) :
    eval z (summand M u v) = eval (Fin.append u z) (multilinearExtension (table M)) *
      eval (Fin.append z v) (multilinearExtension (table M)) := by
  rw [summand, map_mul, eval_rowPoly, eval_colPoly]

/-- The sum of the sumcheck polynomial over the cube is `(M * M)~(u, v)`. -/
theorem sum_eval_summand (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (u v : Fin m → R) :
    ∑ b : Fin m → Bool, eval (bitPoint b) (summand M u v) =
      eval (Fin.append u v) (multilinearExtension (table (M * M))) := by
  simp only [eval_summand, eval_multilinearExtension_table_mul_self]

/-- Every variable of the sumcheck polynomial has degree at most two. -/
theorem degreeOf_summand_le (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (u v : Fin m → R)
    (j : Fin m) : (summand M u v).degreeOf j ≤ 2 :=
  (degreeOf_mul_le _ _ _).trans (add_le_add (degreeOf_multilinearExtension_le_one _ j)
    (degreeOf_multilinearExtension_le_one _ j))

/-- `M ^ 2 ^ (r + 1)` is the square of `M ^ 2 ^ r`. -/
private theorem pow_two_pow_succ (M : Matrix (Fin m → Bool) (Fin m → Bool) R) (r : ℕ) :
    M ^ 2 ^ (r + 1) = M ^ 2 ^ r * M ^ 2 ^ r := by
  rw [pow_succ, pow_mul, sq]

end Algebra

/-! ### Claims -/

variable {F : Type} [Field F] {m : ℕ}

/-- A claim about a level: a point `(u, v)` of `F^{m + m}` and the claimed value of the
multilinear extension of the level's table there, stored as a sumcheck claim of round `0` so that
the sumcheck stage can bundle sumcheck over the point (`Reduction.bundle`). -/
abbrev LevelClaim (F : Type) (m : ℕ) : Type := Σ _ : Fin (m + m) → F, Sumcheck.Claim F 0

/-- A sumcheck claim of the last round of a level, at the point `(u, v)` it started from. -/
abbrev LevelEnd (F : Type) (m : ℕ) : Type := Σ _ : Fin (m + m) → F, Sumcheck.Claim F m

namespace LevelClaim

/-- The claim that the multilinear extension takes the value `c` at `p`. -/
abbrev ofPoint (p : Fin (m + m) → F) (c : F) : LevelClaim F m := ⟨p, ⟨Fin.elim0, c⟩⟩

/-- The point of the claim. -/
abbrev point (x : LevelClaim F m) : Fin (m + m) → F := x.1

/-- The claimed value. -/
abbrev value (x : LevelClaim F m) : F := x.2.value

end LevelClaim

namespace LevelEnd

/-- The row point `u` of the claim the sumcheck started from. -/
abbrev row (x : LevelEnd F m) : Fin m → F := x.1 ∘ Fin.castAdd m

/-- The column point `v` of the claim the sumcheck started from. -/
abbrev col (x : LevelEnd F m) : Fin m → F := x.1 ∘ Fin.natAdd m

/-- The last sumcheck point `z*`. -/
abbrev mid (x : LevelEnd F m) : Fin m → F := x.2.challenges

/-- The point `(u, z*)`. -/
abbrev left (x : LevelEnd F m) : Fin (m + m) → F := Fin.append x.row x.mid

/-- The point `(z*, v)`. -/
abbrev right (x : LevelEnd F m) : Fin (m + m) → F := Fin.append x.mid x.col

end LevelEnd

/-- The true claims about the matrix `N`. -/
def levelLang (N : Matrix (Fin m → Bool) (Fin m → Bool) F) : Set (LevelClaim F m) :=
  {x | eval x.point (multilinearExtension (table N)) = x.value}

/-- The claim `N u₀ v₀ = c` about an entry, as a claim at the Boolean point `(u₀, v₀)`. -/
abbrev ofEntry (u₀ v₀ : Fin m → Bool) (c : F) : LevelClaim F m :=
  .ofPoint (bitPoint (Fin.append u₀ v₀)) c

theorem ofEntry_mem_levelLang (N : Matrix (Fin m → Bool) (Fin m → Bool) F) (u₀ v₀ : Fin m → Bool)
    (c : F) : ofEntry u₀ v₀ c ∈ levelLang N ↔ N u₀ v₀ = c := by
  simp only [levelLang, Set.mem_ofPred_eq, LevelClaim.point, LevelClaim.value,
    eval_multilinearExtension, table_append]

/-- The sumcheck polynomial of the claim at the point `p = (u, v)`. -/
noncomputable def summandAt (N : Matrix (Fin m → Bool) (Fin m → Bool) F) (p : Fin (m + m) → F) :
    MvPolynomial (Fin m) F :=
  summand N (p ∘ Fin.castAdd m) (p ∘ Fin.natAdd m)

/-- The true last sumcheck claims for the matrix `N`. -/
def endLang (N : Matrix (Fin m → Bool) (Fin m → Bool) F) : Set (LevelEnd F m) :=
  {x | x.2 ∈ language (Sumcheck.rel (summandAt N x.1) m)}

theorem mem_endLang (N : Matrix (Fin m → Bool) (Fin m → Bool) F) (x : LevelEnd F m) :
    x ∈ endLang N ↔ eval x.left (multilinearExtension (table N)) *
      eval x.right (multilinearExtension (table N)) = x.2.value := by
  simp [endLang, language, Sumcheck.rel, Sumcheck.partialSum_self, summandAt, eval_summand]

/-! ### The line step -/

variable [Fintype F] [DecidableEq F]

/-- The verifier's test of the line polynomial `q` against the last sumcheck claim `x`. -/
abbrev lineAccepts (x : LevelEnd F m) (q : Polynomial F) : Prop :=
  q.natDegree ≤ m + m ∧ x.2.value = q.eval 0 * q.eval 1

/-- The claim at the point `t` of the line from `(u, z*)` to `(z*, v)`. -/
def lineClaim (x : LevelEnd F m) (q : Polynomial F) (t : F) : LevelClaim F m :=
  .ofPoint (line x.left x.right t) (q.eval t)

/-- **The line step** for the matrix `N`: the prover sends the restriction `q` of `Ñ` to the line
from `(u, z*)` to `(z*, v)`; the verifier checks the last sumcheck claim against `q 0 * q 1`,
draws `t` and outputs the claim `Ñ(ℓ(t)) = q(t)`. -/
noncomputable def lineStep (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    Reduction OracleSpec.empty OracleSpec.empty (Sumcheck.roundSpec F) (LevelEnd F m) Unit
      (LevelClaim F m) Unit where
  prover x _ :=
    let q := restrictLine x.left x.right (table N)
    pure (show ProbOracleComp OracleSpec.empty
        (Polynomial F × (F → ProbOracleComp OracleSpec.empty _)) from
      pure (q, fun t => pure (lineClaim x q t, ())))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun x c => do
        let q ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (Sumcheck.roundSpec F))
          (.inr (.inl ()))
        return if lineAccepts x q then some (lineClaim x q c.1) else none }

theorem lineStep_outputOn (N : Matrix (Fin m → Bool) (Fin m → Bool) F) (x : LevelEnd F m)
    (q : Polynomial F) (t : F) :
    (lineStep N).verifier.outputOn x (q, t, ()) =
      if lineAccepts x q then some (lineClaim x q t) else none :=
  rfl

omit [Fintype F] [DecidableEq F] in
/-- The honest line polynomial passes the check exactly when the last sumcheck claim is true. -/
theorem eval_restrictLine_mul (N : Matrix (Fin m → Bool) (Fin m → Bool) F) (x : LevelEnd F m) :
    (restrictLine x.left x.right (table N)).eval 0 *
        (restrictLine x.left x.right (table N)).eval 1 =
      eval x.left (multilinearExtension (table N)) *
        eval x.right (multilinearExtension (table N)) := by
  rw [eval_restrictLine, eval_restrictLine, line_zero, line_one]

/-- **The line step is perfectly complete.** -/
theorem lineStep_complete (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (lineStep N).Complete World.plain (fun x _ => x ∈ endLang N)
      (fun y _ => y ∈ levelLang N) 0 := by
  intro x w hxw
  have hacc : lineAccepts x (restrictLine x.left x.right (table N)) :=
    ⟨natDegree_restrictLine_le _ _ _,
      ((mem_endLang N x).mp hxw).symm.trans (eval_restrictLine_mul N x).symm⟩
  simp only [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    lineStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind,
    PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  exact Probability.PMF.tsum_mul_le_of_forall_le _ fun t => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h =>
      h ⟨(lineStep_outputOn N x _ _).trans (ite_eq_left hacc),
        (eval_restrictLine _ _ (table N) t).symm⟩)

/-- **The line step is round-by-round sound** with error `(m + m) / |F|`: a false last sumcheck
claim forces a line polynomial other than the true restriction, which agrees with it at a random
point with probability at most `(m + m) / |F|`. -/
theorem lineStep_rbrSound (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (lineStep N).verifier.RbrSound (endLang N) (levelLang N)
      (((m + m : ℕ) : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun x p => match p with
    | none | some (_, none) => x ∈ endLang N
    | some (q, some (t, _)) => x ∈ endLang N ∨ (lineAccepts x q ∧
        q.eval t = (restrictLine x.left x.right (table N)).eval t),
    fun _ hx => hx, fun x => ⟨fun hS _ => hS,
      fun q => ⟨fun hS => ?_, fun t hS ⟨_, hy, hout⟩ => ?_⟩⟩⟩
  · by_cases hacc : lineAccepts x q
    · have hne : q ≠ restrictLine x.left x.right (table N) := fun h => hS <|
        (mem_endLang N x).mpr ((h ▸ hacc.2).trans (eval_restrictLine_mul N x)).symm
      exact (ProbComp.eval_uniform F).symm ▸
        Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne hacc.1
          (natDegree_restrictLine_le _ _ _) fun _ ht => (ht.resolve_left hS).2
    · dsimp only [lineStep] at hS ⊢
      simp [hacc, hS]
  · rw [lineStep_outputOn] at hout
    split_ifs at hout with hacc
    exact hS <| Or.inr ⟨hacc, (Option.some.inj hout ▸ hy).symm.trans (eval_restrictLine ..).symm⟩

/-! ### The sumcheck stage and one level -/

/-- The sumcheck stage for the matrix `N`: on a claim `((u, v), c)` about `N * N`, sumcheck on
`Ñ(u, z) * Ñ(z, v)` in the `m` variables `z`, bundled over `(u, v)`. -/
noncomputable def sumcheckStage (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    Reduction OracleSpec.empty OracleSpec.empty (iterSpec (fun _ => Sumcheck.roundSpec F) m)
      (LevelClaim F m) Unit (LevelEnd F m) Unit :=
  Sumcheck.bundleRounds 2 (summandAt N) m

omit [Fintype F] [DecidableEq F] in
/-- A round-`0` sumcheck claim on the summand is a claim about `N * N`. -/
theorem mem_language_rel_zero (N : Matrix (Fin m → Bool) (Fin m → Bool) F) (x : LevelClaim F m) :
    x.2 ∈ language (Sumcheck.rel (summandAt N x.1) 0) ↔ x ∈ levelLang (N * N) := by
  simp [language, Sumcheck.rel, Subsingleton.elim x.2.challenges Fin.elim0,
    Sumcheck.partialSum_zero_eq_sum, levelLang, summandAt, sum_eval_summand,
    show Fin.append (x.point ∘ Fin.castAdd m) (x.point ∘ Fin.natAdd m) = x.point from
      Fin.append_castAdd_natAdd]

/-- The sumcheck stage is perfectly complete. -/
theorem sumcheckStage_complete (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (sumcheckStage N).Complete World.plain (fun x _ => x ∈ levelLang (N * N))
      (fun y _ => y ∈ endLang N) 0 := by
  simpa only [sumcheckStage, endLang, Set.mem_ofPred_eq, mem_language_rel_zero] using
    Sumcheck.bundleRounds_complete 2 (le_rfl (a := m)) (summandAt N)
      (fun _ => degreeOf_summand_le N _ _)

/-- The sumcheck stage is round-by-round sound with error `2 / |F|` per round. -/
theorem sumcheckStage_rbrSound (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (sumcheckStage N).verifier.RbrSound (levelLang (N * N)) (endLang N)
      (PerChallenge.iterate (fun _ => ((2 : ℝ≥0∞) / Fintype.card F, ())) m) := by
  have h : {x : LevelClaim F m | x.2 ∈ language (Sumcheck.rel (summandAt N x.1) 0)} =
      levelLang (N * N) := Set.ext (mem_language_rel_zero N)
  simpa only [sumcheckStage, endLang, h, Nat.cast_ofNat] using
    Sumcheck.bundleRounds_rbrSound 2 (le_rfl (a := m)) (summandAt N)
      (fun _ => degreeOf_summand_le N _ _)

/-- The rounds of one level: `m` sumcheck rounds, then the line step. -/
abbrev stepSpec (F : Type) [Semiring F] (m : ℕ) : Spec :=
  iterSpec (fun _ => Sumcheck.roundSpec F) m ++ Sumcheck.roundSpec F

/-- **One level**: a claim about `N * N` becomes a claim about `N`. -/
noncomputable def step (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    Reduction OracleSpec.empty OracleSpec.empty (stepSpec F m) (LevelClaim F m) Unit
      (LevelClaim F m) Unit :=
  (sumcheckStage N).append (lineStep N)

/-- The per-round errors of one level: `2 / |F|` per sumcheck round and `(m + m) / |F|` for the
line step. -/
noncomputable def stepError (F : Type) [Field F] [Fintype F] (m : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (stepSpec F m) :=
  PerChallenge.append _ _
    (PerChallenge.iterate (fun _ => ((2 : ℝ≥0∞) / Fintype.card F, ())) m)
    (((m + m : ℕ) : ℝ≥0∞) / Fintype.card F, ())

theorem step_complete (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (step N).Complete World.plain (fun y _ => y ∈ levelLang (N * N))
      (fun y _ => y ∈ levelLang N) 0 :=
  add_zero (0 : ℝ≥0∞) ▸ (sumcheckStage_complete N).append (lineStep_complete N)

theorem step_rbrSound (N : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (step N).verifier.RbrSound (levelLang (N * N)) (levelLang N) (stepError F m) :=
  (sumcheckStage_rbrSound N).append (lineStep_rbrSound N)

omit [DecidableEq F] in
theorem sum_stepError :
    PerChallenge.sum (stepSpec F m) (stepError F m) = ((4 * m : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [stepError, PerChallenge.sum_append, PerChallenge.sum_iterate, PerChallenge.sum,
    add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc,
    ← ENNReal.add_div]
  exact congrArg (· / _) (by exact_mod_cast (show m * 2 + (m + m) = 4 * m by omega))

/-! ### The input step and the protocol -/

/-- **The input step**: the verifier checks the claim about `M` by evaluating `M̃`. -/
noncomputable def inputStep (M : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    Reduction OracleSpec.empty OracleSpec.empty [] (LevelClaim F m) Unit Unit Unit where
  prover _ _ := pure ((), ())
  verifier :=
    { samplers := ()
      decide := fun y _ =>
        pure (if eval y.point (multilinearExtension (table M)) = y.value then some () else none) }

omit [Fintype F] in
/-- **The input step is perfectly complete.** -/
theorem inputStep_complete (M : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (inputStep M).Complete World.plain (fun y _ => y ∈ levelLang M) Accept 0 := fun y _ hyw => by
  simp only [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    inputStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
    (ite_eq_right fun h => h ⟨ite_eq_left hyw, trivial⟩))

omit [Fintype F] in
/-- **The input step is round-by-round sound** without error. -/
theorem inputStep_rbrSound (M : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (inputStep M).verifier.RbrSound (levelLang M) Set.univ () :=
  ⟨fun y _ => y ∈ levelLang M, fun _ hy => hy, fun y hS ⟨_, _, hout⟩ => by
    simp [Verifier.outputOn, inputStep, show eval y.point _ ≠ y.value from hS] at hout⟩

/-- The rounds of `t` levels. -/
def protocolSpec (F : Type) [Semiring F] (m : ℕ) : ℕ → Spec
  | 0 => []
  | t + 1 => stepSpec F m ++ protocolSpec F m t

/-- **The repeated-squaring protocol** for claims about `M ^ 2 ^ t`: `t` levels, each reducing a
claim about `M ^ 2 ^ (r + 1)` to a claim about `M ^ 2 ^ r`, then the input step. -/
noncomputable def protocol (M : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    (t : ℕ) → Reduction OracleSpec.empty OracleSpec.empty (protocolSpec F m t) (LevelClaim F m)
      Unit Unit Unit
  | 0 => inputStep M
  | t + 1 => (step (M ^ 2 ^ t)).append (protocol M t)

/-- The per-round errors of `protocol`. -/
noncomputable def protocolError (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (t : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (protocolSpec F m t)
  | 0 => ()
  | t + 1 => PerChallenge.append _ _ (stepError F m) (protocolError F m t)

/-- **Completeness**: the honest prover convinces the verifier of a true claim about `M ^ 2 ^ t`
with probability one. -/
theorem protocol_complete (M : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    ∀ t, (protocol M t).Complete World.plain (fun y _ => y ∈ levelLang (M ^ 2 ^ t)) Accept 0
  | 0 => by rw [pow_zero, pow_one]; exact inputStep_complete M
  | t + 1 => add_zero (0 : ℝ≥0∞) ▸ (pow_two_pow_succ M t ▸ step_complete (M ^ 2 ^ t)).append
      (protocol_complete M t)

theorem protocol_rbrSound (M : Matrix (Fin m → Bool) (Fin m → Bool) F) :
    ∀ t, (protocol M t).verifier.RbrSound (levelLang (M ^ 2 ^ t)) Set.univ (protocolError F m t)
  | 0 => by rw [pow_zero, pow_one]; exact inputStep_rbrSound M
  | t + 1 => (pow_two_pow_succ M t ▸ step_rbrSound (M ^ 2 ^ t)).append (protocol_rbrSound M t)

omit [DecidableEq F] in
theorem sum_protocolError :
    ∀ t, PerChallenge.sum (protocolSpec F m t) (protocolError F m t) =
      ((4 * m * t : ℕ) : ℝ≥0∞) / Fintype.card F
  | 0 => by
    rw [mul_zero, Nat.cast_zero, ENNReal.zero_div]
    rfl
  | t + 1 => (PerChallenge.sum_append (stepError F m) (protocolError F m t)).trans <| by
    rw [sum_stepError, sum_protocolError t, ← ENNReal.add_div]
    exact congrArg (· / _) (by exact_mod_cast (show 4 * m + 4 * m * t = 4 * m * (t + 1) by ring))

/-- **Soundness**, following [Goldwasser, Kalai, Rothblum][GoldwasserKalaiRothblum2015]: any prover
convinces the verifier of a false claim about `M ^ 2 ^ t` with probability at most
`4 * m * t / |F|`. -/
theorem protocol_sound (M : Matrix (Fin m → Bool) (Fin m → Bool) F) (t : ℕ) :
    (protocol M t).verifier.Sound (oP := OracleSpec.empty) World.plain (levelLang (M ^ 2 ^ t))
      Set.univ ((4 * m * t : ℕ) / Fintype.card F) := by
  simpa only [sum_protocolError] using (protocol_rbrSound M t).sound

/-- Over a field with at least `12 * m * t` elements, the soundness error is at most `1 / 3`. -/
theorem protocol_sound_of_le_card (M : Matrix (Fin m → Bool) (Fin m → Bool) F) (t : ℕ)
    (hF : 12 * m * t ≤ Fintype.card F) :
    (protocol M t).verifier.Sound (oP := OracleSpec.empty) World.plain (levelLang (M ^ 2 ^ t))
      Set.univ (1 / 3) := fun x hx α P => (protocol_sound M t x hx α P).trans <|
  (ENNReal.div_le_iff_le_mul (Or.inr (by simp)) (Or.inr (by simp))).mpr <| by
    rw [one_div, mul_comm (3⁻¹), ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (show 4 * m * t * 3 = 12 * m * t by ring) ▸ hF

end Cslib.Interactive.GKR.MatrixPower
