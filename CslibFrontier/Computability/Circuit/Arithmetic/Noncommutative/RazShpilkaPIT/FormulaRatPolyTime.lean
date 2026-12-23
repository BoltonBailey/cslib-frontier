/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralRatPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic polynomial-time Raz–Shpilka non-commutative formula PIT and equivalence over `ℚ`

This module certifies deterministic polynomial-time (`ComputableInPolyTime`) polynomial identity
testing and equivalence over the rational numbers `ℚ` for non-commutative arithmetic formulas
(`Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) n`), reusing:

* the coefficient-parametric reverse-Polish (RPN) encoding, RPN-to-ABP stack machine (`evalRPN`),
  correctness theorems (`razShpilkaFormulaDataIsZeroOf_eq_true_iff`,
  `razShpilkaFormulaDataEquivOf_eq_true_iff`), and parametric stack bit-length bound
  (`length_encABPListWith_le`) in `RazShpilkaPIT.Formula`, and
* the rational general non-commutative ABP PIT and equivalence deciders
  (`razShpilkaGeneralRatDataIsZero`, `razShpilkaGeneralRatDataEquiv`) in
  `RazShpilkaPIT.GeneralRatPolyTime`.

## Main definitions

* `Cslib.Circuits.Arithmetic.NoncommFormulaRatPair`: equivalence instances, recording a shared
  variable count `numVars` with a left formula `lhs` and a right formula `rhs` over `ℚ`.
* `Cslib.Circuits.Arithmetic.encNoncommFormulaRat`,
  `Cslib.Circuits.Arithmetic.encNoncommFormulaRatPair`: specializations of the parametric RPN
  formula encodings to `ℚ` via `encRat` (unary structural `ℕ` fields via `encUnary`; binary
  rational constants via `encRat`); the pair encoding transports
  `encNoncommFormulaPairWith ℚ encRat` along the field layout `(numVars, (lhs, rhs))`.
* `Cslib.Circuits.Arithmetic.NoncommFormulaPITRat`,
  `Cslib.Circuits.Arithmetic.NoncommFormulaEquivRat`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaRatDataIsZero`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaRatDataEquiv`: languages and polynomial-time deciders
  for rational non-commutative formula PIT and equivalence.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaFormulaRatDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaRatIsZero_polyTime`: correctness and polynomial-time
  computability for rational non-commutative formula PIT.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaRatDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaRatEquiv_polyTime`: correctness and polynomial-time
  computability for rational non-commutative formula equivalence.

## Implementation notes

During RPN stack evaluation (`evalRPN`) over `ℚ`, `GeneralNoncommABPData.add` sums direct
source-to-sink entries, whereas `mul` only copies entries. Tracking per-stack-item denominator
divisors `D_G` and magnitude bounds `M_G` (`q.den ∣ D_G ∧ |q| ≤ M_G`) keeps `∏ D_G` dividing the
consumed token denominator product and `∑ M_G` bounded by the consumed token numerator-magnitude
sum, preventing exponential rational bit-length blowup across arbitrary RPN token streams in
`foldlWith_spec`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-! ### Rational RPN formula encodings, languages, and deciders -/

section FormulaRat

/-- Encoding of a postfix formula token `NoncommFormulaToken ℚ` (`kind` and `varIdx` in unary via
`encUnary`; `coeff` in binary via `encRat`). -/
private abbrev encNoncommFormulaRatToken : NoncommFormulaToken ℚ ↪ List Bool :=
  encNoncommFormulaTokenWith ℚ encRat

/-- Encoding of a reverse-Polish-notation token sequence for formulas over `ℚ` (`kind` and `varIdx`
in unary via `encUnary`; `coeff` in binary via `encRat`). -/
private abbrev encNoncommFormulaRatRPN : List (NoncommFormulaToken ℚ) ↪ List Bool :=
  encNoncommFormulaRPNWith ℚ encRat

/-- Framed encoding of a non-commutative arithmetic formula `(n, f)` over `ℚ` (`n` and token
structural `ℕ` fields in unary via `encUnary`; `ℚ` scalars in binary via `encRat`). -/
abbrev encNoncommFormulaRat :
    (Σ n : ℕ, Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) n) ↪ List Bool :=
  encNoncommFormulaWith ℚ encRat

/-- An instance of rational non-commutative formula equivalence: two formulas over `ℚ` in the same
`numVars` variables. -/
structure NoncommFormulaRatPair where
  /-- Number of variables shared by both formulas. -/
  numVars : ℕ
  /-- Left-hand formula. -/
  lhs : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) numVars
  /-- Right-hand formula. -/
  rhs : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) numVars

/-- Framed encoding of a rational formula pair `⟨numVars, lhs, rhs⟩`, laid out as
`encNoncommFormulaPairWith ℚ encRat ⟨numVars, (lhs, rhs)⟩` (`numVars` and token structural `ℕ`
fields in unary via `encUnary`; `ℚ` scalars in binary via `encRat`). -/
@[expose] def encNoncommFormulaRatPair : NoncommFormulaRatPair ↪ List Bool :=
  encOfEquiv
    ⟨fun x => ⟨x.numVars, x.lhs, x.rhs⟩, fun ⟨n, f, g⟩ => ⟨n, f, g⟩, fun _ => rfl,
      fun ⟨_, _, _⟩ => rfl⟩
    (encNoncommFormulaPairWith ℚ encRat)

/-- Unfolding `encNoncommFormulaRatPair` to the field layout `(numVars, (lhs, rhs))`. -/
@[simp]
theorem encNoncommFormulaRatPair_apply (x : NoncommFormulaRatPair) :
    encNoncommFormulaRatPair x = encNoncommFormulaPairWith ℚ encRat ⟨x.numVars, x.lhs, x.rhs⟩ :=
  rfl

/-- Language of non-commutative arithmetic formulas `(n, f)` over `ℚ` whose polynomial is
identically zero in `FreeAlgebra ℚ (Fin n)`. -/
@[expose] def NoncommFormulaPITRat :
    Set (Σ n : ℕ, Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) n) :=
  { x | x.2.noncommPolynomial = 0 }

/-- Language of rational formula pairs `⟨n, f, g⟩` whose two formulas compute the same
non-commutative polynomial in `FreeAlgebra ℚ (Fin n)`. -/
@[expose] def NoncommFormulaEquivRat : Set NoncommFormulaRatPair :=
  { x | x.lhs.noncommPolynomial = x.rhs.noncommPolynomial }

/-- Deterministic polynomial-time PIT decider for rational non-commutative formulas on RPN token
streams. -/
def razShpilkaFormulaRatDataIsZero (x : ℕ × List (NoncommFormulaToken ℚ)) : Bool :=
  razShpilkaFormulaDataIsZeroOf razShpilkaGeneralRatDataIsZero x

/-- Deterministic polynomial-time equivalence decider for rational non-commutative formulas on
RPN token-stream pairs. -/
def razShpilkaFormulaRatDataEquiv
    (x : ℕ × (List (NoncommFormulaToken ℚ) × List (NoncommFormulaToken ℚ))) : Bool :=
  razShpilkaFormulaDataEquivOf razShpilkaGeneralRatDataEquiv x

/-- Correctness of `razShpilkaFormulaRatDataIsZero`: returns `true` iff
`⟨n, f⟩ ∈ NoncommFormulaPITRat`. -/
theorem razShpilkaFormulaRatDataIsZero_eq_true_iff (n : ℕ)
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) n) :
    razShpilkaFormulaRatDataIsZero (n, f.toRPN) = true ↔
      (⟨n, f⟩ : Sigma fun m =>
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) m) ∈ NoncommFormulaPITRat :=
  razShpilkaFormulaDataIsZeroOf_eq_true_iff
    (fun G hG => (razShpilkaGeneralRatDataIsZero_eq_true_iff G).trans (and_iff_right hG)) n f

/-- Correctness of `razShpilkaFormulaRatDataEquiv`: returns `true` iff
`x ∈ NoncommFormulaEquivRat`. -/
theorem razShpilkaFormulaRatDataEquiv_eq_true_iff (x : NoncommFormulaRatPair) :
    razShpilkaFormulaRatDataEquiv (x.numVars, (x.lhs.toRPN, x.rhs.toRPN)) = true ↔
      x ∈ NoncommFormulaEquivRat :=
  razShpilkaFormulaDataEquivOf_eq_true_iff (fun P h1 h2 =>
    (razShpilkaGeneralRatDataEquiv_eq_true_iff P).trans
      ((and_iff_right h1).trans (and_iff_right h2))) x.numVars x.lhs x.rhs

/-! ### Rational entry-size invariant for RPN stack evaluation -/

private def MatEntryProp (P : ℚ → Prop) (M : List (List ℚ)) : Prop :=
  ∀ r ∈ M, ∀ q ∈ r, P q

private def ABPEntryProp (P : ℚ → Prop) (G : GeneralNoncommABPData ℚ) : Prop :=
  MatEntryProp P G.constRows ∧ ∀ M ∈ G.varMats, MatEntryProp P M

private def RatEntryBound (D M : ℕ) (q : ℚ) : Prop :=
  q.den ∣ D ∧ q.num.natAbs ≤ M * q.den

private theorem matEntryProp_getD {P : ℚ → Prop} (h0 : P 0) {M : List (List ℚ)}
    (hM : MatEntryProp P M) (i j : ℕ) : P ((M.getD i []).getD j 0) := by
  by_cases hi : i < M.length
  · have hr : M.getD i [] ∈ M := List.getD_mem [] hi
    by_cases hj : j < (M.getD i []).length
    · exact hM _ hr _ (List.getD_mem 0 hj)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      exact h0
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact h0

private theorem abpVarMat_entryProp {P : ℚ → Prop} {G : GeneralNoncommABPData ℚ}
    (hG : ABPEntryProp P G) (x : ℕ) : MatEntryProp P (G.varMats.getD x []) := by
  by_cases hx : x < G.varMats.length
  · exact hG.2 _ (List.getD_mem [] hx)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
    intro r hr
    simp at hr

private theorem ratEntryBound_zero (D M : ℕ) : RatEntryBound D M 0 :=
  ⟨one_dvd D, by simp⟩

private theorem ratEntryBound_one {D M : ℕ} (hM : 1 ≤ M) : RatEntryBound D M 1 :=
  ⟨one_dvd D, by simpa using hM⟩

private theorem ratEntryBound_self (q : ℚ) : RatEntryBound q.den q.num.natAbs q :=
  ⟨dvd_rfl, Nat.le_mul_of_pos_right _ q.pos⟩

private theorem ratEntryBound_mono {D₁ D₂ M₁ M₂ : ℕ} {q : ℚ}
    (hD : D₁ ∣ D₂) (hM : M₁ ≤ M₂) (hq : RatEntryBound D₁ M₁ q) : RatEntryBound D₂ M₂ q :=
  ⟨hq.1.trans hD, hq.2.trans (Nat.mul_le_mul_right _ hM)⟩

private theorem ratEntryBound_add {D₁ D₂ M₁ M₂ : ℕ} {a b : ℚ}
    (ha : RatEntryBound D₁ M₁ a) (hb : RatEntryBound D₂ M₂ b) :
    RatEntryBound (D₁ * D₂) (M₁ + M₂) (a + b) := by
  refine ⟨(Rat.add_den_dvd a b).trans (Nat.mul_dvd_mul ha.1 hb.1), ?_⟩
  have hq : ∀ {q : ℚ} {M : ℕ}, q.num.natAbs ≤ M * q.den → |q| ≤ (M : ℚ) := fun {q M} h => by
    rw [Rat.abs_def, Rat.divInt_eq_div, div_le_iff₀ (by exact_mod_cast q.pos)]
    exact_mod_cast h
  have hab : |a + b| ≤ ((M₁ + M₂ : ℕ) : ℚ) := by
    rw [Nat.cast_add]
    exact (abs_add_le a b).trans (add_le_add (hq ha.2) (hq hb.2))
  rw [Rat.abs_def, Rat.divInt_eq_div, div_le_iff₀ (by exact_mod_cast (a + b).pos)] at hab
  exact_mod_cast hab

private theorem ofConst_entryProp (n : ℕ) (c : ℚ) :
    ABPEntryProp (RatEntryBound c.den c.num.natAbs) (GeneralNoncommABPData.ofConst n c) := by
  refine ⟨fun r hr q hq => ?_, fun M hM r hr q hq => ?_⟩
  · simp only [GeneralNoncommABPData.ofConst, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    · rcases hq with rfl | rfl
      · exact ratEntryBound_zero _ _
      · exact ratEntryBound_self _
    · rcases hq with rfl | rfl <;> exact ratEntryBound_zero _ _
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl <;> exact ratEntryBound_zero _ _

private theorem ofVar_entryProp (n v : ℕ) :
    ABPEntryProp (RatEntryBound 1 1) (GeneralNoncommABPData.ofVar (R := ℚ) n v) := by
  refine ⟨fun r hr q hq => ?_, fun M hM r hr q hq => ?_⟩
  · simp only [GeneralNoncommABPData.ofVar, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl <;> exact ratEntryBound_zero _ _
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hM
    split_ifs at hr <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl
    all_goals first | exact ratEntryBound_zero _ _ | exact ratEntryBound_one le_rfl

private theorem addMat_entryProp {D₁ D₂ M₁ M₂ n1 n2 : ℕ} {A B : List (List ℚ)}
    (hA : MatEntryProp (RatEntryBound D₁ M₁) A) (hB : MatEntryProp (RatEntryBound D₂ M₂) B) :
    MatEntryProp (RatEntryBound (D₁ * D₂) (M₁ + M₂)) (GeneralNoncommABPData.addMat n1 n2 A B) := by
  intro r hr q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  dsimp only [GeneralNoncommABPData.addMatEntry]
  have h1 := fun u v => ratEntryBound_mono (dvd_mul_right D₁ D₂) (Nat.le_add_right M₁ M₂)
    (matEntryProp_getD (ratEntryBound_zero D₁ M₁) hA u v)
  have h2 := fun u v => ratEntryBound_mono (dvd_mul_left D₂ D₁) (Nat.le_add_left M₂ M₁)
    (matEntryProp_getD (ratEntryBound_zero D₂ M₂) hB u v)
  split_ifs
  · exact h1 _ _
  · exact h2 _ _
  · exact ratEntryBound_add (matEntryProp_getD (ratEntryBound_zero D₁ M₁) hA _ _)
      (matEntryProp_getD (ratEntryBound_zero D₂ M₂) hB _ _)
  · exact h1 _ _
  · exact ratEntryBound_zero _ _
  · exact h1 _ _
  · exact ratEntryBound_zero _ _
  · exact h2 _ _
  · exact h2 _ _
  · exact ratEntryBound_zero _ _
  · exact ratEntryBound_zero _ _

private theorem mulMat_entryProp {D₁ D₂ M₁ M₂ n1 n2 : ℕ} {A B : List (List ℚ)}
    (hA : MatEntryProp (RatEntryBound D₁ M₁) A) (hB : MatEntryProp (RatEntryBound D₂ M₂) B) :
    MatEntryProp (RatEntryBound (D₁ * D₂) (M₁ + M₂)) (GeneralNoncommABPData.mulMat n1 n2 A B) := by
  intro r hr q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  dsimp only [GeneralNoncommABPData.mulMatEntry]
  have h1 := fun u v => ratEntryBound_mono (dvd_mul_right D₁ D₂) (Nat.le_add_right M₁ M₂)
    (matEntryProp_getD (ratEntryBound_zero D₁ M₁) hA u v)
  have h2 := fun u v => ratEntryBound_mono (dvd_mul_left D₂ D₁) (Nat.le_add_left M₂ M₁)
    (matEntryProp_getD (ratEntryBound_zero D₂ M₂) hB u v)
  split_ifs
  · exact h1 _ _
  · exact h2 _ _
  · exact ratEntryBound_zero _ _
  · exact h2 _ _
  · exact ratEntryBound_zero _ _

private theorem add_entryProp {D₁ D₂ M₁ M₂ : ℕ} {A B : GeneralNoncommABPData ℚ}
    (hA : ABPEntryProp (RatEntryBound D₁ M₁) A) (hB : ABPEntryProp (RatEntryBound D₂ M₂) B) :
    ABPEntryProp (RatEntryBound (D₁ * D₂) (M₁ + M₂)) (A.add B) :=
  ⟨addMat_entryProp hA.1 hB.1, fun _ hM => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    exact addMat_entryProp (abpVarMat_entryProp hA x) (abpVarMat_entryProp hB x)⟩

private theorem mul_entryProp {D₁ D₂ M₁ M₂ : ℕ} {A B : GeneralNoncommABPData ℚ}
    (hA : ABPEntryProp (RatEntryBound D₁ M₁) A) (hB : ABPEntryProp (RatEntryBound D₂ M₂) B) :
    ABPEntryProp (RatEntryBound (D₁ * D₂) (M₁ + M₂)) (A.mul B) :=
  ⟨mulMat_entryProp hA.1 hB.1, fun _ hM => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    exact mulMat_entryProp (abpVarMat_entryProp hA x) (abpVarMat_entryProp hB x)⟩

private def RatStackBounds (consumed : List (NoncommFormulaToken ℚ))
    (stk : List (GeneralNoncommABPData ℚ)) : Prop :=
  ∃ ds : List (ℕ × ℕ),
    List.Forall₂ (fun p G => 0 < p.1 ∧ ABPEntryProp (RatEntryBound p.1 p.2) G) ds stk ∧
    (ds.map Prod.fst).prod ∣ (consumed.map fun t => t.coeff.den).prod ∧
    (ds.map Prod.snd).sum ≤ (consumed.map fun t => t.coeff.num.natAbs + 1).sum

/-- Combined RPN stack invariant over `ℚ`: structural well-formedness (`RPNStackInv`) together with
per-ABP denominator divisors and magnitude bounds whose product/sum stay bounded by the consumed
RPN tokens. -/
private structure RatStackInv (n : ℕ) (consumed : List (NoncommFormulaToken ℚ))
    (stk : List (GeneralNoncommABPData ℚ)) : Prop where
  base : RPNStackInv n consumed.length stk
  bounds : RatStackBounds consumed stk

private theorem ratStackInv_step {n : ℕ} {consumed : List (NoncommFormulaToken ℚ)}
    {stk : List (GeneralNoncommABPData ℚ)} {tok : NoncommFormulaToken ℚ}
    (hinv : RatStackInv n consumed stk) :
    RatStackInv n (consumed ++ [tok]) (rpnDataStep n stk tok) := by
  refine ⟨by
    simpa only [List.length_append, List.length_singleton] using
      rpnDataStep_invariant_step (tok := tok) hinv.base, ?_⟩
  obtain ⟨ds, hrel, hprod, hsum⟩ := hinv.bounds
  have hprod_app : ((consumed ++ [tok]).map fun t => t.coeff.den).prod =
      (consumed.map fun t => t.coeff.den).prod * tok.coeff.den := by simp
  have hsum_app : ((consumed ++ [tok]).map fun t => t.coeff.num.natAbs + 1).sum =
      (consumed.map fun t => t.coeff.num.natAbs + 1).sum + (tok.coeff.num.natAbs + 1) := by simp
  have hnoop : RatStackBounds (consumed ++ [tok]) stk :=
    ⟨ds, hrel, hprod_app ▸ dvd_mul_of_dvd_left hprod _, by omega⟩
  have hbin : ∀ (op : GeneralNoncommABPData ℚ → GeneralNoncommABPData ℚ → GeneralNoncommABPData ℚ),
      (∀ {D₁ D₂ M₁ M₂ A B}, ABPEntryProp (RatEntryBound D₁ M₁) A →
        ABPEntryProp (RatEntryBound D₂ M₂) B →
        ABPEntryProp (RatEntryBound (D₁ * D₂) (M₁ + M₂)) (op A B)) →
      !stk.isEmpty = true → !stk.tail.isEmpty = true →
      RatStackBounds (consumed ++ [tok])
        (op (stk.tail.headD (GeneralNoncommABPData.ofConst n 0))
          (stk.headD (GeneralNoncommABPData.ofConst n 0)) :: stk.tail.tail) := by
    intro op hop hne1 hne2
    rcases hrel with _ | ⟨hb, _ | ⟨ha, hrest⟩⟩
    · simp at hne1
    · simp at hne2
    · rename_i pb b pa a ds' rest'
      refine ⟨(pa.1 * pb.1, pa.2 + pb.2) :: ds',
        List.Forall₂.cons ⟨Nat.mul_pos ha.1 hb.1, hop ha.2 hb.2⟩ hrest, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons] at hprod ⊢
        rw [hprod_app, mul_comm pa.1 pb.1, mul_assoc]
        exact dvd_mul_of_dvd_left hprod _
      · simp only [List.map_cons, List.sum_cons] at hsum ⊢
        omega
  dsimp only [rpnDataStep]
  split_ifs
  · exact ⟨(1, 1) :: ds, List.Forall₂.cons ⟨Nat.one_pos, ofVar_entryProp n tok.varIdx⟩ hrel,
      by simp only [List.map_cons, List.prod_cons, one_mul, hprod_app]
         exact dvd_mul_of_dvd_left hprod _,
      by simp only [List.map_cons, List.sum_cons, hsum_app]
         omega⟩
  · exact ⟨(tok.coeff.den, tok.coeff.num.natAbs) :: ds,
      List.Forall₂.cons ⟨tok.coeff.pos, ofConst_entryProp n tok.coeff⟩ hrel,
      by simp only [List.map_cons, List.prod_cons, hprod_app]
         rw [mul_comm]
         exact Nat.mul_dvd_mul_right hprod _,
      by simp only [List.map_cons, List.sum_cons, hsum_app]
         omega⟩
  · exact hbin GeneralNoncommABPData.add add_entryProp (by assumption) (by assumption)
  · exact hnoop
  · exact hnoop
  · exact hbin GeneralNoncommABPData.mul mul_entryProp (by assumption) (by assumption)
  · exact hnoop
  · exact hnoop

private theorem ratEntryBound_encRat_len {D M L : ℕ} {q : ℚ} (hDpos : 0 < D)
    (hD : D ≤ 2 ^ (L ^ 2)) (hM : M ≤ 2 ^ (2 * L)) (hq : RatEntryBound D M q) :
    (encRat q).length ≤ 3 * L ^ 2 + 4 * L + 6 := by
  have hden : q.den ≤ 2 ^ (L ^ 2) := (Nat.le_of_dvd hDpos hq.1).trans hD
  have hnum : q.num.natAbs ≤ 2 ^ (L ^ 2 + 2 * L) := by
    calc q.num.natAbs ≤ M * q.den := hq.2
      _ ≤ 2 ^ (2 * L) * 2 ^ (L ^ 2) := Nat.mul_le_mul hM hden
      _ = 2 ^ (L ^ 2 + 2 * L) := by rw [← pow_add, add_comm]
  have hden_sz : q.den.size ≤ L ^ 2 + 1 :=
    Nat.size_le.mpr (hden.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  have hnum_sz : q.num.natAbs.size ≤ L ^ 2 + 2 * L + 1 :=
    Nat.size_le.mpr (hnum.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  rw [length_encRat]
  omega

private theorem ratStackInv_entry_len_le {n : ℕ} {toks consumed : List (NoncommFormulaToken ℚ)}
    {stk : List (GeneralNoncommABPData ℚ)} (hpref : consumed <+: toks)
    (hinv : RatStackInv n consumed stk) :
    let L := (encFormulaRPNInputWith ℚ encRat (n, toks)).length
    ∀ G ∈ stk,
      (∀ r ∈ G.constRows, ∀ q ∈ r, (encRat q).length ≤ 3 * L ^ 2 + 4 * L + 6) ∧
      (∀ mat ∈ G.varMats, ∀ r ∈ mat, ∀ q ∈ r, (encRat q).length ≤ 3 * L ^ 2 + 4 * L + 6) := by
  intro L G hG
  obtain ⟨ds, hrel, hprod, hsum⟩ := hinv.bounds
  obtain ⟨p, hp_mem, hp_pos, hp_ent⟩ :
      ∃ p ∈ ds, 0 < p.1 ∧ ABPEntryProp (RatEntryBound p.1 p.2) G := by
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hrel
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hG
    exact ⟨ds[i]'(hlen.symm ▸ hi), List.getElem_mem _, hget i (hlen.symm ▸ hi) hi⟩
  have htok_len : ∀ t ∈ consumed, (encRat t.coeff).length ≤ L := fun t ht =>
    (show (encRat t.coeff).length ≤ (encNoncommFormulaRatToken t).length by
      enc_len [encNoncommFormulaRatToken, encNoncommFormulaTokenWith_apply]).trans <|
      (length_le_encList_of_mem encNoncommFormulaRatToken (hpref.subset ht)).trans
        (length_le_encProd_right encUnary encNoncommFormulaRatRPN (n, toks))
  have hcons_le : consumed.length ≤ L :=
    hpref.length_le.trans ((length_le_length_encList _ toks).trans
      (length_le_encProd_right encUnary encNoncommFormulaRatRPN (n, toks)))
  have hden_pos : 0 < (consumed.map fun t => t.coeff.den).prod :=
    List.prod_pos (List.forall_mem_map.2 fun t _ => t.coeff.pos)
  have hden_le := List.prod_le_pow_length (consumed.map fun t => t.coeff.den) (2 ^ L)
    (List.forall_mem_map.2 fun t ht => (num_den_le_of_length_encRat_le (htok_len t ht)).2)
  have hmag_le := List.sum_le_length_nsmul (consumed.map fun t => t.coeff.num.natAbs + 1) (2 ^ L)
    (List.forall_mem_map.2 fun t ht => Nat.succ_le_of_lt
      ((natAbs_num_lt_two_pow_length_encRat t.coeff).trans_le
        (Nat.pow_le_pow_right zero_lt_two (htok_len t ht))))
  rw [List.length_map] at hden_le
  rw [List.length_map, smul_eq_mul] at hmag_le
  have hp1_le : p.1 ≤ 2 ^ (L ^ 2) :=
    ((Nat.le_of_dvd hden_pos
        ((List.dvd_prod (List.mem_map_of_mem (f := Prod.fst) hp_mem)).trans hprod)).trans
      hden_le).trans <| by
        rw [← pow_mul, sq]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left L hcons_le)
  have hp2_le : p.2 ≤ 2 ^ (2 * L) :=
    (((List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.snd) hp_mem)).trans hsum).trans
      hmag_le).trans <| by
        rw [two_mul, pow_add]
        exact (Nat.mul_le_mul_right _ hcons_le).trans
          (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  exact ⟨fun r hr q hq => ratEntryBound_encRat_len hp_pos hp1_le hp2_le (hp_ent.1 r hr q hq),
    fun mat hmat r hr q hq =>
      ratEntryBound_encRat_len hp_pos hp1_le hp2_le (hp_ent.2 mat hmat r hr q hq)⟩

private theorem evalRPN_rat_polyTime :
    ComputableInPolyTime (fun x : ℕ × List (NoncommFormulaToken ℚ) => evalRPN x.1 x.2)
      (encFormulaRPNInputWith ℚ encRat) (encABPListWith ℚ encRat) := by
  let encPair := encFormulaRPNInputWith ℚ encRat
  exact (foldlWith_spec
    (encIn := encPair) (encP := encUnary) (encA := encNoncommFormulaRatToken)
    (encB := encABPListWith ℚ encRat) (encL := encNoncommFormulaRatRPN)
    (par := fun x => x.1) (list := fun x => x.2) (init := fun _ => [])
    (by polytime) (by polytime) (by polytime) (rpnDataStep_polyTimeOf rat_add)
    (fun x consumed stk => RatStackInv x.1 consumed stk)
    (fun _ => ⟨⟨fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩,
      ⟨[], List.Forall₂.nil, by simp, by simp⟩⟩)
    (fun _ _ _ _ _ hinv => ratStackInv_step hinv)
    (PolyBounded.of_forall_le 600 6 fun _ => le_rfl)
    (fun x consumed stk hpref hinv => by
      set L := (encPair x).length
      have hn_le : x.1 ≤ L := by enc_len [L, encPair, encFormulaRPNInputWith]
      have htoks_le : x.2.length ≤ L :=
        (length_le_length_encList _ x.2).trans
          (length_le_encProd_right encUnary encNoncommFormulaRatRPN x)
      have hstkLen := length_encABPListWith_le encRat (B := 3 * L ^ 2 + 4 * L + 6)
        ⟨hinv.base.wellFormed, hinv.base.numVars_eq,
          hinv.base.vertexSum_le.trans (Nat.mul_le_mul_left 2 (hpref.length_le.trans htoks_le))⟩
        (ratStackInv_entry_len_le hpref hinv)
      have hT1 : 8 * (8 * (3 * L ^ 2 + 4 * L + 6) + 9) * (x.1 + 1) * L ^ 2 ≤
          456 * (L + 1) ^ 5 := by
        have h1 : 8 * (8 * (3 * L ^ 2 + 4 * L + 6) + 9) ≤ 456 * (L + 1) ^ 2 := by nlinarith
        have h2 : (x.1 + 1) * L ^ 2 ≤ (L + 1) ^ 3 :=
          (Nat.mul_le_mul (show x.1 + 1 ≤ L + 1 by omega)
            (Nat.pow_le_pow_left (show L ≤ L + 1 by omega) 2)).trans_eq (by ring)
        calc 8 * (8 * (3 * L ^ 2 + 4 * L + 6) + 9) * (x.1 + 1) * L ^ 2
            = 8 * (8 * (3 * L ^ 2 + 4 * L + 6) + 9) * ((x.1 + 1) * L ^ 2) := by ring
          _ ≤ 456 * (L + 1) ^ 2 * (L + 1) ^ 3 := Nat.mul_le_mul h1 h2
          _ = 456 * (L + 1) ^ 5 := by ring
      have hpow5 : (L + 1) ^ 5 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : (L + 1) ^ 2 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith)).1

/-- Polynomial-time computability of the rational RPN formula PIT decider under
`encNoncommFormulaRat`. -/
theorem razShpilkaFormulaRatIsZero_polyTime :
    ComputableInPolyTime
      (fun ⟨n, f⟩ => razShpilkaFormulaRatDataIsZero (n, f.toRPN))
      encNoncommFormulaRat encBool :=
  razShpilkaFormulaIsZeroOf_polyTime encRat evalRPN_rat_polyTime
    razShpilkaGeneralRatDataIsZero_polyTime

/-- Polynomial-time computability of the rational RPN formula equivalence decider under
`encNoncommFormulaRatPair`. -/
theorem razShpilkaFormulaRatEquiv_polyTime :
    ComputableInPolyTime
      (fun x : NoncommFormulaRatPair =>
        razShpilkaFormulaRatDataEquiv (x.numVars, (x.lhs.toRPN, x.rhs.toRPN)))
      encNoncommFormulaRatPair encBool :=
  (razShpilkaFormulaEquivOf_polyTime encRat evalRPN_rat_polyTime
    razShpilkaGeneralRatDataEquiv_polyTime).comp'
      (ComputableInPolyTime.of_eq (f := fun x : NoncommFormulaRatPair =>
        (⟨x.numVars, x.lhs, x.rhs⟩ : Σ n : ℕ,
          Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) n ×
          Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ) n))
        (encOut := encNoncommFormulaPairWith ℚ encRat) fun _ => rfl)

end FormulaRat

end Cslib.Circuits.Arithmetic
