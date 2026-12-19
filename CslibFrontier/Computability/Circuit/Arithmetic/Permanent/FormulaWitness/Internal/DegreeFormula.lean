/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness.Internal.ParseTree
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness.Internal.TreeEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval-DP arithmetic formula construction and degree padding (internal)

Internal arithmetic formula builders, fixed-degree `k ≥ 2` interval-DP Boolean-sum formula
construction, Boolean-sum padding across degrees `0..d`, and explicit polynomial size bounds
yielding `circuitFormula`, `size_circuitFormula_le`, and `booleanSum_circuitFormula`. Sibling
`FormulaWitness` modules import this file privately so none of these helpers enter the public API
of `CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness`.
-/

public section

namespace Cslib.Circuits.Arithmetic.FormulaWitness.Internal

open MvPolynomial Finset Cslib.Circuits
open scoped Cslib.Circuits.Arithmetic.FormulaWitness.Internal

universe u

/-- Split a Boolean assignment on `Fin (m₁ + m₂)` into assignments on `Fin m₁` and `Fin m₂`. -/
@[expose] def finAddEquivProd (m₁ m₂ : ℕ) :
    (Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) where
  toFun e := (fun i => e (Fin.castAdd m₂ i), fun j => e (Fin.natAdd m₁ j))
  invFun p := Fin.append p.1 p.2
  left_inv e := by
    funext i
    induction i using Fin.addCases with
    | left j => simp only [Fin.append_left]
    | right j => simp only [Fin.append_right]
  right_inv p := by ext i <;> simp only [Fin.append_left, Fin.append_right]

variable {K : Type u} [CommRing K]

private abbrev fEval {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (F : Formula (arithSignature K) N) : R :=
  F.eval (arithInterpretationWith K c) x

/-- Applying a polynomial projection to a formula's formal polynomial evaluates the formula at the
projected inputs. -/
theorem projection_fEval {N n : ℕ} (ρ : Fin N → Fin n ⊕ K) (F : Formula (arithSignature K) N) :
    projection ρ (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin N) K)) X) =
      F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
        (fun i => Sum.elim X C (ρ i)) := by
  let φ : Homomorphism (arithInterpretationWith K (C : K → MvPolynomial (Fin N) K))
      (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) :=
    ⟨projection ρ, fun op _ => by cases op <;> simp [arithInterpretationWith]⟩
  refine (F.map_eval φ X).trans ?_
  congr 1 with i
  simp [φ, projection_X]

/-! ### Private arithmetic formula builders -/

private def fConst {N : ℕ} (c : K) : Formula (arithSignature K) N :=
  .gate (.const c) Fin.elim0

private def fAdd {N : ℕ} (f g : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  .gate₂ .add rfl f g

private def fMul {N : ℕ} (f g : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  .gate₂ .mul rfl f g

private def fOneSub {N : ℕ} (f : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fAdd (fConst 1) (fMul (fConst (-1)) f)

private def fEqBool {N : ℕ} (u v : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fAdd (fMul u v) (fMul (fOneSub u) (fOneSub v))

@[local simp]
private theorem fEval_const {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (a : K) : fEval c x (fConst a) = c a := rfl

@[local simp]
private theorem fEval_input {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (i : Fin N) : fEval c x (.input i) = x i := rfl

@[local simp]
private theorem fEval_add {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (f g : Formula (arithSignature K) N) :
    fEval c x (fAdd f g) = fEval c x f + fEval c x g := by
  simp [fAdd, Formula.eval_gate₂]

@[local simp]
private theorem fEval_mul {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (f g : Formula (arithSignature K) N) :
    fEval c x (fMul f g) = fEval c x f * fEval c x g := by
  simp [fMul, Formula.eval_gate₂]

@[local simp]
private theorem fEval_oneSub {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (f : Formula (arithSignature K) N) :
    fEval c x (fOneSub f) = 1 - fEval c x f := by
  simp only [fOneSub, fEval_add, fEval_const, fEval_mul, map_one, map_neg]
  ring

@[local simp]
private theorem fEval_eqBool {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (u v : Formula (arithSignature K) N) :
    fEval c x (fEqBool u v) =
      fEval c x u * fEval c x v + (1 - fEval c x u) * (1 - fEval c x v) := by
  simp only [fEqBool, fEval_add, fEval_mul, fEval_oneSub]

omit [CommRing K] in
@[local simp]
private theorem size_fConst {N : ℕ} (a : K) : (fConst (N := N) a).size = 1 := by
  simp [fConst]

omit [CommRing K] in
@[local simp]
private theorem size_fAdd {N : ℕ} (f g : Formula (arithSignature K) N) :
    (fAdd f g).size = f.size + g.size + 1 := by
  simp [fAdd, Formula.size_gate₂]

omit [CommRing K] in
@[local simp]
private theorem size_fMul {N : ℕ} (f g : Formula (arithSignature K) N) :
    (fMul f g).size = f.size + g.size + 1 := by
  simp [fMul, Formula.size_gate₂]

@[local simp]
private theorem size_fOneSub {N : ℕ} (f : Formula (arithSignature K) N) :
    (fOneSub f).size = f.size + 4 := by
  simp only [fOneSub, size_fAdd, size_fMul, size_fConst]
  omega

@[local simp]
private theorem size_fEqBool {N : ℕ} (u v : Formula (arithSignature K) N) :
    (fEqBool u v).size = 2 * u.size + 2 * v.size + 11 := by
  simp only [fEqBool, size_fAdd, size_fMul, size_fOneSub]
  omega

private def fFoldFin {N : ℕ} (z : K)
    (op : Formula (arithSignature K) N → Formula (arithSignature K) N →
      Formula (arithSignature K) N) :
    {m : ℕ} → (Fin m → Formula (arithSignature K) N) → Formula (arithSignature K) N
  | 0, _ => fConst z
  | _ + 1, f => op (fFoldFin z op fun i => f i.castSucc) (f (Fin.last _))

omit [CommRing K] in
private theorem size_fFoldFin_le {N m B : ℕ} (z : K)
    (op : Formula (arithSignature K) N → Formula (arithSignature K) N →
      Formula (arithSignature K) N)
    (hop : ∀ a b, (op a b).size = a.size + b.size + 1)
    (f : Fin m → Formula (arithSignature K) N) (hB : ∀ i, (f i).size ≤ B) :
    (fFoldFin z op f).size ≤ 1 + m * (B + 1) := by
  induction m with
  | zero => simp [fFoldFin]
  | succ m ih =>
    simp only [fFoldFin, hop]
    have h1 := ih (fun i => f i.castSucc) (fun i => hB i.castSucc)
    have h2 := hB (Fin.last m)
    have hring : 1 + (m + 1) * (B + 1) = 1 + m * (B + 1) + B + 1 := by ring
    omega

private noncomputable def fSum {N : ℕ} {α : Type*} [Fintype α]
    (f : α → Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fFoldFin 0 fAdd (f ∘ (Fintype.equivFin α).symm)

private noncomputable def fProd {N : ℕ} {α : Type*} [Fintype α]
    (f : α → Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fFoldFin 1 fMul (f ∘ (Fintype.equivFin α).symm)

@[local simp]
private theorem fEval_fSum {N : ℕ} {α : Type*} [Fintype α] {R : Type*} [CommRing R]
    (c : K →+* R) (x : Fin N → R) (f : α → Formula (arithSignature K) N) :
    fEval c x (fSum f) = ∑ a : α, fEval c x (f a) := by
  have hfin : ∀ {m : ℕ} (g : Fin m → Formula (arithSignature K) N),
      fEval c x (fFoldFin 0 fAdd g) = ∑ i : Fin m, fEval c x (g i) := by
    intro m g
    induction m with
    | zero => simp [fFoldFin]
    | succ _ ih => rw [fFoldFin, fEval_add, ih, Fin.sum_univ_castSucc]
  rw [fSum, hfin]
  exact (Fintype.equivFin α).symm.sum_comp (fun a => fEval c x (f a))

@[local simp]
private theorem fEval_fProd {N : ℕ} {α : Type*} [Fintype α] {R : Type*} [CommRing R]
    (c : K →+* R) (x : Fin N → R) (f : α → Formula (arithSignature K) N) :
    fEval c x (fProd f) = ∏ a : α, fEval c x (f a) := by
  have hfin : ∀ {m : ℕ} (g : Fin m → Formula (arithSignature K) N),
      fEval c x (fFoldFin 1 fMul g) = ∏ i : Fin m, fEval c x (g i) := by
    intro m g
    induction m with
    | zero => simp [fFoldFin]
    | succ _ ih => rw [fFoldFin, fEval_mul, ih, Fin.prod_univ_castSucc]
  rw [fProd, hfin]
  exact (Fintype.equivFin α).symm.prod_comp (fun a => fEval c x (f a))

private theorem size_fSum_le {N : ℕ} {α : Type*} [Fintype α] {B : ℕ}
    (f : α → Formula (arithSignature K) N) (hB : ∀ a, (f a).size ≤ B) :
    (fSum f).size ≤ 1 + Fintype.card α * (B + 1) :=
  size_fFoldFin_le 0 fAdd size_fAdd _ fun _ => hB _

private theorem size_fProd_le {N : ℕ} {α : Type*} [Fintype α] {B : ℕ}
    (f : α → Formula (arithSignature K) N) (hB : ∀ a, (f a).size ≤ B) :
    (fProd f).size ≤ 1 + Fintype.card α * (B + 1) :=
  size_fFoldFin_le 1 fMul size_fMul _ fun _ => hB _

private noncomputable def fAtMostOne {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fProd fun p : {p : α × α // p.1 ≠ p.2} => fOneSub (fMul (f p.val.1) (f p.val.2))

private theorem size_fAtMostOne_le {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {B : ℕ}
    (f : α → Formula (arithSignature K) N) (hB : ∀ a, (f a).size ≤ B) :
    (fAtMostOne f).size ≤ 1 + Fintype.card α * Fintype.card α * (2 * B + 6) := by
  have hcard : Fintype.card {p : α × α // p.1 ≠ p.2} ≤ Fintype.card α * Fintype.card α :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_prod α α)
  have hstep := size_fProd_le (B := 2 * B + 5)
    (fun p : {p : α × α // p.1 ≠ p.2} => fOneSub (fMul (f p.val.1) (f p.val.2))) fun p => by
      simp only [size_fOneSub, size_fMul]
      have h1 := hB p.val.1
      have h2 := hB p.val.2
      omega
  exact hstep.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) 1)

private theorem fEval_atMostOne_bool {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (f : α → Formula (arithSignature K) N) (b : α → Bool)
    (hb : ∀ a, fEval c x (f a) = bif b a then 1 else 0) :
    fEval c x (fAtMostOne f) =
      if (∀ a₁ a₂, b a₁ = true → b a₂ = true → a₁ = a₂) then 1 else 0 := by
  rw [fAtMostOne, fEval_fProd]
  by_cases hu : ∀ a₁ a₂, b a₁ = true → b a₂ = true → a₁ = a₂
  · rw [ite_eq_left hu]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [fEval_oneSub, fEval_mul, hb, hb]
    cases h1 : b p.val.1 <;> cases h2 : b p.val.2
    · simp
    · simp
    · simp
    · exact absurd (hu p.val.1 p.val.2 h1 h2) p.property
  · rw [ite_eq_right hu]
    push Not at hu
    obtain ⟨a₁, a₂, h1, h2, hne⟩ := hu
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨(a₁, a₂), hne⟩ : {p : α × α // p.1 ≠ p.2})) ?_
    simp [hb, h1, h2]

private theorem sum_bool_of_atMostOne {α : Type*} [Fintype α] {R : Type*} [CommRing R]
    (b : α → Bool) (hu : ∀ a₁ a₂, b a₁ = true → b a₂ = true → a₁ = a₂) :
    (∑ a : α, (bif b a then (1 : R) else 0)) = if ∃ a, b a = true then 1 else 0 := by
  by_cases hex : ∃ a, b a = true
  · rw [ite_eq_left hex]
    obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro a _ hne
      cases ha : b a
      · rfl
      · exact absurd (hu a a₀ ha ha₀) hne
    · exact fun h => absurd (Finset.mem_univ a₀) h
  · rw [ite_eq_right hex]
    push Not at hex
    exact Finset.sum_eq_zero fun a _ => by simp [Bool.eq_false_iff.mpr (hex a)]

private theorem ite_one_zero_mul {R : Type*} [MulZeroOneClass R] (P Q : Prop) [Decidable P]
    [Decidable Q] :
    (if P then (1 : R) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem eval_eqBool_bool {R : Type*} [CommRing R] (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : R) else 0) * (if Q then 1 else 0) +
      (1 - if P then 1 else 0) * (1 - if Q then 1 else 0) =
    if (P ↔ Q) then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem prod_ite_one_zero {ι R : Type*} [Fintype ι] [CommRing R] (P : ι → Prop)
    [DecidablePred P] [Decidable (∀ i, P i)] :
    (∏ i : ι, if P i then (1 : R) else 0) = if ∀ i, P i then 1 else 0 := by
  by_cases h : ∀ i, P i
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem projection_booleanAssignment_fEval {n m : ℕ}
    (F : Formula (arithSignature K) (n + m)) (e : Fin m → Bool) :
    projection (booleanAssignment e) (fEval (C : K →+* MvPolynomial (Fin (n + m)) K) X F) =
      fEval (C : K →+* MvPolynomial (Fin n) K)
        (Fin.append X fun j => C (bif e j then 1 else 0)) F := by
  refine (projection_fEval (booleanAssignment e) F).trans ?_
  congr 1 with i
  induction i using Fin.addCases with
  | left j => simp [booleanAssignment]
  | right j => simp [booleanAssignment]

/-! ### Fixed-degree `k ≥ 2` interval-DP formula witness -/

private noncomputable def bVarIdx {n s k : ℕ} (b : BoolIdx s k) :
    Fin (n + Fintype.card (BoolIdx s k)) :=
  Fin.natAdd n (Fintype.equivFin (BoolIdx s k) b)

private noncomputable abbrev fBoolVar {n s k : ℕ} (b : BoolIdx s k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  .input (bVarIdx b)

private noncomputable def fAct {n s k : ℕ} (I : NonUnitInt k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  fSum fun g : Fin s => fBoolVar (.inr (I, g))

private noncomputable def fValidTree {n s k : ℕ} (hk : 2 ≤ k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  let v1 := fProd fun I : NonUnitInt k => fAtMostOne fun g : Fin s => fBoolVar (.inr (I, g))
  let v2 := fAct (rootInt hk)
  let v3 := fProd fun I : NonUnitInt k =>
    fMul (fAtMostOne fun t : ChildSplit k I => fBoolVar (.inl t.val))
      (fEqBool (fAct I) (fSum fun t : ChildSplit k I => fBoolVar (.inl t.val)))
  let v4 := fProd fun I : {I : NonUnitInt k // I ≠ rootInt hk} =>
    fMul (fAtMostOne fun t : ParentSplit k I.val => fBoolVar (.inl t.val))
      (fEqBool (fAct I.val) (fSum fun t : ParentSplit k I.val => fBoolVar (.inl t.val)))
  fMul (fMul v1 v2) (fMul v3 v4)

private noncomputable def fLinWire {n m s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) : Formula (arithSignature K) (n + m) :=
  fSum fun i : Fin n => fMul (fConst (linWeight p w (.input i))) (.input (Fin.castAdd m i))

private theorem fEval_fLinWire {n m s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) {x : Fin (n + m) → MvPolynomial (Fin n) K}
    (hx : ∀ i : Fin n, x (Fin.castAdd m i) = X i) :
    fEval (C : K →+* MvPolynomial (Fin n) K) x (fLinWire p w) =
      MvPolynomial.homogeneousComponent 1 (wireVal p w) := by
  rw [fLinWire, fEval_fSum, homogeneousComponent_one_wireVal]
  exact Finset.sum_congr rfl fun i _ => by simp [hx]

private theorem size_fLinWire_le {n m s : ℕ} (p : Program (arithSignature K) n s) (w : Wire n s) :
    (fLinWire (m := m) p w).size ≤ 1 + 3 * n := by
  have h := size_fSum_le (B := 2)
    (fun i : Fin n => fMul (fConst (linWeight p w (.input i))) (.input (Fin.castAdd m i)))
    (fun _ => by simp)
  simp only [Fintype.card_fin] at h
  exact h.trans_eq (by ring)

private noncomputable def fChildFactor {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (a b : ℕ) : Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  if h : a + 2 ≤ b ∧ b ≤ k then
    fSum fun g : Fin s =>
      fMul (fConst (mulCoeff p w g))
        (fBoolVar (.inr ((⟨⟨a, by omega⟩, ⟨b, by omega⟩, h.1⟩ : NonUnitInt k), g)))
  else
    fLinWire p w

private theorem size_fChildFactor_le {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (a b : ℕ) : (fChildFactor p (k := k) w a b).size ≤ 1 + 3 * s + 3 * n := by
  dsimp only [fChildFactor]
  split_ifs with h
  · have hsum := size_fSum_le (B := 2)
      (fun g : Fin s => fMul (fConst (mulCoeff p w g))
        (fBoolVar (n := n) (.inr ((⟨⟨a, by omega⟩, ⟨b, by omega⟩, h.1⟩ : NonUnitInt k), g))))
      (fun _ => by simp)
    simp only [Fintype.card_fin] at hsum
    omega
  · have hlin := size_fLinWire_le (m := Fintype.card (BoolIdx s k)) p w
    omega

private noncomputable def splitFactor {n s k : ℕ} (p : Program (arithSignature K) n s)
    (t : SplitIdx k) : Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  let inner := fSum fun g : Fin s =>
    fMul (fBoolVar (.inr (t.int, g)))
      (fMul (fChildFactor p (mulLhs p g) t.a.val t.m.val)
            (fChildFactor p (mulRhs p g) t.m.val t.b.val))
  fAdd (fOneSub (fBoolVar (.inl t))) (fMul (fBoolVar (.inl t)) inner)

private noncomputable def fDegreeK {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (hk : 2 ≤ k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  fMul (fValidTree hk) (fMul (fChildFactor p w 0 k) (fProd (splitFactor p)))

private noncomputable def treeEvalVec {n s k : ℕ} (e : BoolIdx s k → Bool) :
    Fin (n + Fintype.card (BoolIdx s k)) → MvPolynomial (Fin n) K :=
  Fin.append X fun j => C (bif e ((Fintype.equivFin (BoolIdx s k)).symm j) then 1 else 0)

local notation "evalT(" e ")" =>
  fEval (C : K →+* MvPolynomial (Fin _) K) (treeEvalVec e)

private def splitsIn (k off end_ : ℕ) : Finset (SplitIdx k) :=
  Finset.univ.filter fun t => off ≤ t.a.val ∧ t.b.val ≤ end_

private def nodeSplit {k len off : ℕ} (hof : off + len ≤ k) (m : Fin len) (hm : 1 ≤ m.val) :
    SplitIdx k :=
  ⟨⟨off, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right off len) hof)⟩,
   ⟨off + m.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left m.isLt.le off) hof)⟩,
   ⟨off + len, Nat.lt_succ_of_le hof⟩,
   Nat.lt_add_of_pos_right hm,
   Nat.add_lt_add_left m.isLt off⟩

@[local simp]
private theorem treeEvalVec_bVarIdx {n s k : ℕ} (e : BoolIdx s k → Bool) (b : BoolIdx s k) :
    treeEvalVec (K := K) (n := n) e (bVarIdx b) = (bif e b then 1 else 0) := by
  simp only [treeEvalVec, bVarIdx, Fin.append_right, Equiv.symm_apply_apply]
  cases e b <;> simp

open Classical in
private theorem fEval_fAct {n s k : ℕ} (e : BoolIdx s k → Bool) (I : NonUnitInt k)
    (hI : ∀ g₁ g₂ : Fin s, e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂) :
    evalT(e) (fAct (K := K) (n := n) I) =
      if ∃ g : Fin s, e (.inr (I, g)) = true then 1 else 0 := by
  simp only [fAct, fEval_fSum, fEval_input, treeEvalVec_bVarIdx]
  convert sum_bool_of_atMostOne (R := MvPolynomial (Fin n) K) (fun g => e (.inr (I, g))) hI

open Classical in
private theorem fEval_fProd_atMostOne_and_eqBool {n s k : ℕ} {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (e : BoolIdx s k → Bool) (IOf : ι → NonUnitInt k)
    (hI : ∀ i g₁ g₂, e (.inr (IOf i, g₁)) = true → e (.inr (IOf i, g₂)) = true → g₁ = g₂)
    (idx : ∀ i, α i → BoolIdx s k) :
    evalT(e)
      (fProd fun i : ι =>
        fMul (fAtMostOne fun t : α i => fBoolVar (K := K) (n := n) (idx i t))
          (fEqBool (fAct (IOf i)) (fSum fun t : α i => fBoolVar (idx i t)))) =
    if ∀ i : ι,
        (∀ t₁ t₂ : α i, e (idx i t₁) = true → e (idx i t₂) = true → t₁ = t₂) ∧
        ((∃ g : Fin s, e (.inr (IOf i, g)) = true) ↔ (∃ t : α i, e (idx i t) = true))
      then 1 else 0 := by
  rw [fEval_fProd, ← prod_ite_one_zero]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fEval_mul, fEval_atMostOne_bool _ _ _ (fun t => e (idx i t)) (fun _ => by simp)]
  by_cases hu : ∀ t₁ t₂ : α i, e (idx i t₁) = true → e (idx i t₂) = true → t₁ = t₂
  · rw [ite_eq_left hu, one_mul, fEval_eqBool, fEval_fAct e (IOf i) (hI i), fEval_fSum]
    simp_rw [fEval_input, treeEvalVec_bVarIdx]
    rw [sum_bool_of_atMostOne (R := MvPolynomial (Fin n) K) (fun t => e (idx i t)) hu,
      eval_eqBool_bool]
    exact if_congr (and_iff_right hu).symm rfl rfl
  · rw [ite_eq_right hu, zero_mul, ite_eq_right fun hc => hu hc.1]

open Classical in
private theorem fEval_fValidTree {n s k : ℕ} (hk : 2 ≤ k) (e : BoolIdx s k → Bool) :
    evalT(e) (fValidTree (K := K) (n := n) hk) = if IsValidTreeAssign hk e then 1 else 0 := by
  dsimp only [fValidTree]
  simp only [fEval_mul]
  have hv1 : evalT(e)
      (fProd fun I : NonUnitInt k => fAtMostOne fun g : Fin s =>
        fBoolVar (K := K) (n := n) (.inr (I, g))) =
      if ∀ I : NonUnitInt k, ∀ g₁ g₂ : Fin s,
        e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂ then 1 else 0 := by
    rw [fEval_fProd, ← prod_ite_one_zero]
    refine Finset.prod_congr rfl fun I _ => ?_
    convert fEval_atMostOne_bool (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fun g : Fin s => fBoolVar (.inr (I, g))) (fun g => e (.inr (I, g))) (fun _ => by simp)
  rw [hv1]
  by_cases h1 : ∀ I : NonUnitInt k, ∀ g₁ g₂ : Fin s,
      e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂
  · rw [ite_eq_left h1, one_mul, fEval_fAct e (rootInt hk) (h1 (rootInt hk)),
      fEval_fProd_atMostOne_and_eqBool (α := fun I => ChildSplit k I)
        e (fun I => I) h1 (fun _ t => .inl t.val),
      fEval_fProd_atMostOne_and_eqBool
        (α := fun I : {I : NonUnitInt k // I ≠ rootInt hk} => ParentSplit k I.val)
        e Subtype.val (fun I => h1 I.val) (fun _ t => .inl t.val),
      ite_one_zero_mul, ite_one_zero_mul]
    refine if_congr ⟨fun ⟨h2, h3, h4⟩ => ?_, fun hv => ?_⟩ rfl rfl
    · exact ⟨h1, h2, fun I => (h3 I).1, fun I => (h3 I).2,
        fun I hI => (h4 ⟨I, hI⟩).1, fun I hI => (h4 ⟨I, hI⟩).2⟩
    · exact ⟨hv.rootActive, fun I => ⟨hv.childUnique I, hv.childIff I⟩,
        fun I => ⟨hv.parentUnique I.val I.property, hv.parentIff I.val I.property⟩⟩
  · rw [ite_eq_right h1, zero_mul, zero_mul, ite_eq_right fun hv => h1 hv.gateUnique]

private theorem encodeTree_node_root_gate {s k len off : ℕ} (T_full : PTree s k)
    {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hN : ∀ a mid b g, off ≤ a → b ≤ off + len →
      (treeHasNode 0 T_full a mid b g ↔ treeHasNode off (.node m hm g₀ tl tr) a mid b g))
    {I : NonUnitInt k} (ha : I.a.val = off) (hb : I.b.val = off + len) (g : Fin s) :
    encodeTree T_full (.inr (I, g)) = decide (g = g₀) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [encodeTree_inr_eq_true, decide_eq_true_iff, ha, hb]
  simp_rw [hN off _ (off + len) g le_rfl le_rfl, treeHasNode_root_iff]
  exact ⟨fun ⟨_, _, hg⟩ => hg, fun hg => ⟨off + m.val, rfl, hg⟩⟩

private theorem fEval_fChildFactor_node {n s k len off : ℕ} (p : Program (arithSignature K) n s)
    (T_full : PTree s k) (hof : off + len ≤ k) {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)} (w : Wire n s)
    (hN : ∀ a mid b g, off ≤ a → b ≤ off + len →
      (treeHasNode 0 T_full a mid b g ↔ treeHasNode off (.node m hm g₀ tl tr) a mid b g)) :
    evalT(encodeTree T_full) (fChildFactor p (k := k) w off (off + len)) =
      C (mulCoeff p w g₀) := by
  have hmlt := m.isLt
  dsimp only [fChildFactor]
  rw [dite_eq_left (⟨by omega, hof⟩ : off + 2 ≤ off + len ∧ off + len ≤ k),
    fEval_fSum, Finset.sum_eq_single g₀]
  · simp only [fEval_mul, fEval_const, fEval_input, treeEvalVec_bVarIdx]
    rw [encodeTree_node_root_gate T_full hN rfl rfl]
    simp
  · intro g _ hne
    simp only [fEval_mul, fEval_const, fEval_input, treeEvalVec_bVarIdx]
    rw [encodeTree_node_root_gate T_full hN rfl rfl]
    simp [hne]
  · exact fun h => absurd (Finset.mem_univ g₀) h

private theorem fEval_splitFactor_node_root {n s k len off : ℕ} (p : Program (arithSignature K) n s)
    (T_full : PTree s k) (hof : off + len ≤ k) {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hN : ∀ a mid b g, off ≤ a → b ≤ off + len →
      (treeHasNode 0 T_full a mid b g ↔ treeHasNode off (.node m hm g₀ tl tr) a mid b g)) :
    evalT(encodeTree T_full) (splitFactor p (nodeSplit hof m hm)) =
      evalT(encodeTree T_full) (fChildFactor p (k := k) (mulLhs p g₀) off (off + m.val)) *
      evalT(encodeTree T_full)
        (fChildFactor p (k := k) (mulRhs p g₀) (off + m.val) (off + len)) := by
  have ht0_true : encodeTree T_full (.inl (nodeSplit hof m hm)) = true := by
    rw [encodeTree_inl_eq_true]
    exact ⟨g₀, (hN off (off + m.val) (off + len) g₀ le_rfl le_rfl).mpr
      (treeHasNode_root_iff.mpr ⟨rfl, rfl⟩)⟩
  dsimp only [splitFactor]
  simp only [fEval_add, fEval_oneSub, fEval_mul, fEval_input, treeEvalVec_bVarIdx, ht0_true,
    Bool.cond_true, sub_self, zero_add, one_mul, fEval_fSum]
  rw [Finset.sum_eq_single g₀]
  · rw [encodeTree_node_root_gate T_full hN rfl rfl]
    simp [nodeSplit]
  · intro g _ hne
    rw [encodeTree_node_root_gate T_full hN rfl rfl]
    simp [hne]
  · exact fun h => absurd (Finset.mem_univ g₀) h

private theorem prod_splitFactor_node_split {n s k len off : ℕ}
    (p : Program (arithSignature K) n s) (T_full : PTree s k) (hof : off + len ≤ k)
    {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hN : ∀ a mid b g, off ≤ a → b ≤ off + len →
      (treeHasNode 0 T_full a mid b g ↔ treeHasNode off (.node m hm g₀ tl tr) a mid b g)) :
    ∏ t ∈ splitsIn k off (off + len), evalT(encodeTree T_full) (splitFactor p t) =
      evalT(encodeTree T_full) (splitFactor p (nodeSplit hof m hm)) *
        (∏ t ∈ splitsIn k off (off + m.val), evalT(encodeTree T_full) (splitFactor p t)) *
        (∏ t ∈ splitsIn k (off + m.val) (off + len),
          evalT(encodeTree T_full) (splitFactor p t)) := by
  have hmlt := m.isLt
  set S := splitsIn k off (off + len)
  set SL := splitsIn k off (off + m.val)
  set SR := splitsIn k (off + m.val) (off + len)
  let t₀ := nodeSplit hof m hm
  have hsub : insert t₀ (SL ∪ SR) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_union, S, SL, SR, splitsIn, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_rfl, le_rfl⟩
    · omega
    · omega
  have hdisjLR : Disjoint SL SR := Finset.disjoint_left.mpr fun t htL htR => by
    simp only [SL, SR, splitsIn, Finset.mem_filter, Finset.mem_univ, true_and] at htL htR
    have := t.h₁
    have := t.h₂
    omega
  have ht0_not : t₀ ∉ SL ∪ SR := by
    simp only [Finset.mem_union, not_or, SL, SR, splitsIn, Finset.mem_filter, Finset.mem_univ,
      true_and, t₀, nodeSplit]
    omega
  have hterm_one : ∀ t ∈ S, t ∉ insert t₀ (SL ∪ SR) →
      evalT(encodeTree T_full) (splitFactor p t) = 1 := by
    intro t ht hnot
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hnot
    have htb := (Finset.mem_filter.mp ht).2
    have hfalse : encodeTree T_full (.inl t) = false := by
      refine Bool.eq_false_iff.mpr fun h => ?_
      obtain ⟨g, hg⟩ := (encodeTree_inl_eq_true T_full t).mp h
      have hnode := (hN t.a.val t.m.val t.b.val g htb.1 htb.2).mp hg
      simp only [treeHasNode] at hnode
      rcases hnode with ⟨h1, h2', h3, _⟩ | hl | hr
      · exact hnot.1 (SplitIdx.ext (Fin.ext h1) (Fin.ext h2') (Fin.ext h3))
      · exact hnot.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by grind⟩)
      · exact hnot.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by grind⟩)
    simp [splitFactor, hfalse]
  rw [← Finset.prod_subset hsub hterm_one, Finset.prod_insert ht0_not,
    Finset.prod_union hdisjLR, mul_assoc]

private theorem fEval_splitWeight_subtree {n s k : ℕ} (p : Program (arithSignature K) n s)
    (T_full : PTree s k) {len : ℕ} (off : ℕ) (hof : off + len ≤ k)
    (T : PTree s len) (w : Wire n s)
    (hN : ∀ a mid b g, off ≤ a → b ≤ off + len →
      (treeHasNode 0 T_full a mid b g ↔ treeHasNode off T a mid b g)) :
    evalT(encodeTree T_full) (fChildFactor p (k := k) w off (off + len)) *
      ∏ t ∈ splitsIn k off (off + len), evalT(encodeTree T_full) (splitFactor p t) =
    T.val p w := by
  fun_induction PTree.val p T w generalizing off with
  | case1 w =>
    have hchild_eq : evalT(encodeTree T_full) (fChildFactor p (k := k) w off (off + 1)) =
        MvPolynomial.homogeneousComponent 1 (wireVal p w) := by
      dsimp only [fChildFactor]
      rw [dite_eq_right (by omega : ¬ (off + 2 ≤ off + 1 ∧ off + 1 ≤ k))]
      exact fEval_fLinWire p w fun i => Fin.append_left _ _ i
    have hempty : splitsIn k off (off + 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t _ h => by
        have := t.h₁
        have := t.h₂
        omega
    rw [hchild_eq, hempty, Finset.prod_empty, mul_one]
  | case2 len m hm g₀ tl tr w ihL ihR =>
    have hmlt := m.isLt
    have ihL' := ihL off (by omega) fun a mid b g ha hb =>
      (hN a mid b g ha (by omega)).trans (treeHasNode_node_left hb)
    have ihR' := ihR (off + m.val) (by omega) fun a mid b g ha hb =>
      (hN a mid b g (by omega) (by omega)).trans (treeHasNode_node_right ha)
    rw [show off + m.val + (len - m.val) = off + len by omega] at ihR'
    rw [fEval_fChildFactor_node p T_full hof w hN, prod_splitFactor_node_split p T_full hof hN,
      fEval_splitFactor_node_root p T_full hof hN, ← ihL', ← ihR']
    ring

private theorem booleanSum_fDegreeK {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (hk : 2 ≤ k) :
    booleanSum (Fintype.card (BoolIdx s k))
        (fEval (C : K →+* MvPolynomial (Fin (n + Fintype.card (BoolIdx s k))) K) X
          (fDegreeK p w hk)) =
      MvPolynomial.homogeneousComponent k (wireVal p w) := by
  rw [homogeneousComponent_eq_sum_ptree p (by omega) w]
  dsimp only [booleanSum]
  simp_rw [projection_booleanAssignment_fEval]
  let eqvB : (BoolIdx s k → Bool) ≃ (Fin (Fintype.card (BoolIdx s k)) → Bool) :=
    Equiv.arrowCongr (Fintype.equivFin (BoolIdx s k)) (Equiv.refl Bool)
  rw [← eqvB.sum_comp]
  have hvec : ∀ e, fEval (C : K →+* MvPolynomial (Fin n) K)
      (Fin.append X fun j => C (bif eqvB e j then 1 else 0)) (fDegreeK p w hk) =
      evalT(e) (fDegreeK p w hk) := fun _ => rfl
  simp_rw [hvec]
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (encodeTree (s := s) (k := k))))
    fun e _ hnot => by
      have hnv : ¬ IsValidTreeAssign hk e := fun hv => hnot <| by
        obtain ⟨T, rfl⟩ := exists_encodeTree_of_isValid hk hv
        exact Finset.mem_image_of_mem _ (Finset.mem_univ T)
      rw [fDegreeK, fEval_mul, fEval_fValidTree hk e, ite_eq_right hnv, zero_mul]]
  rw [Finset.sum_image fun _ _ _ _ h => encodeTree_injective h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fDegreeK, fEval_mul, fEval_fValidTree hk (encodeTree T),
    ite_eq_left (isValidTreeAssign_encodeTree hk T), one_mul]
  have hsubT := fEval_splitWeight_subtree p T 0 (by omega) T w fun _ _ _ _ _ _ => Iff.rfl
  have hall : splitsIn k 0 (0 + k) = Finset.univ := by
    ext t
    simp only [splitsIn, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, zero_add]
    have hlt := t.b.isLt
    exact (iff_true _).mpr (by omega)
  rw [hall, zero_add] at hsubT
  simpa only [fEval_mul, fEval_fProd] using hsubT

/-! ### Polynomial size bounds for `fDegreeK` -/

private theorem size_fAct_le {n s k : ℕ} (I : NonUnitInt k) :
    (fAct (K := K) (n := n) (s := s) I).size ≤ 1 + s := by
  simpa only [fAct, Fintype.card_fin, Nat.zero_add, mul_one] using
    size_fSum_le (B := 0) (fun g : Fin s => fBoolVar (K := K) (n := n) (.inr (I, g)))
      (fun _ => by simp)

private theorem size_fProd_atMostOne_and_eqBool_le {n s k : ℕ} {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (c : ℕ) (IOf : ι → NonUnitInt k) (idx : ∀ i, α i → BoolIdx s k)
    (hι : Fintype.card ι ≤ (k + 1) ^ 2) (hα : ∀ i, Fintype.card (α i) ≤ c * (k + 1)) :
    (fProd fun i : ι =>
      fMul (fAtMostOne fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t))
        (fEqBool (fAct (IOf i))
          (fSum fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t)))).size ≤
      1 + (6 * c ^ 2 + 2 * c + 18) * ((k + 1) ^ 4 * (s + 1)) := by
  have hv := (size_fProd_le (B := 6 * c ^ 2 * (k + 1) ^ 2 + 2 * s + 2 * c * (k + 1) + 17)
    (fun i : ι =>
      fMul (fAtMostOne fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t))
        (fEqBool (fAct (IOf i))
          (fSum fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t))))
    fun i => by
      simp only [size_fMul, size_fEqBool]
      have h1 := size_fAtMostOne_le (B := 0)
        (fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t)) (fun _ => by simp)
      have hsum := size_fSum_le (B := 0)
        (fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t)) (fun _ => by simp)
      have h2 := size_fAct_le (K := K) (n := n) (s := s) (IOf i)
      have hc := hα i
      nlinarith).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hι) 1)
  have h24 : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h34 : (k + 1) ^ 3 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith [Nat.le_mul_of_pos_right ((k + 1) ^ 4) (Nat.succ_pos s),
    Nat.one_le_pow 4 (k + 1) (by omega)]

private theorem size_fValidTree_le {n s k : ℕ} (hk : 2 ≤ k) :
    (fValidTree (K := K) (n := n) (s := s) hk).size ≤
      6 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 75 * (k + 1) ^ 4 * (s + 1) + 7 := by
  dsimp only [fValidTree]
  simp only [size_fMul]
  have hv1 : (fProd fun I : NonUnitInt k =>
      fAtMostOne fun g : Fin s => fBoolVar (K := K) (n := n) (.inr (I, g))).size ≤
      1 + (k + 1) ^ 2 * (6 * s * s + 2) :=
    (size_fProd_le (B := 6 * s * s + 1) _ fun I => by
      have h1 := size_fAtMostOne_le (B := 0)
        (fun g : Fin s => fBoolVar (K := K) (n := n) (.inr (I, g))) (fun _ => by simp)
      simp only [Fintype.card_fin] at h1
      nlinarith).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_nonUnitInt_le k)) 1)
  have hv2 := size_fAct_le (K := K) (n := n) (s := s) (rootInt hk)
  have hv3 := size_fProd_atMostOne_and_eqBool_le (K := K) (n := n) (s := s)
    (α := fun I => ChildSplit k I) 1 (fun I => I) (fun _ t => .inl t.val)
    (card_nonUnitInt_le k) (fun I => by simpa using card_childSplit_le k I)
  have hv4 := size_fProd_atMostOne_and_eqBool_le (K := K) (n := n) (s := s)
    (α := fun I : {I : NonUnitInt k // I ≠ rootInt hk} => ParentSplit k I.val)
    2 Subtype.val (fun _ t => .inl t.val)
    ((Fintype.card_subtype_le _).trans (card_nonUnitInt_le k))
    (fun I => card_parentSplit_le k I.val)
  have h24 : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1p : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 (k + 1) (by omega)
  have hsq : s * s ≤ (s + 1) ^ 2 * (n + 1) := by nlinarith
  nlinarith [Nat.mul_le_mul h24 hsq]

private theorem size_splitWt_le {n s k : ℕ} (p : Program (arithSignature K) n s) :
    (fProd (splitFactor p (k := k))).size ≤
      1 + 8 * (k + 1) ^ 4 * (s + 1) + 12 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by
  have hsplitWt := (size_fProd_le (B := 7 + s * (6 * s + 6 * n + 5)) (splitFactor p (k := k))
    fun t => by
      dsimp only [splitFactor]
      rw [size_fAdd, size_fOneSub, size_fMul]
      have hinner := size_fSum_le (B := 6 * s + 6 * n + 4)
        (fun g : Fin s =>
          fMul (fBoolVar (.inr (t.int, g)))
            (fMul (fChildFactor p (mulLhs p g) t.a.val t.m.val)
                  (fChildFactor p (mulRhs p g) t.m.val t.b.val)))
        (fun g => by
          simp only [size_fMul, Formula.size_input]
          have h1 := size_fChildFactor_le p (k := k) (mulLhs p g) t.a.val t.m.val
          have h2 := size_fChildFactor_le p (k := k) (mulRhs p g) t.m.val t.b.val
          omega)
      simp only [Fintype.card_fin, Formula.size_input] at hinner ⊢
      nlinarith).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_splitIdx_le k)) 1)
  have h34 : (k + 1) ^ 3 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hs12 : s * (6 * s + 6 * n + 5) ≤ 12 * (s + 1) ^ 2 * (n + 1) := by
    nlinarith [Nat.mul_le_mul (Nat.le_succ s) (show 6 * s + 6 * n + 5 ≤ 12 * (s + 1) * (n + 1)
      by nlinarith)]
  nlinarith [Nat.mul_le_mul h34 hs12, Nat.le_mul_of_pos_right ((k + 1) ^ 4) (Nat.succ_pos s)]

private theorem size_fDegreeK_le {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (hk : 2 ≤ k) :
    (fDegreeK p w hk).size ≤
      60 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 50 * (k + 1) ^ 4 * (s + 1) + 50 := by
  dsimp only [fDegreeK]
  simp only [size_fMul]
  have hv := size_fValidTree_le (K := K) (n := n) (s := s) hk
  have hroot := size_fChildFactor_le p (k := k) w 0 k
  have hsp := size_splitWt_le p (k := k)
  have h1p : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 (k + 1) (by omega)
  have hYX : (k + 1) ^ 4 * (s + 1) ≤ (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by
    nlinarith [Nat.mul_le_mul_left ((k + 1) ^ 4) (show s + 1 ≤ (s + 1) ^ 2 * (n + 1) by nlinarith)]
  have hsn : 1 + 3 * s + 3 * n ≤ 3 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by
    have h1 : 1 + 3 * s + 3 * n ≤ 3 * ((s + 1) * (n + 1)) := by nlinarith
    have h2 : (s + 1) * (n + 1) ≤ (s + 1) ^ 2 * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (by nlinarith)
    have h3 := Nat.mul_le_mul_right ((s + 1) ^ 2 * (n + 1)) h1p
    simp only [one_mul, mul_assoc] at h3 ⊢
    omega
  nlinarith

/-! ### Padding Boolean sums across degrees `0..d` -/

private noncomputable def padFormula {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (F : Formula (arithSignature K) (n + m₁)) : Formula (arithSignature K) (n + m₂) :=
  fMul (F.rename fun i => Fin.castLE (Nat.add_le_add_left h n) i)
    (fProd fun j : Fin (m₂ - m₁) =>
      fOneSub (.input (Fin.natAdd n ⟨m₁ + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩)))

private theorem size_padFormula_le {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (F : Formula (arithSignature K) (n + m₁)) :
    (padFormula h F).size ≤ F.size + 5 * (m₂ - m₁) + 2 := by
  dsimp only [padFormula]
  rw [size_fMul, show (F.rename _).size = F.size from Formula.cost_rename (fun _ => 1) _ F]
  have hz := size_fProd_le (B := 4)
    (fun j : Fin (m₂ - m₁) =>
      fOneSub (Formula.input (σ := arithSignature K) (n := n + m₂)
        (Fin.natAdd n ⟨m₁ + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩)))
    (fun _ => by simp)
  simp only [Fintype.card_fin] at hz
  omega

private theorem fEval_padZeros {n m₁ m₂ : ℕ} (hsplit : m₂ = m₁ + (m₂ - m₁))
    (e₁ : Fin m₁ → Bool) (e₂ : Fin (m₂ - m₁) → Bool) :
    fEval (C : K →+* MvPolynomial (Fin n) K)
      (Fin.append X fun i => C (bif Fin.append e₁ e₂ (finCongr hsplit i) then 1 else 0))
      (fProd fun j : Fin (m₂ - m₁) =>
        fOneSub (.input (Fin.natAdd n ⟨m₁ + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩))) =
      if e₂ = fun _ => false then 1 else 0 := by
  rw [fEval_fProd, if_congr funext_iff rfl rfl, ← prod_ite_one_zero]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fEval_oneSub, fEval_input, Fin.append_right,
    show finCongr hsplit ⟨m₁ + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩ = Fin.natAdd m₁ j from
      Fin.ext rfl,
    Fin.append_right]
  cases hj : e₂ j <;> simp

private theorem booleanSum_padFormula {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (F : Formula (arithSignature K) (n + m₁)) :
    booleanSum m₂ (fEval (C : K →+* MvPolynomial (Fin (n + m₂)) K) X (padFormula h F)) =
      booleanSum m₁ (fEval (C : K →+* MvPolynomial (Fin (n + m₁)) K) X F) := by
  dsimp only [booleanSum]
  simp_rw [projection_booleanAssignment_fEval]
  have hsplit : m₂ = m₁ + (m₂ - m₁) := by omega
  let eqv : (Fin m₂ → Bool) ≃ (Fin m₁ → Bool) × (Fin (m₂ - m₁) → Bool) :=
    (Equiv.arrowCongr (finCongr hsplit) (Equiv.refl Bool)).trans (finAddEquivProd m₁ (m₂ - m₁))
  have heqv : ∀ e₁ e₂ i, eqv.symm (e₁, e₂) i = Fin.append e₁ e₂ (finCongr hsplit i) :=
    fun _ _ _ => rfl
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin (m₂ - m₁) => false)]
  · dsimp only [padFormula]
    simp_rw [heqv]
    rw [fEval_mul, fEval_padZeros hsplit e₁ (fun _ => false), ite_eq_left rfl, mul_one, fEval,
      Formula.eval_rename]
    congr 1 with i
    induction i using Fin.addCases with
    | left x =>
      have hcast : Fin.castLE (Nat.add_le_add_left h n) (Fin.castAdd m₁ x) = Fin.castAdd m₂ x :=
        Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_left]
    | right y =>
      have hcast : Fin.castLE (Nat.add_le_add_left h n) (Fin.natAdd n y) =
          Fin.natAdd n (Fin.castLE h y) := Fin.ext rfl
      have hcast2 : finCongr hsplit (Fin.castLE h y) = Fin.castAdd (m₂ - m₁) y := Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_right, hcast2, Fin.append_left]
  · intro e₂ _ hne
    dsimp only [padFormula]
    simp_rw [heqv]
    rw [fEval_mul, fEval_padZeros hsplit e₁ e₂, ite_eq_right hne, mul_zero]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

private theorem card_boolIdx_le_bound {s d : ℕ} (k : Fin (d + 1)) :
    Fintype.card (BoolIdx s k.val) ≤ (d + 1) ^ 3 + (d + 1) ^ 2 * s := by
  have hk : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
  exact (card_boolIdx_le s k.val).trans (Nat.add_le_add
    (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 3)
    (Nat.mul_le_mul_right s (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2)))

private noncomputable def circuitDegreeTerm {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (d : ℕ) (k : Fin (d + 1)) :
    Formula (arithSignature K) (n + ((d + 1) ^ 3 + (d + 1) ^ 2 * s)) :=
  if hk0 : k.val = 0 then
    padFormula (Nat.zero_le _) (fConst (constVal p w))
  else if hk1 : k.val = 1 then
    padFormula (Nat.zero_le _) (fLinWire (m := 0) p w)
  else
    padFormula (card_boolIdx_le_bound k) (fDegreeK p w (by omega))

private theorem size_circuitDegreeTerm_le {n s d : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (k : Fin (d + 1)) :
    (circuitDegreeTerm p w d k).size ≤
      60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) +
      50 * (d + 1) ^ 4 * (s + 1) + 5 * ((d + 1) ^ 3 + (d + 1) ^ 2 * s) + 60 := by
  let M := (d + 1) ^ 3 + (d + 1) ^ 2 * s
  have hkle : k.val + 1 ≤ d + 1 := k.isLt
  dsimp only [circuitDegreeTerm]
  split_ifs with hk0 hk1
  · have h := size_padFormula_le (Nat.zero_le M) (fConst (K := K) (N := n + 0) (constVal p w))
    simp only [size_fConst, Nat.sub_zero] at h
    omega
  · have h := size_padFormula_le (Nat.zero_le M) (fLinWire (m := 0) p w)
    have hl := size_fLinWire_le (m := 0) p w
    have h12 : 1 ≤ (d + 1) ^ 4 * (s + 1) ^ 2 :=
      Nat.mul_pos (Nat.one_le_pow 4 (d + 1) (by omega)) (Nat.one_le_pow 2 (s + 1) (by omega))
    have h3 : n + 1 ≤ (d + 1) ^ 4 * ((s + 1) ^ 2 * (n + 1)) := by
      simpa only [one_mul, mul_assoc] using Nat.mul_le_mul_right (n + 1) h12
    simp only [Nat.sub_zero, M, mul_assoc] at h ⊢
    omega
  · have h := size_padFormula_le (card_boolIdx_le_bound (s := s) k) (fDegreeK p w (by omega))
    have hd2 := size_fDegreeK_le p w (by omega : 2 ≤ k.val)
    have hp4 : (k.val + 1) ^ 4 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_left hkle 4
    have hsub : M - Fintype.card (BoolIdx s k.val) ≤ M := Nat.sub_le _ _
    have ha : 60 * (k.val + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) ≤
        60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by gcongr
    have hb : 50 * (k.val + 1) ^ 4 * (s + 1) ≤ 50 * (d + 1) ^ 4 * (s + 1) := by gcongr
    omega

/-- Combined Boolean-sum arithmetic formula representing all homogeneous components up to degree `d`
of wire `w` in program `p`. -/
noncomputable def circuitFormula {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (d : ℕ) :
    Formula (arithSignature K) (n + ((d + 1) ^ 3 + (d + 1) ^ 2 * s)) :=
  fSum (circuitDegreeTerm p w d)

/-- Explicit polynomial size bound for `circuitFormula p w d`. -/
theorem size_circuitFormula_le {n s d : ℕ} (p : Program (arithSignature K) n s) (w : Wire n s) :
    (circuitFormula p w d).size ≤
      70 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) +
      60 * (d + 1) ^ 5 * (s + 1) + 100 * (d + 1) ^ 2 + 100 := by
  have hF := size_fSum_le (circuitDegreeTerm p w d) (size_circuitDegreeTerm_le p w)
  simp only [Fintype.card_fin] at hF
  have h34 : (d + 1) ^ 3 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h24 : (d + 1) ^ 2 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hM : 5 * ((d + 1) ^ 3 + (d + 1) ^ 2 * s) ≤ 5 * (d + 1) ^ 4 * (s + 1) := by nlinarith
  have hmul : (d + 1) * (60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 50 * (d + 1) ^ 4 * (s + 1) +
      5 * ((d + 1) ^ 3 + (d + 1) ^ 2 * s) + 60 + 1) ≤
      60 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) + 55 * (d + 1) ^ 5 * (s + 1) + 61 * (d + 1) := by
    have hstep := Nat.mul_le_mul_left (d + 1) (show
      60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 50 * (d + 1) ^ 4 * (s + 1) +
        5 * ((d + 1) ^ 3 + (d + 1) ^ 2 * s) + 60 + 1 ≤
      60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 55 * (d + 1) ^ 4 * (s + 1) + 61 by nlinarith)
    exact hstep.trans_eq (by ring)
  have hlin : 61 * (d + 1) ≤ 100 * (d + 1) ^ 2 := by nlinarith
  dsimp only [circuitFormula]
  simp only [mul_assoc] at hF hmul ⊢
  omega

/-- The Boolean sum of `circuitFormula p w d` equals `wireVal p w` whenever `totalDegree ≤ d`. -/
theorem booleanSum_circuitFormula {n s d : ℕ} (p : Program (arithSignature K) n s) (w : Wire n s)
    (hd : (wireVal p w).totalDegree ≤ d) :
    booleanSum ((d + 1) ^ 3 + (d + 1) ^ 2 * s)
        ((circuitFormula p w d).eval (arithInterpretationWith K C) X) =
      wireVal p w := by
  change booleanSum _ (fEval (C : K →+* MvPolynomial (Fin _) K) X (fSum _)) = _
  rw [fEval_fSum]
  have hcomm : booleanSum ((d + 1) ^ 3 + (d + 1) ^ 2 * s)
      (∑ k : Fin (d + 1), fEval (C : K →+* MvPolynomial (Fin _) K) X (circuitDegreeTerm p w d k)) =
      ∑ k : Fin (d + 1), booleanSum ((d + 1) ^ 3 + (d + 1) ^ 2 * s)
        (fEval (C : K →+* MvPolynomial (Fin _) K) X (circuitDegreeTerm p w d k)) := by
    simp only [booleanSum, map_sum]
    exact Finset.sum_comm
  rw [hcomm]
  trans ∑ k : Fin (d + 1), MvPolynomial.homogeneousComponent k.val (wireVal p w)
  · refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [circuitDegreeTerm]
    split_ifs with hk0 hk1
    · rw [booleanSum_padFormula, booleanSum_zero, fEval_const, hk0,
        MvPolynomial.homogeneousComponent_zero, constVal]
    · rw [booleanSum_padFormula, booleanSum_zero, hk1]
      exact fEval_fLinWire p w fun _ => rfl
    · rw [booleanSum_padFormula]
      exact booleanSum_fDegreeK p w (by omega)
  · rw [Fin.sum_univ_eq_sum_range (fun k => MvPolynomial.homogeneousComponent k (wireVal p w))]
    exact sum_homogeneousComponent_of_totalDegree_le hd

end Cslib.Circuits.Arithmetic.FormulaWitness.Internal
