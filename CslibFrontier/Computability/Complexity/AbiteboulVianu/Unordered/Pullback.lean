/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.Tuple
public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import CslibFrontier.Logics.FirstOrder.Operator.Relabel
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Quotient-tuple pullback of ordered `FO(LFP)` and `FO(PFP)` formulas

Given a tuple width `k : ℕ`, a closed checked `FO(LFP)` formula `ltF` defining a strict weak order
on `Fin k → M` whose quotient is ranked by a surjection `rank : (Fin k → M) → Fin q` (`2 ≤ q`),
and closed checked `FO(LFP)` formulas defining each input relation of a relational language `L'`
on `k`-tuples up to `rank`, this module:

1. Synthesizes closed checked `FO(LFP)` formulas for equality (`eqvF`), weak order (`leF`),
   numeric constants (`isZeroF`, `isOneF`, `isMaxF`), successor (`isSuccF`), doubling (`doubleF`,
   a `2k`-ary positive LFP), and binary digit membership (`bitF`, a `2k`-ary positive LFP).
2. Pulls back arbitrary ordered formulas `Operator.Formula (Ordered.language L') LFP.shape Γ α`
   to `Operator.Formula L LFP.shape (Γ.map (· * k)) (α × Fin k)`.
3. Proves syntactic preservation of `LFP.policy` well-formedness and polarity
   (`wellFormed_onFormula`, `checkPolarity_onFormula`) and semantic preservation on all finite
   structures under both `LFP.interpretation` (`realize_onFormula_lfp`) and `PFP.interpretation`
   (`realize_onFormula_pfp`).

This module provides the quotient-pullback step used in
`CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered` to prove the unordered
Abiteboul–Vianu theorem (`P = PSPACE ↔ LFP = PFP` on unordered finite structures).

## Main definitions

* `Cslib.Logic.FO.Unordered.Pullback.RankSpec`: surjection compatibility for a strict weak order.
* `Cslib.Logic.FO.Unordered.Pullback.eqvF`, `bitF`: checked `FO(LFP)` equality and `BIT` predicates
  defined from `ltF` (via exposed `≤`, `0`, `1`, `max`, successor, doubling, and halving formulas).
* `Cslib.Logic.FO.Unordered.Pullback.onFormula`, `onLFPSentence`, `onPFPSentence`: quotient-tuple
  pullback of ordered `FO(LFP)` and `FO(PFP)` formulas and sentences.

## Main results

* `Cslib.Logic.FO.Unordered.Pullback.realize_eqvF`, `realize_bitF`: numeric semantics.
* `Cslib.Logic.FO.Unordered.Pullback.wellFormed_onFormula`: preservation of `LFP.policy`.
* `Cslib.Logic.FO.Unordered.Pullback.realize_onLFPSentence`: semantic correctness for `FO(LFP)`.
* `Cslib.Logic.FO.Unordered.Pullback.realize_onPFPSentence`: semantic correctness for `FO(PFP)`.

## References

* [S. Abiteboul and V. Vianu, *Computing with First-Order Logic*][AbiteboulVianu1995].
* [N. Immerman, *Descriptive Complexity*][Immerman1999].
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Unordered.Pullback

/-! ### Generic helpers for `Fin (k + k)` packing and closed formulas -/

/-- Pack two `k`-tuples into a `(k + k)`-tuple via `Fin.addCases`. -/
@[expose] def pairTuple {β : Type*} {k : ℕ} (x y : Fin k → β) : Fin (k + k) → β :=
  Fin.addCases x y

/-- Left `k`-block of `pairTuple x y`. -/
theorem pairTuple_left {β : Type*} {k : ℕ} (x y : Fin k → β) (i : Fin k) :
    pairTuple x y (Fin.castAdd k i) = x i :=
  Fin.addCases_left i

/-- Right `k`-block of `pairTuple x y`. -/
theorem pairTuple_right {β : Type*} {k : ℕ} (x y : Fin k → β) (i : Fin k) :
    pairTuple x y (Fin.natAdd k i) = y i :=
  Fin.addCases_right i

/-- Re-packing the left and right `k`-blocks of a `(k + k)`-tuple recovers the original tuple. -/
theorem pairTuple_eta {β : Type*} {k : ℕ} (p : Fin (k + k) → β) :
    pairTuple (fun i => p (Fin.castAdd k i)) (fun i => p (Fin.natAdd k i)) = p := by
  funext q
  exact Fin.addCases (fun i => Fin.addCases_left i) (fun i => Fin.addCases_right i) q

/-- Term realization commutes with `pairTuple`. -/
theorem realize_pairTuple {L : Language.{0, 0}} {α M : Type} [L.Structure M] {k : ℕ}
    (v : α → M) (x y : Fin k → L.Term α) :
    (fun p => (pairTuple x y p).realize v) =
      pairTuple (fun i => (x i).realize v) (fun i => (y i).realize v) := by
  funext p
  exact Fin.addCases (fun i => by rw [pairTuple_left, pairTuple_left])
    (fun i => by rw [pairTuple_right, pairTuple_right]) p

/-- Lift a closed-relation formula (context `[]`) into an arbitrary relation context `Γ`. -/
@[expose] def liftNil {L : Language.{0, 0}} (Γ : List ℕ) {α : Type}
    (φ : LFP.RawFormula L [] α) : LFP.RawFormula L Γ α :=
  φ.relabelRel fun {_} (r : Operator.RelVar [] _) => nomatch r

private theorem wellFormed_liftNil {L : Language.{0, 0}} (Γ : List ℕ) {α : Type}
    (φ : LFP.RawFormula L [] α) :
    (liftNil Γ φ).wellFormed LFP.policy = φ.wellFormed LFP.policy :=
  Operator.Formula.wellFormed_relabelRel LFP.policy φ _

private theorem checkPolarity_liftNil {L : Language.{0, 0}} (Γ : List ℕ) {α : Type}
    (φ : LFP.RawFormula L [] α) (s : Bool) (mark : Operator.Marking Γ) :
    (liftNil Γ φ).checkPolarity LFP.policy.variance s mark = true := by
  rw [liftNil, Operator.Formula.checkPolarity_relabelRel]
  convert Operator.Formula.checkPolarity_false LFP.policy.variance φ s using 2
  exact funext fun _ => funext fun r => nomatch r

private theorem realize_liftNil {L : Language.{0, 0}} {Γ : List ℕ} {α M : Type} [L.Structure M]
    (I : Operator.Interpretation LFP.shape M) (φ : LFP.RawFormula L [] α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (liftNil Γ φ).Realize I ρ v ↔ φ.Realize I ScopedEnv.empty v := by
  rw [liftNil, Operator.Formula.realize_relabelRel]
  exact iff_of_eq (congrArg (fun e => φ.Realize I e v)
    (ScopedEnv.ext (funext fun _ => funext fun r => nomatch r)))

/-- Apply a binary `k`-tuple formula in `[]` to two variable mappings. -/
@[expose] def app2 {L : Language.{0, 0}} {k : ℕ} {α : Type}
    (φ : LFP.RawFormula L [] (Fin k ⊕ Fin k)) (f g : Fin k → α) : LFP.RawFormula L [] α :=
  φ.relabel (Sum.elim f g)

private theorem realize_app2 {L : Language.{0, 0}} {k : ℕ} {α M : Type} [L.Structure M]
    (I : Operator.Interpretation LFP.shape M) (φ : LFP.RawFormula L [] (Fin k ⊕ Fin k))
    (f g : Fin k → α) (ρ : Operator.RelEnv [] M) (v : α → M) :
    (app2 φ f g).Realize I ρ v ↔ φ.Realize I ρ (Sum.elim (v ∘ f) (v ∘ g)) := by
  rw [app2, Operator.Formula.realize_relabel,
    show v ∘ Sum.elim f g = Sum.elim (v ∘ f) (v ∘ g) from
      funext fun | .inl _ => rfl | .inr _ => rfl]

/-- Universal quantifier over a `k`-tuple (derived from `Operator.Formula.exs`). -/
@[expose] def alls {L : Language.{0, 0}} {Γ : List ℕ} {α : Type} (k : ℕ)
    (φ : LFP.RawFormula L Γ (α ⊕ Fin k)) : LFP.RawFormula L Γ α :=
  Operator.Formula.neg ((Operator.Formula.neg φ).exs k)

private theorem realize_alls {L : Language.{0, 0}} {Γ : List ℕ} {α M : Type} [L.Structure M]
    (I : Operator.Interpretation LFP.shape M) (k : ℕ) (φ : LFP.RawFormula L Γ (α ⊕ Fin k))
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (alls k φ).Realize I ρ v ↔ ∀ xs : Fin k → M, φ.Realize I ρ (Sum.elim v xs) := by
  simp only [alls, Operator.Formula.realize_neg, Operator.Formula.realize_exs, not_exists, not_not]

private theorem wellFormed_alls {L : Language.{0, 0}} {Γ : List ℕ} {α : Type} (k : ℕ)
    (φ : LFP.RawFormula L Γ (α ⊕ Fin k)) :
    (alls k φ).wellFormed LFP.policy = φ.wellFormed LFP.policy := by
  simp only [alls, Operator.Formula.wellFormed, Operator.Formula.wellFormed_exs]

/-- Bundle a surjection from `Fin k → M` onto `Fin q` compatible with a strict weak order
formula. -/
structure RankSpec {L : Language.{0, 0}} {k q : ℕ} {M : Type} [L.Structure M]
    (ltF : LFP.Formula L [] (Fin k ⊕ Fin k)) (rank : (Fin k → M) → Fin q) : Prop where
  /-- `rank` surjects onto `Fin q`. -/
  surj : Function.Surjective rank
  /-- `ltF` computes strict comparison of ranks. -/
  realize_lt : ∀ u w : Fin k → M,
    ltF.Realize ScopedEnv.empty (Sum.elim u w) ↔ rank u < rank w

/-! ### Part 1: Defining numeric predicates (`=`, `≤`, `0`, `1`, `max`, `succ`, `double`, `BIT`) -/

section Numeric

variable {L : Language.{0, 0}} {k : ℕ} (ltF : LFP.Formula L [] (Fin k ⊕ Fin k))

/-- Incomparability (`rank u = rank w`). -/
@[expose] def eqvF : LFP.Formula L [] (Fin k ⊕ Fin k) :=
  ⟨.conj (.neg ltF.val) (.neg (app2 ltF.val Sum.inr Sum.inl)), by
    simp only [app2, Operator.Formula.wellFormed, Operator.Formula.wellFormed_relabel,
      ltF.property, Bool.and_self]⟩

/-- Weak order (`rank u ≤ rank w`). -/
@[expose] def leF : LFP.Formula L [] (Fin k ⊕ Fin k) :=
  ⟨.neg (app2 ltF.val Sum.inr Sum.inl), by
    simp only [app2, Operator.Formula.wellFormed, Operator.Formula.wellFormed_relabel,
      ltF.property]⟩

/-- Minimum element predicate (`rank u = 0`). -/
@[expose] def isZeroF : LFP.Formula L [] (Fin k) :=
  ⟨alls k (leF ltF).val, by
    rw [wellFormed_alls]; exact (leF ltF).property⟩

/-- Maximum element predicate (`(rank u).val = q - 1`). -/
@[expose] def isMaxF : LFP.Formula L [] (Fin k) :=
  ⟨alls k (app2 (leF ltF).val Sum.inr Sum.inl), by
    rw [wellFormed_alls, app2, Operator.Formula.wellFormed_relabel]; exact (leF ltF).property⟩

/-- Immediate successor predicate (`(rank u).val + 1 = (rank w).val`). -/
@[expose] def isSuccF : LFP.Formula L [] (Fin k ⊕ Fin k) :=
  ⟨.conj ltF.val (alls k
    ((app2 ltF.val (Sum.inl ∘ Sum.inl) Sum.inr).neg.disj
      (app2 (leF ltF).val (Sum.inl ∘ Sum.inr) Sum.inr))), by
    simp only [app2, Operator.Formula.disj, Operator.Formula.wellFormed, wellFormed_alls,
      Operator.Formula.wellFormed_relabel, ltF.property, (leF ltF).property, Bool.and_self]⟩

/-- Element with rank `1` (`(rank u).val = 1`). -/
@[expose] def isOneF : LFP.Formula L [] (Fin k) :=
  ⟨(Operator.Formula.conj ((isZeroF ltF).val.relabel Sum.inr)
    (app2 (isSuccF ltF).val Sum.inr Sum.inl)).exs k, by
    simp only [app2, Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed,
      Operator.Formula.wellFormed_relabel, (isZeroF ltF).property, (isSuccF ltF).property,
      Bool.and_self]⟩

/-- Raw body for `double(u, w)` (`2 * (rank u).val = (rank w).val`). -/
@[expose] def doubleBody : LFP.RawFormula L [k + k] (Empty ⊕ Fin (k + k)) :=
  let u : Fin k → Empty ⊕ Fin (k + k) := fun i => .inr (Fin.castAdd k i)
  let w : Fin k → Empty ⊕ Fin (k + k) := fun i => .inr (Fin.natAdd k i)
  let base : LFP.RawFormula L [k + k] (Empty ⊕ Fin (k + k)) :=
    liftNil [k + k] (.conj ((isZeroF ltF).val.relabel u) ((isZeroF ltF).val.relabel w))
  let γ := (((Empty ⊕ Fin (k + k)) ⊕ Fin k) ⊕ Fin k) ⊕ Fin k
  let u' : Fin k → γ := fun i => .inl (.inl (.inl (u i)))
  let w' : Fin k → γ := fun i => .inl (.inl (.inl (w i)))
  let u0 : Fin k → γ := fun i => .inl (.inl (.inr i))
  let w0 : Fin k → γ := fun i => .inl (.inr i)
  let w1 : Fin k → γ := fun i => .inr i
  let s1 := liftNil [k + k] (app2 (isSuccF ltF).val u0 u')
  let s2 := liftNil [k + k] (app2 (isSuccF ltF).val w0 w1)
  let s3 := liftNil [k + k] (app2 (isSuccF ltF).val w1 w')
  let recAtom : LFP.RawFormula L [k + k] γ :=
    .rel .here (pairTuple (fun i => .var (u0 i)) (fun i => .var (w0 i)))
  let stepCore : LFP.RawFormula L [k + k] γ := .conj s1 (.conj s2 (.conj s3 recAtom))
  base.disj (((stepCore.exs k).exs k).exs k)

private theorem positive_doubleBody : LFP.Positive (doubleBody ltF) := by
  unfold LFP.Positive doubleBody
  simp only [Operator.Formula.disj, Operator.Formula.checkPolarity,
    Operator.Formula.checkPolarity_exs, checkPolarity_liftNil,
    Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_or]

private theorem wellFormed_doubleBody : (doubleBody ltF).wellFormed LFP.policy = true := by
  unfold doubleBody
  simp only [app2, Operator.Formula.disj, Operator.Formula.wellFormed,
    Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed_relabel, wellFormed_liftNil,
    (isZeroF ltF).property, (isSuccF ltF).property, Bool.and_self]

/-- Package a closed positive `(k + k)`-ary LFP body into a binary `k`-tuple `LFP.Formula`. -/
@[expose] def binaryLFP (body : LFP.RawFormula L [k + k] (Empty ⊕ Fin (k + k)))
    (hwf : body.wellFormed LFP.policy = true) (hpos : LFP.Positive body) :
    LFP.Formula L [] (Fin k ⊕ Fin k) :=
  ⟨LFP.lfp (body.relabel (Sum.map Empty.elim id))
    (pairTuple (fun i => .var (.inl i)) (fun i => .var (.inr i))), by
    rw [LFP.wellFormed_lfp, Operator.Formula.wellFormed_relabel]
    exact ⟨hwf, by unfold LFP.Positive; rwa [Operator.Formula.checkPolarity_relabel]⟩⟩

/-- Checked `FO(LFP)` formula expressing `2 * (rank u).val = (rank w).val`. -/
@[expose] def doubleF : LFP.Formula L [] (Fin k ⊕ Fin k) :=
  binaryLFP (doubleBody ltF) (by exact wellFormed_doubleBody ltF) (by exact positive_doubleBody ltF)

/-- Checked `FO(LFP)` formula expressing `2 * (rank h).val + 1 = (rank u).val`. -/
@[expose] def oddHalfF : LFP.Formula L [] (Fin k ⊕ Fin k) :=
  ⟨(Operator.Formula.conj
    (app2 (doubleF ltF).val (Sum.inl ∘ Sum.inr) Sum.inr)
    (app2 (isSuccF ltF).val Sum.inr (Sum.inl ∘ Sum.inl))).exs k, by
    simp only [app2, Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed,
      Operator.Formula.wellFormed_relabel, (doubleF ltF).property, (isSuccF ltF).property,
      Bool.and_self]⟩

/-- Checked `FO(LFP)` formula expressing `(rank u).val % 2 = 1`. -/
@[expose] def isOddF : LFP.Formula L [] (Fin k) :=
  ⟨(oddHalfF ltF).val.exs k, by
    rw [Operator.Formula.wellFormed_exs]; exact (oddHalfF ltF).property⟩

/-- Checked `FO(LFP)` formula expressing `(rank u).val / 2 = (rank h).val`. -/
@[expose] def isHalfF : LFP.Formula L [] (Fin k ⊕ Fin k) :=
  ⟨(app2 (doubleF ltF).val Sum.inr Sum.inl).disj (oddHalfF ltF).val, by
    simp only [app2, Operator.Formula.disj, Operator.Formula.wellFormed,
      Operator.Formula.wellFormed_relabel, (doubleF ltF).property, (oddHalfF ltF).property,
      Bool.and_self]⟩

/-- Raw body for `bit(u, idx)` (`(rank u).val.testBit (rank idx).val = true`). -/
@[expose] def bitBody : LFP.RawFormula L [k + k] (Empty ⊕ Fin (k + k)) :=
  let u : Fin k → Empty ⊕ Fin (k + k) := fun i => .inr (Fin.castAdd k i)
  let idx : Fin k → Empty ⊕ Fin (k + k) := fun i => .inr (Fin.natAdd k i)
  let base : LFP.RawFormula L [k + k] (Empty ⊕ Fin (k + k)) :=
    liftNil [k + k] (.conj ((isZeroF ltF).val.relabel idx) ((isOddF ltF).val.relabel u))
  let γ := ((Empty ⊕ Fin (k + k)) ⊕ Fin k) ⊕ Fin k
  let u' : Fin k → γ := fun i => .inl (.inl (u i))
  let idx' : Fin k → γ := fun i => .inl (.inl (idx i))
  let i0 : Fin k → γ := fun i => .inl (.inr i)
  let h : Fin k → γ := fun i => .inr i
  let s1 := liftNil [k + k] (app2 (isSuccF ltF).val i0 idx')
  let s2 := liftNil [k + k] (app2 (isHalfF ltF).val u' h)
  let recAtom : LFP.RawFormula L [k + k] γ :=
    .rel .here (pairTuple (fun i => .var (h i)) (fun i => .var (i0 i)))
  let stepCore : LFP.RawFormula L [k + k] γ := .conj s1 (.conj s2 recAtom)
  base.disj ((stepCore.exs k).exs k)

private theorem positive_bitBody : LFP.Positive (bitBody ltF) := by
  unfold LFP.Positive bitBody
  simp only [Operator.Formula.disj, Operator.Formula.checkPolarity,
    Operator.Formula.checkPolarity_exs, checkPolarity_liftNil,
    Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_or]

private theorem wellFormed_bitBody : (bitBody ltF).wellFormed LFP.policy = true := by
  unfold bitBody
  simp only [app2, Operator.Formula.disj, Operator.Formula.wellFormed,
    Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed_relabel, wellFormed_liftNil,
    (isZeroF ltF).property, (isOddF ltF).property, (isSuccF ltF).property,
    (isHalfF ltF).property, Bool.and_self]

/-- Checked `FO(LFP)` formula expressing `(rank u).val.testBit (rank i).val = true`. -/
@[expose] def bitF : LFP.Formula L [] (Fin k ⊕ Fin k) :=
  binaryLFP (bitBody ltF) (by exact wellFormed_bitBody ltF) (by exact positive_bitBody ltF)

/-! #### Exact semantics of numeric formulas under a `RankSpec` -/

variable {ltF} {q : ℕ} {M : Type} [L.Structure M] {rank : (Fin k → M) → Fin q}

/-- Exact equality semantics of `eqvF`. -/
theorem realize_eqvF (hr : RankSpec ltF rank) (u w : Fin k → M) :
    (eqvF ltF).Realize ScopedEnv.empty (Sum.elim u w) ↔ rank u = rank w := by
  have hlt := hr.realize_lt
  dsimp only [LFP.Formula.Realize] at hlt
  fo_simp [eqvF, LFP.Formula.Realize, realize_app2, hlt, Fin.ext_iff]
  omega

private theorem realize_leF (hr : RankSpec ltF rank) (u w : Fin k → M) :
    (leF ltF).val.Realize LFP.interpretation ScopedEnv.empty (Sum.elim u w) ↔ rank u ≤ rank w := by
  fo_simp [leF, realize_app2]
  exact (not_congr (hr.realize_lt w u)).trans not_lt

private theorem realize_isZeroF (hr : RankSpec ltF rank) (u : Fin k → M) :
    (isZeroF ltF).val.Realize LFP.interpretation ScopedEnv.empty u ↔ (rank u).val = 0 := by
  simp only [isZeroF, realize_alls, realize_leF hr, Fin.le_iff_val_le_val]
  rw [← hr.surj.forall (p := fun y => (rank u).val ≤ y.val)]
  exact ⟨fun h => Nat.eq_zero_of_le_zero (h ⟨0, (rank u).pos⟩), fun hu y => by omega⟩

private theorem realize_isMaxF (hr : RankSpec ltF rank) (u : Fin k → M) :
    (isMaxF ltF).val.Realize LFP.interpretation ScopedEnv.empty u ↔ (rank u).val = q - 1 := by
  simp only [isMaxF, realize_alls, realize_app2, Sum.elim_comp_inr, Sum.elim_comp_inl,
    realize_leF hr, Fin.le_iff_val_le_val]
  rw [← hr.surj.forall (p := fun y => y.val ≤ (rank u).val)]
  refine ⟨fun h => ?_, fun hu y => by omega⟩
  have hmax : q - 1 ≤ (rank u).val := h ⟨q - 1, Nat.sub_lt (rank u).pos Nat.one_pos⟩
  omega

private theorem realize_isSuccF (hr : RankSpec ltF rank) (u w : Fin k → M) :
    (isSuccF ltF).val.Realize LFP.interpretation ScopedEnv.empty (Sum.elim u w) ↔
      (rank u).val + 1 = (rank w).val := by
  have hlt : ∀ x y, ltF.val.Realize LFP.interpretation ScopedEnv.empty (Sum.elim x y) ↔
      (rank x).val < (rank y).val := hr.realize_lt
  simp only [isSuccF, Operator.Formula.realize_conj, realize_alls, Operator.Formula.realize_disj,
    Operator.Formula.realize_neg, realize_app2, ← Function.comp_assoc, Sum.elim_comp_inl,
    Sum.elim_comp_inr, hlt, realize_leF hr, Fin.le_iff_val_le_val]
  rw [← hr.surj.forall (p := fun y => ¬ (rank u).val < y.val ∨ (rank w).val ≤ y.val)]
  refine ⟨fun ⟨hl, hmin⟩ => ?_, fun h => ⟨by omega, fun y => by omega⟩⟩
  have hs : ¬ (rank u).val < (rank u).val + 1 ∨ (rank w).val ≤ (rank u).val + 1 :=
    hmin ⟨(rank u).val + 1, by omega⟩
  omega

private theorem realize_isOneF (hr : RankSpec ltF rank) (hq : 2 ≤ q) (u : Fin k → M) :
    (isOneF ltF).val.Realize LFP.interpretation ScopedEnv.empty u ↔ (rank u).val = 1 := by
  simp only [isOneF, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
    Operator.Formula.realize_relabel, realize_app2, Sum.elim_comp_inr, Sum.elim_comp_inl,
    realize_isZeroF hr, realize_isSuccF hr]
  rw [← hr.surj.exists (p := fun y => y.val = 0 ∧ y.val + 1 = (rank u).val)]
  exact ⟨fun ⟨_, h0, h1⟩ => by omega, fun h => ⟨⟨0, by omega⟩, rfl, h.symm⟩⟩

private theorem realize_binaryLFP (body : LFP.RawFormula L [k + k] (Empty ⊕ Fin (k + k)))
    (hwf : body.wellFormed LFP.policy = true) (hpos : LFP.Positive body)
    (P : Fin q → Fin q → Prop)
    (hclosed : ∀ u w : Fin k → M,
      body.Realize LFP.interpretation
        (ScopedEnv.cons {ws | P (rank (fun i => ws (Fin.castAdd k i)))
          (rank (fun i => ws (Fin.natAdd k i)))} ScopedEnv.empty)
        (Sum.elim Empty.elim (pairTuple u w)) → P (rank u) (rank w))
    (hcomplete : ∀ R : Set (Fin (k + k) → M),
      (∀ u w, body.Realize LFP.interpretation (ScopedEnv.cons R ScopedEnv.empty)
        (Sum.elim Empty.elim (pairTuple u w)) → pairTuple u w ∈ R) →
      ∀ u w, P (rank u) (rank w) → pairTuple u w ∈ R)
    (u w : Fin k → M) :
    (binaryLFP body hwf hpos).val.Realize LFP.interpretation ScopedEnv.empty (Sum.elim u w) ↔
      P (rank u) (rank w) := by
  let S := LFP.stepHom (M := M) body hpos ScopedEnv.empty Empty.elim
  have hposR : LFP.Positive (body.relabel (Sum.map (Empty.elim : Empty → Fin k ⊕ Fin k) id)) := by
    simpa only [LFP.Positive, Operator.Formula.checkPolarity_relabel] using hpos
  have hbody_eq : LFP.stepHom (body.relabel (Sum.map Empty.elim id)) hposR
      ScopedEnv.empty (Sum.elim u w) = S := OrderHom.ext _ _ <| funext fun R => Set.ext fun zs => by
    fo_simp [S, LFP.stepHom, OrderHom.coe_mk, LFP.step]
    exact iff_of_eq (congrArg (body.Realize LFP.interpretation (ScopedEnv.cons R ScopedEnv.empty))
      (funext fun | .inl x => x.elim | .inr _ => rfl))
  have hlfp : S.lfp = {zs | P (rank (fun i => zs (Fin.castAdd k i)))
      (rank (fun i => zs (Fin.natAdd k i)))} :=
    Set.Subset.antisymm (S.lfp_le fun zs hzs => hclosed _ _ (by rwa [pairTuple_eta]))
      fun zs hzs => pairTuple_eta zs ▸ hcomplete S.lfp (fun x y hxy => S.map_lfp ▸ hxy) _ _ hzs
  rw [binaryLFP, LFP.realize_lfp _ hposR, hbody_eq, hlfp, realize_pairTuple]
  fo_simp [pairTuple_left, pairTuple_right]

private theorem realize_doubleF (hr : RankSpec ltF rank) (u w : Fin k → M) :
    (doubleF ltF).val.Realize LFP.interpretation ScopedEnv.empty (Sum.elim u w) ↔
      2 * (rank u).val = (rank w).val := by
  refine realize_binaryLFP (doubleBody ltF) (wellFormed_doubleBody ltF) (positive_doubleBody ltF)
    (fun a b => 2 * a.val = b.val) (fun x y h => ?_) (fun R hR x y hxy => ?_) u w
  · fo_simp [doubleBody, realize_liftNil, realize_app2, realize_pairTuple, pairTuple_left,
      pairTuple_right, ScopedEnv.cons_here, realize_isZeroF hr, realize_isSuccF hr] at h
    rcases h with ⟨h0, h1⟩ | ⟨_, _, _, h1, h2, h3, hrec⟩ <;> grind
  · suffices ∀ n (x y : Fin k → M), (rank x).val = n → 2 * n = (rank y).val →
        pairTuple x y ∈ R from this _ x y rfl hxy
    intro n
    induction n with
    | zero =>
      intro x y hx hy
      apply hR
      fo_simp [doubleBody, realize_liftNil, pairTuple_left, pairTuple_right, realize_isZeroF hr]
      exact Or.inl ⟨hx, by grind⟩
    | succ n ih =>
      intro x y hx hy
      obtain ⟨u0, hu0⟩ := hr.surj ⟨n, by omega⟩
      obtain ⟨w0, hw0⟩ := hr.surj ⟨2 * n, by omega⟩
      obtain ⟨w1, hw1⟩ := hr.surj ⟨2 * n + 1, by omega⟩
      apply hR
      fo_simp [doubleBody, realize_liftNil, realize_app2, realize_pairTuple, pairTuple_left,
        pairTuple_right, ScopedEnv.cons_here, realize_isSuccF hr]
      exact Or.inr ⟨u0, w0, w1, by grind, by grind, by grind,
        ih u0 w0 (by grind) (by grind)⟩

private theorem realize_oddHalfF (hr : RankSpec ltF rank) (u h : Fin k → M) :
    (oddHalfF ltF).val.Realize LFP.interpretation ScopedEnv.empty (Sum.elim u h) ↔
      2 * (rank h).val + 1 = (rank u).val := by
  simp only [oddHalfF, Operator.Formula.realize_exs, Operator.Formula.realize_conj, realize_app2,
    ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr, realize_doubleF hr,
    realize_isSuccF hr]
  rw [← hr.surj.exists (p := fun y => 2 * (rank h).val = y.val ∧ y.val + 1 = (rank u).val)]
  exact ⟨fun ⟨_, h1, h2⟩ => by omega, fun hod => ⟨⟨2 * (rank h).val, by omega⟩, rfl, hod⟩⟩

private theorem realize_isOddF (hr : RankSpec ltF rank) (u : Fin k → M) :
    (isOddF ltF).val.Realize LFP.interpretation ScopedEnv.empty u ↔ (rank u).val % 2 = 1 := by
  simp only [isOddF, Operator.Formula.realize_exs, realize_oddHalfF hr]
  rw [← hr.surj.exists (p := fun y => 2 * y.val + 1 = (rank u).val)]
  exact ⟨fun ⟨_, h⟩ => by omega,
    fun h => ⟨⟨(rank u).val / 2, by omega⟩,
      (show 2 * ((rank u).val / 2) + 1 = (rank u).val by omega)⟩⟩

private theorem realize_isHalfF (hr : RankSpec ltF rank) (u h : Fin k → M) :
    (isHalfF ltF).val.Realize LFP.interpretation ScopedEnv.empty (Sum.elim u h) ↔
      (rank u).val / 2 = (rank h).val := by
  simp only [isHalfF, Operator.Formula.realize_disj, realize_app2, Sum.elim_comp_inr,
    Sum.elim_comp_inl, realize_doubleF hr, realize_oddHalfF hr]
  omega

/-- Exact `Nat.testBit` semantics of the synthesized `FO(LFP)` formula `bitF`. -/
theorem realize_bitF (hr : RankSpec ltF rank) (u i : Fin k → M) :
    (bitF ltF).Realize ScopedEnv.empty (Sum.elim u i) ↔
      (rank u).val.testBit (rank i).val = true := by
  refine realize_binaryLFP (bitBody ltF) (wellFormed_bitBody ltF) (positive_bitBody ltF)
    (fun a b => a.val.testBit b.val = true) (fun x y h => ?_) (fun R hR x y hxy => ?_) u i
  · fo_simp [bitBody, realize_liftNil, realize_app2, realize_pairTuple, pairTuple_left,
      pairTuple_right, ScopedEnv.cons_here, realize_isZeroF hr, realize_isOddF hr,
      realize_isSuccF hr, realize_isHalfF hr] at h
    rcases h with ⟨h0, hodd⟩ | ⟨i0, h', hs, hhalf, hrec⟩
    · rw [h0, Nat.testBit_zero, decide_eq_true_eq]
      exact hodd
    · rwa [← hs, Nat.testBit_succ, hhalf]
  · suffices ∀ n (x y : Fin k → M), (rank y).val = n → (rank x).val.testBit n = true →
        pairTuple x y ∈ R from this _ x y rfl hxy
    intro n
    induction n with
    | zero =>
      intro x y hy htb
      apply hR
      fo_simp [bitBody, realize_liftNil, pairTuple_left, pairTuple_right, realize_isZeroF hr,
        realize_isOddF hr]
      exact Or.inl ⟨hy, by simpa [Nat.testBit_zero] using htb⟩
    | succ n ih =>
      intro x y hy htb
      obtain ⟨i0, hi0⟩ := hr.surj ⟨n, by omega⟩
      obtain ⟨h', hh'⟩ := hr.surj ⟨(rank x).val / 2, by omega⟩
      apply hR
      fo_simp [bitBody, realize_liftNil, realize_app2, realize_pairTuple, pairTuple_left,
        pairTuple_right, ScopedEnv.cons_here, realize_isSuccF hr, realize_isHalfF hr]
      exact Or.inr ⟨i0, h', by simp [hi0, hy], by simp [hh'],
        ih h' i0 (by simp [hi0]) (by simpa [hh', Nat.testBit_succ] using htb)⟩

end Numeric

/-! ### Part 2: Pulling back arbitrary ordered `FO(LFP)` and `FO(PFP)` formulas -/

section Translate

variable {L L' : Language.{0, 0}} [L'.IsRelational] {k : ℕ}
  (ltF : LFP.Formula L [] (Fin k ⊕ Fin k))
  (relF : ∀ {r : ℕ}, L'.Relations r → LFP.Formula L [] (Fin r × Fin k))

/-- Formula asserting that the fresh right `k`-tuple encodes the value of an ordered term `t`. -/
@[expose] def termEq {β : Type} :
    (Ordered.language L').Term β → LFP.RawFormula L [] ((β × Fin k) ⊕ Fin k)
  | .var x => app2 (eqvF ltF).val (fun j => .inl (x, j)) Sum.inr
  | .func (.inl f) _ => isEmptyElim f
  | .func (.inr .zero) _ => (isZeroF ltF).val.relabel Sum.inr
  | .func (.inr .one) _ => (isOneF ltF).val.relabel Sum.inr
  | .func (.inr .max) _ => (isMaxF ltF).val.relabel Sum.inr

private theorem wellFormed_termEq {β : Type} (t : (Ordered.language L').Term β) :
    (termEq ltF t).wellFormed LFP.policy = true := by
  rcases t with _ | ⟨f | c, _⟩
  · simp [termEq, app2, (eqvF ltF).property]
  · exact isEmptyElim f
  · cases c <;> simp [termEq, (isZeroF ltF).property, (isOneF ltF).property, (isMaxF ltF).property]

/-- Conjunction over `i : Fin r` asserting
`rank (Cslib.BitString.block xs i) = (ts i).realize vt`. -/
@[expose] def termsEq {β : Type} :
    {r : ℕ} → (Fin r → (Ordered.language L').Term β) →
      LFP.RawFormula L [] ((β × Fin k) ⊕ Fin (r * k))
  | 0, _ => .ofFO ⊤
  | r + 1, ts =>
    let head : LFP.RawFormula L [] ((β × Fin k) ⊕ Fin ((r + 1) * k)) :=
      (termEq ltF (ts 0)).relabel (Sum.map id (fun j => finProdFinEquiv (0, j)))
    let tail : LFP.RawFormula L [] ((β × Fin k) ⊕ Fin ((r + 1) * k)) :=
      (termsEq (fun i => ts i.succ)).relabel
        (Sum.map id (fun p => finProdFinEquiv ((finProdFinEquiv.symm p).1.succ,
          (finProdFinEquiv.symm p).2)))
    .conj head tail

private theorem wellFormed_termsEq {β : Type} :
    ∀ {r : ℕ} (ts : Fin r → (Ordered.language L').Term β),
      (termsEq ltF ts).wellFormed LFP.policy = true
  | 0, _ => rfl
  | _ + 1, ts => by
    simp only [termsEq, Operator.Formula.wellFormed, Operator.Formula.wellFormed_relabel,
      wellFormed_termEq, wellFormed_termsEq, Bool.and_self]

/-- Existentially name the `r` coordinate blocks encoding `ts` before evaluating `body`. -/
@[expose] def withTerms {Γ : List ℕ} {β : Type} {r : ℕ}
    (ts : Fin r → (Ordered.language L').Term β)
    (body : LFP.RawFormula L Γ ((β × Fin k) ⊕ Fin (r * k))) :
    LFP.RawFormula L Γ (β × Fin k) :=
  (Operator.Formula.conj (liftNil Γ (termsEq ltF ts)) body).exs (r * k)

private theorem wellFormed_withTerms {Γ : List ℕ} {β : Type} {r : ℕ}
    (ts : Fin r → (Ordered.language L').Term β)
    (body : LFP.RawFormula L Γ ((β × Fin k) ⊕ Fin (r * k))) :
    (withTerms ltF ts body).wellFormed LFP.policy = body.wellFormed LFP.policy := by
  simp only [withTerms, Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed,
    wellFormed_liftNil, wellFormed_termsEq, Bool.true_and]

private theorem checkPolarity_withTerms {Γ : List ℕ} {β : Type} {r : ℕ}
    (ts : Fin r → (Ordered.language L').Term β)
    (body : LFP.RawFormula L Γ ((β × Fin k) ⊕ Fin (r * k)))
    (s : Bool) (mark : Operator.Marking Γ) :
    (withTerms ltF ts body).checkPolarity LFP.policy.variance s mark =
      body.checkPolarity LFP.policy.variance s mark := by
  simp only [withTerms, Operator.Formula.checkPolarity_exs, Operator.Formula.checkPolarity,
    checkPolarity_liftNil, Bool.true_and]

/-- Existentially name two ordered terms and apply a binary `k`-tuple formula `ψ`. -/
@[expose] def withTerms₂ {β : Type} (ts : Fin 2 → (Ordered.language L').Term β)
    (ψ : LFP.Formula L [] (Fin k ⊕ Fin k)) : LFP.RawFormula L [] (β × Fin k) :=
  withTerms ltF ts (app2 ψ.val (fun j => .inr (finProdFinEquiv (0, j)))
    (fun j => .inr (finProdFinEquiv (1, j))))

/-- Pull back a `BoundedFormula` over `Ordered.language L'` into a closed raw `FO(LFP)` formula. -/
@[expose] def onBoundedFormula {α : Type} :
    {n : ℕ} → (Ordered.language L').BoundedFormula α n →
      LFP.RawFormula L [] ((α ⊕ Fin n) × Fin k)
  | _, .falsum => .ofFO ⊥
  | _, .equal s t => withTerms₂ ltF ![s, t] (eqvF ltF)
  | _, .rel (.inl R) ts =>
    withTerms ltF ts ((relF R).val.relabel (fun p => .inr (finProdFinEquiv p)))
  | _, .rel (.inr .le) ts => withTerms₂ ltF ts (leF ltF)
  | _, .rel (.inr .bit) ts => withTerms₂ ltF ts (bitF ltF)
  | _, .imp φ ψ => (onBoundedFormula φ).neg.disj (onBoundedFormula ψ)
  | _, .all φ =>
    alls k ((onBoundedFormula φ).relabel fun p => match p.1 with
      | .inl a => .inl (.inl a, p.2)
      | .inr j => Fin.lastCases (.inr p.2) (fun i => .inl (.inr i, p.2)) j)

private theorem wellFormed_onBoundedFormula {α : Type} :
    ∀ {n : ℕ} (φ : (Ordered.language L').BoundedFormula α n),
      (onBoundedFormula ltF relF φ).wellFormed LFP.policy = true
  | _, .falsum => rfl
  | _, .equal _ _ => by
    simp [onBoundedFormula, withTerms₂, wellFormed_withTerms, app2, (eqvF ltF).property]
  | _, .rel (.inl R) _ => by simp [onBoundedFormula, wellFormed_withTerms, (relF R).property]
  | _, .rel (.inr .le) _ => by
    simp [onBoundedFormula, withTerms₂, wellFormed_withTerms, app2, (leF ltF).property]
  | _, .rel (.inr .bit) _ => by
    simp [onBoundedFormula, withTerms₂, wellFormed_withTerms, app2, (bitF ltF).property]
  | _, .imp φ ψ => by
    simp [onBoundedFormula, Operator.Formula.disj, Operator.Formula.wellFormed,
      wellFormed_onBoundedFormula φ, wellFormed_onBoundedFormula ψ]
  | _, .all φ => by simp [onBoundedFormula, wellFormed_alls, wellFormed_onBoundedFormula φ]

/-- Pull back a scoped `FO(LFP)`/`FO(PFP)` formula over `Ordered.language L'` to `k`-tuples over
`L`, multiplying every relation arity by `k`. -/
@[expose] def onFormula :
    {Γ : List ℕ} → {α : Type} → LFP.RawFormula (Ordered.language L') Γ α →
      LFP.RawFormula L (Γ.map (· * k)) (α × Fin k)
  | Γ, _, .ofFO φ =>
    liftNil (Γ.map (· * k))
      ((onBoundedFormula ltF relF φ).relabel fun p => (Sum.elim id Fin.elim0 p.1, p.2))
  | _, _, .rel r ts =>
    withTerms ltF ts (.rel (r.scale k) (fun i => .var (.inr i)))
  | _, _, .neg φ => .neg (onFormula φ)
  | _, _, .conj φ ψ => .conj (onFormula φ) (onFormula ψ)
  | _, _, .ex φ => Operator.Tuple.exBlock (onFormula φ)
  | _, _, .op _ body ts =>
    withTerms ltF ts (LFP.lfp
      (((onFormula (body 0)).relabel Operator.Tuple.scopeMap).relabel (Sum.map Sum.inl id))
      (fun i => .var (.inr i)))

/-- Quotient-tuple pullback preserves syntactic polarity for `LFP.policy`. -/
theorem checkPolarity_onFormula {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula (Ordered.language L') Γ α) (s : Bool)
    (mark : Operator.Marking (Γ.map (· * k))) :
    (onFormula ltF relF φ).checkPolarity LFP.policy.variance s mark =
      φ.checkPolarity LFP.policy.variance s (fun {_} r => mark (r.scale k)) := by
  induction φ generalizing s with
  | ofFO _ => exact checkPolarity_liftNil _ _ s mark
  | rel _ _ => simp only [onFormula, checkPolarity_withTerms, Operator.Formula.checkPolarity]
  | neg _ ih => exact ih _ _
  | conj _ _ ih₁ ih₂ => simp only [onFormula, Operator.Formula.checkPolarity, ih₁, ih₂]
  | ex _ ih => simp only [onFormula, Operator.Tuple.checkPolarity_exBlock,
      Operator.Formula.checkPolarity, ih]
  | @op Γ' _ r body _ ih =>
    simp only [onFormula, checkPolarity_withTerms, LFP.lfp, Operator.Formula.checkPolarity,
      Operator.Formula.checkPolarity_relabel, ih, Fin.forall_fin_one]
    dsimp only [LFP.policy]
    exact congrArg (fun m : Operator.Marking (r :: Γ') =>
        decide ((body 0).checkPolarity LFP.policy.variance s m = true))
      (funext fun _ => funext fun v => by cases v <;> rfl)

/-- Quotient-tuple pullback preserves `LFP.policy` well-formedness at every nested binder. -/
theorem wellFormed_onFormula {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula (Ordered.language L') Γ α) :
    (onFormula ltF relF φ).wellFormed LFP.policy = φ.wellFormed LFP.policy := by
  induction φ with
  | ofFO _ =>
    simp [onFormula, wellFormed_liftNil, wellFormed_onBoundedFormula, Operator.Formula.wellFormed]
  | rel _ _ => simp only [onFormula, wellFormed_withTerms, Operator.Formula.wellFormed]
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => simp only [onFormula, Operator.Formula.wellFormed, ih₁, ih₂]
  | ex _ ih => simp only [onFormula, Operator.Tuple.wellFormed_exBlock,
      Operator.Formula.wellFormed, ih]
  | @op Γ' _ r body _ ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [onFormula, wellFormed_withTerms, LFP.wellFormed_lfp,
      Operator.Formula.wellFormed_relabel, LFP.Positive, Operator.Formula.checkPolarity_relabel,
      checkPolarity_onFormula, ih, Operator.Formula.wellFormed, decide_eq_true_eq,
      Fin.forall_fin_one, LFP.inner_positive_eq_headMark]
    exact and_congr Iff.rfl (iff_of_eq (congrArg
      (fun m : Operator.Marking (r :: Γ') =>
        (body 0).checkPolarity LFP.policy.variance true m = true)
      (funext fun _ => funext fun v => by cases v <;> rfl)))

/-! #### Semantic preservation under both `LFP.interpretation` and `PFP.interpretation` -/

private theorem realize_termEq {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    {β : Type} (t : (Ordered.language L').Term β) (v : β × Fin k → M) (xs : Fin k → M) :
    letI : Fact (2 ≤ q) := ⟨hq⟩
    (termEq ltF t).Realize LFP.interpretation ScopedEnv.empty (Sum.elim v xs) ↔
      rank xs = t.realize (fun b => rank (fun j => v (b, j))) := by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  rcases t with x | ⟨f | c, _⟩
  · fo_simp [termEq, realize_app2]
    exact (realize_eqvF hr _ _).trans eq_comm
  · exact isEmptyElim f
  · cases c <;> fo_simp [termEq, Fin.ext_iff]
    · exact realize_isZeroF hr xs
    · exact realize_isOneF hr hq xs
    · exact realize_isMaxF hr xs

private theorem realize_termsEq {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    {β : Type} :
    ∀ {r : ℕ} (ts : Fin r → (Ordered.language L').Term β)
      (v : β × Fin k → M) (xs : Fin (r * k) → M),
      letI : Fact (2 ≤ q) := ⟨hq⟩
      (termsEq ltF ts).Realize LFP.interpretation ScopedEnv.empty (Sum.elim v xs) ↔
        ∀ i, rank (Cslib.BitString.block xs i) = (ts i).realize (fun b => rank (fun j => v (b, j)))
  | 0, _, _, _ => by simp [termsEq]
  | r + 1, ts, v, xs => by
    let _ : Fact (2 ≤ q) := ⟨hq⟩
    let xs' : Fin (r * k) → M := fun p =>
      xs (finProdFinEquiv ((finProdFinEquiv.symm p).1.succ, (finProdFinEquiv.symm p).2))
    have h0 : Sum.elim v xs ∘ Sum.map id (fun j => finProdFinEquiv (0, j)) =
        Sum.elim v (Cslib.BitString.block xs 0) := funext fun | .inl _ => rfl | .inr _ => rfl
    have h1 : Sum.elim v xs ∘ Sum.map id (fun p => finProdFinEquiv
        ((finProdFinEquiv.symm p).1.succ, (finProdFinEquiv.symm p).2)) =
        Sum.elim v xs' := funext fun | .inl _ => rfl | .inr _ => rfl
    have hblk (i : Fin r) : Cslib.BitString.block xs' i = Cslib.BitString.block xs i.succ :=
      funext fun j => by simp only [Cslib.BitString.block, xs', Equiv.symm_apply_apply]
    fo_simp [termsEq, h0, h1, realize_termEq ltF hq hr, realize_termsEq hq hr, hblk,
      Fin.forall_fin_succ]

private theorem blockMap_surjective {α β : Type*} {r : ℕ} {f : (Fin k → α) → β}
    (hf : Function.Surjective f) :
    Function.Surjective
      (fun xs : Fin (r * k) → α => fun i : Fin r => f (Cslib.BitString.block xs i)) := by
  intro ys
  choose g hg using fun i => hf (ys i)
  refine ⟨fun p => g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2, funext fun i => ?_⟩
  exact (congrArg f (funext fun j => by
    simp only [Cslib.BitString.block, Equiv.symm_apply_apply])).trans (hg i)

private theorem realize_withTerms {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    {I : Operator.Interpretation LFP.shape M}
    (hI : ∀ {γ : Type} (φ : LFP.RawFormula L [] γ) (_ : φ.wellFormed LFP.policy = true)
      (w : γ → M), φ.Realize I ScopedEnv.empty w ↔
        φ.Realize LFP.interpretation ScopedEnv.empty w)
    {Γ : List ℕ} {β : Type} {r : ℕ}
    (ts : Fin r → (Ordered.language L').Term β)
    (body : LFP.RawFormula L Γ ((β × Fin k) ⊕ Fin (r * k)))
    (ρ : Operator.RelEnv Γ M) (v : β × Fin k → M)
    (P : (Fin r → Fin q) → Prop)
    (hbody : ∀ xs : Fin (r * k) → M,
      body.Realize I ρ (Sum.elim v xs) ↔ P (fun i => rank (Cslib.BitString.block xs i))) :
    letI : Fact (2 ≤ q) := ⟨hq⟩
    (withTerms ltF ts body).Realize I ρ v ↔
      P (fun i => (ts i).realize (fun b => rank (fun j => v (b, j)))) := by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  fo_simp [withTerms, realize_liftNil, hI _ (wellFormed_termsEq ltF ts),
    realize_termsEq ltF hq hr, hbody, ← funext_iff]
  rw [← (blockMap_surjective (k := k) hr.surj).exists
    (p := fun ys => ys = (fun i => (ts i).realize (fun b => rank (fun j => v (b, j)))) ∧ P ys)]
  simp only [exists_eq_left]

private theorem rank_sumElim {q : ℕ} {M : Type} {rank : (Fin k → M) → Fin q}
    {α : Type} {n : ℕ} (v : (α ⊕ Fin n) × Fin k → M) :
    (fun b => rank (fun j => v (b, j))) =
      Sum.elim (fun a => rank (fun j => v (.inl a, j)))
        (fun i => rank (fun j => v (.inr i, j))) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

private theorem realize_withTerms₂ {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    {α : Type} {n : ℕ} (ts : Fin 2 → (Ordered.language L').Term (α ⊕ Fin n))
    (ψ : LFP.Formula L [] (Fin k ⊕ Fin k)) (Q : Fin q → Fin q → Prop)
    (hψ : ∀ u w : Fin k → M, ψ.Realize ScopedEnv.empty (Sum.elim u w) ↔ Q (rank u) (rank w))
    (v : (α ⊕ Fin n) × Fin k → M) :
    letI : Fact (2 ≤ q) := ⟨hq⟩
    (withTerms₂ ltF ts ψ).Realize LFP.interpretation ScopedEnv.empty v ↔
      let vt := Sum.elim (fun a => rank (fun j => v (.inl a, j)))
        (fun i => rank (fun j => v (.inr i, j)))
      Q ((ts 0).realize vt) ((ts 1).realize vt) := by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  simpa only [withTerms₂, rank_sumElim] using realize_withTerms ltF hq hr (fun _ _ _ => Iff.rfl) ts
    (app2 ψ.val (fun j => .inr (finProdFinEquiv (0, j))) (fun j => .inr (finProdFinEquiv (1, j))))
    ScopedEnv.empty v (fun ys => Q (ys 0) (ys 1)) fun xs =>
      (realize_app2 LFP.interpretation ψ.val _ _ ScopedEnv.empty _).trans
        (hψ (Cslib.BitString.block xs 0) (Cslib.BitString.block xs 1))

private theorem realize_onBoundedFormula {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    (hrel : ∀ {r} (R : L'.Relations r) (v : Fin r × Fin k → M),
      (relF R).Realize ScopedEnv.empty v ↔
        Structure.RelMap R (fun i => rank (fun j => v (i, j))))
    {α : Type} :
    ∀ {n : ℕ} (φ : (Ordered.language L').BoundedFormula α n)
      (v : (α ⊕ Fin n) × Fin k → M),
      letI : Fact (2 ≤ q) := ⟨hq⟩
      (onBoundedFormula ltF relF φ).Realize LFP.interpretation ScopedEnv.empty v ↔
        φ.Realize (fun a => rank (fun j => v (.inl a, j)))
          (fun i => rank (fun j => v (.inr i, j))) := by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  intro n φ
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t => exact realize_withTerms₂ ltF hq hr ![s, t] (eqvF ltF) Eq (realize_eqvF hr)
  | rel R ts =>
    cases R with
    | inl R =>
      intro v
      change _ ↔ Structure.RelMap R _
      simpa only [onBoundedFormula, rank_sumElim] using
        realize_withTerms ltF hq hr (fun _ _ _ => Iff.rfl) ts
          ((relF R).val.relabel (fun p => .inr (finProdFinEquiv p)))
          ScopedEnv.empty v (Structure.RelMap R) fun xs => by
            rw [Operator.Formula.realize_relabel]
            exact hrel R (fun p => xs (finProdFinEquiv p))
    | inr R =>
      cases R with
      | le => exact realize_withTerms₂ ltF hq hr ts (leF ltF) (· ≤ ·) (realize_leF hr)
      | bit =>
        exact realize_withTerms₂ ltF hq hr ts (bitF ltF) (fun x y => x.val.testBit y.val = true)
          (realize_bitF hr)
  | imp φ ψ ih₁ ih₂ =>
    intro v
    fo_simp [onBoundedFormula, ih₁, ih₂, or_iff_not_imp_left]
  | @all n φ ih =>
    intro v
    have hsnoc (xs : Fin k → M) :
        (fun i : Fin (n + 1) => rank (fun j => (Sum.elim v xs)
          (Fin.lastCases (.inr j) (fun l => .inl (.inr l, j)) i))) =
        Fin.snoc (fun l => rank (fun j => v (.inr l, j))) (rank xs) :=
      funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
    fo_simp [onBoundedFormula, realize_alls, ih, hsnoc]
    exact (hr.surj.forall (p := fun a =>
      φ.Realize (fun x => rank (fun j => v (.inl x, j)))
        (Fin.snoc (fun l => rank (fun j => v (.inr l, j))) a))).symm

private theorem pfpVal_preimage_eq {α β : Type*} {p : α → β} (hp : Function.Surjective p)
    (F : Set α → Set α) (G : Set β → Set β)
    (h : ∀ R, F (p ⁻¹' R) = p ⁻¹' (G R)) : PFP.pfpVal F = p ⁻¹' (PFP.pfpVal G) := by
  have hiter (m : ℕ) : F^[m] ∅ = p ⁻¹' (G^[m] ∅) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]
  ext x
  simp only [PFP.pfpVal, Set.mem_preimage, Set.mem_ofPred_eq, hiter,
    (Set.preimage_injective.mpr hp).eq_iff]

private theorem realize_exBlock_surj {q : ℕ} {M : Type} [L.Structure M]
    {rank : (Fin k → M) → Fin q} (hsurj : Function.Surjective rank)
    (I : Operator.Interpretation LFP.shape M) {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula L Γ (Option α × Fin k)) (ρ : Operator.RelEnv Γ M) (v : α × Fin k → M)
    (P : (Option α → Fin q) → Prop)
    (hφ : ∀ w : Option α × Fin k → M,
      φ.Realize I ρ w ↔ P (fun a => rank (fun j => w (a, j)))) :
    (Operator.Tuple.exBlock φ).Realize I ρ v ↔
      ∃ x : Fin q, P (Option.elim · x fun a => rank (fun j => v (a, j))) := by
  have hopt (xs : Fin k → M) :
      (fun a : Option α => rank fun j => (Sum.elim v xs ∘ fun p : Option α × Fin k =>
        match p.1 with | none => .inr p.2 | some a => .inl (a, p.2)) (a, j)) =
      (Option.elim · (rank xs) fun a => rank fun j => v (a, j)) :=
    funext fun | none => rfl | some _ => rfl
  simp only [Operator.Tuple.exBlock, Operator.Formula.realize_exs,
    Operator.Formula.realize_relabel, hφ]
  exact (exists_congr fun xs => iff_of_eq (congrArg P (hopt xs))).trans
    (hsurj.exists (p := fun x => P (Option.elim · x fun a => rank fun j => v (a, j)))).symm

/-- Exact semantic preservation of `onFormula` for arbitrary (possibly non-monotone) `FO(PFP)`
formulas on finite structures. -/
theorem realize_onFormula_pfp {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M] [Finite M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    (hrel : ∀ {r} (R : L'.Relations r) (v : Fin r × Fin k → M),
      (relF R).Realize ScopedEnv.empty v ↔
        Structure.RelMap R (fun i => rank (fun j => v (i, j))))
    {Γ : List ℕ} {α : Type} (φ : PFP.Formula (Ordered.language L') Γ α) :
    ∀ (ρs : Operator.RelEnv (Γ.map (· * k)) M) (ρt : Operator.RelEnv Γ (Fin q)),
      (∀ {r} (b : Operator.RelVar Γ r) xs,
        xs ∈ ρs (b.scale k) ↔ (fun i => rank (Cslib.BitString.block xs i)) ∈ ρt b) →
      ∀ v : α × Fin k → M,
        letI : Fact (2 ≤ q) := ⟨hq⟩
        (onFormula ltF relF φ).Realize PFP.interpretation ρs v ↔
          φ.Realize PFP.interpretation ρt (fun a => rank (fun j => v (a, j))) := by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  have hI : ∀ {γ : Type} (ψ : LFP.RawFormula L [] γ) (_ : ψ.wellFormed LFP.policy = true)
      (w : γ → M), ψ.Realize PFP.interpretation ScopedEnv.empty w ↔
        ψ.Realize LFP.interpretation ScopedEnv.empty w :=
    fun ψ hwf w => (PFP.realize_lfp_eq_pfp ψ hwf ScopedEnv.empty w).symm
  induction φ with
  | ofFO ψ =>
    intro ρs _ _ v
    fo_simp [onFormula, realize_liftNil, hI _ (wellFormed_onBoundedFormula ltF relF ψ),
      realize_onBoundedFormula ltF relF hq hr hrel]
    exact iff_of_eq (congrArg (BoundedFormula.Realize ψ _) (Subsingleton.elim _ _))
  | rel b ts =>
    exact fun ρs ρt hρ v => realize_withTerms ltF hq hr hI ts
      (.rel (b.scale k) (fun i => .var (.inr i))) ρs v (· ∈ ρt b) (hρ b)
  | neg _ ih => exact fun ρs ρt hρ v => not_congr (ih ρs ρt hρ v)
  | conj _ _ ih₁ ih₂ => exact fun ρs ρt hρ v => and_congr (ih₁ ρs ρt hρ v) (ih₂ ρs ρt hρ v)
  | ex _ ih =>
    exact fun ρs ρt hρ v => realize_exBlock_surj hr.surj PFP.interpretation _ ρs v _ (ih ρs ρt hρ)
  | @op Γ' α' r body ts ih =>
    intro ρs ρt hρ v
    let p : (Fin (r * k) → M) → (Fin r → Fin q) := fun xs i => rank (Cslib.BitString.block xs i)
    let vt : α' → Fin q := fun a => rank (fun j => v (a, j))
    let b : PFP.Formula L ((r * k) :: Γ'.map (· * k))
        (((α' × Fin k) ⊕ Fin (r * k)) ⊕ Fin (r * k)) :=
      ((onFormula ltF relF (body 0)).relabel Operator.Tuple.scopeMap).relabel (Sum.map Sum.inl id)
    change (withTerms ltF ts (PFP.pfp b (fun i => .var (.inr i)))).Realize
      PFP.interpretation ρs v ↔ (PFP.pfp (body 0) ts).Realize PFP.interpretation ρt vt
    rw [PFP.realize_pfp]
    exact realize_withTerms ltF hq hr hI ts
      (PFP.pfp b (fun i => .var (.inr i))) ρs v (· ∈ PFP.pfpVal (PFP.step (body 0) ρt vt))
      fun xs => by
        rw [PFP.realize_pfp]
        exact Set.ext_iff.mp (pfpVal_preimage_eq (blockMap_surjective (k := k) hr.surj)
          (PFP.step b ρs (Sum.elim v xs)) (PFP.step (body 0) ρt vt)
          fun R => Set.ext fun ys => by
            fo_simp [PFP.step, b]
            rw [ih 0 (ScopedEnv.cons (p ⁻¹' R) ρs) (ScopedEnv.cons R ρt)
              fun {_} c zs => by cases c with | here => rfl | there c => exact hρ c zs]
            exact iff_of_eq (congrArg _ (funext fun | .inl _ => rfl | .inr _ => rfl))) xs

/-- Exact semantic preservation of `onFormula` for checked `FO(LFP)` formulas on finite
structures. -/
theorem realize_onFormula_lfp {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M] [Finite M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    (hrel : ∀ {r} (R : L'.Relations r) (v : Fin r × Fin k → M),
      (relF R).Realize ScopedEnv.empty v ↔
        Structure.RelMap R (fun i => rank (fun j => v (i, j))))
    {Γ : List ℕ} {α : Type} (φ : LFP.RawFormula (Ordered.language L') Γ α)
    (hwf : φ.wellFormed LFP.policy = true) :
    ∀ (ρs : Operator.RelEnv (Γ.map (· * k)) M) (ρt : Operator.RelEnv Γ (Fin q)),
      (∀ {r} (b : Operator.RelVar Γ r) xs,
        xs ∈ ρs (b.scale k) ↔ (fun i => rank (Cslib.BitString.block xs i)) ∈ ρt b) →
      ∀ v : α × Fin k → M,
        letI : Fact (2 ≤ q) := ⟨hq⟩
        (onFormula ltF relF φ).Realize LFP.interpretation ρs v ↔
          φ.Realize LFP.interpretation ρt (fun a => rank (fun j => v (a, j))) :=
  fun ρs ρt hρ v => by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  rw [PFP.realize_lfp_eq_pfp _ ((wellFormed_onFormula ltF relF φ).trans hwf),
    PFP.realize_lfp_eq_pfp _ hwf]
  exact realize_onFormula_pfp ltF relF hq hr hrel φ ρs ρt hρ v

/-- Checked `FO(LFP)` sentence pullback along a quotient-tuple interpretation. -/
@[expose] def onLFPSentence (φ : LFP.Formula (Ordered.language L') [] Empty) :
    LFP.Formula L [] Empty :=
  ⟨(onFormula ltF relF φ.val).relabel Prod.fst, by
    rw [Operator.Formula.wellFormed_relabel, wellFormed_onFormula]
    exact φ.property⟩

/-- `FO(PFP)` sentence pullback along a quotient-tuple interpretation. -/
@[expose] def onPFPSentence (φ : PFP.Formula (Ordered.language L') [] Empty) :
    PFP.Formula L [] Empty :=
  (onFormula ltF relF φ).relabel Prod.fst

/-- The underlying raw formula of `onLFPSentence` coincides with `onPFPSentence`. -/
@[simp] theorem onLFPSentence_val (φ : LFP.Formula (Ordered.language L') [] Empty) :
    (onLFPSentence ltF relF φ).val = onPFPSentence ltF relF φ.val :=
  rfl

/-- Exact truth preservation for `onPFPSentence` on finite structures. -/
theorem realize_onPFPSentence {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M] [Finite M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    (hrel : ∀ {r} (R : L'.Relations r) (v : Fin r × Fin k → M),
      (relF R).Realize ScopedEnv.empty v ↔
        Structure.RelMap R (fun i => rank (fun j => v (i, j))))
    (φ : PFP.Formula (Ordered.language L') [] Empty) :
    letI : Fact (2 ≤ q) := ⟨hq⟩
    (onPFPSentence ltF relF φ).Realize (M := M) PFP.interpretation ScopedEnv.empty
        Empty.elim ↔
      φ.Realize (M := Fin q) PFP.interpretation ScopedEnv.empty Empty.elim := by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  rw [onPFPSentence, Operator.Formula.realize_relabel,
    realize_onFormula_pfp (M := M) ltF relF hq hr hrel φ
      ScopedEnv.empty ScopedEnv.empty (fun {_} r => nomatch r)]
  exact iff_of_eq (congrArg (φ.Realize (M := Fin q) PFP.interpretation ScopedEnv.empty)
    (Subsingleton.elim _ _))

/-- Exact truth preservation for `onLFPSentence` on finite structures. -/
theorem realize_onLFPSentence {q : ℕ} (hq : 2 ≤ q) {M : Type} [L.Structure M] [Finite M]
    [L'.Structure (Fin q)] {rank : (Fin k → M) → Fin q} (hr : RankSpec ltF rank)
    (hrel : ∀ {r} (R : L'.Relations r) (v : Fin r × Fin k → M),
      (relF R).Realize ScopedEnv.empty v ↔
        Structure.RelMap R (fun i => rank (fun j => v (i, j))))
    (φ : LFP.Formula (Ordered.language L') [] Empty) :
    letI : Fact (2 ≤ q) := ⟨hq⟩
    (onLFPSentence ltF relF φ).Realize (M := M) ScopedEnv.empty Empty.elim ↔
      φ.Realize (M := Fin q) ScopedEnv.empty Empty.elim := by
  let _ : Fact (2 ≤ q) := ⟨hq⟩
  rw [LFP.Formula.Realize, PFP.realize_lfp_eq_pfp _ (onLFPSentence ltF relF φ).property,
    onLFPSentence_val, LFP.Formula.Realize, PFP.realize_lfp_eq_pfp _ φ.property]
  exact realize_onPFPSentence ltF relF hq hr hrel φ.val

end Translate

end Cslib.Logic.FO.Unordered.Pullback
