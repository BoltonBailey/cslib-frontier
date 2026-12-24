/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval

/-!
# Monotone Span Programs for Monotone Threshold Formulas

This module constructs a recursive Shamir/Vandermonde monotone-span-program compiler
(`ThresholdFormula.toMonotoneSpanProgram`) as an intermediate step toward [BonehShoup2023],
Theorem 22.16 (Section 22.5.2.4, pp. 982–983; tracked in #5684). Given a valid monotone
threshold formula `φ` over `Party` (whose leaves are labeled by parties `p : Party` and whose
internal gates `threshold k args` satisfy `1 ≤ k ≤ args.length`, generalizing `n`-ary AND
`k = args.length` and `n`-ary OR `k = 1`) and a field `F` admitting enough distinct nonzero
evaluation points (`φ.maxFanin < Fintype.card F` when `F` is finite, any `F` when `Infinite F`,
or an explicit injective nonzero map `pts : Fin n → F` with `φ.maxFanin ≤ n`), it builds a
monotone span program `P : MonotoneSpanProgram F Party` such that:

* each party `p` holds `P.rowDim p = φ.leafCountOf p` rows, so the total row count equals
  `φ.leafCount` (`∑ p, P.rowDim p = φ.leafCount` when `[Fintype Party]`);
* the auxiliary randomness dimension satisfies `P.tailDim + 1 ≤ φ.leafCount`;
* `P.Accepts S ↔ φ.eval S = true` for every coalition `S : Finset Party`
  (`P.accessStructure = φ.accessStructure`).

## Scope

* `[BonehShoup2023]`, Theorem 22.16 (Section 22.5.2.4, pp. 982–983) is stated for monotone
  formulas with `N` inputs over a finite prime field `ℤ_q` with `q > |φ|`, yielding an MSP and
  derived LSSS with share dimension `|φ|_i`. Here `[Field F]` and `[Fintype Party]` generalize
  `ℤ_q` and `{1, ..., N}`, `φ.maxFanin < Fintype.card F` strictly weakens `q > |φ|` (since
  `φ.maxFanin ≤ φ.leafCount` for valid `φ`), and `exists_monotoneSpanProgram_of_infinite` is an
  infinite-field extension beyond the finite-field theorem.
* This module is an intermediate compilation step toward Theorem 22.16 rather than a
  registered endpoint, leaving #5684 open. Combining `exists_monotoneSpanProgram_of_lt_card`
  with `linearUniformAccessScheme`
  (`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`) yields an
  information-theoretic LSSS using `Classical.choose` reconstruction without computational
  efficiency certificates (#5293).
* The gate-validity condition `ThresholdFormula.IsValid` (`1 ≤ k ≤ args.length` at every gate) is
  necessary for exact `MonotoneSpanProgram` realization: `k = 0` accepts `∅`, whereas every
  `MonotoneSpanProgram` rejects `∅` (`MonotoneSpanProgram.not_accepts_empty`), and `k > args.length`
  represents a constant-false gate whose row count in an empty program would be `0 ≠ leafCount`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula`: inductive monotone threshold formulas.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.IsValid`: validity (`1 ≤ k ≤ args.length`
  at every threshold gate).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.leafCount`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.leafCountOf`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.maxFanin`: leaf counts and maximum gate
  fan-in.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.eval`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accessStructure`: Boolean evaluation and
  monotone access structure.
* `Cslib.Circuits.MonotoneSpanProgram.ofParty`,
  `Cslib.Circuits.MonotoneSpanProgram.thresholdCompose`: single-party and `k`-of-`m` threshold MSP
  combinators.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toMonotoneSpanProgram`: recursive
  Vandermonde/Shamir row-substitution compiler.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.accepts_ofParty_iff`,
  `Cslib.Circuits.MonotoneSpanProgram.accepts_thresholdCompose_iff`: acceptance semantics of the
  leaf and `k`-of-`m` threshold MSP combinators.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.sum_leafCountOf`: sum of per-party leaf
  counts equals `φ.leafCount`.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.eval_mono`: monotonicity of formula
  evaluation.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.rowDim_toMonotoneSpanProgram`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.sum_rowDim_toMonotoneSpanProgram`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.tailDim_toMonotoneSpanProgram_add_one_le`:
  exact per-party row count, total row count `φ.leafCount`, and column bound.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accepts_toMonotoneSpanProgram_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accessStructure_toMonotoneSpanProgram`:
  exact acceptance and access-structure equivalence (`P.accessStructure = φ.accessStructure`).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.exists_monotoneSpanProgram_of_lt_card`:
  finite-field MSP realization step toward [BonehShoup2023], Theorem 22.16 (tracked in #5684).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.exists_monotoneSpanProgram_of_infinite`:
  infinite-field MSP extension beyond [BonehShoup2023], Theorem 22.16.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5.2.4, Theorem 22.16 (pp. 982–983) and Construction 22.2 (pp. 979–980).
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

open Cslib.Crypto.Protocols.SecretSharing

section Combinators

/-- Single-party monotone span program accepting coalitions containing `p`
(leaf base case toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16, pp. 982–983).
Party `p` holds the single `1 × 1` matrix `!![1]`, and every other party holds `0` rows. -/
@[expose] def ofParty (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p : Party) :
    MonotoneSpanProgram F Party where
  tailDim := 0
  rowDim q := if q = p then 1 else 0
  matrix _ _ _ := 1

@[simp]
theorem ofParty_rowDim (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p q : Party) :
    (ofParty F p).rowDim q = if q = p then 1 else 0 :=
  rfl

/-- `ofParty F p` accepts a coalition `S` iff `p ∈ S`. -/
theorem accepts_ofParty_iff {F Party : Type*} [Field F] [DecidableEq Party]
    (p : Party) (S : Finset Party) :
    (ofParty F p).Accepts S ↔ p ∈ S := by
  refine ⟨fun hacc => by_contra fun hp =>
    (ofParty F p).not_accepts_of_exists_nullVector (fun _ => 1) rfl
      (fun q hq => funext fun r =>
        absurd r.isLt (by simp [ofParty, show q ≠ p by grind])) hacc,
    fun hp => (accepts_iff_exists_vecMul _ _).mpr ⟨fun _ _ => 1, funext fun c => ?_⟩⟩
  fin_cases c
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single_of_mem ⟨p, hp⟩ (Finset.mem_univ _)]
  · simp only [show ∀ r c, (ofParty F p).matrix p r c = 1 from fun _ _ => rfl,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [ofParty]
  · exact fun q _ hne => Finset.sum_eq_zero fun r _ =>
      absurd r.isLt (by simp [ofParty, Subtype.coe_ne_coe.mpr hne])

/-- `k`-out-of-`m` Shamir/Vandermonde row-substitution combinator on monotone span programs
(inductive gate step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16, pp. 982–983).
Given evaluation points `pts : Fin m → F` and child programs `sub`, each row `(a, b)` of
`sub i` is expanded to `(a, a * pts i, …, a * pts i ^ (k - 1), 0, …, b, …, 0)` with `b` placed
in child `i`'s disjoint auxiliary block. -/
@[expose] def thresholdCompose {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    MonotoneSpanProgram F Party where
  tailDim := (k - 1) + ∑ i : Fin m, (sub i).tailDim
  rowDim p := ∑ i : Fin m, (sub i).rowDim p
  matrix p r c :=
    (fun pr : (i : Fin m) × Fin ((sub i).rowDim p) =>
      match c with
      | ⟨0, _⟩ => (sub pr.fst).matrix p pr.snd 0
      | ⟨ct + 1, hct⟩ =>
        match finSumFinEquiv.symm ⟨ct, Nat.lt_of_succ_lt_succ hct⟩ with
        | Sum.inl j => (sub pr.fst).matrix p pr.snd 0 * pts pr.fst ^ (j.val + 1)
        | Sum.inr cs =>
          (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
            if h : pc.fst = pr.fst then
              (sub pr.fst).matrix p pr.snd
                (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
            else 0) (finSigmaFinEquiv.symm cs))
      (finSigmaFinEquiv.symm r)

@[simp]
theorem thresholdCompose_tailDim {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    (thresholdCompose k pts sub).tailDim = (k - 1) + ∑ i : Fin m, (sub i).tailDim :=
  rfl

@[simp]
theorem thresholdCompose_rowDim {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) (p : Party) :
    (thresholdCompose k pts sub).rowDim p = ∑ i : Fin m, (sub i).rowDim p :=
  rfl

/-- Row-index equivalence identifying `(i : Fin m) × Fin ((sub i).rowDim p)` with
`Fin ((thresholdCompose k pts sub).rowDim p)`. -/
@[expose] def composeRowEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) (p : Party) :
    ((i : Fin m) × Fin ((sub i).rowDim p)) ≃ Fin ((thresholdCompose k pts sub).rowDim p) :=
  finSigmaFinEquiv

/-- Tail-column equivalence identifying `Fin (k - 1) ⊕ ((i : Fin m) × Fin ((sub i).tailDim))`
with `Fin (thresholdCompose k pts sub).tailDim`. -/
@[expose] def composeTailEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    (Fin (k - 1) ⊕ ((i : Fin m) × Fin ((sub i).tailDim))) ≃
      Fin (thresholdCompose k pts sub).tailDim :=
  (Equiv.sumCongr (Equiv.refl (Fin (k - 1))) finSigmaFinEquiv).trans finSumFinEquiv

private theorem thresholdCompose_matrix_apply {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p))
    (c : Fin (((k - 1) + ∑ x : Fin m, (sub x).tailDim) + 1)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩) c =
      match c with
      | ⟨0, _⟩ => (sub i).matrix p ri 0
      | ⟨ct + 1, hct⟩ =>
        match finSumFinEquiv.symm ⟨ct, Nat.lt_of_succ_lt_succ hct⟩ with
        | Sum.inl j => (sub i).matrix p ri 0 * pts i ^ (j.val + 1)
        | Sum.inr cs =>
          (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
            if h : pc.fst = i then
              (sub i).matrix p ri
                (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
            else 0) (finSigmaFinEquiv.symm cs) := by
  have h := Equiv.symm_apply_apply (composeRowEquiv k pts sub p) ⟨i, ri⟩
  dsimp only [thresholdCompose, composeRowEquiv] at h ⊢
  generalize finSigmaFinEquiv.symm
    (finSigmaFinEquiv (⟨i, ri⟩ : (x : Fin m) × Fin ((sub x).rowDim p))) = pr at h ⊢
  subst h
  rfl

/-- Column-`0` matrix entry of `thresholdCompose` on child `i`'s `ri`-th row. -/
theorem thresholdCompose_matrix_zero {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩) 0 =
      (sub i).matrix p ri 0 :=
  thresholdCompose_matrix_apply k pts sub p i ri 0

/-- Vandermonde polynomial column entry `Sum.inl j` of `thresholdCompose` on child `i`'s
`ri`-th row. -/
theorem thresholdCompose_matrix_succ_inl {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p)) (j : Fin (k - 1)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩)
        (Fin.succ (composeTailEquiv k pts sub (Sum.inl j))) =
      (sub i).matrix p ri 0 * pts i ^ (j.val + 1) :=
  (thresholdCompose_matrix_apply k pts sub p i ri
    (Fin.succ (finSumFinEquiv (Sum.inl j)))).trans <| by
    dsimp only [Fin.succ]
    rw [Equiv.symm_apply_apply]

/-- Disjoint child tail column entry `Sum.inr ⟨i', ci'⟩` of `thresholdCompose` on child `i`'s
`ri`-th row. -/
theorem thresholdCompose_matrix_succ_inr {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p))
    (i' : Fin m) (ci' : Fin ((sub i').tailDim)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩)
        (Fin.succ (composeTailEquiv k pts sub (Sum.inr ⟨i', ci'⟩))) =
      if h : i' = i then
        (sub i).matrix p ri
          (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) ci'))
      else 0 :=
  (thresholdCompose_matrix_apply k pts sub p i ri
    (Fin.succ (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨i', ci'⟩))))).trans <| by
    dsimp only [Fin.succ]
    rw [Equiv.symm_apply_apply]
    dsimp only []
    rw [Equiv.symm_apply_apply]

private def packComposeVec {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F) :
    Fin ((thresholdCompose k pts sub).tailDim + 1) → F :=
  Fin.cases s₀ (fun ct =>
    match (composeTailEquiv k pts sub).symm ct with
    | Sum.inl j => g j
    | Sum.inr pc => t pc.fst pc.snd)

private theorem thresholdCompose_mulVec_packComposeVec {F Party : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin params.threshold → F)
    (t : (i : Fin m) → Fin ((sub i).tailDim) → F) (p : Party) (i : Fin m)
    (ri : Fin ((sub i).rowDim p)) :
    ((thresholdCompose (params.threshold + 1) params.point sub).matrix p *ᵥ
        packComposeVec (params.threshold + 1) params.point sub s₀ g t)
        (composeRowEquiv (params.threshold + 1) params.point sub p ⟨i, ri⟩) =
      ((sub i).matrix p *ᵥ Fin.cons (Shamir.share params g s₀ i) (t i)) ri := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, thresholdCompose_matrix_zero,
    ← Equiv.sum_comp (composeTailEquiv (params.threshold + 1) params.point sub),
    Fintype.sum_sum_type, Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hne =>
      Finset.sum_eq_zero fun ci' _ => by
        rw [thresholdCompose_matrix_succ_inr, dite_eq_right hne, zero_mul]]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    thresholdCompose_matrix_succ_inl, thresholdCompose_matrix_succ_inr, ↓reduceDIte,
    Fin.cast_refl, id_eq, packComposeVec, Fin.cases_zero, Fin.cases_succ, Equiv.symm_apply_apply,
    Shamir.share, Shamir.Polynomial.sharingPolynomial_eval, Shamir.Polynomial.eval_tailPolynomial,
    pow_succ', mul_add, Finset.mul_sum, ← add_assoc]
  exact congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring))

private theorem sum_vecMul_thresholdCompose {F Party : Type*} [Field F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (S : Finset Party) (u : (i : Fin m) → (p : S) → Fin ((sub i).rowDim p.val) → F) :
    (∑ p : S,
        (fun r =>
          u ((composeRowEquiv k pts sub p.val).symm r).fst p
            ((composeRowEquiv k pts sub p.val).symm r).snd) ᵥ*
          (thresholdCompose k pts sub).matrix p.val) =
      fun c =>
        Fin.cases
          (∑ i : Fin m, (∑ p : S, u i p ᵥ* (sub i).matrix p.val) 0)
          (fun ct =>
            match (composeTailEquiv k pts sub).symm ct with
            | Sum.inl j => ∑ i : Fin m, (∑ p : S, u i p ᵥ* (sub i).matrix p.val) 0 *
                pts i ^ (j.val + 1)
            | Sum.inr pc =>
              (∑ p : S, u pc.fst p ᵥ* (sub pc.fst).matrix p.val) pc.snd.succ)
          c := by
  ext c
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  trans ∑ i : Fin m, ∑ p : S, ∑ r : Fin ((sub i).rowDim p.val),
      u i p r * (thresholdCompose k pts sub).matrix p.val
        (composeRowEquiv k pts sub p.val ⟨i, r⟩) c
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp (composeRowEquiv k pts sub p.val), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Equiv.symm_apply_apply]
  cases c using Fin.cases with
  | zero => simp only [thresholdCompose_matrix_zero, Fin.cases_zero]
  | succ ct =>
    obtain ⟨j | ⟨i', ci'⟩, rfl⟩ := (composeTailEquiv k pts sub).surjective ct
    · simp only [Fin.cases_succ, Equiv.symm_apply_apply, thresholdCompose_matrix_succ_inl]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    · simp only [Fin.cases_succ, Equiv.symm_apply_apply, thresholdCompose_matrix_succ_inr]
      rw [Finset.sum_eq_single_of_mem i' (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]]
      simp

private theorem sum_lagrange_basis_eval_zero_mul_pow {F : Type*} [Field F] {m : ℕ}
    {pts : Fin m → F} (hpts : Function.Injective pts) {K : Finset (Fin m)}
    {d : ℕ} (hd : d < K.card) :
    ∑ i ∈ K, (Lagrange.basis K pts i).eval 0 * pts i ^ d = (0 : F) ^ d := by
  have hdeg : (Polynomial.X ^ d : Polynomial F).degree < K.card :=
    (Polynomial.degree_X_pow_le d).trans_lt (by exact_mod_cast hd)
  simpa using (Lagrange.eval_eq_sum_eval_basis_mul_eval hpts.injOn hdeg 0).symm

/-- Exact acceptance characterization of `thresholdCompose` when `1 ≤ k ≤ m` and `pts` are
distinct and nonzero: `thresholdCompose k pts sub` accepts `S` iff at least `k` child programs
`sub i` accept `S`. -/
theorem accepts_thresholdCompose_iff {F Party : Type*} [Field F] {m : ℕ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {pts : Fin m → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (sub : Fin m → MonotoneSpanProgram F Party) (S : Finset Party) :
    open Classical in
    (thresholdCompose k pts sub).Accepts S ↔
      k ≤ (Finset.univ.filter fun i : Fin m => (sub i).Accepts S).card := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  refine ⟨fun hacc => by_contra fun hlt => ?_, fun hcard => ?_⟩
  · let accSet := Finset.univ.filter fun i : Fin m => (sub i).Accepts S
    have hle : accSet.card ≤ t := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    let params : Shamir.Params F (Fin m) := ⟨t, by simpa using hkm, pts, hpts_inj, hpts_nz⟩
    let g := Shamir.interpCoeffs params accSet hle 1 0
    let tVec (i : Fin m) : Fin ((sub i).tailDim) → F :=
      if hi : (sub i).Accepts S then 0
      else Shamir.share params g 1 i •
        Fin.tail (Classical.choose ((sub i).exists_nullVector_of_not_accepts hi))
    refine not_accepts_of_exists_nullVector _ (packComposeVec (t + 1) pts sub 1 g tVec) rfl
      (fun p hp => funext fun r => ?_) hacc
    obtain ⟨⟨i, ri⟩, rfl⟩ := (composeRowEquiv (t + 1) pts sub p).surjective r
    rw [thresholdCompose_mulVec_packComposeVec params sub 1 g tVec p i ri]
    by_cases hi : (sub i).Accepts S
    · rw [show Fin.cons (α := fun _ => F) (Shamir.share params g 1 i) (tVec i) = 0 from
          funext <| Fin.cases (Shamir.share_interpCoeffs params accSet hle 1 0
            ⟨i, by simp [accSet, hi]⟩) fun _ => by simp [tVec, hi],
        Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply]
    · obtain ⟨hv0, hvnull⟩ := Classical.choose_spec ((sub i).exists_nullVector_of_not_accepts hi)
      rw [show Fin.cons (α := fun _ => F) (Shamir.share params g 1 i) (tVec i) =
            Shamir.share params g 1 i •
              Classical.choose ((sub i).exists_nullVector_of_not_accepts hi) from
          funext <| Fin.cases (by simp [hv0]) fun _ => by simp [tVec, hi, Fin.tail],
        Matrix.mulVec_smul, hvnull p hp, smul_zero, Pi.zero_apply, Pi.zero_apply]
  · obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcard
    let hmem (i : Fin m) (hi : i ∈ K) :=
      ((sub i).accepts_iff_exists_vecMul S).mp (Finset.mem_filter.mp (hKsub hi)).2
    let w (i : Fin m) (p : S) : Fin ((sub i).rowDim p.val) → F :=
      if hi : i ∈ K then (Lagrange.basis K pts i).eval 0 • Classical.choose (hmem i hi) p else 0
    have hrow (i : Fin m) : (∑ p : S, w i p ᵥ* (sub i).matrix p.val) =
        if i ∈ K then (Lagrange.basis K pts i).eval 0 • (sub i).target else 0 := by
      split_ifs with hi
      · simp only [w, dite_eq_left hi, Matrix.smul_vecMul, ← Finset.smul_sum,
          Classical.choose_spec (hmem i hi)]
      · simp [w, hi]
    refine (accepts_iff_exists_vecMul _ _).mpr ⟨fun p r =>
      w ((composeRowEquiv (t + 1) pts sub p.val).symm r).fst p
        ((composeRowEquiv (t + 1) pts sub p.val).symm r).snd, ?_⟩
    rw [sum_vecMul_thresholdCompose]
    simp_rw [hrow]
    refine funext (Fin.cases ?_ fun ct => ?_)
    · refine Fin.cases_zero.trans ?_
      simpa [ite_apply, Finset.sum_ite_mem] using
        sum_lagrange_basis_eval_zero_mul_pow hpts_inj (K := K) (d := 0) (by omega)
    · obtain ⟨x, rfl⟩ := (composeTailEquiv (t + 1) pts sub).surjective ct
      rw [Fin.cases_succ, Equiv.symm_apply_apply, target, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      cases x with
      | inl j => simpa [ite_apply, ite_mul, Finset.sum_ite_mem] using
          sum_lagrange_basis_eval_zero_mul_pow hpts_inj (K := K) (d := j.val + 1) (by omega)
      | inr pc => simp [target, ite_apply]

end Combinators

end Cslib.Circuits.MonotoneSpanProgram

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits
open Cslib.Circuits.MonotoneSpanProgram

universe u v

/-- A monotone threshold formula over `Party` (step toward [BonehShoup2023], Section 22.5.2.4,
Theorem 22.16, pp. 982–983): leaves are labeled by parties `p : Party`, and internal nodes
`threshold k args` compute the `k`-out-of-`args.length` threshold function on their child
subformulas (generalizing `n`-ary AND `k = args.length` and `n`-ary OR `k = 1`). -/
inductive ThresholdFormula (Party : Type*) : Type _ where
  /-- A leaf labeled by party `p`. -/
  | leaf (p : Party)
  /-- A `k`-out-of-`args.length` threshold gate over child formulas `args`. -/
  | threshold (k : ℕ) (args : List (ThresholdFormula Party))

namespace ThresholdFormula

section Operations

variable {Party : Type*}

/-- Strong structural induction principle on `ThresholdFormula Party` resolving the nested
`List (ThresholdFormula Party)` recursion once for all theorems. -/
@[elab_as_elim]
theorem recOn' {P : ThresholdFormula Party → Prop} (φ : ThresholdFormula Party)
    (leaf : ∀ p, P (.leaf p))
    (threshold : ∀ k args, (∀ c ∈ args, P c) → P (.threshold k args)) : P φ :=
  match φ with
  | .leaf p => leaf p
  | .threshold k args => threshold k args fun c _ => recOn' c leaf threshold
termination_by sizeOf φ

mutual

/-- Boolean validity checker: every threshold gate satisfies `1 ≤ k ≤ args.length`. -/
@[expose] def isValidBool : ThresholdFormula Party → Bool
  | .leaf _ => true
  | .threshold k args => decide (1 ≤ k ∧ k ≤ args.length) && isValidList args

/-- Helper checking `isValidBool` across a list of child formulas. -/
@[expose] def isValidList : List (ThresholdFormula Party) → Bool
  | [] => true
  | c :: cs => c.isValidBool && isValidList cs

end

/-- Every threshold gate satisfies `1 ≤ k ≤ args.length`. Necessary for exact `MonotoneSpanProgram`
realization since `k = 0` accepts `∅`, whereas every `MonotoneSpanProgram` rejects `∅`
(`MonotoneSpanProgram.not_accepts_empty`), and `k > m` yields constant `false`. -/
@[expose] def IsValid (φ : ThresholdFormula Party) : Prop :=
  φ.isValidBool = true

@[simp]
theorem isValid_threshold_iff (k : ℕ) (args : List (ThresholdFormula Party)) :
    (threshold k args).IsValid ↔ 1 ≤ k ∧ k ≤ args.length ∧ ∀ c ∈ args, c.IsValid := by
  suffices isValidList args = true ↔ ∀ c ∈ args, c.IsValid by
    simp [IsValid, isValidBool, this, and_assoc]
  induction args with
  | nil => simp [isValidList]
  | cons c cs ih => simp [isValidList, IsValid, ih]

instance decidableIsValid (φ : ThresholdFormula Party) : Decidable φ.IsValid :=
  inferInstanceAs (Decidable (φ.isValidBool = true))

mutual

/-- Total number of leaves in `φ` ([BonehShoup2023], Section 22.5.2.4, Theorem 22.16 formula size,
pp. 982–983). -/
@[expose] def leafCount : ThresholdFormula Party → ℕ
  | .leaf _ => 1
  | .threshold _ args => leafCountList args

/-- Helper summing `leafCount` across a list of child formulas. -/
@[expose] def leafCountList : List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => c.leafCount + leafCountList cs

end

@[simp]
theorem leafCount_leaf (p : Party) : (leaf p).leafCount = 1 :=
  rfl

@[simp]
theorem leafCount_threshold (k : ℕ) (args : List (ThresholdFormula Party)) :
    (threshold k args).leafCount = (args.map leafCount).sum := by
  induction args with
  | nil => rfl
  | cons c cs ih => simpa [leafCount, leafCountList] using ih

mutual

/-- Number of leaves labeled by party `p` in `φ`. -/
@[expose] def leafCountOf [DecidableEq Party] (p : Party) : ThresholdFormula Party → ℕ
  | .leaf q => if q = p then 1 else 0
  | .threshold _ args => leafCountOfList p args

/-- Helper summing `leafCountOf p` across child formulas. -/
@[expose] def leafCountOfList [DecidableEq Party] (p : Party) :
    List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => c.leafCountOf p + leafCountOfList p cs

end

@[simp]
theorem leafCountOf_leaf [DecidableEq Party] (p q : Party) :
    (leaf q).leafCountOf p = if q = p then 1 else 0 :=
  rfl

@[simp]
theorem leafCountOf_threshold [DecidableEq Party] (p : Party) (k : ℕ)
    (args : List (ThresholdFormula Party)) :
    (threshold k args).leafCountOf p = (args.map (leafCountOf p)).sum := by
  induction args with
  | nil => rfl
  | cons c cs ih => simpa [leafCountOf, leafCountOfList] using ih

private theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) (by simp))

/-- Sum of `φ.leafCountOf p` over all parties `p` equals `φ.leafCount`. -/
theorem sum_leafCountOf [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party) :
    ∑ p : Party, φ.leafCountOf p = φ.leafCount := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q => simp
  | threshold k args ih =>
    simp only [leafCountOf_threshold, leafCount_threshold, list_map_sum_eq_fin_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => ih _ (List.getElem_mem i.isLt)

mutual

/-- Maximum gate fan-in (`args.length`) occurring anywhere in `φ` (`0` for a leaf). -/
@[expose] def maxFanin : ThresholdFormula Party → ℕ
  | .leaf _ => 0
  | .threshold _ args => max args.length (maxFaninList args)

/-- Helper computing the maximum `maxFanin` across child formulas. -/
@[expose] def maxFaninList : List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => max c.maxFanin (maxFaninList cs)

end

/-- Maximum child `maxFanin` bound for any member `c ∈ args`. -/
theorem maxFanin_le_of_mem_maxFaninList {c : ThresholdFormula Party}
    {args : List (ThresholdFormula Party)} (hc : c ∈ args) :
    c.maxFanin ≤ maxFaninList args := by
  induction args with
  | nil => cases hc
  | cons a as ih => rcases List.mem_cons.mp hc with rfl | hcs <;> grind [maxFaninList]

mutual

/-- Boolean evaluation of a monotone threshold formula on coalition `S : Finset Party`. -/
@[expose] def eval [DecidableEq Party] (S : Finset Party) : ThresholdFormula Party → Bool
  | .leaf p => decide (p ∈ S)
  | .threshold k args => decide (k ≤ countTrue S args)

/-- Helper counting how many child formulas evaluate to `true` on `S`. -/
@[expose] def countTrue [DecidableEq Party] (S : Finset Party) :
    List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => (if c.eval S then 1 else 0) + countTrue S cs

end

@[simp]
theorem eval_leaf [DecidableEq Party] (S : Finset Party) (p : Party) :
    (leaf p).eval S = decide (p ∈ S) :=
  rfl

@[simp]
theorem eval_threshold [DecidableEq Party] (S : Finset Party) (k : ℕ)
    (args : List (ThresholdFormula Party)) :
    (threshold k args).eval S = decide (k ≤ args.countP (eval S)) := by
  suffices countTrue S args = args.countP (eval S) by simp [eval, this]
  induction args with
  | nil => rfl
  | cons c cs ih => cases h : c.eval S <;> simp [countTrue, h, ih, Nat.add_comm]

/-- Evaluating a monotone threshold formula is monotone in the coalition `S`. -/
theorem eval_mono [DecidableEq Party] (φ : ThresholdFormula Party) :
    Monotone (fun S : Finset Party => φ.eval S = true) :=
  ThresholdFormula.recOn' φ
    (fun _ _ _ hST hS => by simpa using hST (by simpa using hS))
    (fun k _ ih _ _ hST hS => by
      simpa using (by simpa using hS : k ≤ _).trans
        (List.countP_mono_left fun c hc => ih c hc hST))

/-- The monotone `AccessStructure` recognized by a threshold formula `φ`. -/
@[expose] def accessStructure [DecidableEq Party] (φ : ThresholdFormula Party) :
    AccessStructure Party where
  authorized S := φ.eval S = true
  mono _ _ hST hS := eval_mono φ hST hS

@[simp]
theorem accessStructure_authorized_iff [DecidableEq Party] (φ : ThresholdFormula Party)
    (S : Finset Party) :
    φ.accessStructure.authorized S ↔ φ.eval S = true :=
  Iff.rfl

instance [DecidableEq Party] (φ : ThresholdFormula Party) (S : Finset Party) :
    Decidable (φ.accessStructure.authorized S) :=
  inferInstanceAs (Decidable (φ.eval S = true))

end Operations

section Compilation

mutual

/-- Recursive Shamir/Vandermonde row-substitution compiler converting a monotone threshold formula
`φ` into a `MonotoneSpanProgram F Party`, using evaluation points `pts : Fin n → F` with
`hφ : φ.maxFanin ≤ n` (intermediate step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16,
pp. 982–983). -/
@[expose] def toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) :
    (φ : ThresholdFormula Party) → φ.maxFanin ≤ n → MonotoneSpanProgram F Party
  | .leaf p, _ => MonotoneSpanProgram.ofParty F p
  | .threshold k args, hφ =>
    let hlen : args.length ≤ n := (le_max_left _ _).trans hφ
    MonotoneSpanProgram.thresholdCompose k
      (fun i : Fin args.length => pts (Fin.castLE hlen i))
      (compileList pts args ((le_max_right _ _).trans hφ))

/-- Helper compiling a list of child formulas into `Fin args.length → MonotoneSpanProgram`. -/
@[expose] def compileList {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) :
    (args : List (ThresholdFormula Party)) → maxFaninList args ≤ n →
      Fin args.length → MonotoneSpanProgram F Party
  | [], _, i => i.elim0
  | c :: _, h, ⟨0, _⟩ => toMonotoneSpanProgram pts c ((le_max_left _ _).trans h)
  | _ :: cs, h, ⟨j + 1, hj⟩ =>
    compileList pts cs ((le_max_right _ _).trans h) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

end

/-- Coordinatewise unfolding of `compileList pts args h i`. -/
theorem compileList_apply {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F)
    (args : List (ThresholdFormula Party))
    (h : maxFaninList args ≤ n) (i : Fin args.length) :
    compileList pts args h i =
      toMonotoneSpanProgram pts args[i.val]
        ((maxFanin_le_of_mem_maxFaninList (List.getElem_mem i.isLt)).trans h) := by
  induction args with
  | nil => exact i.elim0
  | cons _ _ ih =>
    rcases i with ⟨_ | j, hj⟩
    · rfl
    · exact ih ((le_max_right _ _).trans h) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Each party `p` receives exactly `φ.leafCountOf p` rows in `φ.toMonotoneSpanProgram pts hφ`. -/
theorem rowDim_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ}
    (pts : Fin n → F) (φ : ThresholdFormula Party) (hφ : φ.maxFanin ≤ n) (p : Party) :
    (toMonotoneSpanProgram pts φ hφ).rowDim p = φ.leafCountOf p := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q => simp [toMonotoneSpanProgram, eq_comm]
  | threshold k args ih =>
    simp only [toMonotoneSpanProgram, thresholdCompose_rowDim, leafCountOf_threshold,
      list_map_sum_eq_fin_sum]
    exact Finset.sum_congr rfl fun i _ =>
      compileList_apply pts args ((le_max_right _ _).trans hφ) i ▸ ih _ (List.getElem_mem i.isLt) _

/-- Total row count of `φ.toMonotoneSpanProgram pts hφ` equals `φ.leafCount`
(step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16, p. 983). -/
theorem sum_rowDim_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [Fintype Party] [DecidableEq Party] {n : ℕ}
    (pts : Fin n → F) (φ : ThresholdFormula Party) (hφ : φ.maxFanin ≤ n) :
    ∑ p : Party, (toMonotoneSpanProgram pts φ hφ).rowDim p = φ.leafCount :=
  (Finset.sum_congr rfl fun p _ => rowDim_toMonotoneSpanProgram pts φ hφ p).trans φ.sum_leafCountOf

/-- For every valid formula, the column count `tailDim + 1` of `φ.toMonotoneSpanProgram pts hφ`
is at most `φ.leafCount`. -/
theorem tailDim_toMonotoneSpanProgram_add_one_le {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n) :
    (toMonotoneSpanProgram pts φ hφ).tailDim + 1 ≤ φ.leafCount := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q => simp [toMonotoneSpanProgram, ofParty]
  | threshold k args ih =>
    rw [isValid_threshold_iff] at hvalid
    simp only [toMonotoneSpanProgram, thresholdCompose_tailDim, leafCount_threshold,
      list_map_sum_eq_fin_sum]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin args.length) _ =>
      compileList_apply pts args ((le_max_right _ _).trans hφ) i ▸
        ih _ (List.getElem_mem i.isLt) (hvalid.2.2 _ (List.getElem_mem i.isLt)) _
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum
    omega

/-- **Acceptance Equivalence** (step toward [BonehShoup2023], Section 22.5.2.4, Theorem 22.16,
pp. 982–983): for any valid monotone threshold formula `φ` and any injective nonzero
evaluation-point assignment `pts : Fin n → F` with `φ.maxFanin ≤ n`,
`φ.toMonotoneSpanProgram pts hφ` accepts coalition `S` iff `φ.eval S = true`. -/
theorem accepts_toMonotoneSpanProgram_iff {F : Type u} {Party : Type v}
    [Field F] [DecidableEq Party] {n : ℕ} {pts : Fin n → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n)
    (S : Finset Party) :
    (toMonotoneSpanProgram pts φ hφ).Accepts S ↔ φ.eval S = true := by
  classical
  induction φ using ThresholdFormula.recOn' with
  | leaf p => simp [toMonotoneSpanProgram, accepts_ofParty_iff]
  | threshold k args ih =>
    rw [isValid_threshold_iff] at hvalid
    rw [toMonotoneSpanProgram, accepts_thresholdCompose_iff hvalid.1 hvalid.2.1
      (fun _ _ h => Fin.castLE_injective _ (hpts_inj h)) (fun i => hpts_nz _),
      eval_threshold, decide_eq_true_eq, List.countP_eq_card_filter_getElem]
    exact iff_of_eq <| congrArg (fun s : Finset (Fin args.length) => k ≤ s.card) <|
      Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, compileList_apply]
        exact ih _ (List.getElem_mem i.isLt) (hvalid.2.2 _ (List.getElem_mem i.isLt)) _

/-- The access structure recognized by `φ.toMonotoneSpanProgram pts hφ` equals
`φ.accessStructure`. -/
theorem accessStructure_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Field F] [DecidableEq Party] {n : ℕ} {pts : Fin n → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n) :
    (toMonotoneSpanProgram pts φ hφ).accessStructure = φ.accessStructure :=
  AccessStructure.ext <| funext fun S =>
    propext (accepts_toMonotoneSpanProgram_iff hpts_inj hpts_nz φ hvalid hφ S)

private theorem exists_monotoneSpanProgram_of_pts {F : Type u} {Party : Type v}
    [Field F] [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) {pts : Fin φ.maxFanin → F}
    (hinj : Function.Injective pts) (hnz : ∀ i, pts i ≠ 0) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = φ.accessStructure ∧
      (∀ p, P.rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, P.rowDim p = φ.leafCount ∧
      P.tailDim + 1 ≤ φ.leafCount :=
  ⟨toMonotoneSpanProgram pts φ le_rfl,
    accessStructure_toMonotoneSpanProgram hinj hnz φ hvalid le_rfl,
    rowDim_toMonotoneSpanProgram pts φ le_rfl,
    sum_rowDim_toMonotoneSpanProgram pts φ le_rfl,
    tailDim_toMonotoneSpanProgram_add_one_le pts φ hvalid le_rfl⟩

/-- Intermediate finite-field MSP step toward [BonehShoup2023], Theorem 22.16
(Section 22.5.2.4, pp. 982–983; tracked in #5684): for every valid monotone threshold formula `φ`
and finite field `F` with `φ.maxFanin < Fintype.card F`, there exists a
`MonotoneSpanProgram F Party` recognizing `φ.accessStructure` with per-party row counts
`φ.leafCountOf`, total row count `φ.leafCount`, and column count at most `φ.leafCount`.
Generalizes Theorem 22.16's prime field `ℤ_q`, party set `{1, ..., N}`, and `q > |φ|` hypothesis,
without the derived LSSS efficiency claims (#5293). -/
theorem exists_monotoneSpanProgram_of_lt_card {F : Type u} {Party : Type v}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) (hcard : φ.maxFanin < Fintype.card F) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = φ.accessStructure ∧
      (∀ p, P.rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, P.rowDim p = φ.leafCount ∧
      P.tailDim + 1 ≤ φ.leafCount := by
  classical
  have hle : φ.maxFanin ≤ Fintype.card { x : F // x ≠ 0 } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  obtain ⟨e⟩ := Fintype.truncEquivFin { x : F // x ≠ 0 }
  exact exists_monotoneSpanProgram_of_pts φ hvalid
    (Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hle)))
    fun i => (e.symm (Fin.castLE hle i)).property

/-- Infinite-field MSP extension (beyond [BonehShoup2023], Theorem 22.16, Section 22.5.2.4,
pp. 982–983, which is stated for finite prime fields `ℤ_q`): every valid monotone threshold formula
`φ` over an infinite field `F` has a `MonotoneSpanProgram F Party` recognizing `φ.accessStructure`
with total row count `φ.leafCount` and column count at most `φ.leafCount`. -/
theorem exists_monotoneSpanProgram_of_infinite {F : Type u} {Party : Type v}
    [Field F] [Infinite F] [Fintype Party] [DecidableEq Party]
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = φ.accessStructure ∧
      (∀ p, P.rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, P.rowDim p = φ.leafCount ∧
      P.tailDim + 1 ≤ φ.leafCount := by
  have hinf : ({ x : F | x ≠ 0 } : Set F).Infinite :=
    Set.Infinite.mono (s := Set.univ \ {0}) (fun _ hx => hx.2)
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : F)))
  exact exists_monotoneSpanProgram_of_pts φ hvalid
    (Subtype.val_injective.comp (hinf.natEmbedding.injective.comp Fin.val_injective))
    fun i => ((hinf.natEmbedding) i.val).property

-- Positive witness: a valid wide flat threshold-2 gate (fan-in 25, beyond the prior `Fin.cons`
-- exponential blowup threshold) compiles cleanly, assigns 1 row to the last party, and accepts a
-- 2-party coalition containing the last party.
private example :
    let args : List (ThresholdFormula ℕ) := (List.range 25).map .leaf
    let φ : ThresholdFormula ℕ := .threshold 2 args
    let pts : Fin 25 → ℚ := fun i => (i.val + 1 : ℚ)
    let hφ : φ.maxFanin ≤ 25 := by decide
    let P := φ.toMonotoneSpanProgram pts hφ
    φ.IsValid ∧ P.tailDim = 1 ∧ P.rowDim 24 = 1 ∧
      compileList pts args ((le_max_right _ _).trans hφ) ⟨24, by decide⟩ =
        MonotoneSpanProgram.ofParty ℚ 24 ∧
      P.Accepts {0, 24} := by
  intro args φ pts hφ P
  have hinj : Function.Injective pts := fun i j hij =>
    Fin.ext (Nat.succ.inj (by dsimp only [pts] at hij; exact_mod_cast hij))
  have hnz : ∀ i : Fin 25, pts i ≠ 0 := fun i => by positivity
  have hvalid : φ.IsValid := by decide
  refine ⟨hvalid, ?_, ?_, rfl, ?_⟩
  · simp only [P, φ, toMonotoneSpanProgram, thresholdCompose_tailDim, compileList_apply,
      args, List.getElem_map, ofParty, Finset.sum_const_zero, add_zero]
  · rw [rowDim_toMonotoneSpanProgram]
    decide
  · rw [accepts_toMonotoneSpanProgram_iff hinj hnz φ hvalid hφ]
    decide

-- Positive witness for nested threshold gates: a depth-16 chain of 2-of-2 gates compiles cleanly
-- with `tailDim = 16`, `rowDim 0 = 1`, and column-0 / last-column entries equal to `1` without
-- `Fin.cases` recursion overhead.
private example :
    let chain : ThresholdFormula ℕ :=
      (List.range 16).foldl (fun acc i => .threshold 2 [acc, .leaf (i + 1)]) (.leaf 0)
    let pts : Fin 2 → ℕ := fun i => i.val + 1
    let hφ : chain.maxFanin ≤ 2 := by decide
    let P := chain.toMonotoneSpanProgram pts hφ
    chain.IsValid ∧ P.tailDim = 16 ∧ P.rowDim 0 = 1 ∧
      P.matrix 0 ⟨0, by decide⟩ ⟨16, by decide⟩ = 1 := by
  refine ⟨by decide, rfl, rfl, by decide⟩

-- Negative and boundary witness: the same fan-in-25 threshold-2 gate rejects the singleton
-- coalition `{24}` (below threshold `k = 2`), and an invalid `k = 0` gate is rejected by `IsValid`
-- and cannot be realized by any `MonotoneSpanProgram`.
private example :
    let args : List (ThresholdFormula ℕ) := (List.range 25).map .leaf
    let φ : ThresholdFormula ℕ := .threshold 2 args
    let pts : Fin 25 → ℚ := fun i => (i.val + 1 : ℚ)
    let hφ : φ.maxFanin ≤ 25 := by decide
    ¬ (φ.toMonotoneSpanProgram pts hφ).Accepts {24} ∧
      ¬ (ThresholdFormula.threshold 0 [.leaf (0 : ℕ)]).IsValid ∧
      ∀ P : MonotoneSpanProgram ℚ ℕ,
        P.accessStructure ≠ (ThresholdFormula.threshold 0 [.leaf 0]).accessStructure := by
  intro args φ pts hφ
  have hinj : Function.Injective pts := fun i j hij =>
    Fin.ext (Nat.succ.inj (by dsimp only [pts] at hij; exact_mod_cast hij))
  have hnz : ∀ i : Fin 25, pts i ≠ 0 := fun i => by positivity
  have hvalid : φ.IsValid := by decide
  refine ⟨?_, by decide, fun P h => P.not_accepts_empty ?_⟩
  · rw [accepts_toMonotoneSpanProgram_iff hinj hnz φ hvalid hφ]
    decide
  · have hemp : (ThresholdFormula.threshold 0 [.leaf (0 : ℕ)]).accessStructure.authorized ∅ := by
      decide
    rwa [← h] at hemp

end Compilation

end ThresholdFormula

end Cslib.Crypto.Protocols.SecretSharing
