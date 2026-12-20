/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.FunctionalMethod
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Tactic.Ring

/-!
# Addressing-Lifted Iterated Matrix Multiplication and Constant-Depth IPS Upper Bound

This module constructs the addressing-lifted `IMM` polynomial family and proves its two core
structural properties from Behera, Hansen, Limaye, and Srinivasan
[BeheraHansenLimayeSrinivasan2026] (ECCC TR26-002):

1. **Addressing-lifted variable tree and polynomial (`LiftedVar`, `liftedVarCard`,
   `liftedVarEquiv`, `liftedImmPoly`, `liftedImmRefutationPoly`)**:
   A `(b + 1)`-ary tree of depth `r` whose `(b + 1) ^ r` leaves are entries of generic
   `2 ^ k × 2 ^ k` matrices and whose internal nodes carry `b * k` fresh addressing bits.
2. **Half-specialization (`halfSpecMap`, `aeval_halfSpecMap_liftedImmPoly`)**:
   Over any field `K` with `2 ≠ 0`, setting every addressing bit to `2⁻¹` maps
   `liftedImmPoly K b k r i j` to
   `(2⁻¹) ^ (((b + 1) ^ r - 1) * k) * (List.ofFn (immMatrix K (2 ^ k) ((b + 1) ^ r))).prod i j`
   (and at `(0, 0)`, to a nonzero scalar multiple of `imm K (2 ^ k) ((b + 1) ^ r)`).
3. **Linear-in-axioms constant-depth `SPCertificate` refutation upper bound
   (`refutableInLinearSP_liftedImmRefutationPoly`, `liftedRefutationWireBound_le_pow`)**:
   Over any commutative ring `K`, `liftedImmRefutationPoly K b k r :: boolAxioms ...` admits a
   linear-in-axioms `SPCertificate` refutation of product-depth at most `r + 1` and wire-size at
   most `liftedRefutationWireBound b k r ≤ (2 ^ k) ^ (r * (2 * b + 8) + 12)` (exponent linear in
   `b` for fixed `r`).

## Scope and attribution note

This module formalizes the addressing-lifted `IMM` construction, its `2⁻¹`-specialization, and
its linear-in-axioms constant-depth `SPCertificate` refutation upper bound following
[BeheraHansenLimayeSrinivasan2026]; internal theorem and section locators were not verified against
the primary ECCC TR26-002 text. The explicit wire-size bound `liftedRefutationWireBound` and
polynomial exponent `r * (2 * b + 8) + 12` are library-specific bounds derived from the
repository's canonical `SPCircuit` and `SPCertificate` interfaces.

## Main definitions

* `Cslib.Logic.PL.IPS.LiftedVar`, `Cslib.Logic.PL.IPS.liftedVarCard`,
  `Cslib.Logic.PL.IPS.liftedVarEquiv`: addressing-lifted variable tree and canonical indexing.
* `Cslib.Logic.PL.IPS.liftedImmPoly`, `Cslib.Logic.PL.IPS.liftedImmRefutationPoly`: the
  addressing-lifted `IMM` polynomial and its `{±1}`-valued refutation instance `2 * G - 1`.
* `Cslib.Logic.PL.IPS.halfSpecMap`, `Cslib.Logic.PL.IPS.halfSpecCircuit`: `2⁻¹`-specialization
  maps from `LiftedVar b k r` to `IMM` variables.
* `Cslib.Logic.PL.IPS.liftedRefutationWireBound`: explicit wire-size upper bound for the
  product-depth-`(r + 1)` linear `SPCertificate` refutation.

## Main results

* `Cslib.Logic.PL.IPS.liftedVarCard_eq`, `Cslib.Logic.PL.IPS.liftedVarCard_le_pow`: exact and
  asymptotic variable counts.
* `Cslib.Logic.PL.IPS.aeval_halfSpecMap_liftedImmPoly`: exact `2⁻¹`-specialization to `IMM`.
* `Cslib.Logic.PL.IPS.refutableInLinearSP_liftedImmRefutationPoly`: linear-in-axioms
  constant-depth `SPCertificate` refutation upper bound at product-depth `r + 1`.
* `Cslib.Logic.PL.IPS.liftedRefutationWireBound_le_pow`: polynomial-in-`2 ^ k` wire-size bound
  with exponent linear in `b`.

## References

* [A. R. Behera, M. R. D. Hansen, N. Limaye, S. Srinivasan, *Separation Results for Constant-Depth
  and Multilinear Ideal Proof Systems*][BeheraHansenLimayeSrinivasan2026], ECCC TR26-002, 2026.
-/

public section

namespace Cslib.Logic.PL.IPS

open Finset MvPolynomial Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Section 1: Addressing-lifted variable tree and canonical indexing -/

section LiftedVarTree

/-- Variables of the addressing-lifted `IMM` tree of branching factor `b + 1`, bit width `k`
(matrix dimension `2 ^ k`), and depth `r`. -/
inductive LiftedVar (b k : ℕ) : ℕ → Type
  | base (i j : Fin (2 ^ k)) : LiftedVar b k 0
  | child {r : ℕ} (u : Fin (b + 1)) (v : LiftedVar b k r) : LiftedVar b k (r + 1)
  | addr {r : ℕ} (e : Fin b) (t : Fin k) : LiftedVar b k (r + 1)
  deriving DecidableEq

/-- Exact variable count of `LiftedVar b k r`. -/
@[expose] def liftedVarCard (b k : ℕ) : ℕ → ℕ
  | 0 => 2 ^ k * 2 ^ k
  | r + 1 => (b + 1) * liftedVarCard b k r + b * k

/-- Closed form for `liftedVarCard b k r`. -/
theorem liftedVarCard_eq (b k : ℕ) : ∀ r : ℕ,
    liftedVarCard b k r = (b + 1) ^ r * (2 ^ k) ^ 2 + ((b + 1) ^ r - 1) * k
  | 0 => by simp [liftedVarCard, sq]
  | r + 1 => by
    rw [liftedVarCard, liftedVarCard_eq b k r]
    zify [Nat.one_le_pow r (b + 1) (Nat.succ_pos b),
      Nat.one_le_pow (r + 1) (b + 1) (Nat.succ_pos b)]
    ring

/-- Coarse polynomial bound `liftedVarCard b k r ≤ (2 ^ k) ^ 4` whenever
`10 * (b + 1) ^ r ≤ k`. -/
theorem liftedVarCard_le_pow {b k r : ℕ} (hk : 10 * (b + 1) ^ r ≤ k) :
    liftedVarCard b k r ≤ (2 ^ k) ^ 4 := by
  rw [liftedVarCard_eq]
  have hd : (b + 1) ^ r ≤ 2 ^ k := (by omega : (b + 1) ^ r ≤ k).trans Nat.lt_two_pow_self.le
  have h1 : 1 ≤ (b + 1) ^ r := Nat.one_le_pow r (b + 1) (Nat.succ_pos b)
  have hn : 2 ≤ 2 ^ k := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ hd)
    (Nat.mul_le_mul ((Nat.sub_le _ 1).trans hd) Nat.lt_two_pow_self.le)).trans <|
    (by ring : 2 ^ k * (2 ^ k) ^ 2 + 2 ^ k * 2 ^ k = (2 ^ k + 1) * (2 ^ k) ^ 2).trans_le <|
      (Nat.mul_le_mul_right _ (by nlinarith : 2 ^ k + 1 ≤ (2 ^ k) ^ 2)).trans_eq (by ring)

private theorem liftedVarCard_le_succ (b k r : ℕ) :
    liftedVarCard b k r ≤ liftedVarCard b k (r + 1) :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos b)).trans (Nat.le_add_right _ _)

private theorem liftedVarCard_mono {b k r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    liftedVarCard b k r₁ ≤ liftedVarCard b k r₂ :=
  monotone_nat_of_le_succ (liftedVarCard_le_succ b k) h

private def liftedVarStepEquiv (b k r : ℕ) :
    LiftedVar b k (r + 1) ≃ (Fin (b + 1) × LiftedVar b k r) ⊕ (Fin b × Fin k) where
  toFun
    | .child u v => Sum.inl (u, v)
    | .addr e t => Sum.inr (e, t)
  invFun
    | Sum.inl (u, v) => .child u v
    | Sum.inr (e, t) => .addr e t
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨u, v⟩ | ⟨e, t⟩ <;> rfl

/-- Canonical bijection `LiftedVar b k r ≃ Fin (liftedVarCard b k r)`. -/
def liftedVarEquiv (b k : ℕ) : ∀ r : ℕ, LiftedVar b k r ≃ Fin (liftedVarCard b k r)
  | 0 =>
    { toFun := fun | .base i j => finProdFinEquiv (i, j)
      invFun := fun idx =>
        let p := finProdFinEquiv.symm idx
        .base p.1 p.2
      left_inv := fun v => by
        cases v with
        | base i j => simp
      right_inv := fun idx => by
        dsimp only
        exact finProdFinEquiv.apply_symm_apply idx }
  | r + 1 =>
    (liftedVarStepEquiv b k r).trans <|
      (Equiv.sumCongr
        ((Equiv.prodCongr (Equiv.refl (Fin (b + 1))) (liftedVarEquiv b k r)).trans
          finProdFinEquiv)
        finProdFinEquiv).trans finSumFinEquiv

private def pathVertex {α : Type*} {b : ℕ} (i j : α) (p : Fin b → α) : Fin (b + 2) → α :=
  Fin.snoc (Fin.cons i p) j

private theorem pathVertex_zero {α : Type*} {b : ℕ} (i j : α) (p : Fin b → α) :
    pathVertex i j p 0 = i := by
  simp [pathVertex, Fin.snoc, Fin.cons]

private theorem pathVertex_last {α : Type*} {b : ℕ} (i j : α) (p : Fin b → α) :
    pathVertex i j p (Fin.last (b + 1)) = j := by
  simp [pathVertex]

private theorem pathVertex_cons {α : Type*} {b : ℕ} (i k j : α) (p : Fin b → α)
    (t : Fin (b + 2)) : pathVertex i j (Fin.cons k p) t.succ = pathVertex k j p t :=
  Fin.lastCases (by simp [pathVertex]) (fun _ => by
    rw [pathVertex, pathVertex, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc,
      Fin.cons_succ]) t

end LiftedVarTree

/-! ### Section 2: Addressing-lifted `IMM` polynomial and `2⁻¹`-specialization -/

section LiftedImmPoly

/-- The **addressing-lifted `IMM` polynomial** `liftedImmPoly K b k r i j` over a commutative ring
`K` [BeheraHansenLimayeSrinivasan2026]. -/
@[expose] noncomputable def liftedImmPoly (K : Type*) [CommRing K] (b k : ℕ) :
    ∀ r : ℕ, Fin (2 ^ k) → Fin (2 ^ k) → MvPolynomial (LiftedVar b k r) K
  | 0, i, j => X (.base i j)
  | r + 1, i, j =>
    ∑ p : Fin b → Fin (2 ^ k),
      let path : Fin (b + 2) → Fin (2 ^ k) := Fin.snoc (Fin.cons i p) j
      (∏ e : Fin b,
        MvPolynomial.rename (LiftedVar.addr e) (indicatorPoly ((equivFin k).symm (p e)))) *
      (∏ u : Fin (b + 1),
        MvPolynomial.rename (LiftedVar.child u)
          (liftedImmPoly K b k r (path u.castSucc) (path u.succ)))

/-- The `{±1}`-valued addressing-lifted `IMM` refutation polynomial `2 * G_r(0, 0) - 1` indexed
canonically on `Fin (liftedVarCard b k r)` [BeheraHansenLimayeSrinivasan2026]. -/
@[expose] noncomputable def liftedImmRefutationPoly (K : Type*) [CommRing K] (b k r : ℕ) :
    MvPolynomial (Fin (liftedVarCard b k r)) K :=
  2 * MvPolynomial.rename (liftedVarEquiv b k r) (liftedImmPoly K b k r 0 0) - 1

private def liftedBlockIdx {b d : ℕ} (u : Fin (b + 1)) (t : Fin d) : Fin ((b + 1) * d) :=
  ⟨u.val * d + t.val, by
    have hu : u.val + 1 ≤ b + 1 := u.isLt
    calc u.val * d + t.val < u.val * d + d := Nat.add_lt_add_left t.isLt _
      _ = (u.val + 1) * d := by ring
      _ ≤ (b + 1) * d := Nat.mul_le_mul_right d hu⟩

private theorem list_prod_ofFn_mul_block {α : Type*} [Monoid α] (d : ℕ) :
    ∀ (b : ℕ) (M : Fin ((b + 1) * d) → α),
      (List.ofFn M).prod =
        (List.ofFn fun u : Fin (b + 1) =>
          (List.ofFn fun t : Fin d => M (liftedBlockIdx u t)).prod).prod
  | 0, M => by
    simp only [Nat.zero_add, one_mul, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    exact congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ => by simp [liftedBlockIdx])
  | b + 1, M => by
    have hsplit : (b + 2) * d = d + (b + 1) * d := by ring
    rw [show List.ofFn M = List.ofFn (fun i : Fin (d + (b + 1) * d) => M (i.cast hsplit.symm)) from
          List.ext_getElem (by simp [hsplit]) fun _ _ _ => by simp,
      List.ofFn_add, List.prod_append, List.ofFn_succ, List.prod_cons,
      list_prod_ofFn_mul_block d b]
    congr 1
    · exact congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ => by simp [liftedBlockIdx])
    · refine congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ => ?_)
      simpa only [List.getElem_ofFn] using congrArg List.prod (List.ext_getElem (by simp)
        fun _ _ _ => by
          simp only [List.getElem_ofFn, liftedBlockIdx]
          exact congrArg M (Fin.ext (by
            simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
            ring)))

private theorem matrix_prod_ofFn_eq_sum_pathVertex {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] : ∀ {b : ℕ} (M : Fin (b + 1) → Matrix ι ι R) (i j : ι),
    (List.ofFn M).prod i j =
      ∑ p : Fin b → ι,
        ∏ u : Fin (b + 1), M u (pathVertex i j p u.castSucc) (pathVertex i j p u.succ)
  | 0, M, i, j => by
    change (List.ofFn (n := 1) M).prod i j = _
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fintype.sum_unique, Fin.prod_univ_one]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, pathVertex_zero,
      show (1 : Fin 2) = Fin.last 1 from rfl, pathVertex_last]
  | b + 1, M, i, j => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrix_prod_ofFn_eq_sum_pathVertex (fun u => M u.succ) k j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.prod_univ_succ (f := fun u => M u _ _), Fin.consEquiv_apply, Fin.castSucc_zero,
      Fin.succ_zero_eq_one, pathVertex_zero,
      show (1 : Fin (b + 3)) = (0 : Fin (b + 2)).succ from rfl, pathVertex_cons, pathVertex_zero]
    exact congrArg _ (Finset.prod_congr rfl fun u _ => by
      rw [Fin.castSucc_succ, pathVertex_cons, pathVertex_cons])

/-- Variable-level `2⁻¹`-specialization sending every base variable to the corresponding `IMM`
matrix entry and every addressing variable to `2⁻¹`. -/
noncomputable def halfSpecMap (K : Type*) [Field K] (b k : ℕ) :
    ∀ {r : ℕ}, LiftedVar b k r → MvPolynomial (Fin ((b + 1) ^ r) × Fin (2 ^ k) × Fin (2 ^ k)) K
  | 0, .base i j => X (0, i, j)
  | r + 1, .child u v =>
    MvPolynomial.rename
      (fun (t, i, j) =>
        ((liftedBlockIdx u t).cast (pow_succ' (b + 1) r).symm, i, j))
      (halfSpecMap K b k v)
  | _ + 1, .addr _ _ => MvPolynomial.C (2 : K)⁻¹

/-- Circuit-level `2⁻¹`-specialization classifying each lifted variable as either an `IMM` input
entry or an addressing bit substituted with `2⁻¹`. -/
def halfSpecCircuit (b k : ℕ) :
    ∀ {r : ℕ}, LiftedVar b k r →
      (Fin ((b + 1) ^ r) × Fin (2 ^ k) × Fin (2 ^ k)) ⊕ Unit
  | 0, .base i j => Sum.inl (0, i, j)
  | r + 1, .child u v =>
    match halfSpecCircuit b k v with
    | Sum.inl (t, i, j) => Sum.inl ((liftedBlockIdx u t).cast (pow_succ' (b + 1) r).symm, i, j)
    | Sum.inr () => Sum.inr ()
  | _ + 1, .addr _ _ => Sum.inr ()

/-- `halfSpecMap` agrees with `halfSpecCircuit` on every variable. -/
theorem halfSpecMap_eq_halfSpecCircuit (K : Type*) [Field K] (b k : ℕ) :
    ∀ {r : ℕ} (v : LiftedVar b k r),
      halfSpecMap K b k v =
        match halfSpecCircuit b k v with
        | Sum.inl x => X x
        | Sum.inr () => MvPolynomial.C (2 : K)⁻¹
  | 0, .base i j => rfl
  | r + 1, .child u v => by
    simp only [halfSpecMap, halfSpecCircuit, halfSpecMap_eq_halfSpecCircuit K b k v]
    cases halfSpecCircuit b k v <;> simp
  | _ + 1, .addr _ _ => rfl

private theorem aeval_halfSpecMap_addrProd {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (b k r : ℕ) (p : Fin b → Fin (2 ^ k)) :
    (∏ e : Fin b, MvPolynomial.aeval (halfSpecMap K b k (r := r + 1))
      (MvPolynomial.rename (LiftedVar.addr e)
        (indicatorPoly ((equivFin k).symm (p e)) : MvPolynomial (Fin k) K))) =
      MvPolynomial.C ((2 : K)⁻¹ ^ (b * k)) := by
  have h12 : (1 : MvPolynomial (Fin ((b + 1) ^ (r + 1)) × Fin (2 ^ k) × Fin (2 ^ k)) K) -
      MvPolynomial.C (2 : K)⁻¹ = MvPolynomial.C (2 : K)⁻¹ := by
    rw [← map_one MvPolynomial.C, ← map_sub]
    exact congrArg MvPolynomial.C (sub_eq_iff_eq_add.2 (by rw [← two_mul, mul_inv_cancel₀ h2]))
  have hfac (e : Fin b) (t : Fin k) :
      MvPolynomial.aeval (halfSpecMap K b k (r := r + 1) ∘ LiftedVar.addr e)
        (if (equivFin k).symm (p e) t then (X t : MvPolynomial (Fin k) K) else 1 - X t) =
        MvPolynomial.C (2 : K)⁻¹ := by
    cases (equivFin k).symm (p e) t <;> simp [halfSpecMap, h12]
  simp only [aeval_rename, indicatorPoly, map_prod, hfac, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← map_pow, ← pow_mul, mul_comm k b]

/-- **Half-specialization of `liftedImmPoly`** [BeheraHansenLimayeSrinivasan2026]: over any field
`K` with `2 ≠ 0`, setting every addressing variable to `2⁻¹` maps `liftedImmPoly K b k r i j` to
`(2⁻¹) ^ (((b + 1) ^ r - 1) * k)` times entry `(i, j)` of the `(b + 1) ^ r`-fold generic matrix
product. -/
theorem aeval_halfSpecMap_liftedImmPoly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b k : ℕ) :
    ∀ (r : ℕ) (i j : Fin (2 ^ k)),
      MvPolynomial.aeval (halfSpecMap K b k) (liftedImmPoly K b k r i j) =
        MvPolynomial.C ((2 : K)⁻¹ ^ (((b + 1) ^ r - 1) * k)) *
          (List.ofFn (immMatrix K (2 ^ k) ((b + 1) ^ r))).prod i j
  | 0, i, j => by
    simp only [liftedImmPoly, aeval_X, halfSpecMap, pow_zero, Nat.sub_self, zero_mul, map_one,
      one_mul]
    change X (0, i, j) = (List.ofFn (immMatrix K (2 ^ k) 1)).prod i j
    simp [List.ofFn_succ, immMatrix]
  | r + 1, i, j => by
    let emb (u : Fin (b + 1)) (x : Fin ((b + 1) ^ r) × Fin (2 ^ k) × Fin (2 ^ k)) :=
      ((liftedBlockIdx u x.1).cast (pow_succ' (b + 1) r).symm, x.2.1, x.2.2)
    have hchild (u : Fin (b + 1)) (a c : Fin (2 ^ k)) :
        MvPolynomial.aeval (halfSpecMap K b k (r := r + 1))
          (MvPolynomial.rename (LiftedVar.child u) (liftedImmPoly K b k r a c)) =
          MvPolynomial.C ((2 : K)⁻¹ ^ (((b + 1) ^ r - 1) * k)) *
            (List.ofFn fun t : Fin ((b + 1) ^ r) =>
              immMatrix K (2 ^ k) ((b + 1) ^ (r + 1))
                ((liftedBlockIdx u t).cast (pow_succ' (b + 1) r).symm)).prod a c := by
      rw [aeval_rename,
        congrArg (fun h : MvPolynomial (LiftedVar b k r) K →ₐ[K] _ => h (liftedImmPoly K b k r a c))
          (MvPolynomial.algHom_ext
            (f := MvPolynomial.aeval (halfSpecMap K b k (r := r + 1) ∘ LiftedVar.child u))
            (g := (MvPolynomial.rename (emb u)).comp
              (MvPolynomial.aeval (halfSpecMap K b k (r := r))))
            fun _ => by simp [emb, halfSpecMap]),
        AlgHom.comp_apply, aeval_halfSpecMap_liftedImmPoly h2 b k r a c, map_mul, rename_C]
      refine congrArg _ (congrFun (congrFun ((map_list_prod
        (MvPolynomial.rename (emb u)).mapMatrix _).trans ?_) a) c)
      rw [List.map_ofFn]
      exact congrArg (List.prod ∘ List.ofFn) (funext fun _ => Matrix.ext fun _ _ => by
        simp [emb, immMatrix])
    have hexp : b * k + (b + 1) * (((b + 1) ^ r - 1) * k) = ((b + 1) ^ (r + 1) - 1) * k := by
      zify [Nat.one_le_pow r (b + 1) (Nat.succ_pos b),
        Nat.one_le_pow (r + 1) (b + 1) (Nat.succ_pos b)]
      ring
    rw [liftedImmPoly, map_sum,
      show List.ofFn (immMatrix K (2 ^ k) ((b + 1) ^ (r + 1))) =
        List.ofFn fun idx : Fin ((b + 1) * (b + 1) ^ r) =>
          immMatrix K (2 ^ k) ((b + 1) ^ (r + 1)) (idx.cast (pow_succ' (b + 1) r).symm) from
        List.ext_getElem (by simp [pow_succ']) fun _ _ _ => by simp,
      list_prod_ofFn_mul_block, matrix_prod_ofFn_eq_sum_pathVertex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_prod, map_prod, aeval_halfSpecMap_addrProd h2 b k r p]
    simp_rw [hchild, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul, ← pow_add]
    rw [mul_comm (((b + 1) ^ r - 1) * k) (b + 1), hexp]
    rfl

end LiftedImmPoly

/-! ### Section 3: Constant-depth `SPCircuit` upper bound and linear Boolean-axiom proof -/

section UpperBound

private theorem prod_sq_sub_prod {R : Type*} [CommRing R] : ∀ {m : ℕ} (a : Fin m → R),
    (∏ i : Fin m, a i) ^ 2 - ∏ i : Fin m, a i =
      ∑ i : Fin m,
        (∏ j ∈ Finset.Iio i, a j ^ 2) * (a i ^ 2 - a i) * (∏ j ∈ Finset.Ioi i, a j)
  | 0, _ => by simp
  | m + 1, a => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
      show Finset.Iio (0 : Fin (m + 1)) = ∅ from Finset.ext fun _ => by simp, Finset.prod_empty,
      one_mul, show Finset.Ioi (0 : Fin (m + 1)) = Finset.univ.map (Fin.succEmb m) from
        Finset.ext (Fin.cases (by simp) fun _ => by simp), Finset.prod_map]
    have hlt (i : Fin m) : Finset.Iio i.succ = insert 0 ((Finset.Iio i).map (Fin.succEmb m)) :=
      Finset.ext (Fin.cases (by simp) fun _ => by simp [Fin.succ_lt_succ_iff])
    have hgt (i : Fin m) : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb m) :=
      Finset.ext (Fin.cases (by simp) fun _ => by simp [Fin.succ_lt_succ_iff])
    have hnot0 (i : Fin m) : (0 : Fin (m + 1)) ∉ (Finset.Iio i).map (Fin.succEmb m) := by simp
    simp only [hlt, hgt, Finset.prod_insert (hnot0 _), Finset.prod_map, Fin.coe_succEmb,
      mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← prod_sq_sub_prod (fun i : Fin m => a i.succ)]
    ring

private theorem mux_sq_sub_mux {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (c a : ι → R) :
    (∑ i : ι, c i * a i) ^ 2 - ∑ i : ι, c i * a i =
      (∑ i : ι, c i * (a i ^ 2 - a i)) +
      (∑ i : ι, (c i ^ 2 - c i) * a i ^ 2) +
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (c i * c j) * a i * a j) := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show ∑ j ∈ Finset.univ.erase i, c i * a i * (c j * a j) =
      ∑ j ∈ Finset.univ.erase i, c i * c j * a i * a j from
        Finset.sum_congr rfl fun _ _ => by ring]
  ring

private def spProdList {K : Type*} {N : ℕ} (L : List (SPCircuit K N)) : SPCircuit K N :=
  SPCircuit.mul fun j : Fin L.length => L.get j

private theorem polynomial_spProdList {K : Type*} [CommSemiring K] {N : ℕ}
    (L : List (SPCircuit K N)) :
    (spProdList L).polynomial = (L.map SPCircuit.polynomial).prod := by
  rw [spProdList, SPCircuit.polynomial_mul, ← List.prod_ofFn]
  exact congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ => by simp)

private theorem productDepth_spProdList_le {K : Type*} {N Δ : ℕ} {L : List (SPCircuit K N)}
    (hL : ∀ C ∈ L, C.productDepth ≤ Δ) : (spProdList L).productDepth ≤ Δ + 1 :=
  SPCircuit.productDepth_mul_le _ fun j => hL _ (List.get_mem L j)

private theorem wireSize_spProdList_le {K : Type*} {N W : ℕ} {L : List (SPCircuit K N)}
    (hL : ∀ C ∈ L, C.wireSize ≤ W) :
    (spProdList L).wireSize ≤ L.length * (W + 1) + N + 1 := by
  refine (SPCircuit.wireSize_mul_le _).trans ?_
  have hsum : (∑ j : Fin L.length, (L.get j).wireSize) ≤ L.length * W :=
    (Finset.sum_le_card_nsmul Finset.univ _ W fun j _ => hL _ (List.get_mem L j)).trans (by simp)
  nlinarith

private theorem wireSize_sumOn_spProdList_le {ι K : Type*} {M C_cnt L W : ℕ}
    {s : Finset ι} (coeff : ι → K) (f : ι → List (SPCircuit K M))
    (hs : #s ≤ C_cnt) (hM : M + 1 ≤ W)
    (hlen : ∀ x ∈ s, (f x).length ≤ L)
    (hws : ∀ x ∈ s, ∀ c ∈ f x, c.wireSize ≤ 2 * W) :
    (SPCircuit.sumOn s coeff fun x => spProdList (f x)).wireSize ≤
      C_cnt * (3 * L + 2) * W + W := by
  refine (SPCircuit.wireSize_sumOn_le s coeff _).trans ?_
  have heach x (hx : x ∈ s) : (spProdList (f x)).wireSize + 1 ≤ (3 * L + 2) * W := by
    have := wireSize_spProdList_le (hws x hx)
    have := Nat.mul_le_mul_right (2 * W + 1) (hlen x hx)
    nlinarith
  have hsum : (∑ x ∈ s, ((spProdList (f x)).wireSize + 1)) ≤ C_cnt * ((3 * L + 2) * W) :=
    (Finset.sum_le_card_nsmul _ _ _ heach).trans (Nat.mul_le_mul_right _ hs)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  nlinarith

private def litSPCircuit {K : Type*} [One K] [Neg K] {N : ℕ} (bit : Bool) (v : Fin N) :
    SPCircuit K N :=
  if bit then SPCircuit.input v else SPCircuit.add ![1, -1] ![SPCircuit.const 1, SPCircuit.input v]

private theorem polynomial_litSPCircuit {K : Type*} [CommRing K] {N : ℕ} (bit : Bool) (v : Fin N) :
    (litSPCircuit (K := K) bit v).polynomial = if bit then X v else 1 - X v := by
  cases bit
  · simp only [litSPCircuit, Bool.false_eq_true, ↓reduceIte, SPCircuit.polynomial_add,
      SPCircuit.polynomial_const, SPCircuit.polynomial_input, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_neg]
    ring
  · simp [litSPCircuit]

private theorem productDepth_litSPCircuit {K : Type*} [One K] [Neg K] {N : ℕ} (bit : Bool)
    (v : Fin N) : (litSPCircuit (K := K) bit v).productDepth = 0 := by
  cases bit
  · exact Nat.eq_zero_of_le_zero <|
      SPCircuit.productDepth_add_le _ _ fun j => by fin_cases j <;> simp
  · simp [litSPCircuit]

private theorem wireSize_litSPCircuit_le {K : Type*} [One K] [Neg K] {N : ℕ} (bit : Bool)
    (v : Fin N) : (litSPCircuit (K := K) bit v).wireSize ≤ 3 * N + 4 := by
  cases bit
  · refine (SPCircuit.wireSize_add_le _ _).trans ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      SPCircuit.wireSize_const, SPCircuit.wireSize_input]
    omega
  · exact (SPCircuit.wireSize_input (K := K) v).trans_le (by omega)

private theorem lit_sq_sub_lit {V R : Type*} [CommRing R] (bit : Bool) (v : V) :
    ((if bit then X v else 1 - X v : MvPolynomial V R) ^ 2) -
      (if bit then X v else 1 - X v) = boolAxiom v := by
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, boolAxiom]
  ring

private noncomputable def substBoolAll {K : Type*} [CommRing K] {N : ℕ}
    (P : MvPolynomial (Fin (N + N)) K) : MvPolynomial (Fin N) K :=
  MvPolynomial.aeval (Fin.addCases (X : Fin N → MvPolynomial (Fin N) K) boolAxiom) P

private def IsLinearInSecondHalf {K : Type*} [CommSemiring K] {N : ℕ}
    (P : MvPolynomial (Fin (N + N)) K) : Prop :=
  ∀ d ∈ P.support, (∑ i : Fin N, d (Fin.natAdd N i)) = 1

private theorem isLinearInSecondHalf_X_natAdd {K : Type*} [CommSemiring K] {N : ℕ} (v : Fin N) :
    IsLinearInSecondHalf (X (Fin.natAdd N v) : MvPolynomial (Fin (N + N)) K) := by
  classical
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp [Finsupp.single_apply]

private theorem isLinearInSecondHalf_add {K : Type*} [CommSemiring K] {N : ℕ}
    {P Q : MvPolynomial (Fin (N + N)) K}
    (hP : IsLinearInSecondHalf P) (hQ : IsLinearInSecondHalf Q) :
    IsLinearInSecondHalf (P + Q) := fun d hd =>
  (Finset.mem_union.1 (support_add hd)).elim (hP d) (hQ d)

private theorem isLinearInSecondHalf_C_mul {K : Type*} [CommSemiring K] {N : ℕ} (c : K)
    {P : MvPolynomial (Fin (N + N)) K} (hP : IsLinearInSecondHalf P) :
    IsLinearInSecondHalf (MvPolynomial.C c * P) := fun d hd =>
  hP d (support_smul (smul_eq_C_mul P c ▸ hd))

private theorem isLinearInSecondHalf_sum {ι K : Type*} [CommSemiring K] {N : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial (Fin (N + N)) K} (hf : ∀ i ∈ s, IsLinearInSecondHalf (f i)) :
    IsLinearInSecondHalf (∑ i ∈ s, f i) := by
  classical
  intro d hd
  obtain ⟨i, hi, hdi⟩ := Finset.mem_biUnion.1 (support_sum hd)
  exact hf i hi d hdi

private theorem isLinearInSecondHalf_rename_castAdd_mul {K : Type*} [CommSemiring K] {N : ℕ}
    (Q : MvPolynomial (Fin N) K) {P : MvPolynomial (Fin (N + N)) K}
    (hP : IsLinearInSecondHalf P) :
    IsLinearInSecondHalf (MvPolynomial.rename (Fin.castAdd N) Q * P) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hd)
  obtain ⟨e', -, rfl⟩ := Finset.mem_image.1
    ((support_rename_of_injective (Fin.castAdd_injective N N) (p := Q)) ▸ he)
  have he0 (i : Fin N) : Finsupp.mapDomain (Fin.castAdd N) e' (Fin.natAdd N i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ =>
      Nat.ne_of_lt (j.isLt.trans_le (Nat.le_add_right N i)) (congrArg Fin.val hj)
  simpa only [FunLike.coe_add, Pi.add_apply, he0, zero_add] using hP f hf

/-- Unified linearity-preservation under renaming `Fin (N + N)` into a two-part target `(l, r)`
with disjoint ranges and injective `r` (used for both `childEmbed2` and `Sum.inl`/`Sum.inr`). -/
private theorem sum_support_rename_secondHalf {K : Type*} [CommSemiring K] {N : ℕ}
    {α β γ : Type*} [Fintype β]
    (l : α → γ) (r : β → γ) (hr : Function.Injective r) (hdisj : ∀ a b, l a ≠ r b)
    (f : Fin N → α) (g : Fin N → β) {P : MvPolynomial (Fin (N + N)) K}
    (hP : IsLinearInSecondHalf P) :
    let φ : Fin (N + N) → γ := Fin.addCases (l ∘ f) (r ∘ g)
    ∀ d ∈ (MvPolynomial.rename φ P).support, (∑ j : β, d (r j)) = 1 := by
  classical
  intro φ d hd
  have hren : MvPolynomial.rename φ P =
      ∑ e ∈ P.support, MvPolynomial.monomial (Finsupp.mapDomain φ e) (P.coeff e) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ => rename_monomial φ e (P.coeff e)
  obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.1 (support_sum (hren ▸ hd))
  rw [Finset.mem_singleton.1 (support_monomial_subset hde)]
  have hmd (j : β) : (Finsupp.mapDomain φ e) (r j) =
      ∑ x : Fin (N + N), Finsupp.single (φ x) (e x) (r j) := by
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _)]
    exact map_sum (FunLike.evalAddMonoidHom (γ →₀ ℕ) (r j)) _ Finset.univ
  simp_rw [hmd]
  rw [Finset.sum_comm, Fin.sum_univ_add,
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun j _ => by simp [φ, (hdisj _ _).symm],
    zero_add]
  simpa only [φ, Fin.addCases_right, Function.comp_apply, Finsupp.single_apply, hr.eq_iff,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hP e he

private theorem substBoolAll_rename_castAdd {K : Type*} [CommRing K] {N : ℕ}
    (Q : MvPolynomial (Fin N) K) :
    substBoolAll (MvPolynomial.rename (Fin.castAdd N) Q) = Q := by
  rw [substBoolAll, aeval_rename,
    show Fin.addCases (X : Fin N → MvPolynomial (Fin N) K) boolAxiom ∘ Fin.castAdd N = X from
      funext fun _ => by simp, aeval_X_left_apply]

private def renameSPCircuit {K : Type*} {N₁ N₂ : ℕ} (ρ : Fin N₁ → Fin N₂) (C : SPCircuit K N₁) :
    SPCircuit K N₂ :=
  SPCircuit.substCircuit (fun i => SPCircuit.input (ρ i)) C

private theorem polynomial_renameSPCircuit {K : Type*} [CommSemiring K] {N₁ N₂ : ℕ}
    (ρ : Fin N₁ → Fin N₂) (C : SPCircuit K N₁) :
    (renameSPCircuit ρ C).polynomial = MvPolynomial.rename ρ C.polynomial := by
  rw [renameSPCircuit, SPCircuit.polynomial_substCircuit]
  exact congrArg (fun h : MvPolynomial (Fin N₁) K →ₐ[K] MvPolynomial (Fin N₂) K => h C.polynomial)
    (MvPolynomial.algHom_ext fun _ => by simp)

private theorem productDepth_renameSPCircuit_le {K : Type*} {N₁ N₂ : ℕ} (ρ : Fin N₁ → Fin N₂)
    (C : SPCircuit K N₁) : (renameSPCircuit ρ C).productDepth ≤ C.productDepth := by
  simpa only [renameSPCircuit, add_zero] using SPCircuit.productDepth_substCircuit_le (B := 0)
    (G := fun i : Fin N₁ => (SPCircuit.input (K := K) (ρ i) : SPCircuit K N₂)) (fun _ => by simp) C

private theorem wireSize_renameSPCircuit_le {K : Type*} {N₁ N₂ : ℕ} (ρ : Fin N₁ → Fin N₂)
    (C : SPCircuit K N₁) : (renameSPCircuit ρ C).wireSize ≤ C.wireSize + (N₁ + 1) * N₂ := by
  refine (SPCircuit.wireSize_substCircuit_le _ C).trans ?_
  simp only [SPCircuit.wireSize_input, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  nlinarith

private def childEmbed (b k r : ℕ) (u : Fin (b + 1)) :
    Fin (liftedVarCard b k r) → Fin (liftedVarCard b k (r + 1)) :=
  fun i => liftedVarEquiv b k (r + 1) (.child u ((liftedVarEquiv b k r).symm i))

private def childEmbed2 (b k r : ℕ) (u : Fin (b + 1)) :
    Fin (liftedVarCard b k r + liftedVarCard b k r) →
      Fin (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)) :=
  Fin.addCases (Fin.castAdd _ ∘ childEmbed b k r u) (Fin.natAdd _ ∘ childEmbed b k r u)

private theorem substBoolAll_rename_childEmbed2 {K : Type*} [CommRing K] {b k r : ℕ}
    (u : Fin (b + 1)) (P : MvPolynomial (Fin (liftedVarCard b k r + liftedVarCard b k r)) K) :
    substBoolAll (MvPolynomial.rename (childEmbed2 b k r u) P) =
      MvPolynomial.rename (childEmbed b k r u) (substBoolAll P) := by
  rw [substBoolAll, substBoolAll, aeval_rename, ← AlgHom.comp_apply]
  congr 1
  exact MvPolynomial.algHom_ext <| Fin.addCases
    (fun _ => by simp [childEmbed2])
    (fun _ => by
      simp only [AlgHom.comp_apply, aeval_X, Function.comp_apply, childEmbed2, Fin.addCases_right,
        boolAxiom, map_sub, map_pow, rename_X])

private theorem isLinearInSecondHalf_rename_childEmbed2 {K : Type*} [CommSemiring K] {b k r : ℕ}
    (u : Fin (b + 1)) {P : MvPolynomial (Fin (liftedVarCard b k r + liftedVarCard b k r)) K}
    (hP : IsLinearInSecondHalf P) :
    IsLinearInSecondHalf (MvPolynomial.rename (childEmbed2 b k r u) P) :=
  sum_support_rename_secondHalf (Fin.castAdd _) (Fin.natAdd _) (Fin.natAdd_injective _ _)
    (fun a b h => Nat.ne_of_lt (a.isLt.trans_le (Nat.le_add_right _ b)) (congrArg Fin.val h))
    (childEmbed b k r u) (childEmbed b k r u) hP

private def addrEmbed (b k r : ℕ) (e : Fin b) (t : Fin k) : Fin (liftedVarCard b k (r + 1)) :=
  liftedVarEquiv b k (r + 1) (.addr e t)

private def flatBits {b k : ℕ} (p : Fin b → Fin (2 ^ k)) (idx : Fin (b * k)) : Bool :=
  let pair := finProdFinEquiv.symm idx
  (equivFin k).symm (p pair.1) pair.2

private def flatAddr (b k r : ℕ) (idx : Fin (b * k)) : Fin (liftedVarCard b k (r + 1)) :=
  let pair := finProdFinEquiv.symm idx
  addrEmbed b k r pair.1 pair.2

private noncomputable def flatLitPoly (K : Type*) [CommRing K] (b k r : ℕ)
    (p : Fin b → Fin (2 ^ k)) (idx : Fin (b * k)) :
    MvPolynomial (Fin (liftedVarCard b k (r + 1))) K :=
  if flatBits p idx then X (flatAddr b k r idx) else 1 - X (flatAddr b k r idx)

private theorem prod_flatLitPoly_eq (K : Type*) [CommRing K] (b k r : ℕ)
    (p : Fin b → Fin (2 ^ k)) :
    (∏ idx : Fin (b * k), flatLitPoly K b k r p idx) =
      MvPolynomial.rename (liftedVarEquiv b k (r + 1))
        (∏ e : Fin b,
          MvPolynomial.rename (LiftedVar.addr e) (indicatorPoly ((equivFin k).symm (p e)))) := by
  rw [map_prod, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [indicatorPoly, map_prod, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  cases h : (equivFin k).symm (p e) t <;> simp [flatLitPoly, flatBits, flatAddr, addrEmbed, h]

private theorem exists_flatBits_ne {b k : ℕ} {p p' : Fin b → Fin (2 ^ k)} (hne : p ≠ p') :
    ∃ idx : Fin (b * k), flatBits p idx ≠ flatBits p' idx := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 hne
  obtain ⟨t, ht⟩ := Function.ne_iff.1 fun h => he ((equivFin k).symm.injective h)
  exact ⟨finProdFinEquiv (e, t), by simpa only [flatBits, Equiv.symm_apply_apply] using ht⟩

private def liftedStepFactor (b k : ℕ) : ℕ :=
  40 * (b * k + b + 3) ^ 2 * (2 ^ k) ^ (2 * b)

private def liftedLevelWireBound (b k N s : ℕ) : ℕ :=
  liftedStepFactor b k ^ s * (4 * (N + 1) ^ 2)

private structure LevelCircuits (K : Type*) [CommRing K] (b k r W : ℕ) where
  gCirc : Fin (2 ^ k) → Fin (2 ^ k) → SPCircuit K (liftedVarCard b k r)
  gPoly : ∀ i j, (gCirc i j).polynomial =
    MvPolynomial.rename (liftedVarEquiv b k r) (liftedImmPoly K b k r i j)
  gPD : ∀ i j, (gCirc i j).productDepth ≤ r
  gWS : ∀ i j, (gCirc i j).wireSize ≤ W
  bCirc : Fin (2 ^ k) → Fin (2 ^ k) →
    SPCircuit K (liftedVarCard b k r + liftedVarCard b k r)
  bAll : ∀ i j, substBoolAll (bCirc i j).polynomial =
    (gCirc i j).polynomial ^ 2 - (gCirc i j).polynomial
  bLin : ∀ i j, IsLinearInSecondHalf (bCirc i j).polynomial
  bPD : ∀ i j, (bCirc i j).productDepth ≤ r
  bWS : ∀ i j, (bCirc i j).wireSize ≤ W

private noncomputable def levelCircuitsBase (K : Type*) [CommRing K] (b k N : ℕ)
    (hN : liftedVarCard b k 0 ≤ N) :
    LevelCircuits K b k 0 (4 * (N + 1) ^ 2) where
  gCirc i j := SPCircuit.input (liftedVarEquiv b k 0 (.base i j))
  gPoly i j := by simp [liftedImmPoly]
  gPD _ _ := by simp
  gWS i j := by rw [SPCircuit.wireSize_input]; nlinarith
  bCirc i j := SPCircuit.input (Fin.natAdd _ (liftedVarEquiv b k 0 (.base i j)))
  bAll i j := by
    simp only [SPCircuit.polynomial_input, substBoolAll, aeval_X, Fin.addCases_right, boolAxiom]
  bLin i j := by rw [SPCircuit.polynomial_input]; exact isLinearInSecondHalf_X_natAdd _
  bPD _ _ := by simp
  bWS i j := by rw [SPCircuit.wireSize_input]; nlinarith

private theorem map_polynomial_ofFn {K : Type*} [CommSemiring K] {N m : ℕ}
    (f : Fin m → SPCircuit K N) :
    ((List.ofFn f).map SPCircuit.polynomial).prod = ∏ j : Fin m, (f j).polynomial := by
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

private def liftedG2 {K : Type*} [CommRing K] {b k r W : ℕ} (ih : LevelCircuits K b k r W)
    (i j : Fin (2 ^ k)) (p : Fin b → Fin (2 ^ k)) (u : Fin (b + 1)) :
    SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)) :=
  renameSPCircuit (fun v => Fin.castAdd _ (childEmbed b k r u v))
    (ih.gCirc (pathVertex i j p u.castSucc) (pathVertex i j p u.succ))

private theorem polynomial_liftedG2 {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) (p : Fin b → Fin (2 ^ k))
    (u : Fin (b + 1)) :
    (liftedG2 ih i j p u).polynomial =
      MvPolynomial.rename (Fin.castAdd _)
        (MvPolynomial.rename (liftedVarEquiv b k (r + 1))
          (MvPolynomial.rename (LiftedVar.child u)
            (liftedImmPoly K b k r (pathVertex i j p u.castSucc) (pathVertex i j p u.succ)))) := by
  rw [liftedG2, polynomial_renameSPCircuit, ih.gPoly, rename_rename, rename_rename, rename_rename]
  exact congrArg (fun f => MvPolynomial.rename f _) (funext fun _ => by simp [childEmbed])

private theorem productDepth_liftedG2_le {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) (p : Fin b → Fin (2 ^ k))
    (u : Fin (b + 1)) :
    (liftedG2 ih i j p u).productDepth ≤ r :=
  (productDepth_renameSPCircuit_le _ _).trans (ih.gPD _ _)

private theorem wireSize_liftedG2_le {K : Type*} [CommRing K] {b k r N W : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) (p : Fin b → Fin (2 ^ k))
    (u : Fin (b + 1)) :
    (liftedG2 ih i j p u).wireSize ≤ 2 * W := by
  have := (liftedVarCard_le_succ b k r).trans hN
  have := wireSize_renameSPCircuit_le
    (fun v => Fin.castAdd (liftedVarCard b k (r + 1)) (childEmbed b k r u v))
    (ih.gCirc (pathVertex i j p u.castSucc) (pathVertex i j p u.succ))
  have := ih.gWS (pathVertex i j p u.castSucc) (pathVertex i j p u.succ)
  dsimp only [liftedG2]
  nlinarith

private theorem prod_map_toList_rename_castAdd {α K : Type*} [CommSemiring K] {N : ℕ}
    (s : Finset α) (f : α → SPCircuit K (N + N)) (g : α → MvPolynomial (Fin N) K)
    (hfg : ∀ a, (f a).polynomial = MvPolynomial.rename (Fin.castAdd N) (g a)) :
    ((s.toList.map f).map SPCircuit.polynomial).prod =
      MvPolynomial.rename (Fin.castAdd N) (∏ a ∈ s, g a) := by
  rw [List.map_map,
    show SPCircuit.polynomial ∘ f = MvPolynomial.rename (Fin.castAdd N) ∘ g from funext hfg,
    ← List.map_map, ← map_list_prod, Finset.prod_map_toList]

private theorem wireSize_step_poly_bound {b k W m c : ℕ} (hm : m ≤ b * k + b + 3)
    (hc : c ≤ 3) :
    (2 ^ k) ^ (2 * b) * m * (3 * (c * (b * k + b + 3)) + 2) * W + W ≤
      12 * (b * k + b + 3) ^ 2 * (2 ^ k) ^ (2 * b) * W := by
  set t := b * k + b + 3
  have hct : 3 * (c * t) + 2 ≤ 11 * t := by
    have := Nat.mul_le_mul_right t hc
    omega
  have hle : m * (3 * (c * t) + 2) ≤ 11 * t ^ 2 := by nlinarith
  have h1 : 1 ≤ t ^ 2 * (2 ^ k) ^ (2 * b) :=
    Nat.mul_pos (by positivity) (Nat.one_le_pow _ _ (Nat.pow_pos two_pos))
  nlinarith [Nat.mul_le_mul_right W (Nat.mul_le_mul_left ((2 ^ k) ^ (2 * b)) hle),
    Nat.mul_le_mul_right W h1]

private theorem prod_map_flatMap_rename_castAdd {α K : Type*} [CommSemiring K] {N : ℕ}
    (L : List α) (f : α → List (SPCircuit K (N + N))) (g : α → MvPolynomial (Fin N) K)
    (hfg : ∀ a ∈ L,
      ((f a).map SPCircuit.polynomial).prod = MvPolynomial.rename (Fin.castAdd N) (g a)) :
    ((L.flatMap f).map SPCircuit.polynomial).prod =
      MvPolynomial.rename (Fin.castAdd N) (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      map_mul]
    rw [hfg a (List.mem_cons_self ..), ih fun x hx => hfg x (List.mem_cons_of_mem a hx)]

/-- Shared block-product `SPCircuit` builder for all three terms of the recursive `B_{r+1}` step. -/
private noncomputable def stepBBlocks {ι K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) (s : Finset ι) (coeff : ι → K)
    (lead : ι → SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)))
    (litSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b * k))))
    (gSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b + 1)))) :
    SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)) :=
  let N1 := liftedVarCard b k (r + 1)
  let lit2 (p : Fin b → Fin (2 ^ k)) (idx : Fin (b * k)) : SPCircuit K (N1 + N1) :=
    litSPCircuit (K := K) (flatBits p idx) (Fin.castAdd N1 (flatAddr b k r idx))
  SPCircuit.sumOn s coeff fun x =>
    spProdList (lead x ::
      ((litSets x).flatMap (fun ps => ps.2.toList.map (lit2 ps.1)) ++
       (gSets x).flatMap (fun ps => ps.2.toList.map (liftedG2 ih i j ps.1))))

private noncomputable abbrev childPoly (K : Type*) [CommRing K] (b k r : ℕ)
    (i j : Fin (2 ^ k)) (p : Fin b → Fin (2 ^ k)) (u : Fin (b + 1)) :
    MvPolynomial (Fin (liftedVarCard b k (r + 1))) K :=
  MvPolynomial.rename (liftedVarEquiv b k (r + 1))
    (MvPolynomial.rename (LiftedVar.child u)
      (liftedImmPoly K b k r (pathVertex i j p u.castSucc) (pathVertex i j p u.succ)))

private theorem polynomial_stepBBlocks_rest {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k))
    (litSets : List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b * k))))
    (gSets : List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b + 1)))) :
    let N1 := liftedVarCard b k (r + 1)
    let lit2 (p : Fin b → Fin (2 ^ k)) (idx : Fin (b * k)) : SPCircuit K (N1 + N1) :=
      litSPCircuit (K := K) (flatBits p idx) (Fin.castAdd N1 (flatAddr b k r idx))
    (((litSets.flatMap (fun ps => ps.2.toList.map (lit2 ps.1)) ++
       gSets.flatMap (fun ps => ps.2.toList.map (liftedG2 ih i j ps.1))).map
        SPCircuit.polynomial).prod) =
      MvPolynomial.rename (Fin.castAdd N1)
        ((litSets.map fun ps => ∏ a ∈ ps.2, flatLitPoly K b k r ps.1 a).prod *
         (gSets.map fun ps => ∏ a ∈ ps.2, childPoly K b k r i j ps.1 a).prod) := by
  intro N1 lit2
  simp only [List.map_append, List.prod_append, map_mul]
  exact congrArg₂ (· * ·)
    (prod_map_flatMap_rename_castAdd _ _ _ fun ps _ =>
      prod_map_toList_rename_castAdd ps.2 (lit2 ps.1) (flatLitPoly K b k r ps.1) fun a => by
        dsimp only [lit2]
        rw [polynomial_litSPCircuit]
        cases hbit : flatBits ps.1 a <;> simp [flatLitPoly, hbit])
    (prod_map_flatMap_rename_castAdd _ _ _ fun ps _ =>
      prod_map_toList_rename_castAdd ps.2 (liftedG2 ih i j ps.1) (childPoly K b k r i j ps.1)
        (polynomial_liftedG2 ih i j ps.1))

private theorem substBoolAll_stepBBlocks {ι K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) (s : Finset ι) (coeff : ι → K)
    (lead : ι → SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)))
    (litSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b * k))))
    (gSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b + 1)))) :
    substBoolAll (stepBBlocks ih i j s coeff lead litSets gSets).polynomial =
      ∑ x ∈ s, MvPolynomial.C (coeff x) * (substBoolAll (lead x).polynomial *
        (((litSets x).map fun ps => ∏ a ∈ ps.2, flatLitPoly K b k r ps.1 a).prod *
         ((gSets x).map fun ps => ∏ a ∈ ps.2, childPoly K b k r i j ps.1 a).prod)) := by
  rw [stepBBlocks, SPCircuit.polynomial_sumOn, substBoolAll, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, aeval_C, algebraMap_eq, polynomial_spProdList, List.map_cons, List.prod_cons,
    polynomial_stepBBlocks_rest ih i j (litSets x) (gSets x), map_mul]
  exact congrArg (MvPolynomial.C (coeff x) * ·)
    (congrArg (substBoolAll (lead x).polynomial * ·) (substBoolAll_rename_castAdd _))

private theorem isLinearInSecondHalf_stepBBlocks {ι K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) {s : Finset ι} (coeff : ι → K)
    (lead : ι → SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)))
    (litSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b * k))))
    (gSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b + 1))))
    (hlead : ∀ x ∈ s, IsLinearInSecondHalf (lead x).polynomial) :
    IsLinearInSecondHalf (stepBBlocks ih i j s coeff lead litSets gSets).polynomial := by
  rw [stepBBlocks, SPCircuit.polynomial_sumOn]
  refine isLinearInSecondHalf_sum _ fun x hx => isLinearInSecondHalf_C_mul (coeff x) ?_
  rw [polynomial_spProdList, List.map_cons, List.prod_cons,
    polynomial_stepBBlocks_rest ih i j (litSets x) (gSets x), mul_comm]
  exact isLinearInSecondHalf_rename_castAdd_mul _ (hlead x hx)

private theorem productDepth_stepBBlocks_le {ι K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) {s : Finset ι} (coeff : ι → K)
    (lead : ι → SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)))
    (litSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b * k))))
    (gSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b + 1))))
    (hlead : ∀ x ∈ s, (lead x).productDepth ≤ r) :
    (stepBBlocks ih i j s coeff lead litSets gSets).productDepth ≤ r + 1 := by
  refine SPCircuit.productDepth_sumOn_le _ fun x hx => productDepth_spProdList_le fun c hc => ?_
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hlead x hx
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · simp [productDepth_litSPCircuit]
    · exact productDepth_liftedG2_le ih i j _ _

private theorem wireSize_stepBBlocks_le {ι K : Type*} [CommRing K] {b k r N W m : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k))
    (hm_le : m ≤ b * k + b + 3)
    {s : Finset ι} (hs : #s ≤ (2 ^ k) ^ (2 * b) * m) (coeff : ι → K)
    (lead : ι → SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)))
    (litSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b * k))))
    (gSets : ι → List ((Fin b → Fin (2 ^ k)) × Finset (Fin (b + 1))))
    (hlit_len : ∀ x ∈ s, (litSets x).length ≤ 3) (hg_len : ∀ x ∈ s, (gSets x).length ≤ 3)
    (hlead_ws : ∀ x ∈ s, (lead x).wireSize ≤ 2 * W) :
    (stepBBlocks ih i j s coeff lead litSets gSets).wireSize ≤
      12 * (b * k + b + 3) ^ 2 * (2 ^ k) ^ (2 * b) * W := by
  refine (wireSize_sumOn_spProdList_le (C_cnt := (2 ^ k) ^ (2 * b) * m)
    (L := 3 * (b * k + b + 3)) (W := W) coeff _ hs (by nlinarith)
    (fun x hx => by
      have h1 := (List.length_flatMap_le (l := litSets x) (k := b * k)
        (f := fun ps => ps.2.toList.map fun idx =>
          litSPCircuit (K := K) (flatBits ps.1 idx)
            (Fin.castAdd (liftedVarCard b k (r + 1)) (flatAddr b k r idx)))
        fun ps _ => by simpa using Finset.card_le_univ ps.2).trans
        (Nat.mul_le_mul_right (b * k) (hlit_len x hx))
      have h2 := (List.length_flatMap_le (l := gSets x) (k := b + 1)
        (f := fun ps => ps.2.toList.map (liftedG2 ih i j ps.1))
        fun ps _ => by simpa using Finset.card_le_univ ps.2).trans
        (Nat.mul_le_mul_right (b + 1) (hg_len x hx))
      simp only [List.length_cons, List.length_append]
      omega)
    (fun x hx c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hlead_ws x hx
      · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hc
        rcases hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
        · exact (wireSize_litSPCircuit_le _ _).trans (by nlinarith)
        · exact wireSize_liftedG2_le hN hW ih i j _ _)).trans
    (wireSize_step_poly_bound hm_le le_rfl)

private noncomputable def stepG {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    SPCircuit K (liftedVarCard b k (r + 1)) :=
  SPCircuit.sumOn Finset.univ (fun _ => 1) fun p : Fin b → Fin (2 ^ k) =>
    spProdList (List.ofFn (fun idx : Fin (b * k) =>
        litSPCircuit (K := K) (flatBits p idx) (flatAddr b k r idx)) ++
      List.ofFn (fun u : Fin (b + 1) =>
        renameSPCircuit (childEmbed b k r u)
          (ih.gCirc (pathVertex i j p u.castSucc) (pathVertex i j p u.succ))))

private theorem polynomial_stepG {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepG ih i j).polynomial =
      MvPolynomial.rename (liftedVarEquiv b k (r + 1)) (liftedImmPoly K b k (r + 1) i j) := by
  rw [stepG, SPCircuit.polynomial_sumOn, liftedImmPoly, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_one, one_mul, polynomial_spProdList, List.map_append, List.prod_append,
    map_polynomial_ofFn, map_polynomial_ofFn, map_mul, ← prod_flatLitPoly_eq, map_prod]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun idx _ => polynomial_litSPCircuit _ _)
    (Finset.prod_congr rfl fun u _ => by
      rw [polynomial_renameSPCircuit, ih.gPoly, rename_rename, rename_rename]
      exact congrArg (fun f => MvPolynomial.rename f _) (funext fun _ => by simp [childEmbed]))

private theorem productDepth_stepG_le {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepG ih i j).productDepth ≤ r + 1 := by
  refine SPCircuit.productDepth_sumOn_le _ fun p _ => productDepth_spProdList_le fun c hc => ?_
  rcases List.mem_append.1 hc with h1 | h2
  · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 h1
    simp [productDepth_litSPCircuit]
  · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 h2
    exact (productDepth_renameSPCircuit_le _ _).trans (ih.gPD _ _)

private theorem wireSize_stepG_le {K : Type*} [CommRing K] {b k r N W : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepG ih i j).wireSize ≤ liftedStepFactor b k * W := by
  have hN0 : liftedVarCard b k r ≤ N := (liftedVarCard_le_succ b k r).trans hN
  have hcard_p : #(Finset.univ : Finset (Fin b → Fin (2 ^ k))) ≤ (2 ^ k) ^ (2 * b) * 1 := by
    rw [mul_one, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Nat.pow_pos two_pos) (by omega)
  exact (wireSize_sumOn_spProdList_le (C_cnt := (2 ^ k) ^ (2 * b) * 1)
    (L := 1 * (b * k + b + 3)) (W := W) (fun _ => (1 : K)) _ hcard_p (by nlinarith)
    (fun _ _ => by
      simp only [List.length_append, List.length_ofFn]
      omega)
    (fun p _ c hc => by
      rcases List.mem_append.1 hc with h1 | h2
      · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 h1
        exact (wireSize_litSPCircuit_le _ _).trans (by nlinarith)
      · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h2
        have := wireSize_renameSPCircuit_le (childEmbed b k r u)
          (ih.gCirc (pathVertex i j p u.castSucc) (pathVertex i j p u.succ))
        have := ih.gWS (pathVertex i j p u.castSucc) (pathVertex i j p u.succ)
        nlinarith)).trans ((wireSize_step_poly_bound (m := 1) (c := 1) (by omega)
    (by omega)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))))

private noncomputable def stepB1 {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)) :=
  stepBBlocks ih i j (Finset.univ : Finset ((Fin b → Fin (2 ^ k)) × Fin (b + 1))) (fun _ => 1)
    (fun pu => renameSPCircuit (childEmbed2 b k r pu.2)
      (ih.bCirc (pathVertex i j pu.1 pu.2.castSucc) (pathVertex i j pu.1 pu.2.succ)))
    (fun pu => [(pu.1, Finset.univ)])
    (fun pu => [(pu.1, Finset.Iio pu.2), (pu.1, Finset.Iio pu.2), (pu.1, Finset.Ioi pu.2)])

private theorem substBoolAll_stepB1 {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    substBoolAll (stepB1 ih i j).polynomial =
      ∑ p : Fin b → Fin (2 ^ k),
        (∏ idx : Fin (b * k), flatLitPoly K b k r p idx) *
          ((∏ u : Fin (b + 1), childPoly K b k r i j p u) ^ 2 -
            ∏ u : Fin (b + 1), childPoly K b k r i j p u) := by
  rw [stepB1, substBoolAll_stepBBlocks, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [prod_sq_sub_prod (childPoly K b k r i j p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hB : substBoolAll (renameSPCircuit (childEmbed2 b k r u)
      (ih.bCirc (pathVertex i j p u.castSucc) (pathVertex i j p u.succ))).polynomial =
      childPoly K b k r i j p u ^ 2 - childPoly K b k r i j p u := by
    rw [polynomial_renameSPCircuit, substBoolAll_rename_childEmbed2, ih.bAll, map_sub, map_pow,
      ih.gPoly, childPoly, rename_rename, rename_rename]
    exact congrArg (fun f => MvPolynomial.rename f _ ^ 2 - MvPolynomial.rename f _)
      (funext fun _ => by simp [childEmbed])
  simp only [map_one, one_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, hB, Finset.prod_pow]
  ring

private noncomputable def stepB2 {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)) :=
  stepBBlocks ih i j (Finset.univ : Finset ((Fin b → Fin (2 ^ k)) × Fin (b * k))) (fun _ => 1)
    (fun pt => SPCircuit.input (Fin.natAdd _ (flatAddr b k r pt.2)))
    (fun pt => [(pt.1, Finset.Iio pt.2), (pt.1, Finset.Iio pt.2), (pt.1, Finset.Ioi pt.2)])
    (fun pt => [(pt.1, Finset.univ), (pt.1, Finset.univ)])

private theorem substBoolAll_stepB2 {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    substBoolAll (stepB2 ih i j).polynomial =
      ∑ p : Fin b → Fin (2 ^ k),
        ((∏ idx : Fin (b * k), flatLitPoly K b k r p idx) ^ 2 -
          ∏ idx : Fin (b * k), flatLitPoly K b k r p idx) *
          (∏ u : Fin (b + 1), childPoly K b k r i j p u) ^ 2 := by
  rw [stepB2, substBoolAll_stepBBlocks, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [prod_sq_sub_prod (flatLitPoly K b k r p), Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [map_one, one_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, SPCircuit.polynomial_input, substBoolAll, aeval_X, Fin.addCases_right,
    ← lit_sq_sub_lit (flatBits p t), Finset.prod_pow, flatLitPoly]
  ring

private theorem prod_flatLitPoly_mul_of_ne {K : Type*} [CommRing K] {b k r : ℕ}
    {p p' : Fin b → Fin (2 ^ k)} {idx : Fin (b * k)} (hne : flatBits p idx ≠ flatBits p' idx) :
    (∏ a : Fin (b * k), flatLitPoly K b k r p a) *
      (∏ a : Fin (b * k), flatLitPoly K b k r p' a) =
      -(boolAxiom (flatAddr b k r idx)) *
        ((∏ a ∈ Finset.univ.erase idx, flatLitPoly K b k r p a) *
         (∏ a ∈ Finset.univ.erase idx, flatLitPoly K b k r p' a)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
  have hpair : flatLitPoly K b k r p idx * flatLitPoly K b k r p' idx =
      -(boolAxiom (flatAddr b k r idx)) := by
    dsimp only [flatLitPoly]
    cases ha : flatBits p idx <;> cases hb : flatBits p' idx <;>
      simp_all only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, boolAxiom] <;> ring
  rw [← hpair]
  ring

private noncomputable def stepB3 {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)) :=
  open Classical in
  let offDiag : Finset ((Fin b → Fin (2 ^ k)) × (Fin b → Fin (2 ^ k))) :=
    Finset.univ.filter fun pp => pp.1 ≠ pp.2
  let diffIdx (pp : {x // x ∈ offDiag}) : Fin (b * k) :=
    (exists_flatBits_ne (Finset.mem_filter.1 pp.property).2).choose
  stepBBlocks ih i j (Finset.univ : Finset {x // x ∈ offDiag}) (fun _ => -1)
    (fun pp => SPCircuit.input (Fin.natAdd _ (flatAddr b k r (diffIdx pp))))
    (fun pp => [(pp.val.1, Finset.univ.erase (diffIdx pp)),
      (pp.val.2, Finset.univ.erase (diffIdx pp))])
    (fun pp => [(pp.val.1, Finset.univ), (pp.val.2, Finset.univ)])

private theorem substBoolAll_stepB3 {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    substBoolAll (stepB3 ih i j).polynomial =
      ∑ p : Fin b → Fin (2 ^ k), ∑ p' ∈ Finset.univ.erase p,
        ((∏ a : Fin (b * k), flatLitPoly K b k r p a) *
          (∏ a : Fin (b * k), flatLitPoly K b k r p' a)) *
        (∏ u : Fin (b + 1), childPoly K b k r i j p u) *
        (∏ u : Fin (b + 1), childPoly K b k r i j p' u) := by
  classical
  rw [stepB3, substBoolAll_stepBBlocks]
  let F (p p' : Fin b → Fin (2 ^ k)) : MvPolynomial (Fin (liftedVarCard b k (r + 1))) K :=
    ((∏ a, flatLitPoly K b k r p a) * ∏ a, flatLitPoly K b k r p' a) *
      (∏ u, childPoly K b k r i j p u) * ∏ u, childPoly K b k r i j p' u
  refine (Finset.sum_congr (g := fun pp => F pp.val.1 pp.val.2) rfl fun pp _ => ?_).trans ?_
  · have hdiff := (exists_flatBits_ne (Finset.mem_filter.1 pp.property).2).choose_spec
    simp only [map_neg, map_one, neg_one_mul, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, SPCircuit.polynomial_input, substBoolAll, aeval_X, Fin.addCases_right,
      F, prod_flatLitPoly_mul_of_ne hdiff]
    ring
  · rw [Finset.sum_coe_sort (Finset.univ.filter fun pp : (Fin b → Fin (2 ^ k)) × _ => pp.1 ≠ pp.2)
      (fun x => F x.1 x.2), Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ => by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (Finset.ext fun _ => by simp [ne_comm]) fun _ _ => rfl

private noncomputable def stepBCirc {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    SPCircuit K (liftedVarCard b k (r + 1) + liftedVarCard b k (r + 1)) :=
  SPCircuit.add ![1, 1, 1] ![stepB1 ih i j, stepB2 ih i j, stepB3 ih i j]

private theorem substBoolAll_stepBCirc {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    substBoolAll (stepBCirc ih i j).polynomial =
      (stepG ih i j).polynomial ^ 2 - (stepG ih i j).polynomial := by
  simp only [stepBCirc, SPCircuit.polynomial_add, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, one_mul,
    substBoolAll, map_add]
  change substBoolAll (stepB1 ih i j).polynomial + substBoolAll (stepB2 ih i j).polynomial +
    substBoolAll (stepB3 ih i j).polynomial = _
  rw [substBoolAll_stepB1, substBoolAll_stepB2, substBoolAll_stepB3, polynomial_stepG,
    liftedImmPoly, map_sum]
  simp_rw [map_mul, ← prod_flatLitPoly_eq, map_prod]
  exact (mux_sq_sub_mux _ _).symm

private theorem isLinearInSecondHalf_stepBCirc {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    IsLinearInSecondHalf (stepBCirc ih i j).polynomial := by
  simp only [stepBCirc, SPCircuit.polynomial_add, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, one_mul]
  exact isLinearInSecondHalf_add
    (isLinearInSecondHalf_add
      (isLinearInSecondHalf_stepBBlocks ih i j _ _ _ _ fun pu _ => by
        rw [polynomial_renameSPCircuit]
        exact isLinearInSecondHalf_rename_childEmbed2 pu.2 (ih.bLin _ _))
      (isLinearInSecondHalf_stepBBlocks ih i j _ _ _ _ fun _ _ =>
        SPCircuit.polynomial_input (K := K) _ ▸ isLinearInSecondHalf_X_natAdd _))
    (isLinearInSecondHalf_stepBBlocks ih i j _ _ _ _ fun _ _ =>
      SPCircuit.polynomial_input (K := K) _ ▸ isLinearInSecondHalf_X_natAdd _)

private theorem productDepth_stepBCirc_le {K : Type*} [CommRing K] {b k r W : ℕ}
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepBCirc ih i j).productDepth ≤ r + 1 :=
  SPCircuit.productDepth_add_le _ _ fun t => by
    fin_cases t
    · exact productDepth_stepBBlocks_le ih i j _ _ _ _ fun pu _ =>
        (productDepth_renameSPCircuit_le _ _).trans (ih.bPD _ _)
    · exact productDepth_stepBBlocks_le ih i j _ _ _ _ fun _ _ => by simp
    · exact productDepth_stepBBlocks_le ih i j _ _ _ _ fun _ _ => by simp

private theorem wireSize_stepB1_le {K : Type*} [CommRing K] {b k r N W : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepB1 ih i j).wireSize ≤ 12 * (b * k + b + 3) ^ 2 * (2 ^ k) ^ (2 * b) * W := by
  have := (liftedVarCard_le_succ b k r).trans hN
  refine wireSize_stepBBlocks_le (m := b + 1) hN hW ih i j (by omega)
    (by simpa [Fintype.card_prod, Fintype.card_fun] using
      Nat.mul_le_mul_right (b + 1) (Nat.pow_le_pow_right (Nat.pow_pos two_pos)
        (show b ≤ 2 * b by omega)))
    _ _ _ _ (fun _ _ => by simp) (fun _ _ => by simp) fun pu _ => ?_
  have := wireSize_renameSPCircuit_le (childEmbed2 b k r pu.2)
    (ih.bCirc (pathVertex i j pu.1 pu.2.castSucc) (pathVertex i j pu.1 pu.2.succ))
  have := ih.bWS (pathVertex i j pu.1 pu.2.castSucc) (pathVertex i j pu.1 pu.2.succ)
  nlinarith

private theorem wireSize_stepB2_le {K : Type*} [CommRing K] {b k r N W : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepB2 ih i j).wireSize ≤ 12 * (b * k + b + 3) ^ 2 * (2 ^ k) ^ (2 * b) * W :=
  wireSize_stepBBlocks_le (m := b * k) hN hW ih i j (by omega)
    (by simpa [Fintype.card_prod, Fintype.card_fun] using
      Nat.mul_le_mul_right (b * k) (Nat.pow_le_pow_right (Nat.pow_pos two_pos)
        (show b ≤ 2 * b by omega)))
    _ _ _ _ (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => (SPCircuit.wireSize_input (K := K) _).trans_le (by nlinarith))

private theorem wireSize_stepB3_le {K : Type*} [CommRing K] {b k r N W : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepB3 ih i j).wireSize ≤ 12 * (b * k + b + 3) ^ 2 * (2 ^ k) ^ (2 * b) * W := by
  classical
  exact wireSize_stepBBlocks_le (m := 1) hN hW ih i j (by omega)
    (by simpa only [mul_one, Finset.card_univ, Fintype.card_coe] using
      (Finset.card_filter_le _ _).trans (by simp [two_mul, pow_add]))
    _ _ _ _ (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => (SPCircuit.wireSize_input (K := K) _).trans_le (by nlinarith))

private theorem wireSize_stepBCirc_le {K : Type*} [CommRing K] {b k r N W : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) (i j : Fin (2 ^ k)) :
    (stepBCirc ih i j).wireSize ≤ liftedStepFactor b k * W := by
  have h1 := wireSize_stepB1_le hN hW ih i j
  have h2 := wireSize_stepB2_le hN hW ih i j
  have h3 := wireSize_stepB3_le hN hW ih i j
  refine (SPCircuit.wireSize_add_le _ _).trans ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1W : W ≤ (b * k + b + 3) ^ 2 * (2 ^ k) ^ (2 * b) * W :=
    Nat.le_mul_of_pos_left W (by positivity)
  unfold liftedStepFactor
  nlinarith

private noncomputable def levelCircuitsStep {K : Type*} [CommRing K] {b k r N W : ℕ}
    (hN : liftedVarCard b k (r + 1) ≤ N) (hW : 4 * (N + 1) ^ 2 ≤ W)
    (ih : LevelCircuits K b k r W) :
    LevelCircuits K b k (r + 1) (liftedStepFactor b k * W) where
  gCirc i j := stepG ih i j
  gPoly i j := polynomial_stepG ih i j
  gPD i j := productDepth_stepG_le ih i j
  gWS i j := wireSize_stepG_le hN hW ih i j
  bCirc i j := stepBCirc ih i j
  bAll i j := substBoolAll_stepBCirc ih i j
  bLin i j := isLinearInSecondHalf_stepBCirc ih i j
  bPD i j := productDepth_stepBCirc_le ih i j
  bWS i j := wireSize_stepBCirc_le hN hW ih i j

private theorem liftedLevelWireBound_zero (b k N : ℕ) :
    4 * (N + 1) ^ 2 = liftedLevelWireBound b k N 0 := by
  simp [liftedLevelWireBound]

private theorem liftedLevelWireBound_succ (b k N s : ℕ) :
    liftedStepFactor b k * liftedLevelWireBound b k N s = liftedLevelWireBound b k N (s + 1) := by
  simp only [liftedLevelWireBound, pow_succ', mul_assoc]

private theorem four_mul_sq_le_liftedLevelWireBound (b k N s : ℕ) :
    4 * (N + 1) ^ 2 ≤ liftedLevelWireBound b k N s := by
  refine Nat.le_mul_of_pos_left _ (Nat.pow_pos ?_)
  unfold liftedStepFactor
  positivity

private noncomputable def levelCircuits (K : Type*) [CommRing K] (b k r : ℕ) :
    ∀ s ≤ r, LevelCircuits K b k s (liftedLevelWireBound b k (liftedVarCard b k r) s)
  | 0, hs =>
    liftedLevelWireBound_zero b k (liftedVarCard b k r) ▸
      levelCircuitsBase K b k (liftedVarCard b k r) (liftedVarCard_mono hs)
  | s + 1, hs =>
    liftedLevelWireBound_succ b k (liftedVarCard b k r) s ▸
      levelCircuitsStep (liftedVarCard_mono hs)
        (four_mul_sq_le_liftedLevelWireBound b k (liftedVarCard b k r) s)
        (levelCircuits K b k r s (Nat.le_of_succ_le hs))

/-- Explicit wire-size upper bound for the linear-in-axioms `SPCertificate` refutation of
`liftedImmRefutationPoly K b k r :: boolAxioms ...` at product-depth `r + 1`. -/
def liftedRefutationWireBound (b k r : ℕ) : ℕ :=
  let N := liftedVarCard b k r
  2 * liftedLevelWireBound b k N r + 10 * (N + 1) ^ 2

private theorem mul_pow_le_pow_add {n c a b x : ℕ} (hc : c ≤ n ^ a) (hx : x ≤ c * n ^ b) :
    x ≤ n ^ (b + a) :=
  (hx.trans (Nat.mul_le_mul_right _ hc)).trans_eq ((pow_add n b a).trans (mul_comm _ _)).symm

/-- Polynomial-in-`2 ^ k` upper bound on `liftedRefutationWireBound b k r` whose exponent
`r * (2 * b + 8) + 12` is linear in `b` [BeheraHansenLimayeSrinivasan2026]. -/
theorem liftedRefutationWireBound_le_pow {b k r : ℕ} (hk : 10 * (b + 1) ^ r ≤ k) :
    liftedRefutationWireBound b k r ≤ (2 ^ k) ^ (r * (2 * b + 8) + 12) := by
  let n := 2 ^ k
  have hd_pos : 1 ≤ (b + 1) ^ r := Nat.one_le_pow r (b + 1) (Nat.succ_pos b)
  have hn_ge : 16 ≤ n :=
    (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hn2 : 256 ≤ n ^ 2 := by nlinarith
  have hd_le_n : (b + 1) ^ r ≤ n := (by omega : (b + 1) ^ r ≤ k).trans Nat.lt_two_pow_self.le
  have hN_le : liftedVarCard b k r ≤ n ^ 4 := liftedVarCard_le_pow hk
  have hN1_sq : 4 * (liftedVarCard b k r + 1) ^ 2 ≤ n ^ 10 := by
    have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    exact mul_pow_le_pow_add (a := 2) (b := 8) (by omega : 16 ≤ n ^ 2)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : liftedVarCard b k r + 1 ≤ 2 * n ^ 4)
        2)).trans_eq (by ring))
  have hpow : liftedStepFactor b k ^ r ≤ n ^ (r * (2 * b + 8)) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hb_le_n : b ≤ n :=
        ((Nat.le_succ b).trans (Nat.le_self_pow (by omega) (b + 1))).trans hd_le_n
      have hbk : b * k + b + 3 ≤ 2 * n ^ 2 := by
        have : b * k ≤ n * n := Nat.mul_le_mul hb_le_n Nat.lt_two_pow_self.le
        nlinarith
      have h40 : 40 * (b * k + b + 3) ^ 2 ≤ n ^ 8 :=
        (mul_pow_le_pow_add (a := 2) (b := 4) (by omega : 160 ≤ n ^ 2)
          ((Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left hbk 2)).trans_eq (by ring))).trans
          (Nat.pow_le_pow_right (by omega) (by decide))
      exact (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ h40).trans_eq
        (by rw [← pow_add, add_comm])) r).trans_eq (by rw [← pow_mul, mul_comm])
  unfold liftedRefutationWireBound liftedLevelWireBound
  have hprod := (Nat.mul_le_mul hpow hN1_sq).trans_eq (pow_add n _ _).symm
  have h10' := Nat.pow_le_pow_right (by omega : 1 ≤ n) (Nat.le_add_left 10 (r * (2 * b + 8)))
  refine mul_pow_le_pow_add (a := 2) (b := r * (2 * b + 8) + 10) (by omega : 5 ≤ n ^ 2) ?_
  dsimp only [n] at hN1_sq hprod h10' ⊢
  omega

private def topRefutationCircuit {K : Type*} [AddGroupWithOne K] {N : ℕ}
    (G0 B0 : SPCircuit K (N + N + 1)) : SPCircuit K (N + N + 1) :=
  SPCircuit.add ![1, -4]
    ![SPCircuit.mul ![SPCircuit.input (Fin.last (N + N)),
        SPCircuit.add ![2, -1] ![G0, SPCircuit.const 1]], B0]

private theorem productDepth_topRefutation_le {K : Type*} [AddGroupWithOne K] {N r : ℕ}
    {G0 B0 : SPCircuit K (N + N + 1)} (hG0 : G0.productDepth ≤ r) (hB0 : B0.productDepth ≤ r) :
    (topRefutationCircuit G0 B0).productDepth ≤ r + 1 :=
  SPCircuit.productDepth_add_le _ _ fun a => by
    fin_cases a
    · exact SPCircuit.productDepth_mul_le (Δ := r) _ fun t => by
        fin_cases t
        · simp
        · exact SPCircuit.productDepth_add_le _ _ fun u => by fin_cases u <;> simp [hG0]
    · exact hB0.trans (Nat.le_succ r)

private theorem wireSize_topRefutation_le {K : Type*} [AddGroupWithOne K] {N W : ℕ} (hN : 1 ≤ N)
    {G0 B0 : SPCircuit K (N + N + 1)}
    (hG0 : G0.wireSize ≤ W + (N + 1) * (N + N + 1))
    (hB0 : B0.wireSize ≤ W + (N + N + 1) * (N + N + 1)) :
    (topRefutationCircuit G0 B0).wireSize ≤ 2 * W + 10 * (N + 1) ^ 2 := by
  have h2G := SPCircuit.wireSize_add_le (K := K) ![2, -1] ![G0, SPCircuit.const 1]
  have hmul := SPCircuit.wireSize_mul_le (K := K) ![SPCircuit.input (Fin.last (N + N)),
      SPCircuit.add ![2, -1] ![G0, SPCircuit.const 1]]
  have htop := SPCircuit.wireSize_add_le (K := K) ![1, -4]
    ![SPCircuit.mul ![SPCircuit.input (Fin.last (N + N)),
        SPCircuit.add ![2, -1] ![G0, SPCircuit.const 1]], B0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    SPCircuit.wireSize_const, SPCircuit.wireSize_input] at h2G hmul htop
  dsimp only [topRefutationCircuit]
  nlinarith

/-- **Linear-in-axioms constant-depth `SPCertificate` refutation upper bound**
[BeheraHansenLimayeSrinivasan2026]: over any commutative ring `K`, the addressing-lifted `IMM`
system `liftedImmRefutationPoly K b k r :: boolAxioms (Fin (liftedVarCard b k r)) K` admits a
linear-in-axioms constant-depth `SPCertificate` refutation of product-depth at most `r + 1` and
wire-size at most `liftedRefutationWireBound b k r`. -/
theorem refutableInLinearSP_liftedImmRefutationPoly (K : Type*) [CommRing K] (b k r : ℕ) :
    RefutableInLinearSPWireSizeAndProductDepth
      (liftedImmRefutationPoly K b k r :: boolAxioms (Fin (liftedVarCard b k r)) K)
      (liftedRefutationWireBound b k r) (r + 1) := by
  classical
  let N := liftedVarCard b k r
  let G_ax := boolAxioms (Fin N) K
  let f := liftedImmRefutationPoly K b k r
  let L := levelCircuits K b k r r le_rfl
  let boolIdx (v : Fin N) : Fin G_ax.length :=
    (List.mem_iff_get.1 (boolAxiom_mem_boolAxioms (R := K) v)).choose
  let wireMap : Fin (N + N + 1) → Fin N ⊕ Fin (f :: G_ax).length :=
    Fin.snoc (Fin.addCases Sum.inl (fun v => Sum.inr (boolIdx v).succ)) (Sum.inr 0)
  let G0 := renameSPCircuit (fun v : Fin N => (Fin.castAdd N v).castSucc) (L.gCirc 0 0)
  let B0 := renameSPCircuit Fin.castSucc (L.bCirc 0 0)
  let cert : SPCertificate (Fin N) K (f :: G_ax).length :=
    ⟨N + N + 1, wireMap, topRefutationCircuit G0 B0⟩
  have hpoly : cert.poly = X (Sum.inr 0) * MvPolynomial.rename Sum.inl f - MvPolynomial.C 4 *
      MvPolynomial.rename (Fin.addCases Sum.inl (fun v => Sum.inr (boolIdx v).succ))
        (L.bCirc 0 0).polynomial := by
    simp only [cert, SPCertificate.poly, topRefutationCircuit, G0, B0, SPCircuit.polynomial_add,
      SPCircuit.polynomial_mul, SPCircuit.polynomial_input, SPCircuit.polynomial_const,
      Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, map_mul, map_one, map_neg, map_ofNat, rename_X, one_mul,
      polynomial_renameSPCircuit, L.gPoly 0 0, f, liftedImmRefutationPoly, map_sub, rename_rename]
    rw [show wireMap (Fin.last (N + N)) = Sum.inr 0 by simp [wireMap],
      show wireMap ∘ (fun v : Fin N => (Fin.castAdd N v).castSucc) ∘ liftedVarEquiv b k r =
        Sum.inl ∘ liftedVarEquiv b k r from funext fun _ => by simp [wireMap],
      show wireMap ∘ Fin.castSucc = Fin.addCases Sum.inl (fun v => Sum.inr (boolIdx v).succ) from
        funext fun _ => by simp [wireMap]]
    ring
  have hlin : IsLinearInAxioms cert.poly := by
    rw [hpoly, sub_eq_add_neg, ← neg_mul, ← map_neg, mul_comm (X (Sum.inr 0))]
    exact ((isLinearInAxioms_X_inr 0).rename_inl_mul f).add (IsLinearInAxioms.C_mul (-4)
      (sum_support_rename_secondHalf Sum.inl Sum.inr Sum.inr_injective (fun _ _ => Sum.inl_ne_inr)
        id (fun v => (boolIdx v).succ) (L.bLin 0 0)))
  have h1 : substAxioms (f :: G_ax) cert.poly = 1 := by
    rw [hpoly, substAxioms, map_sub, map_mul, map_mul, aeval_X, Sum.elim_inr, List.get_cons_zero,
      aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply, aeval_C, algebraMap_eq, aeval_rename,
      show Sum.elim (X : Fin N → MvPolynomial (Fin N) K) (f :: G_ax).get ∘
        Fin.addCases Sum.inl (fun v => Sum.inr (boolIdx v).succ) = Fin.addCases X boolAxiom from
        funext <| Fin.addCases (fun _ => by simp) fun v => by
          simp only [Function.comp_apply, Fin.addCases_right, Sum.elim_inr]
          exact (List.mem_iff_get.1 (boolAxiom_mem_boolAxioms (R := K) v)).choose_spec]
    change f * f - MvPolynomial.C 4 * substBoolAll (L.bCirc 0 0).polynomial = 1
    simp only [L.bAll 0 0, L.gPoly 0 0, f, liftedImmRefutationPoly, map_ofNat]
    ring
  exact ⟨cert, ⟨⟨hlin.substZero_eq_zero, h1⟩, hlin⟩,
    wireSize_topRefutation_le ((by positivity : 0 < 2 ^ k * 2 ^ k).trans_le
        (liftedVarCard_mono (Nat.zero_le r)))
      ((wireSize_renameSPCircuit_le _ _).trans (Nat.add_le_add_right (L.gWS 0 0) _))
      ((wireSize_renameSPCircuit_le _ _).trans (Nat.add_le_add_right (L.bWS 0 0) _)),
    productDepth_topRefutation_le ((productDepth_renameSPCircuit_le _ _).trans (L.gPD 0 0))
      ((productDepth_renameSPCircuit_le _ _).trans (L.bPD 0 0))⟩

end UpperBound

end Cslib.Logic.PL.IPS
