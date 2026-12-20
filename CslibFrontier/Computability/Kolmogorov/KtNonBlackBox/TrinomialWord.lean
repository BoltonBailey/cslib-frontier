/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.TrinomialWord
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
public import CslibFrontier.Foundations.Data.Code.RothRuckenstein
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Polynomial-time word arithmetic and kernel solver over `Cslib.TrinomialField`

Binary (`encNat`) arithmetic, polynomial evaluation, dot products, and Gaussian kernel elimination
(`Cslib.LinearAlgebra.kernelVec`) over `Cslib.TrinomialField t` represented as naturals
`< 2 ^ (2 * r_tr)` with `r_tr = 3 ^ t`, together with `ComputableInPolyTime` certificates.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.enumTrinomialField`: canonical exhaustive `Nodup` listing of
  `Cslib.TrinomialField t`.
* `Cslib.Kolmogorov.KtNonBlackBox.gfAddWord`, `gfPowWord`, `gfInvWord`: binary arithmetic
  building on `Cslib.clmulWord`, `Cslib.reduceTrinomialWord`, and `Cslib.trinomialMul` from
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.TrinomialWord`.
* `Cslib.Kolmogorov.KtNonBlackBox.dotGFWord`, `evalPolyGFWord`, `kernelStepWord`,
  `kernelVecWord`: dot product, Horner evaluation, and linear-kernel elimination on `List ℕ`.
-/

@[expose] public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.Code.RothRuckenstein
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem getD_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simp [h]), List.getElem_ofFn, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

theorem headD_filter_range_eq {n : ℕ} (p : ℕ → Bool) (j0 : ℕ) (hj0_lt : j0 < n)
    (hj0_p : p j0 = true) (hmin : ∀ i < j0, p i = false) :
    ((List.range n).filter p).headD 0 = j0 := by
  set nz := (List.range n).filter p
  have hj0_mem : j0 ∈ nz := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hj0_lt, hj0_p⟩
  have hne : nz ≠ [] := List.ne_nil_of_mem hj0_mem
  cases hnz : nz with
  | nil => exact absurd hnz hne
  | cons h t' =>
    have hmem_head : h ∈ nz := hnz ▸ List.mem_cons_self
    have hle1 : j0 ≤ h := by
      by_contra hlt
      have hfalse := hmin h (by omega)
      have htrue : p h = true := (List.mem_filter.mp hmem_head).2
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    have hsorted : nz.Pairwise (· ≤ ·) :=
      (List.pairwise_lt_range.filter p).imp (fun {a b} hab => Nat.le_of_lt hab)
    have hle2 : h ≤ j0 := by
      rcases List.mem_cons.mp (hnz ▸ hj0_mem) with rfl | ht'
      · exact le_rfl
      · exact (List.pairwise_cons.mp (hnz ▸ hsorted)).1 j0 ht'
    simpa [List.headD] using le_antisymm hle2 hle1

/-! ### 1. Enumeration and basic `equivFin` identities for `TrinomialField t` -/

/-- Canonical enumeration of `TrinomialField t` indexed by `a ∈ [0, 2 ^ (2 * 3 ^ t))`. -/
noncomputable def enumTrinomialField (t : ℕ) : List (TrinomialField t) :=
  (List.range (2 ^ (2 * 3 ^ t))).map fun a =>
    if h : a < 2 ^ (2 * 3 ^ t) then (TrinomialField.equivFin t).symm ⟨a, h⟩ else 0

theorem enumTrinomialField_getElem_eq (t a : ℕ) (ha : a < 2 ^ (2 * 3 ^ t)) :
    (enumTrinomialField t)[a]'(by simpa [enumTrinomialField] using ha) =
      (TrinomialField.equivFin t).symm ⟨a, ha⟩ := by
  simp [enumTrinomialField, ha]

theorem length_enumTrinomialField (t : ℕ) :
    (enumTrinomialField t).length = 2 ^ (2 * 3 ^ t) := by
  simp [enumTrinomialField]

theorem nodup_enumTrinomialField (t : ℕ) : (enumTrinomialField t).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < 2 ^ (2 * 3 ^ t) := by simpa [length_enumTrinomialField] using hi
  have hj' : j < 2 ^ (2 * 3 ^ t) := by simpa [length_enumTrinomialField] using hj
  change (enumTrinomialField t)[i] = (enumTrinomialField t)[j] at hij
  rw [enumTrinomialField_getElem_eq t i hi', enumTrinomialField_getElem_eq t j hj'] at hij
  have hval := congrArg Fin.val ((TrinomialField.equivFin t).symm.injective hij)
  exact Fin.ext hval

theorem mem_enumTrinomialField (t : ℕ) (x : TrinomialField t) :
    x ∈ enumTrinomialField t := by
  let a := (TrinomialField.equivFin t x).val
  have ha : a < 2 ^ (2 * 3 ^ t) := (TrinomialField.equivFin t x).isLt
  rw [List.mem_iff_getElem]
  refine ⟨a, by simpa [length_enumTrinomialField] using ha, ?_⟩
  rw [enumTrinomialField_getElem_eq t a ha]
  exact (TrinomialField.equivFin t).symm_apply_apply x

theorem two_mul_three_pow_pos (t : ℕ) : 1 ≤ 3 ^ t :=
  Nat.one_le_pow t 3 (by decide)

private theorem one_lt_two_pow_two_mul_three_pow (t : ℕ) : 1 < 2 ^ (2 * 3 ^ t) := by
  have := two_mul_three_pow_pos t
  exact (show 1 < 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem equivFin_one_trinomial (t : ℕ) :
    (TrinomialField.equivFin t (1 : TrinomialField t)).val = 1 := by
  have hp : polyOfCode 1 = (1 : Polynomial (ZMod 2)) := by
    have h := polyOfCode_two_mul_add 0 (1 : ZMod 2)
    rw [show (1 : ZMod 2).val = 1 from rfl, Nat.mul_zero, Nat.zero_add, polyOfCode_zero,
      mul_zero, add_zero, Polynomial.C_1] at h
    exact h
  have h1 : (1 : TrinomialField t) = AdjoinRoot.mk (trinomial t) (polyOfCode 1) := by
    rw [hp, map_one]
  rw [h1, TrinomialField.val_equivFin_mk_polyOfCode t (one_lt_two_pow_two_mul_three_pow t)]

theorem equivFin_zero_trinomial (t : ℕ) :
    (TrinomialField.equivFin t (0 : TrinomialField t)).val = 0 := by
  have h0 : (0 : TrinomialField t) = AdjoinRoot.mk (trinomial t) (polyOfCode 0) := by
    rw [polyOfCode_zero, map_zero]
  rw [h0, TrinomialField.val_equivFin_mk_polyOfCode t (Nat.two_pow_pos _)]

theorem equivFin_sub_trinomial (t : ℕ) (x y : TrinomialField t) :
    (TrinomialField.equivFin t (x - y)).val =
      (TrinomialField.equivFin t x).val ^^^ (TrinomialField.equivFin t y).val := by
  have hy0 : y + y = 0 := by
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [TrinomialField.val_equivFin_add, Nat.xor_self, equivFin_zero_trinomial]
  have hneg : -y = y := neg_eq_of_add_eq_zero_right hy0
  rw [sub_eq_add_neg, hneg, TrinomialField.val_equivFin_add]

/-! ### 2. Binary arithmetic (`gfAddWord`, `gfPowWord`, `gfInvWord`) -/

attribute [local fun_prop] computableInPolyTime_trinomialMul

/-- Addition of `TrinomialField` words (`encNat`). -/
def gfAddWord (a b : ℕ) : ℕ := a ^^^ b

theorem computableInPolyTime_gfAddWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => gfAddWord p.1 p.2)
      (encProd encNat encNat) encNat :=
  binary_xor.of_enc_eq fun _ => rfl

/-- Repeated-multiplication exponentiation in `TrinomialField`. -/
def gfPowWord (r_tr base exp : ℕ) : ℕ :=
  (List.replicate exp true).foldl (fun acc _ => trinomialMul r_tr acc base)
    (1 &&& (2 ^ (2 * r_tr) - 1))

theorem gfPowWord_lt (r_tr base exp : ℕ) : gfPowWord r_tr base exp < 2 ^ (2 * r_tr) := by
  induction exp with
  | zero =>
    simpa [gfPowWord, Nat.and_two_pow_sub_one_eq_mod] using Nat.mod_lt 1 (Nat.two_pow_pos _)
  | succ exp _ =>
    rw [gfPowWord, List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact trinomialMul_lt _ _ _

theorem gfPowWord_equivFin (t : ℕ) (x : TrinomialField t) (k : ℕ) :
    gfPowWord (3 ^ t) (TrinomialField.equivFin t x).val k =
      (TrinomialField.equivFin t (x ^ k)).val := by
  induction k with
  | zero =>
    rw [gfPowWord, List.replicate_zero, List.foldl_nil, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (one_lt_two_pow_two_mul_three_pow t), pow_zero, equivFin_one_trinomial]
  | succ k ih =>
    rw [gfPowWord, List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← gfPowWord, ih, trinomialMul_equivFin, pow_succ]

theorem computableInPolyTime_gfPowWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => gfPowWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encUnary) encNat := by
  let encP : (ℕ × ℕ) ↪ List Bool := encProd encUnary encNat
  let encIn : ((ℕ × ℕ) × ℕ) ↪ List Bool := encProd encP encUnary
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encBool) (encB := encNat)
    (encL := encBits) (encP := encP)
    (par := Prod.fst) (list := fun p : (ℕ × ℕ) × ℕ => List.replicate p.2 true)
    (init := fun p : (ℕ × ℕ) × ℕ => 1 &&& (2 ^ (2 * p.1.1) - 1))
    (step := fun p acc (_ : Bool) => trinomialMul p.1 acc p.2)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (fun q _ st => st < 2 ^ (2 * q.1.1))
    (fun _ => by
      simpa [Nat.and_two_pow_sub_one_eq_mod] using Nat.mod_lt 1 (Nat.two_pow_pos _))
    (fun _ _ _ _ _ _ => trinomialMul_lt _ _ _)
    (size := fun q => 2 * q.1.1)
    (by growth_poly)
    (fun q _ st _ hst => by
      have hsz : st.size ≤ 2 * q.1.1 := Nat.size_le.2 hst
      simpa [encNat_apply, Nat.size_eq_bits_len] using hsz)).1
  exact hfold.of_enc_eq fun _ => rfl

/-- One repeated-squaring accumulation step for Fermat inversion in `TrinomialField`. -/
def gfInvStep (r_tr : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (trinomialMul r_tr p.1 p.1, trinomialMul r_tr p.2 p.1)

/-- Field inversion on `TrinomialField` words via Fermat's theorem (`a ^ (2 ^ (2 * r_tr) - 2)`),
mapping `0 ↦ 0`. -/
def gfInvWord (r_tr a : ℕ) : ℕ :=
  if r_tr = 0 then 0
  else
    let m := 2 ^ (2 * r_tr) - 1
    let a0 := a &&& m
    let sq1 := trinomialMul r_tr a0 a0
    ((gfInvStep r_tr)^[2 * r_tr - 1] (sq1, 1 &&& m)).2

theorem gfInvWord_lt (r_tr a : ℕ) : gfInvWord r_tr a < 2 ^ (2 * r_tr) := by
  by_cases hr : r_tr = 0
  · simp [gfInvWord, hr]
  · simp only [gfInvWord, hr, ↓reduceIte]
    have hinv : ∀ k : ℕ, ((gfInvStep r_tr)^[k]
        (trinomialMul r_tr (a &&& (2 ^ (2 * r_tr) - 1)) (a &&& (2 ^ (2 * r_tr) - 1)),
          1 &&& (2 ^ (2 * r_tr) - 1))).1 < 2 ^ (2 * r_tr) ∧
        ((gfInvStep r_tr)^[k]
          (trinomialMul r_tr (a &&& (2 ^ (2 * r_tr) - 1)) (a &&& (2 ^ (2 * r_tr) - 1)),
            1 &&& (2 ^ (2 * r_tr) - 1))).2 < 2 ^ (2 * r_tr) := by
      intro k
      induction k with
      | zero =>
        refine ⟨trinomialMul_lt _ _ _, ?_⟩
        simpa [Nat.and_two_pow_sub_one_eq_mod] using Nat.mod_lt 1 (Nat.two_pow_pos _)
      | succ k _ =>
        rw [Function.iterate_succ_apply']
        exact ⟨trinomialMul_lt _ _ _, trinomialMul_lt _ _ _⟩
    exact (hinv (2 * r_tr - 1)).2

theorem gfInvWord_equivFin (t : ℕ) (x : TrinomialField t) :
    gfInvWord (3 ^ t) (TrinomialField.equivFin t x).val =
      (TrinomialField.equivFin t x⁻¹).val := by
  have hr : 3 ^ t ≠ 0 := pow_ne_zero t (by decide)
  have hxlt : (TrinomialField.equivFin t x).val < 2 ^ (2 * 3 ^ t) :=
    (TrinomialField.equivFin t x).isLt
  have hmask : (TrinomialField.equivFin t x).val &&& (2 ^ (2 * 3 ^ t) - 1) =
      (TrinomialField.equivFin t x).val := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hxlt]
  have hmask1 : 1 &&& (2 ^ (2 * 3 ^ t) - 1) = 1 := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (one_lt_two_pow_two_mul_three_pow t)]
  have hstep : ∀ k : ℕ,
      ((gfInvStep (3 ^ t))^[k]
        (trinomialMul (3 ^ t) (TrinomialField.equivFin t x).val (TrinomialField.equivFin t x).val,
          1)) =
        ((TrinomialField.equivFin t (x ^ (2 ^ (k + 1)))).val,
          (TrinomialField.equivFin t (x ^ (2 ^ (k + 1) - 2))).val) := by
    intro k
    induction k with
    | zero =>
      simp [Function.iterate_zero, id_eq, trinomialMul_equivFin, ← sq, equivFin_one_trinomial]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, gfInvStep, trinomialMul_equivFin, trinomialMul_equivFin]
      have hpow1 : x ^ 2 ^ (k + 1) * x ^ 2 ^ (k + 1) = x ^ 2 ^ (k + 1 + 1) := by
        rw [← pow_add]
        refine congrArg (fun e => x ^ e) ?_
        rw [pow_succ (2 : ℕ) (k + 1)]
        omega
      have hpow2 : x ^ (2 ^ (k + 1) - 2) * x ^ 2 ^ (k + 1) = x ^ (2 ^ (k + 1 + 1) - 2) := by
        have h2le : 2 ≤ 2 ^ (k + 1) := by
          simpa [pow_one] using Nat.pow_le_pow_right two_pos (by omega : 1 ≤ k + 1)
        rw [← pow_add]
        refine congrArg (fun e => x ^ e) ?_
        rw [pow_succ (2 : ℕ) (k + 1)]
        omega
      rw [hpow1, hpow2]
  simp only [gfInvWord, hr, ↓reduceIte, hmask, hmask1, hstep]
  have hpos : 1 ≤ 2 * 3 ^ t := by
    have := two_mul_three_pow_pos t
    omega
  rw [Nat.sub_add_cancel hpos]
  by_cases hx0 : x = 0
  · subst hx0
    have h2 : 2 ^ (2 * 3 ^ t) - 2 ≠ 0 := by
      have ht := two_mul_three_pow_pos t
      have h4 : 4 ≤ 2 ^ (2 * 3 ^ t) := by
        simpa [show (2 : ℕ) ^ 2 = 4 from rfl] using
          Nat.pow_le_pow_right two_pos (show 2 ≤ 2 * 3 ^ t by omega)
      omega
    simp [zero_pow h2]
  · have hfermat := Cslib.ForMathlib.FiniteField.pow_card_sub_two_eq_inv x hx0
    rw [TrinomialField.card] at hfermat
    rw [hfermat]

theorem computableInPolyTime_gfInvWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => gfInvWord p.1 p.2)
      (encProd encUnary encNat) encNat := by
  let init : ℕ × ℕ → ℕ × ℕ := fun p =>
    let m := 2 ^ (2 * p.1) - 1
    let a0 := p.2 &&& m
    (trinomialMul p.1 a0 a0, 1 &&& m)
  have hiter := (iterateWith_spec (encIn := encProd encUnary encNat)
    (encPar := encUnary) (encState := encProd encNat encNat)
    (par := Prod.fst) (count := fun p => 2 * p.1 - 1) (init := init) (step := gfInvStep)
    (by polytime) (by polytime) (by polytime [init]) (by polytime [gfInvStep])
    (fun p _ st => st.1 < 2 ^ (2 * p.1) ∧ st.2 < 2 ^ (2 * p.1))
    (fun p => ⟨trinomialMul_lt _ _ _, by
      simpa [init, Nat.and_two_pow_sub_one_eq_mod] using Nat.mod_lt 1 (Nat.two_pow_pos _)⟩)
    (fun _ _ _ _ _ => ⟨trinomialMul_lt _ _ _, trinomialMul_lt _ _ _⟩)
    (size := fun p => 6 * p.1 + 3)
    (by growth_poly)
    (fun p _ st _ hst => by
      have h1 : st.1.bits.length ≤ 2 * p.1 := Nat.size_eq_bits_len st.1 ▸ Nat.size_le.2 hst.1
      have h2 : st.2.bits.length ≤ 2 * p.1 := Nat.size_eq_bits_len st.2 ▸ Nat.size_le.2 hst.2
      enc_len [encNat_apply])).1
  have hfun : (fun p : ℕ × ℕ => gfInvWord p.1 p.2) = fun p =>
      if p.1 = 0 then 0 else ((gfInvStep p.1)^[2 * p.1 - 1] (init p)).2 := rfl
  rw [hfun]
  polytime

/-! ### 3. Dot product, polynomial evaluation, and `kernelVecWord` -/

/-- Dot product of field vectors (`encList encNat`). -/
def dotGFWord (r_tr : ℕ) (u v : List ℕ) : ℕ :=
  (List.range (min u.length v.length)).foldl
    (fun acc i => gfAddWord acc (trinomialMul r_tr (u.getD i 0) (v.getD i 0))) 0

theorem dotGFWord_lt (r_tr : ℕ) (u v : List ℕ) : dotGFWord r_tr u v < 2 ^ (2 * r_tr) := by
  dsimp only [dotGFWord]
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ (2 * r_tr) →
      (l.foldl (fun acc i => gfAddWord acc (trinomialMul r_tr (u.getD i 0) (v.getD i 0))) acc) <
        2 ^ (2 * r_tr) := by
    intro l acc hacc
    induction l generalizing acc with
    | nil => exact hacc
    | cons i l ih => exact ih _ (Nat.xor_lt_two_pow hacc (trinomialMul_lt _ _ _))
  exact hfold _ _ (Nat.two_pow_pos _)

theorem dotGFWord_equivFin (t n : ℕ) (x y : Fin n → TrinomialField t) :
    dotGFWord (3 ^ t)
        (List.ofFn fun i : Fin n => (TrinomialField.equivFin t (x i)).val)
        (List.ofFn fun i : Fin n => (TrinomialField.equivFin t (y i)).val) =
      (TrinomialField.equivFin t (x ⬝ᵥ y)).val := by
  dsimp only [dotGFWord]
  simp only [List.length_ofFn, min_self]
  have hpref : ∀ k : ℕ, ∀ hk : k ≤ n,
      (List.range k).foldl (fun acc i =>
        gfAddWord acc
          (trinomialMul (3 ^ t)
            ((List.ofFn fun j : Fin n => (TrinomialField.equivFin t (x j)).val).getD i 0)
            ((List.ofFn fun j : Fin n => (TrinomialField.equivFin t (y j)).val).getD i 0)))
        0 =
      (TrinomialField.equivFin t
        (∑ j : Fin k, x ⟨j.val, j.isLt.trans_le hk⟩ *
          y ⟨j.val, j.isLt.trans_le hk⟩)).val := by
    intro k hk
    induction k with
    | zero => simp [equivFin_zero_trinomial]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.sum_univ_castSucc, ih (Nat.le_of_succ_le hk)]
      have hk_lt : k < n := hk
      simp only [Fin.val_castSucc, Fin.val_last, getD_ofFn_eq, dite_eq_left hk_lt]
      rw [trinomialMul_equivFin, gfAddWord, ← TrinomialField.val_equivFin_add]
  simpa [dotProduct] using hpref n le_rfl

theorem computableInPolyTime_dotGFWord :
    ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => dotGFWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) (encList encNat))) encNat := by
  let encP := encProd encUnary (encProd (encList encNat) (encList encNat))
  have hfold := (foldlWith_spec (encIn := encP) (encA := encUnary) (encB := encNat)
    (encL := encList encUnary) (encP := encP)
    (par := id) (list := fun p => List.range (min p.2.1.length p.2.2.length))
    (init := fun _ => 0)
    (step := fun p acc i => gfAddWord acc (trinomialMul p.1 (p.2.1.getD i 0) (p.2.2.getD i 0)))
    (by polytime) (by polytime) (by polytime) (by polytime [gfAddWord])
    (fun p _ st => st < 2 ^ (2 * p.1))
    (fun _ => Nat.two_pow_pos _)
    (fun _ _ st _ _ hst => Nat.xor_lt_two_pow hst (trinomialMul_lt _ _ _))
    (size := fun p => 2 * p.1)
    (by growth_poly)
    (fun p _ st _ hst => by
      have hsz : st.size ≤ 2 * p.1 := Nat.size_le.2 hst
      simpa [encNat_apply, Nat.size_eq_bits_len] using hsz)).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Evaluate a univariate polynomial given by ascending `encNat` coefficients via Horner's rule. -/
def evalPolyGFWord (r_tr : ℕ) (cs : List ℕ) (α : ℕ) : ℕ :=
  cs.reverse.foldl
    (fun acc c => gfAddWord (c &&& (2 ^ (2 * r_tr) - 1)) (trinomialMul r_tr α acc)) 0

theorem evalPolyGFWord_lt (r_tr : ℕ) (cs : List ℕ) (α : ℕ) :
    evalPolyGFWord r_tr cs α < 2 ^ (2 * r_tr) := by
  suffices ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ (2 * r_tr) →
      l.foldl
        (fun acc c => gfAddWord (c &&& (2 ^ (2 * r_tr) - 1)) (trinomialMul r_tr α acc)) acc <
        2 ^ (2 * r_tr) from
    this cs.reverse 0 (Nat.two_pow_pos _)
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons c l ih =>
    intro acc _
    exact ih _ (Nat.xor_lt_two_pow
      (Nat.and_two_pow_sub_one_eq_mod c (2 * r_tr) ▸ Nat.mod_lt c (Nat.two_pow_pos _))
      (trinomialMul_lt _ _ _))

theorem evalPolyGFWord_equivFin (t : ℕ) (cs : List (TrinomialField t)) (α : TrinomialField t) :
    evalPolyGFWord (3 ^ t) (cs.map fun c => (TrinomialField.equivFin t c).val)
        (TrinomialField.equivFin t α).val =
      (TrinomialField.equivFin t ((polyOfCoeffs cs).eval α)).val := by
  induction cs with
  | nil => simp [evalPolyGFWord, polyOfCoeffs_nil, equivFin_zero_trinomial]
  | cons c cs ih =>
    rw [evalPolyGFWord, List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← evalPolyGFWord, ih, polyOfCoeffs_cons, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, trinomialMul_equivFin]
    have hmask : (TrinomialField.equivFin t c).val &&& (2 ^ (2 * 3 ^ t) - 1) =
        (TrinomialField.equivFin t c).val := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (TrinomialField.equivFin t c).isLt]
    rw [hmask, gfAddWord, ← TrinomialField.val_equivFin_add]

theorem computableInPolyTime_evalPolyGFWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => evalPolyGFWord p.1.1 p.2 p.1.2)
      (encProd (encProd encUnary encNat) (encList encNat)) encNat := by
  let encP := encProd encUnary encNat
  let encIn := encProd encP (encList encNat)
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encNat) (encB := encNat)
    (encL := encList encNat) (encP := encP)
    (par := Prod.fst) (list := fun p => p.2.reverse) (init := fun _ => 0)
    (step := fun rα acc c => gfAddWord (c &&& (2 ^ (2 * rα.1) - 1)) (trinomialMul rα.1 rα.2 acc))
    (by polytime) (by polytime) (by polytime) (by polytime [gfAddWord])
    (fun p _ st => st < 2 ^ (2 * p.1.1))
    (fun _ => Nat.two_pow_pos _)
    (fun p _ _ c _ _ => Nat.xor_lt_two_pow
      (Nat.and_two_pow_sub_one_eq_mod c (2 * p.1.1) ▸ Nat.mod_lt c (Nat.two_pow_pos _))
      (trinomialMul_lt _ _ _))
    (size := fun p => 2 * p.1.1)
    (by growth_poly)
    (fun p _ st _ hst => by
      have hsz : st.size ≤ 2 * p.1.1 := Nat.size_le.2 hst
      simpa [encNat_apply, Nat.size_eq_bits_len] using hsz)).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Composition rule registering `evalPolyGFWord` for `polytime` (`fun_prop`). -/
@[fun_prop]
theorem polyTime_evalPolyGFWord' {γ : Type} {enc : γ ↪ List Bool}
    {r α : γ → ℕ} {cs : γ → List ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hα : ComputableInPolyTime α enc encNat) :
    ComputableInPolyTime (fun x => evalPolyGFWord (r x) (cs x) (α x)) enc encNat :=
  computableInPolyTime_evalPolyGFWord.comp (g := fun x => ((r x, α x), cs x)) (by polytime)

/-- Initial identity basis for `kernelVecWord` of dimension `cols × cols`. -/
def identityBasisWord (r_tr cols : ℕ) : List (List ℕ) :=
  (List.range cols).map fun i =>
    (List.range cols).map fun j => if i = j then 1 &&& (2 ^ (2 * r_tr) - 1) else 0

/-- Row values vector `b` for `kernelStepWord`. -/
def kernelRowVals (r_tr : ℕ) (a : List ℕ) (N : List (List ℕ)) : List ℕ :=
  N.map fun ni => dotGFWord r_tr a ni

/-- Matrix update along pivot row `j` in `kernelStepWord`. -/
def kernelUpdateRows (r_tr : ℕ) (a : List ℕ) (N : List (List ℕ))
    (b : List ℕ) (j : ℕ) : List (List ℕ) :=
  let P := N.getD j []
  let invβ := gfInvWord r_tr (dotGFWord r_tr a P)
  let m := 2 ^ (2 * r_tr) - 1
  (List.range N.length).map fun i =>
    let c := trinomialMul r_tr (b.getD i 0) invβ
    let ni := N.getD i []
    (List.range ni.length).map fun col =>
      gfAddWord (ni.getD col 0 &&& m) (trinomialMul r_tr c (P.getD col 0))

/-- One elimination step on the candidate basis matrix `N` along row `a`. -/
def kernelStepWord (r_tr : ℕ) (a : List ℕ) (N : List (List ℕ)) : List (List ℕ) :=
  let b := kernelRowVals r_tr a N
  let nz := (List.range b.length).filter fun j => decide (b.getD j 0 ≠ 0)
  if nz.isEmpty then N
  else kernelUpdateRows r_tr a N b (nz.headD 0)

/-- Full Gaussian kernel elimination matching `Cslib.LinearAlgebra.kernelVec`. -/
def kernelVecWord (r_tr cols : ℕ) (rows : List (List ℕ)) : List ℕ :=
  let N := rows.foldl (fun N a => kernelStepWord r_tr a N) (identityBasisWord r_tr cols)
  let nz := (List.range N.length).filter fun i => decide ((N.getD i []).any (· != 0))
  if nz.isEmpty then List.replicate cols 0
  else N.getD (nz.headD 0) []

private def MatrixInv (r_tr cols : ℕ) (N : List (List ℕ)) : Prop :=
  N.length = cols ∧ ∀ row ∈ N, row.length = cols ∧ ∀ v ∈ row, v < 2 ^ (2 * r_tr)

private theorem matrixInv_identityBasisWord (r_tr cols : ℕ) :
    MatrixInv r_tr cols (identityBasisWord r_tr cols) := by
  refine ⟨by simp [identityBasisWord], fun row hrow => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
  refine ⟨by simp, fun v hv => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  split_ifs
  · simpa [Nat.and_two_pow_sub_one_eq_mod] using Nat.mod_lt 1 (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

private theorem matrixInv_kernelStepWord {r_tr cols : ℕ} (a : List ℕ) {N : List (List ℕ)}
    (hN : MatrixInv r_tr cols N) : MatrixInv r_tr cols (kernelStepWord r_tr a N) := by
  dsimp only [kernelStepWord]
  split_ifs
  · exact hN
  · dsimp only [kernelUpdateRows]
    refine ⟨by simp [hN.1], fun row hrow => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi_lt : i < N.length := by simpa using hi
    have hni_len : (N.getD i []).length = cols := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
      exact (hN.2 N[i] (List.getElem_mem hi_lt)).1
    refine ⟨by simp only [List.length_map, List.length_range]; exact hni_len, fun v hv => ?_⟩
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hv
    have hm : ((N.getD i []).getD col 0 &&& (2 ^ (2 * r_tr) - 1)) < 2 ^ (2 * r_tr) :=
      Nat.and_two_pow_sub_one_eq_mod _ (2 * r_tr) ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.xor_lt_two_pow hm (trinomialMul_lt _ _ _)

private theorem length_encList_matrixInv {r_tr cols : ℕ} {N : List (List ℕ)}
    (hN : MatrixInv r_tr cols N) :
    (encList (encList encNat) N).length ≤ cols * (2 * (cols * (4 * r_tr + 1)) + 1) := by
  refine (length_encList_le (encList encNat) N (b := cols * (4 * r_tr + 1))
    fun row hrow => ?_).trans (by simp [hN.1])
  have hrow' := hN.2 row hrow
  have h1 := length_encList_le encNat row (b := 2 * r_tr) fun v hv => by
    have hv_sz : v.size ≤ 2 * r_tr := Nat.size_le.2 (hrow'.2 v hv)
    simpa [encNat_apply, Nat.size_eq_bits_len] using hv_sz
  rw [hrow'.1] at h1
  exact h1.trans (Nat.mul_le_mul_left cols (by omega))

theorem computableInPolyTime_kernelStepWord :
    ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × List ℕ => kernelStepWord p.1.1 p.2 p.1.2)
      (encProd (encProd encUnary (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
  let encIn := encProd (encProd encUnary (encList (encList encNat))) (encList encNat)
  let bFun : (ℕ × List (List ℕ)) × List ℕ → List ℕ := fun p => kernelRowVals p.1.1 p.2 p.1.2
  let nzFun : (ℕ × List (List ℕ)) × List ℕ → List ℕ := fun p =>
    (List.range (bFun p).length).filter fun j => decide ((bFun p).getD j 0 ≠ 0)
  have hdot := computableInPolyTime_dotGFWord
  have hinv := computableInPolyTime_gfInvWord
  have hb : ComputableInPolyTime bFun encIn (encList encNat) := by
    polytime [bFun, kernelRowVals]
  have hnz : ComputableInPolyTime nzFun encIn (encList encUnary) := by
    polytime [nzFun]
  have hupd : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × List ℕ) × (List ℕ × ℕ) =>
        kernelUpdateRows q.1.1.1 q.1.2 q.1.1.2 q.2.1 q.2.2)
      (encProd encIn (encProd (encList encNat) encUnary)) (encList (encList encNat)) := by
    polytime [kernelUpdateRows, gfAddWord]
  have hupd_applied : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ =>
        kernelUpdateRows p.1.1 p.2 p.1.2 (bFun p) ((nzFun p).headD 0))
      encIn (encList (encList encNat)) :=
    hupd.comp (g := fun p => (p, (bFun p, (nzFun p).headD 0))) (by polytime)
  have hfun : (fun p : (ℕ × List (List ℕ)) × List ℕ => kernelStepWord p.1.1 p.2 p.1.2) =
      fun p => if (nzFun p).isEmpty then p.1.2
        else kernelUpdateRows p.1.1 p.2 p.1.2 (bFun p) ((nzFun p).headD 0) := rfl
  rw [hfun]
  polytime

theorem computableInPolyTime_kernelVecWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => kernelVecWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList (encList encNat))) (encList encNat) := by
  let encP := encProd encUnary encUnary
  let encIn := encProd encP (encList (encList encNat))
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encList encNat)
    (encB := encList (encList encNat)) (encL := encList (encList encNat))
    (encP := encUnary) (par := fun p => p.1.1) (list := Prod.snd)
    (init := fun p => identityBasisWord p.1.1 p.1.2) (step := fun r N a => kernelStepWord r a N)
    (by polytime) (by polytime) (by polytime [identityBasisWord])
    computableInPolyTime_kernelStepWord
    (fun p _ N => MatrixInv p.1.1 p.1.2 N)
    (fun p => matrixInv_identityBasisWord p.1.1 p.1.2)
    (fun _ _ _ a _ hN => matrixInv_kernelStepWord a hN)
    (size := fun p => p.1.2 * (2 * (p.1.2 * (4 * p.1.1 + 1)) + 1))
    (by growth_poly)
    (fun p _ N _ hN => length_encList_matrixInv hN)).1
  have hnz : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) =>
      let N := p.2.foldl (fun N a => kernelStepWord p.1.1 a N) (identityBasisWord p.1.1 p.1.2)
      (List.range N.length).filter fun i => decide ((N.getD i []).any (· != 0)))
      encIn (encList encUnary) := by
    have hpred : (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
        decide (((q.1.2.foldl (fun N a => kernelStepWord q.1.1.1 a N)
          (identityBasisWord q.1.1.1 q.1.1.2)).getD q.2 []).any (· != 0))) =
        fun q => ((q.1.2.foldl (fun N a => kernelStepWord q.1.1.1 a N)
          (identityBasisWord q.1.1.1 q.1.1.2)).getD q.2 []).any (· != 0) := by
      funext q
      exact Bool.decide_eq_true
    refine filterWithInput (by polytime) ?_
    rw [hpred]
    polytime
  have hzero : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) =>
      List.replicate p.1.2 0) encIn (encList encNat) := by
    have heq : (fun p : (ℕ × ℕ) × List (List ℕ) => List.replicate p.1.2 0) =
        fun p => (List.range p.1.2).map fun _ => 0 := by
      funext p
      simp [List.map_const']
    rw [heq]
    polytime
  polytime [kernelVecWord]

private theorem matrixInv_foldl_kernelStepWord {r_tr cols : ℕ} (rows : List (List ℕ)) :
    MatrixInv r_tr cols
      (rows.foldl (fun N a => kernelStepWord r_tr a N) (identityBasisWord r_tr cols)) := by
  have hfold : ∀ (l : List (List ℕ)) (N : List (List ℕ)), MatrixInv r_tr cols N →
      MatrixInv r_tr cols (l.foldl (fun N a => kernelStepWord r_tr a N) N) := by
    intro l N hN
    induction l generalizing N with
    | nil => exact hN
    | cons a l ih => exact ih _ (matrixInv_kernelStepWord a hN)
  exact hfold rows (identityBasisWord r_tr cols) (matrixInv_identityBasisWord r_tr cols)

theorem length_kernelVecWord {r_tr cols : ℕ} (rows : List (List ℕ)) :
    (kernelVecWord r_tr cols rows).length = cols := by
  have hinv := matrixInv_foldl_kernelStepWord (r_tr := r_tr) (cols := cols) rows
  dsimp only [kernelVecWord]
  set N := rows.foldl (fun N a => kernelStepWord r_tr a N) (identityBasisWord r_tr cols)
  set nz := (List.range N.length).filter fun i => decide ((N.getD i []).any (· != 0))
  by_cases hemp : nz.isEmpty
  · simp [hemp]
  · simp only [hemp]
    have hne : nz ≠ [] := by simpa [List.isEmpty_iff] using hemp
    have hmem : nz.headD 0 ∈ nz := by
      cases hnz : nz with
      | nil => exact absurd hnz hne
      | cons _ _ => simp [List.headD]
    have hlt : nz.headD 0 < N.length := List.mem_range.mp (List.mem_filter.mp hmem).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact (hinv.2 N[nz.headD 0] (List.getElem_mem hlt)).1

theorem kernelVecWord_lt {r_tr cols : ℕ} (rows : List (List ℕ))
    {v : ℕ} (hv : v ∈ kernelVecWord r_tr cols rows) : v < 2 ^ (2 * r_tr) := by
  have hinv := matrixInv_foldl_kernelStepWord (r_tr := r_tr) (cols := cols) rows
  dsimp only [kernelVecWord] at hv
  set N := rows.foldl (fun N a => kernelStepWord r_tr a N) (identityBasisWord r_tr cols)
  set nz := (List.range N.length).filter fun i => decide ((N.getD i []).any (· != 0))
  by_cases hemp : nz.isEmpty
  · simp only [hemp, ↓reduceIte, List.mem_replicate] at hv
    rw [hv.2]
    exact Nat.two_pow_pos _
  · simp only [hemp] at hv
    have hne : nz ≠ [] := by simpa [List.isEmpty_iff] using hemp
    have hmem : nz.headD 0 ∈ nz := by
      cases hnz : nz with
      | nil => exact absurd hnz hne
      | cons _ _ => simp [List.headD]
    have hlt : nz.headD 0 < N.length := List.mem_range.mp (List.mem_filter.mp hmem).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hv
    exact (hinv.2 N[nz.headD 0] (List.getElem_mem hlt)).2 v hv

private theorem kernelBasisUpTo_equivFin {t R cols : ℕ}
    (A : Matrix (Fin R) (Fin cols) (TrinomialField t)) (k : ℕ) (hk : k ≤ R) :
    ((List.ofFn fun i : Fin R => List.ofFn fun j : Fin cols =>
        (TrinomialField.equivFin t (A i j)).val).take k).foldl
      (fun N a => kernelStepWord (3 ^ t) a N) (identityBasisWord (3 ^ t) cols) =
      List.ofFn fun i : Fin cols => List.ofFn fun col : Fin cols =>
        (TrinomialField.equivFin t (LinearAlgebra.kernelBasisUpTo A k i col)).val := by
  have hmask1 : 1 &&& (2 ^ (2 * 3 ^ t) - 1) = 1 := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (one_lt_two_pow_two_mul_three_pow t)]
  induction k with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, LinearAlgebra.kernelBasisUpTo]
    refine List.ext_getElem (by simp [identityBasisWord]) fun i hi1 _ => ?_
    have hicols : i < cols := by simpa [identityBasisWord] using hi1
    simp only [identityBasisWord, List.getElem_map, List.getElem_range, List.getElem_ofFn, hmask1]
    refine List.ext_getElem (by simp) fun j hj1 _ => ?_
    have hjcols : j < cols := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Pi.single_apply]
    by_cases h : i = j
    · simp [h, equivFin_one_trinomial]
    · have hne_ij : (⟨j, hjcols⟩ : Fin cols) ≠ ⟨i, hicols⟩ :=
        fun he => h (Fin.ext_iff.mp he).symm
      simp [h, hne_ij, equivFin_zero_trinomial]
  | succ k ih =>
    have hk_lt : k < R := by omega
    rw [List.take_succ_eq_append_getElem (by simpa using hk_lt), List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk),
      LinearAlgebra.kernelBasisUpTo, dite_eq_left hk_lt]
    simp only [List.getElem_ofFn]
    set aF := A ⟨k, hk_lt⟩
    set NF := LinearAlgebra.kernelBasisUpTo A k
    let aW := List.ofFn fun j : Fin cols => (TrinomialField.equivFin t (aF j)).val
    let NW := List.ofFn fun i : Fin cols => List.ofFn fun col : Fin cols =>
      (TrinomialField.equivFin t (NF i col)).val
    let bF := LinearAlgebra.rowValues aF NF
    let bW := kernelRowVals (3 ^ t) aW NW
    have hb_eq : bW = List.ofFn fun i : Fin cols => (TrinomialField.equivFin t (bF i)).val := by
      refine List.ext_getElem (by simp [bW, kernelRowVals, NW]) fun i hi1 _ => ?_
      have hi_lt : i < cols := by simpa [bW, kernelRowVals, NW] using hi1
      simp only [bW, kernelRowVals, NW, List.getElem_map, List.getElem_ofFn]
      exact dotGFWord_equivFin t cols aF (NF ⟨i, hi_lt⟩)
    have hbf_zero : ∀ i : Fin cols, (bW.getD i.val 0 = 0) ↔ (bF i = 0) := fun i => by
      rw [hb_eq, getD_ofFn_eq, dite_eq_left i.isLt]
      exact ⟨fun h0 => (TrinomialField.equivFin t).injective
          (Fin.ext (h0.trans (equivFin_zero_trinomial t).symm)),
        fun h0 => by rw [h0, equivFin_zero_trinomial]⟩
    by_cases hb0 : bF = 0
    · have hemp : ((List.range bW.length).filter fun j => decide (bW.getD j 0 ≠ 0)).isEmpty =
          true := by
        rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
        intro j hj
        rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have hjlt : j < cols := by simpa [bW, kernelRowVals, NW] using hj.1
        exact hj.2 ((hbf_zero ⟨j, hjlt⟩).mpr (congrFun hb0 ⟨j, hjlt⟩))
      dsimp only [kernelStepWord]
      change (if ((List.range bW.length).filter fun j => decide (bW.getD j 0 ≠ 0)).isEmpty then
          NW else kernelUpdateRows (3 ^ t) aW NW bW _) = _
      rw [hemp, ite_eq_left rfl]
      refine List.ext_getElem (by simp [NW]) fun i hi1 _ => ?_
      have hi_lt : i < cols := by simpa [NW] using hi1
      have hrv0 : LinearAlgebra.rowValues aF NF ⟨i, hi_lt⟩ = 0 := congrFun hb0 _
      simp [NW, LinearAlgebra.kernelStep, hrv0]
    · obtain ⟨j0, hj0_ne, hj0_lt, hflags⟩ := LinearAlgebra.exists_firstFlags_eq_single hb0
      set nz := (List.range bW.length).filter fun j => decide (bW.getD j 0 ≠ 0)
      have hj_eq : nz.headD 0 = j0.val := by
        refine headD_filter_range_eq (fun j => decide (bW.getD j 0 ≠ 0)) j0.val
          (by simp [bW, kernelRowVals, NW])
          (decide_eq_true (fun h => hj0_ne ((hbf_zero j0).mp h)))
          (fun i hi => by
            have hilt : i < cols := hi.trans j0.isLt
            simp only [decide_eq_false_iff_not, ne_eq, not_not]
            exact (hbf_zero ⟨i, hilt⟩).mpr (hj0_lt ⟨i, hilt⟩ hi))
      have hne_emp : nz.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr
        ⟨j0.val, List.mem_filter.mpr ⟨List.mem_range.mpr (by simp [bW, kernelRowVals, NW]),
          decide_eq_true (fun h => hj0_ne ((hbf_zero j0).mp h))⟩⟩
      dsimp only [kernelStepWord]
      change (if nz.isEmpty then NW else kernelUpdateRows (3 ^ t) aW NW bW (nz.headD 0)) = _
      rw [hne_emp, ite_eq_right Bool.false_ne_true, hj_eq, kernelUpdateRows]
      have hP_eq : NW.getD j0.val [] =
          List.ofFn fun col : Fin cols => (TrinomialField.equivFin t (NF j0 col)).val := by
        rw [getD_ofFn_eq, dite_eq_left j0.isLt]
      have hpivot : LinearAlgebra.pivotVec aF NF = NF j0 := by
        rw [LinearAlgebra.pivotVec, hflags]
        simp [Pi.single_apply]
      refine List.ext_getElem (by simp [NW]) fun i hi1 _ => ?_
      have hi_lt : i < cols := by simpa [NW] using hi1
      simp only [NW, List.getElem_map, List.getElem_range, List.length_ofFn, List.getElem_ofFn]
      refine List.ext_getElem (by simp [dite_eq_left hi_lt]) fun col hcol1 _ => ?_
      have hcol_lt : col < cols := by simpa [getD_ofFn_eq, dite_eq_left hi_lt] using hcol1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hni_col : ((NW.getD i []).getD col 0 &&& (2 ^ (2 * 3 ^ t) - 1)) =
          (TrinomialField.equivFin t (NF ⟨i, hi_lt⟩ ⟨col, hcol_lt⟩)).val := by
        simp only [NW, getD_ofFn_eq, dite_eq_left hi_lt, dite_eq_left hcol_lt]
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (TrinomialField.equivFin t _).isLt]
      have hP_col : (NW.getD j0.val []).getD col 0 =
          (TrinomialField.equivFin t (NF j0 ⟨col, hcol_lt⟩)).val := by
        rw [hP_eq, getD_ofFn_eq, dite_eq_left hcol_lt]
      have hbi : bW.getD i 0 = (TrinomialField.equivFin t (bF ⟨i, hi_lt⟩)).val := by
        rw [hb_eq, getD_ofFn_eq, dite_eq_left hi_lt]
      have hinv : gfInvWord (3 ^ t) (dotGFWord (3 ^ t) aW (NW.getD j0.val [])) =
          (TrinomialField.equivFin t (bF j0)⁻¹).val := by
        rw [hP_eq, dotGFWord_equivFin, show aF ⬝ᵥ NF j0 = bF j0 from rfl, gfInvWord_equivFin]
      rw [hni_col, hP_col, hbi, hinv, trinomialMul_equivFin, trinomialMul_equivFin, gfAddWord,
        ← equivFin_sub_trinomial]
      simp only [LinearAlgebra.kernelStep, hpivot, div_eq_mul_inv, bF]
      rfl

theorem kernelVecWord_equivFin {t R cols : ℕ}
    (A : Matrix (Fin R) (Fin cols) (TrinomialField t)) :
    kernelVecWord (3 ^ t) cols
        (List.ofFn fun i : Fin R => List.ofFn fun j : Fin cols =>
          (TrinomialField.equivFin t (A i j)).val) =
      List.ofFn fun col : Fin cols =>
        (TrinomialField.equivFin t (LinearAlgebra.kernelVec A col)).val := by
  have hN : (List.ofFn fun i : Fin R => List.ofFn fun j : Fin cols =>
      (TrinomialField.equivFin t (A i j)).val).foldl
      (fun N a => kernelStepWord (3 ^ t) a N) (identityBasisWord (3 ^ t) cols) =
      List.ofFn fun i : Fin cols => List.ofFn fun col : Fin cols =>
        (TrinomialField.equivFin t (LinearAlgebra.kernelBasis A i col)).val := by
    have h := kernelBasisUpTo_equivFin A R le_rfl
    rw [List.take_of_length_le (by simp)] at h
    exact h
  dsimp only [kernelVecWord]
  rw [hN]
  set NW := List.ofFn fun i : Fin cols => List.ofFn fun col : Fin cols =>
    (TrinomialField.equivFin t (LinearAlgebra.kernelBasis A i col)).val
  let ind : Fin cols → TrinomialField t := fun i =>
    if LinearAlgebra.kernelBasis A i = 0 then 0 else 1
  have hany : ∀ i : Fin cols,
      (NW.getD i.val []).any (· != 0) = decide (LinearAlgebra.kernelBasis A i ≠ 0) := by
    intro i
    rw [getD_ofFn_eq, dite_eq_left i.isLt, eq_comm, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.any_eq_true, List.mem_ofFn, bne_iff_ne, ne_eq]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      ext col
      apply (TrinomialField.equivFin t).injective
      apply Fin.ext
      rw [Pi.zero_apply, equivFin_zero_trinomial]
      exact hall _ ⟨col, rfl⟩
    · rintro ⟨x, ⟨col, rfl⟩, hcol⟩ h0
      apply hcol
      rw [h0, Pi.zero_apply, equivFin_zero_trinomial]
  by_cases hind : ind = 0
  · have hemp : ((List.range NW.length).filter fun i =>
        decide ((NW.getD i []).any (· != 0))).isEmpty = true := by
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
      intro i hi
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
      have hilt : i < cols := by simpa [NW] using hi.1
      rw [hany ⟨i, hilt⟩, decide_eq_true_eq] at hi
      have hi0 := congrFun hind ⟨i, hilt⟩
      dsimp only [ind] at hi0
      split_ifs at hi0 with h0
      · exact hi.2 h0
      · exact one_ne_zero hi0
    rw [hemp, ite_eq_left rfl]
    rcases LinearAlgebra.sum_firstFlags_smul_eq ind (LinearAlgebra.kernelBasis A) with
      ⟨_, hsum⟩ | ⟨j, hj, _, _⟩
    · refine List.ext_getElem (by simp) fun col hcol1 _ => ?_
      have hcol_lt : col < cols := by simpa using hcol1
      simp only [List.getElem_replicate, List.getElem_ofFn, LinearAlgebra.kernelVec]
      change 0 = (TrinomialField.equivFin t ((∑ i, LinearAlgebra.firstFlags ind i •
        LinearAlgebra.kernelBasis A i) ⟨col, hcol_lt⟩)).val
      rw [hsum, Pi.zero_apply, equivFin_zero_trinomial]
    · exact absurd (congrFun hind j) hj
  · obtain ⟨j0, hj0_ne, hj0_lt, hflags⟩ := LinearAlgebra.exists_firstFlags_eq_single hind
    set nz := (List.range NW.length).filter fun i => decide ((NW.getD i []).any (· != 0))
    have hj0_true : decide ((NW.getD j0.val []).any (· != 0)) = true := by
      rw [decide_eq_true_eq, hany j0, decide_eq_true_eq]
      intro h0
      apply hj0_ne
      simp [ind, h0]
    have hj_eq : nz.headD 0 = j0.val := by
      refine headD_filter_range_eq (fun i => decide ((NW.getD i []).any (· != 0))) j0.val
        (by simp [NW]) hj0_true fun i hi => by
          have hilt : i < cols := hi.trans j0.isLt
          have h0 := hj0_lt ⟨i, hilt⟩ hi
          dsimp only [ind] at h0
          split_ifs at h0 with hk0
          · simp only [decide_eq_false_iff_not, hany ⟨i, hilt⟩, decide_eq_true_eq, not_not]
            exact hk0
          · exact absurd h0 one_ne_zero
    have hne_emp : nz.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      exact ⟨j0.val, List.mem_filter.mpr ⟨List.mem_range.mpr (by simp [NW]), hj0_true⟩⟩
    rw [hne_emp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change NW.getD (nz.headD 0) [] = _
    rw [hj_eq, getD_ofFn_eq, dite_eq_left j0.isLt]
    refine List.ext_getElem (by simp) fun col hcol1 _ => ?_
    have hcol_lt : col < cols := by simpa using hcol1
    simp only [List.getElem_ofFn, LinearAlgebra.kernelVec]
    change (TrinomialField.equivFin t (LinearAlgebra.kernelBasis A j0 ⟨col, hcol_lt⟩)).val =
      (TrinomialField.equivFin t ((∑ i, LinearAlgebra.firstFlags ind i •
        LinearAlgebra.kernelBasis A i) ⟨col, hcol_lt⟩)).val
    rw [hflags]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

end Cslib.Kolmogorov.KtNonBlackBox
