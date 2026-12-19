/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination.Internal.Features
import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.TensorHadamard
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Internal linear system `A`, explicit rational inverse, and dual vector for boundary elimination

Constructs the single-input row realization `rowInput` of the boundary-elimination matrix `matA`,
an explicit rational right-inverse `solveB` via the `d`-fold Kronecker basis transformation and
bidiagonal shift inverse, and the dual row vector `cVec` extracting `targetCol` with exact
cyclic-break magnitude `abs_cVec_cyc`. Imported privately by `BoundaryElimination`.
-/

namespace Cslib.BitString.BoundaryElimination.Internal

open Finset Matrix
open scoped BigOperators

/-! ### Boundary/interior partition and cyclic-shift helpers -/

private def eIdx (d t : ℕ) : Idx d t ≃ BdyIdx d t ⊕ IntIdx d t where
  toFun q :=
    if h : ∃ s : Fin d, q s = none then Sum.inl ⟨q, h⟩
    else Sum.inr fun s =>
      Option.get (q s) (Option.isSome_iff_ne_none.2 fun hq => h ⟨s, hq⟩)
  invFun
    | Sum.inl p => p.val
    | Sum.inr a => intEmbed a
  left_inv q := by
    by_cases h : ∃ s : Fin d, q s = none
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      funext s
      exact Option.some_get _
  right_inv x := by
    rcases x with ⟨q, hq⟩ | a
    · simp only [hq, ↓reduceDIte]
    · have hnot : ¬ ∃ s : Fin d, intEmbed a s = none := by
        rintro ⟨s, hs⟩
        exact Option.some_ne_none (a s) hs
      simp only [hnot, ↓reduceDIte]
      rfl

private theorem eIdx_bdy {d t : ℕ} (p : BdyIdx d t) : eIdx d t p.val = Sum.inl p :=
  (eIdx d t).apply_symm_apply (Sum.inl p)

private theorem eIdx_int {d t : ℕ} (a : IntIdx d t) : eIdx d t (intEmbed a) = Sum.inr a :=
  (eIdx d t).apply_symm_apply (Sum.inr a)

private theorem sum_idx_eq_sum_bdy_add_sum_int {d t : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Idx d t → β) :
    ∑ q : Idx d t, f q = (∑ p : BdyIdx d t, f p.val) + ∑ a : IntIdx d t, f (intEmbed a) := by
  rw [← (eIdx d t).symm.sum_comp, Fintype.sum_sum_type]
  rfl

private def zeroM (d t : ℕ) : Fin (M d t) := ⟨0, M_pos d t⟩

private theorem finRotate_last_of_pos {m : ℕ} (hm : 0 < m) :
    finRotate m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = ⟨0, hm⟩ := by
  cases m with
  | zero => omega
  | succ n => exact finRotate_last (n := n)

private theorem finRotate_lastM (d t : ℕ) :
    finRotate (M d t) (lastM d t) = zeroM d t :=
  finRotate_last_of_pos (M_pos d t)

private theorem apply_finRotate_eq_upperShift_of_pos {m : ℕ} (hm : 0 < m)
    (v : Fin m → ℚ) (j : Fin m) :
    v (finRotate m j) =
      (upperShiftMatrix ℚ m).mulVec v j +
        if j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then v ⟨0, hm⟩ else 0 := by
  cases m with
  | zero => omega
  | succ n =>
    rw [upperShiftMatrix_mulVec]
    change v (finRotate (n + 1) j) =
      (if h : j.val + 1 < n + 1 then v ⟨j.val + 1, h⟩ else 0) +
        if j = Fin.last n then v 0 else 0
    by_cases hj : j = Fin.last n
    · subst hj
      simp
    · have hlt : j.val < n :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h => hj (Fin.ext h)
      simp [finRotate_of_lt hlt, Nat.succ_lt_succ hlt, hj]

private theorem apply_finRotate_eq_upperShift {d t : ℕ} (v : Fin (M d t) → ℚ)
    (j : Fin (M d t)) :
    v (finRotate (M d t) j) =
      (upperShiftMatrix ℚ (M d t)).mulVec v j + if j = lastM d t then v (zeroM d t) else 0 :=
  apply_finRotate_eq_upperShift_of_pos (M_pos d t) v j

private noncomputable def eRowCol (d t : ℕ) : RowB d t ≃ ColB d t :=
  let eBool : BdyIdx d t × Bool ≃ BdyIdx d t ⊕ BdyIdx d t :=
    { toFun := fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      invFun := Sum.elim (·, false) (·, true)
      left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  let eBlock : (BdyIdx d t ⊕ IntIdx d t) ≃ Idx d t := (eIdx d t).symm
  (rowBEquivSum d t).trans <|
    ((Equiv.refl _).sumCongr (Equiv.sumAssoc (Fin (M d t)) (Fin (M d t)) Unit).symm).trans <|
      (eBool.sumCongr (((eInt d t).sumCongr (eInt d t)).sumCongr (Equiv.refl Unit))).trans <|
        (Equiv.sumAssoc _ _ _).symm.trans <|
          (Equiv.sumCongr
            ((Equiv.sumSumSumComm (BdyIdx d t) (BdyIdx d t) (IntIdx d t) (IntIdx d t)).trans
              (eBlock.sumCongr eBlock))
            (Equiv.refl Unit)).trans
            (Equiv.sumAssoc _ _ _)

/-! ### Kronecker product and 1D basis transformation -/

private abbrev kronD {α β : Type*} (d : ℕ) (K : Matrix α β ℚ) :
    Matrix (Fin d → α) (Fin d → β) ℚ :=
  Cslib.Tensor.piKronecker fun _ : Fin d => K

private def vVec (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => -1
  | none, some _ => 1
  | some _, none => 1
  | some a, some j => if j = a then 1 else -1

private def hVec (t : ℕ) : Matrix (Fin (2 ^ t)) (Option (Fin (2 ^ t))) ℚ
  | _, none => 0
  | a, some j => Matrix.sylvesterHadamard ℚ t a j

private def LInvMat (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => -1
  | none, some _ => (2 : ℚ)⁻¹
  | some _, none => 0
  | some a, some b => if a = b then (2 : ℚ)⁻¹ else 0

private def M1 (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => 1
  | none, some _ => 0
  | some _, none => -1
  | some a, some b => if a = b then 1 else 0

private def M1Inv (t : ℕ) : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 1
  | some a, some b => if a = b then 1 else 0

private theorem vVec_mul_LInvMat (t : ℕ) : vVec t * LInvMat t = M1 t := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases a with
  | none =>
    cases b <;> simp [vVec, LInvMat, M1]
  | some i =>
    cases b with
    | none => simp [vVec, LInvMat, M1]
    | some j =>
      simp only [vVec, LInvMat, M1, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        ring
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        ring

private theorem M1_mul_M1Inv (t : ℕ) : M1 t * M1Inv t = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
  cases a with
  | none => cases b <;> simp [M1, M1Inv]
  | some i =>
    cases b with
    | none =>
      simp only [M1, M1Inv, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, reduceCtorEq]
      ring
    | some j =>
      simp [M1, M1Inv]

private theorem hVec_mul_LInvMat (t : ℕ) (a : Fin (2 ^ t)) (b : Option (Fin (2 ^ t))) :
    (hVec t * LInvMat t) a b =
      match b with
      | none => 0
      | some j => (2 : ℚ)⁻¹ * Matrix.sylvesterHadamard ℚ t a j := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases b with
  | none => simp [hVec, LInvMat]
  | some j =>
    simp only [hVec, LInvMat, zero_mul, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring

private theorem kronD_int_int_of_diag {d t : ℕ}
    (K : Matrix (Option (Fin (2 ^ t))) (Option (Fin (2 ^ t))) ℚ) (c : ℚ)
    (hK : ∀ i j, K (some i) (some j) = if i = j then c else 0) (a b : IntIdx d t) :
    kronD d K (intEmbed a) (intEmbed b) = if a = b then c ^ d else 0 := by
  simp only [kronD, Cslib.Tensor.piKronecker_apply, intEmbed, hK]
  by_cases h : a = b
  · subst h
    simp
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

private theorem kronD_M1_bdy_int {d t : ℕ} (p : BdyIdx d t) (a : IntIdx d t) :
    kronD d (M1 t) p.val (intEmbed a) = 0 := by
  obtain ⟨s, hs⟩ := p.property
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, intEmbed, M1])

private theorem kronD_LInvMat_mulVec_int {d t : ℕ} (y : Idx d t → ℚ) (a : IntIdx d t) :
    (kronD d (LInvMat t)).mulVec y (intEmbed a) = ((2 : ℚ) ^ d)⁻¹ * y (intEmbed a) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hbdy : ∑ p : BdyIdx d t, kronD d (LInvMat t) (intEmbed a) p.val * y p.val = 0 :=
    Finset.sum_eq_zero fun p _ => by
      obtain ⟨s, hs⟩ := p.property
      have h0 : kronD d (LInvMat t) (intEmbed a) p.val = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, intEmbed, LInvMat])
      rw [h0, zero_mul]
  rw [hbdy, zero_add]
  simp only [kronD_int_int_of_diag (LInvMat t) 2⁻¹ (fun _ _ => rfl), inv_pow, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem kronD_hVec_LInvMat_mulVec {d t : ℕ} (y : Idx d t → ℚ) (i : Fin (M d t)) :
    ∑ q : Idx d t, (∏ s : Fin d, hVec t (eInt d t i s) (q s)) *
        (kronD d (LInvMat t)).mulVec y q =
      ((2 : ℚ) ^ d)⁻¹ *
        ∑ j : Fin (M d t), tensorHadamard ℚ d t i j * y (intEmbed (eInt d t j)) := by
  change (kronD d (hVec t)).mulVec ((kronD d (LInvMat t)).mulVec y) (eInt d t i) = _
  rw [Matrix.mulVec_mulVec, Cslib.Tensor.piKronecker_mul]
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hbdy : ∑ p : BdyIdx d t,
      Cslib.Tensor.piKronecker (fun _ => hVec t * LInvMat t) (eInt d t i) p.val * y p.val = 0 :=
    Finset.sum_eq_zero fun p _ => by
      obtain ⟨s, hs⟩ := p.property
      have h0 : Cslib.Tensor.piKronecker (fun _ => hVec t * LInvMat t) (eInt d t i) p.val = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hVec_mul_LInvMat, hs])
      rw [h0, zero_mul]
  rw [hbdy, zero_add, ← (eInt d t).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Cslib.Tensor.piKronecker_apply, intEmbed, hVec_mul_LInvMat, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, tensorHadamard_apply, mul_assoc]

/-! ### Single-input realization of `matA` -/

private def realizeRail (q : ℚ) (rail : Bool) : Bool :=
  if rail then decide (q ≠ 1) else decide (q = -1)

private theorem realizeRail_avg {q : ℚ} (hq : q = -1 ∨ q = 0 ∨ q = 1) :
    (sgnQ (realizeRail q false) + sgnQ (realizeRail q true)) / 2 = q := by
  rcases hq with rfl | rfl | rfl <;> simp [realizeRail, sgnQ] <;> norm_num

private def realizeBit (q : ℚ) : Bool := decide (q = -1)

private theorem realizeBit_sgn {q : ℚ} (hq : q = 1 ∨ q = -1) :
    sgnQ (realizeBit q) = q := by
  rcases hq with rfl | rfl <;> norm_num [realizeBit, sgnQ]

private def realizeS4 (q : ℚ) (j : Fin 4) : Bool :=
  if q = 1 then false
  else if q = 1 / 2 then decide (j.val = 3)
  else if q = 0 then decide (2 ≤ j.val)
  else if q = -1 / 2 then decide (1 ≤ j.val)
  else true

private theorem realizeS4_avg {q : ℚ}
    (hq : q = 1 ∨ q = 1 / 2 ∨ q = 0 ∨ q = -1 / 2 ∨ q = -1) :
    (∑ j : Fin 4, sgnQ (realizeS4 q j)) / 4 = q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, realizeS4, sgnQ] <;>
    norm_num

private def negAtZero {d t : ℕ} (hd : 1 ≤ d) (s : Fin d) (v : Option (Fin (2 ^ t)) → ℚ) :
    Option (Fin (2 ^ t)) → ℚ :=
  if s = ⟨0, by omega⟩ then fun o => -v o else v

private noncomputable def rowRailTarget {d t : ℕ} (hd : 1 ≤ d) (blk : RailBlock)
    (r : RowB d t) (s : Fin d) : Option (Fin (2 ^ t)) → ℚ :=
  match blk, r with
  | .X, .bdy p _ => vVec t (p.val s)
  | .X, .top i => hVec t (eInt d t i s)
  | .X, .bot i => negAtZero hd s (vVec t (some (eInt d t i s)))
  | .X, .cyc => vVec t none
  | .U, .bdy p false => vVec t (p.val s)
  | .U, .bdy p true => negAtZero hd s (vVec t (p.val s))
  | .U, .top i => vVec t (some (eInt d t ((finRotate (M d t)).symm i) s))
  | .U, .bot i => hVec t (eInt d t i s)
  | .U, .cyc => vVec t (some (eInt d t (lastM d t) s))

private noncomputable def rowSTarget {d t : ℕ} (hd : 1 ≤ d) (r : RowB d t) (s : Fin d) : ℚ :=
  match r with
  | .bdy _ _ | .top _ => 0
  | .bot i =>
    if s = ⟨0, by omega⟩ then -(1 / 2 : ℚ) * tensorHadamard ℚ d t i (lastM d t) else 1 / 2
  | .cyc => if s = ⟨0, by omega⟩ then -1 else 1

/-- Explicit Boolean input `Z^{(r)} : VarB d t → Bool` realizing row `r` of `matA`. -/
public noncomputable def rowInput {d t : ℕ} (hd : 1 ≤ d) (r : RowB d t) : VarB d t → Bool
  | .x0 s rail => realizeRail (rowRailTarget hd .X r s none) rail
  | .xInt s i => realizeBit (rowRailTarget hd .X r s (some i))
  | .u0 s rail => realizeRail (rowRailTarget hd .U r s none) rail
  | .uInt s i => realizeBit (rowRailTarget hd .U r s (some i))
  | .sBit s j => realizeS4 (rowSTarget hd r s) j

private theorem vVec_pm_one (t : ℕ) (a b : Option (Fin (2 ^ t))) :
    vVec t a b = 1 ∨ vVec t a b = -1 := by
  cases a with
  | none => cases b <;> simp [vVec]
  | some i =>
    cases b with
    | none => exact Or.inl rfl
    | some j => simp only [vVec]; split_ifs <;> simp

private theorem negAtZero_pm_one {d t : ℕ} (hd : 1 ≤ d) (s : Fin d)
    {v : Option (Fin (2 ^ t)) → ℚ} {o : Option (Fin (2 ^ t))} (h : v o = 1 ∨ v o = -1) :
    negAtZero hd s v o = 1 ∨ negAtZero hd s v o = -1 := by
  dsimp only [negAtZero]
  split_ifs
  · rcases h with h | h <;> simp [h]
  · exact h

private theorem rowRailTarget_pm_one_or_zero {d t : ℕ} (hd : 1 ≤ d) (blk : RailBlock)
    (r : RowB d t) (s : Fin d) :
    (rowRailTarget hd blk r s none = -1 ∨ rowRailTarget hd blk r s none = 0 ∨
      rowRailTarget hd blk r s none = 1) ∧
    (∀ j, rowRailTarget hd blk r s (some j) = 1 ∨
      rowRailTarget hd blk r s (some j) = -1) := by
  have ofPmOne {v : Option (Fin (2 ^ t)) → ℚ} (hv : ∀ o', v o' = 1 ∨ v o' = -1) :
      (v none = -1 ∨ v none = 0 ∨ v none = 1) ∧
      (∀ j, v (some j) = 1 ∨ v (some j) = -1) :=
    ⟨(hv none).elim (Or.inr ∘ Or.inr) Or.inl, fun j => hv (some j)⟩
  have fromH (a : Fin (2 ^ t)) :
      (hVec t a none = -1 ∨ hVec t a none = 0 ∨ hVec t a none = 1) ∧
      (∀ j, hVec t a (some j) = 1 ∨ hVec t a (some j) = -1) :=
    ⟨Or.inr (Or.inl rfl),
     fun j => Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℚ t a j⟩
  cases blk with
  | X =>
    cases r with
    | bdy p _ => exact ofPmOne (vVec_pm_one t (p.val s))
    | top i => exact fromH (eInt d t i s)
    | bot i => exact ofPmOne fun o' => negAtZero_pm_one hd s (vVec_pm_one t _ o')
    | cyc => exact ofPmOne (vVec_pm_one t none)
  | U =>
    cases r with
    | bdy p b =>
      cases b with
      | false => exact ofPmOne (vVec_pm_one t (p.val s))
      | true => exact ofPmOne fun o' => negAtZero_pm_one hd s (vVec_pm_one t (p.val s) o')
    | top i => exact ofPmOne (vVec_pm_one t _)
    | bot i => exact fromH (eInt d t i s)
    | cyc => exact ofPmOne (vVec_pm_one t _)

private theorem railFeat_rowInput {d t : ℕ} (hd : 1 ≤ d) (blk : RailBlock)
    (r : RowB d t) (s : Fin d) :
    railFeat blk (rowInput hd r) s = rowRailTarget hd blk r s := by
  funext o
  cases o with
  | none =>
    cases blk <;> exact realizeRail_avg (rowRailTarget_pm_one_or_zero hd _ r s).1
  | some j =>
    cases blk <;> exact realizeBit_sgn ((rowRailTarget_pm_one_or_zero hd _ r s).2 j)

private theorem sBar_rowInput {d t : ℕ} (hd : 1 ≤ d) (r : RowB d t) (s : Fin d) :
    sBar (rowInput hd r) s = rowSTarget hd r s := by
  simp only [sBar, rowInput]
  refine realizeS4_avg ?_
  cases r with
  | bdy _ _ | top _ => exact Or.inr (Or.inr (Or.inl rfl))
  | bot i =>
    simp only [rowSTarget]
    split_ifs
    · rcases tensorHadamard_apply_eq_one_or_neg_one ℚ d t i (lastM d t) with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, mul_one, neg_div]))))
      · exact Or.inr (Or.inl (by rw [h, mul_neg_one, neg_neg]))
    · exact Or.inr (Or.inl rfl)
  | cyc =>
    simp only [rowSTarget]
    split_ifs
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inl rfl

/-- The `(2 P + 1) × (2 P + 1)` matrix `A` whose rows are `PhiQ (rowInput hd r)`. -/
@[expose] public noncomputable def matA {d t : ℕ} (hd : 1 ≤ d) :
    Matrix (RowB d t) (ColB d t) ℚ :=
  fun r j => PhiQ (rowInput hd r) j

private theorem prod_neg_at {d : ℕ} (s0 : Fin d) (f : Fin d → ℚ) :
    (∏ s : Fin d, if s = s0 then -f s else f s) = -∏ s : Fin d, f s := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ s0)]
  simp only [↓reduceIte, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun s hs => ?_
  simp only [(Finset.mem_erase.1 hs).left, ↓reduceIte]

/-! ### Explicit rational inverse `solveB` and exact cyclic-break entry -/

private def LInvLift {d t : ℕ} (yX yU : Idx d t → ℚ) (γ : ℚ) : ColB d t → ℚ
  | Sum.inl q => (kronD d (LInvMat t)).mulVec yX q
  | Sum.inr (Sum.inl q) => (kronD d (LInvMat t)).mulVec yU q
  | Sum.inr (Sum.inr ()) => γ

private theorem matA_mulVec_LInvLift_expand {d t : ℕ} (hd : 1 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (r : RowB d t) :
    (matA hd).mulVec (LInvLift yX yU γ) r =
      (∑ q : Idx d t, (∏ s : Fin d, rowRailTarget hd .X r s (q s)) *
        (kronD d (LInvMat t)).mulVec yX q) +
      (∑ q : Idx d t, (∏ s : Fin d, rowRailTarget hd .U r s (q s)) *
        (kronD d (LInvMat t)).mulVec yU q) +
      (∏ s : Fin d, rowSTarget hd r s) * γ := by
  simp only [Matrix.mulVec, dotProduct, matA, Fintype.sum_sum_type, Fintype.sum_unique,
    PhiQ, railFeat_rowInput, sBar_rowInput, LInvLift, add_assoc]

private theorem sum_vVec_mul_LInv {d t : ℕ} (p : Idx d t) (y : Idx d t → ℚ) :
    ∑ q : Idx d t, (∏ s : Fin d, vVec t (p s) (q s)) *
        (kronD d (LInvMat t)).mulVec y q =
      (kronD d (M1 t)).mulVec y p := by
  change (kronD d (vVec t)).mulVec ((kronD d (LInvMat t)).mulVec y) p = _
  rw [Matrix.mulVec_mulVec, Cslib.Tensor.piKronecker_mul, vVec_mul_LInvMat]

private theorem sum_negAtZero_vVec_mul_LInv {d t : ℕ} (hd : 1 ≤ d) (p : Idx d t)
    (y : Idx d t → ℚ) :
    ∑ q : Idx d t, (∏ s : Fin d, negAtZero hd s (vVec t (p s)) (q s)) *
        (kronD d (LInvMat t)).mulVec y q =
      -(kronD d (M1 t)).mulVec y p := by
  have hterm (q : Idx d t) :
      (∏ s : Fin d, negAtZero hd s (vVec t (p s)) (q s)) = -∏ s : Fin d, vVec t (p s) (q s) := by
    rw [← prod_neg_at (⟨0, by omega⟩ : Fin d) (fun s => vVec t (p s) (q s))]
    exact Finset.prod_congr rfl fun s _ => by dsimp only [negAtZero]; split_ifs <;> rfl
  simp only [hterm, neg_mul, Finset.sum_neg_distrib, sum_vVec_mul_LInv]

private theorem matA_mulVec_bdy {d t : ℕ} (hd : 1 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (p : BdyIdx d t) (sign : Bool) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bdy p sign) =
      if sign then (kronD d (M1 t)).mulVec yX p.val - (kronD d (M1 t)).mulVec yU p.val
      else (kronD d (M1 t)).mulVec yX p.val + (kronD d (M1 t)).mulVec yU p.val := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  cases sign
  · simp only [rowRailTarget, rowSTarget, sum_vVec_mul_LInv, hzero, zero_mul, add_zero,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [rowRailTarget, rowSTarget, sum_vVec_mul_LInv, sum_negAtZero_vVec_mul_LInv, hzero,
      zero_mul, add_zero, sub_eq_add_neg, ↓reduceIte]

private theorem matA_mulVec_top {d t : ℕ} (hd : 1 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (i : Fin (M d t)) :
    (matA hd).mulVec (LInvLift yX yU γ) (.top i) =
      ((2 : ℚ) ^ d)⁻¹ *
        (∑ j : Fin (M d t), tensorHadamard ℚ d t i j * yX (intEmbed (eInt d t j))) +
      (kronD d (M1 t)).mulVec yU (intEmbed (eInt d t ((finRotate (M d t)).symm i))) := by
  have hzero : (∏ _s : Fin d, (0 : ℚ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget, hzero, zero_mul, add_zero]
  exact congrArg₂ (· + ·) (kronD_hVec_LInvMat_mulVec yX i)
    (sum_vVec_mul_LInv (intEmbed (eInt d t ((finRotate (M d t)).symm i))) yU)

private theorem matA_mulVec_bot {d t : ℕ} (hd : 1 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) (i : Fin (M d t)) :
    (matA hd).mulVec (LInvLift yX yU γ) (.bot i) =
      -(kronD d (M1 t)).mulVec yX (intEmbed (eInt d t i)) +
      ((2 : ℚ) ^ d)⁻¹ *
        (∑ j : Fin (M d t), tensorHadamard ℚ d t i j * yU (intEmbed (eInt d t j))) -
      ((2 : ℚ) ^ d)⁻¹ * tensorHadamard ℚ d t i (lastM d t) * γ := by
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget]
  have hX := sum_negAtZero_vVec_mul_LInv hd (intEmbed (eInt d t i)) yX
  dsimp only [intEmbed] at hX
  have hfac (s : Fin d) :
      (if s = ⟨0, by omega⟩ then -(1 / 2 : ℚ) * tensorHadamard ℚ d t i (lastM d t) else 1 / 2) =
        (2 : ℚ)⁻¹ * (if s = ⟨0, by omega⟩ then -tensorHadamard ℚ d t i (lastM d t) else 1) := by
    split_ifs <;> ring
  rw [hX, kronD_hVec_LInvMat_mulVec]
  simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem matA_mulVec_cyc {d t : ℕ} (hd : 1 ≤ d)
    (yX yU : Idx d t → ℚ) (γ : ℚ) :
    (matA hd).mulVec (LInvLift yX yU γ) .cyc =
      (kronD d (M1 t)).mulVec yX (fun _ => none) +
      (kronD d (M1 t)).mulVec yU (intEmbed (eInt d t (lastM d t))) - γ := by
  rw [matA_mulVec_LInvLift_expand]
  simp only [rowRailTarget, rowSTarget]
  have hX := sum_vVec_mul_LInv (fun _ : Fin d => (none : Option (Fin (2 ^ t)))) yX
  have hU := sum_vVec_mul_LInv (intEmbed (eInt d t (lastM d t))) yU
  dsimp only [intEmbed] at hU
  have hS : (∏ s : Fin d, if s = ⟨0, by omega⟩ then (-1 : ℚ) else 1) = -1 := by
    simpa only [Finset.prod_const_one] using prod_neg_at (⟨0, by omega⟩ : Fin d) (fun _ => (1 : ℚ))
  rw [hX, hU, hS]
  ring

private noncomputable def bdyProjLin (d t : ℕ) (sgn : ℚ) :
    (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ) :=
  LinearMap.pi fun p =>
    (2 : ℚ)⁻¹ • (LinearMap.proj (.bdy p false) + sgn • LinearMap.proj (.bdy p true))

private noncomputable def yBdyLin (d t : ℕ) (sgn : ℚ) :
    (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ) :=
  (Matrix.of fun q p : BdyIdx d t => kronD d (M1Inv t) q.val p.val).mulVecLin.comp
    (bdyProjLin d t sgn)

private noncomputable def bdyDotLin {d t : ℕ} (w : BdyIdx d t → ℚ) :
    (BdyIdx d t → ℚ) →ₗ[ℚ] ℚ :=
  ∑ q : BdyIdx d t, w q • LinearMap.proj q

private noncomputable def tb1Lin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  LinearMap.pi (fun i => LinearMap.proj (.top i)) -
    (Matrix.of fun (i : Fin (M d t)) (q : BdyIdx d t) =>
      kronD d (M1 t) (intEmbed (eInt d t ((finRotate (M d t)).symm i))) q.val).mulVecLin.comp
      (yBdyLin d t (-1))

private noncomputable def tb2Lin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  LinearMap.pi (fun i => LinearMap.proj (.bot i)) +
    (Matrix.of fun (i : Fin (M d t)) (q : BdyIdx d t) =>
      kronD d (M1 t) (intEmbed (eInt d t i)) q.val).mulVecLin.comp
      (yBdyLin d t 1)

private noncomputable def tb0Lin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj .cyc -
    ((bdyDotLin fun q => kronD d (M1 t) (fun _ => none) q.val).comp (yBdyLin d t 1) +
     (bdyDotLin fun q => kronD d (M1 t) (intEmbed (eInt d t (lastM d t))) q.val).comp
       (yBdyLin d t (-1)))

private noncomputable def rhsLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  ((4 : ℚ) ^ d)⁻¹ • ((tensorHadamard ℚ d t).mulVecLin.comp (tb2Lin d t)) +
  ((2 : ℚ) ^ d)⁻¹ • (tb1Lin d t) -
  ((((M d t : ℚ) / (4 : ℚ) ^ d) / (2 : ℚ) ^ d) • tb0Lin d t).smulRight
    (Pi.single (lastM d t) (1 : ℚ))

private noncomputable def betaLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  (bidiagInv ℚ (M d t) ((M d t : ℚ) / (4 : ℚ) ^ d)).mulVecLin.comp (rhsLin d t)

private noncomputable def alphaLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ) :=
  (M d t : ℚ)⁻¹ • ((tensorHadamard ℚ d t).mulVecLin.comp (tb1Lin d t - (2 : ℚ) ^ d • betaLin d t))

private noncomputable def gammaLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] ℚ :=
  (2 : ℚ) ^ d • (LinearMap.proj (zeroM d t)).comp (betaLin d t) - tb0Lin d t

private noncomputable def yIdxLin (d t : ℕ)
    (fb : (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ))
    (fi : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ))
    (π : Equiv.Perm (Fin (M d t))) :
    (RowB d t → ℚ) →ₗ[ℚ] (Idx d t → ℚ) where
  toFun b q :=
    match eIdx d t q with
    | Sum.inl p => fb b p
    | Sum.inr a => (2 : ℚ) ^ d * fi b (π ((eInt d t).symm a))
  map_add' b₁ b₂ := by
    funext q
    cases h : eIdx d t q <;> simp only [h, map_add, Pi.add_apply, mul_add]
  map_smul' c b := by
    funext q
    cases h : eIdx d t q <;>
      simp only [h, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private noncomputable abbrev yXLin (d t : ℕ) :=
  yIdxLin d t (yBdyLin d t 1) (alphaLin d t) (Equiv.refl _)

private noncomputable abbrev yULin (d t : ℕ) :=
  yIdxLin d t (yBdyLin d t (-1)) (betaLin d t) (finRotate (M d t))

private noncomputable def solveBLin (d t : ℕ) : (RowB d t → ℚ) →ₗ[ℚ] (ColB d t → ℚ) where
  toFun b := LInvLift (yXLin d t b) (yULin d t b) (gammaLin d t b)
  map_add' b₁ b₂ := by
    funext j
    rcases j with q | (q | ⟨⟩) <;>
      simp only [LInvLift, map_add, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c b := by
    funext j
    rcases j with q | (q | ⟨⟩) <;>
      simp only [LInvLift, map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]

/-- Explicit rational right-inverse solver `solveB d t b` for `matA`. -/
public noncomputable def solveB (d t : ℕ) (b : RowB d t → ℚ) : ColB d t → ℚ :=
  solveBLin d t b

private theorem kronD_M1_mulVec_bdy {d t : ℕ} (y : Idx d t → ℚ) (p0 : BdyIdx d t) :
    (kronD d (M1 t)).mulVec y p0.val =
      ∑ q : BdyIdx d t, kronD d (M1 t) p0.val q.val * y q.val := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  have hint : ∑ a : IntIdx d t, kronD d (M1 t) p0.val (intEmbed a) * y (intEmbed a) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [kronD_M1_bdy_int, zero_mul]
  rw [hint, add_zero]

private theorem kronD_M1_mulVec_bdy_inv {d t : ℕ} (f : BdyIdx d t → ℚ)
    (y : Idx d t → ℚ)
    (hy : ∀ q : BdyIdx d t, y q.val = ∑ p : BdyIdx d t, kronD d (M1Inv t) q.val p.val * f p)
    (p0 : BdyIdx d t) :
    (kronD d (M1 t)).mulVec y p0.val = f p0 := by
  rw [kronD_M1_mulVec_bdy]
  simp only [hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (p : BdyIdx d t) :
      ∑ q : BdyIdx d t, kronD d (M1 t) p0.val q.val * (kronD d (M1Inv t) q.val p.val * f p) =
        if p0 = p then f p else 0 := by
    rw [show ∑ q : BdyIdx d t, kronD d (M1 t) p0.val q.val * (kronD d (M1Inv t) q.val p.val * f p) =
        (kronD d (M1 t)).mulVec (fun q => kronD d (M1Inv t) q p.val) p0.val * f p by
      rw [kronD_M1_mulVec_bdy, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    have hmul : (kronD d (M1 t)).mulVec (fun q => kronD d (M1Inv t) q p.val) p0.val =
        (kronD d (M1 t) * kronD d (M1Inv t)) p0.val p.val := rfl
    rw [hmul, Cslib.Tensor.piKronecker_mul, M1_mul_M1Inv, Cslib.Tensor.piKronecker_one,
      Matrix.one_apply]
    simp only [Subtype.ext_iff.symm, ite_mul, one_mul, zero_mul]
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem kronD_M1_mulVec_int_split {d t : ℕ} (y : Idx d t → ℚ) (a : IntIdx d t) :
    (kronD d (M1 t)).mulVec y (intEmbed a) =
      (∑ q : BdyIdx d t, kronD d (M1 t) (intEmbed a) q.val * y q.val) + y (intEmbed a) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_idx_eq_sum_bdy_add_sum_int]
  congr 1
  simp only [kronD_int_int_of_diag (M1 t) 1 (fun _ _ => rfl), one_pow, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem yIdxLin_bdy {d t : ℕ}
    (fb : (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ))
    (fi : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ))
    (π : Equiv.Perm (Fin (M d t))) (b : RowB d t → ℚ) (p : BdyIdx d t) :
    yIdxLin d t fb fi π b p.val = fb b p := by
  simp only [yIdxLin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_bdy]

private theorem yIdxLin_int {d t : ℕ}
    (fb : (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ))
    (fi : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ))
    (π : Equiv.Perm (Fin (M d t))) (b : RowB d t → ℚ) (j : Fin (M d t)) :
    yIdxLin d t fb fi π b (intEmbed (eInt d t j)) = (2 : ℚ) ^ d * fi b (π j) := by
  simp only [yIdxLin, LinearMap.coe_mk, AddHom.coe_mk, eIdx_int, Equiv.symm_apply_apply]

private theorem hadamard_yIdxLin_sum {d t : ℕ}
    (fb : (RowB d t → ℚ) →ₗ[ℚ] (BdyIdx d t → ℚ))
    (fi : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ))
    (π : Equiv.Perm (Fin (M d t))) (b : RowB d t → ℚ) (i : Fin (M d t)) :
    ((2 : ℚ) ^ d)⁻¹ * ∑ j : Fin (M d t),
        tensorHadamard ℚ d t i j * yIdxLin d t fb fi π b (intEmbed (eInt d t j)) =
      ∑ j : Fin (M d t), tensorHadamard ℚ d t i j * fi b (π j) := by
  have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [yIdxLin_int]
  field_simp

private theorem yIdxLin_yBdyLin {d t : ℕ} (sgn : ℚ)
    (fi : (RowB d t → ℚ) →ₗ[ℚ] (Fin (M d t) → ℚ))
    (π : Equiv.Perm (Fin (M d t))) (b : RowB d t → ℚ) (q : BdyIdx d t) :
    yIdxLin d t (yBdyLin d t sgn) fi π b q.val =
      ∑ p' : BdyIdx d t, kronD d (M1Inv t) q.val p'.val * bdyProjLin d t sgn b p' :=
  (yIdxLin_bdy _ _ _ b q).trans (by simp [yBdyLin, Matrix.mulVec, dotProduct])

private theorem matA_mulVec_solveBLin {d t : ℕ} (hd : 1 ≤ d) (b : RowB d t → ℚ) :
    (matA hd).mulVec (solveBLin d t b) = b := by
  have hM_ne : (M d t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (M_pos d t).ne'
  funext r
  change (matA hd).mulVec (LInvLift (yXLin d t b) (yULin d t b) (gammaLin d t b)) r = b r
  cases r with
  | bdy p sign =>
    rw [matA_mulVec_bdy hd, kronD_M1_mulVec_bdy_inv _ _ (yIdxLin_yBdyLin 1 _ _ b) p,
      kronD_M1_mulVec_bdy_inv _ _ (yIdxLin_yBdyLin (-1) _ _ b) p]
    cases sign <;> simp [bdyProjLin] <;> ring
  | top i =>
    rw [matA_mulVec_top hd, kronD_M1_mulVec_int_split, hadamard_yIdxLin_sum]
    have hHalpha : (tensorHadamard ℚ d t).mulVec (alphaLin d t b) =
        tb1Lin d t b - (2 : ℚ) ^ d • betaLin d t b := by
      simp only [alphaLin, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec_smul, tensorHadamard_mulVec_mulVec, smul_smul,
        inv_mul_cancel₀ hM_ne, one_smul]
    change (tensorHadamard ℚ d t).mulVec (alphaLin d t b) i + _ = b (.top i)
    rw [hHalpha, yIdxLin_int, (finRotate (M d t)).apply_symm_apply]
    simp [yIdxLin_bdy, tb1Lin, Matrix.mulVec, dotProduct]
  | bot i =>
    let H := tensorHadamard ℚ d t
    let β := betaLin d t b
    let ρ : ℚ := (M d t : ℚ) / (4 : ℚ) ^ d
    have h4_eq : (4 : ℚ) ^ d = (2 : ℚ) ^ d * (2 : ℚ) ^ d := by
      rw [← mul_pow]
      norm_num
    have hbidiag : (1 + ρ • upperShiftMatrix ℚ (M d t)).mulVec β = rhsLin d t b := by
      simp only [β, betaLin, LinearMap.comp_apply, Matrix.mulVecLin_apply, ρ, Matrix.mulVec_mulVec,
        one_add_smul_upperShiftMatrix_mul_bidiagInv, Matrix.one_mulVec]
    have hHbeta := congrFun (congrArg H.mulVec hbidiag) i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, rhsLin, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.smulRight_apply, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      tensorHadamard_mulVec_mulVec, Matrix.mulVec_single_one, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply, H] at hHbeta
    rw [matA_mulVec_bot hd, kronD_M1_mulVec_int_split, hadamard_yIdxLin_sum]
    have hUsum :
        ∑ j : Fin (M d t), H i j * β (finRotate (M d t) j) =
          H.mulVec ((upperShiftMatrix ℚ (M d t)).mulVec β) i + H i (lastM d t) * β (zeroM d t) := by
      simp only [apply_finRotate_eq_upperShift, mul_add, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
    rw [hUsum, yIdxLin_int, Equiv.refl_apply]
    apply mul_left_cancel₀ (div_ne_zero hM_ne (by positivity) : ρ ≠ 0)
    simp only [yIdxLin_bdy, alphaLin, gammaLin, tb2Lin, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply, ρ, h4_eq, β, H]
      at hHbeta ⊢
    field_simp at hHbeta ⊢
    linarith
  | cyc =>
    rw [matA_mulVec_cyc hd, kronD_M1_mulVec_int_split, yIdxLin_int, finRotate_lastM,
      kronD_M1_mulVec_bdy (yXLin d t b) ⟨fun _ => none, ⟨⟨0, by omega⟩, rfl⟩⟩]
    simp [yIdxLin_bdy, gammaLin, tb0Lin, bdyDotLin]
    ring

/-- `solveB` is a right inverse of `matA`. -/
public theorem matA_mulVec_solveB {d t : ℕ} (hd : 1 ≤ d) (b : RowB d t → ℚ) :
    (matA hd).mulVec (solveB d t b) = b :=
  matA_mulVec_solveBLin hd b

private noncomputable def matB (d t : ℕ) : Matrix (ColB d t) (RowB d t) ℚ :=
  LinearMap.toMatrix' (solveBLin d t)

private theorem matB_mul_matA {d t : ℕ} (hd : 1 ≤ d) :
    matB d t * matA (t := t) hd = 1 := by
  have hAB : matA (t := t) hd * matB d t = 1 := by
    rw [← Matrix.toMatrix'_mulVecLin (matA (t := t) hd * matB d t), Matrix.mulVecLin_mul]
    ext r₁ r₂
    change (matA (t := t) hd).mulVecLin ((matB d t).mulVecLin (Pi.single r₂ (1 : ℚ))) r₁ =
      (1 : Matrix (RowB d t) (RowB d t) ℚ) r₁ r₂
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, matB, LinearMap.toMatrix'_mulVec,
      matA_mulVec_solveBLin, Pi.single_apply, Matrix.one_apply]
  exact (Matrix.mul_eq_one_comm_of_equiv (eRowCol d t)).mp hAB

/-- Dual row vector `c = e_{targetCol}^T A^{-1}` extracting the un-doubled `targetCol` entry. -/
public noncomputable def cVec (d t : ℕ) : RowB d t → ℚ :=
  fun r => matB d t (targetCol d t) r

/-- Dual extraction identity over `ℝ`: pairing `cVec` with `matA *ᵥ w` recovers `w (targetCol)`. -/
public theorem dual_extract_real {d t : ℕ} (hd : 1 ≤ d) (w : ColB d t → ℝ) :
    ∑ r : RowB d t, (cVec d t r : ℝ) * (∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * w j) =
      w (targetCol d t) := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have hmul : (matB d t).map f * (matA (t := t) hd).map f = 1 := by
    rw [← Matrix.map_mul, matB_mul_matA hd, Matrix.map_one _ (map_zero f) (map_one f)]
  have h := congrFun
    (Matrix.mulVec_mulVec w ((matB d t).map f) ((matA (t := t) hd).map f))
    (targetCol d t)
  rw [hmul, Matrix.one_mulVec] at h
  simpa [f, cVec, Matrix.mulVec, dotProduct] using h

private theorem cVec_cyc_eq {d t : ℕ} :
    cVec d t .cyc = (-((M d t : ℚ) / (4 : ℚ) ^ d)) ^ M d t / (2 : ℚ) ^ d := by
  let eCyc : RowB d t → ℚ := Pi.single (RowB.cyc (d := d) (t := t)) (1 : ℚ)
  have hyBdy0 (sgn : ℚ) : yBdyLin d t sgn eCyc = 0 := by
    have hp : bdyProjLin d t sgn eCyc = 0 := funext fun p => by simp [bdyProjLin, eCyc]
    simp [yBdyLin, hp]
  have htb1 : tb1Lin d t eCyc = 0 := funext fun i => by simp [tb1Lin, hyBdy0 (-1), eCyc]
  have htb2 : tb2Lin d t eCyc = 0 := funext fun i => by simp [tb2Lin, hyBdy0 1, eCyc]
  have htb0 : tb0Lin d t eCyc = 1 := by simp [tb0Lin, hyBdy0 1, hyBdy0 (-1), eCyc]
  have hrhs : rhsLin d t eCyc =
      (-(((M d t : ℚ) / (4 : ℚ) ^ d) / (2 : ℚ) ^ d)) • Pi.single (lastM d t) (1 : ℚ) := by
    simp [rhsLin, htb1, htb2, htb0, neg_smul]
  have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
  rw [cVec, matB, LinearMap.toMatrix'_apply]
  change (kronD d (LInvMat t)).mulVec (yULin d t eCyc) (intEmbed (eInt d t (lastM d t))) = _
  rw [kronD_LInvMat_mulVec_int, yIdxLin_int, finRotate_lastM, ← mul_assoc, inv_mul_cancel₀ h2_ne,
    one_mul]
  simp only [betaLin, LinearMap.comp_apply, Matrix.mulVecLin_apply, hrhs, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [congrFun (Matrix.mulVec_single_one _ (lastM d t)) (zeroM d t)]
  simp only [Matrix.col_apply, bidiagInv, zeroM, lastM, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [show ∀ x : ℚ, x ^ M d t = x ^ (M d t - 1) * x from fun x => by
    rw [← pow_succ, Nat.sub_add_cancel (M_pos d t)]]
  ring

/-- Exact magnitude of the cyclic-break entry `|c_{cyc}| = (k / 4)^(d * k^d) / 2^d`. -/
public theorem abs_cVec_cyc {d t : ℕ} (ht : 2 ≤ t) :
    |(cVec d t .cyc : ℝ)| =
      (((2 ^ t / 4 : ℕ) : ℝ) ^ (d * (2 ^ t) ^ d)) / (2 : ℝ) ^ d := by
  rw [cVec_cyc_eq]
  have hdivR : (M d t : ℝ) / (4 : ℝ) ^ d = ((2 ^ t / 4 : ℕ) : ℝ) ^ d := by
    have h4dvd : 4 ∣ 2 ^ t := by
      rw [show t = (t - 2) + 2 by omega, pow_add]
      exact dvd_mul_left 4 (2 ^ (t - 2))
    have hcast : (2 ^ t : ℝ) / 4 = ((2 ^ t / 4 : ℕ) : ℝ) := by
      rw [Nat.cast_div h4dvd (by norm_num : ((4 : ℕ) : ℝ) ≠ 0)]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    simp only [M, ← div_pow, Nat.cast_pow, Nat.cast_ofNat, hcast]
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_natCast, Rat.cast_ofNat]
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d), hdivR,
    abs_of_nonneg (by positivity), ← pow_mul, M]

end Cslib.BitString.BoundaryElimination.Internal
