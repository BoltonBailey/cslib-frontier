/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.LargeField.Internal.PolynomialTower
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.Linarith

/-!
# Local-rank Gibbs walk and good-anchor selection

Internal Gibbs-walk and anchor-selection layer for the large-field partition-rank proof (`d ≥ 3`).
Relates mode-`0` slice-zero tuples to concrete slice matrices, proves stationarity of the
coordinate Gibbs resampling operator (`gibbsStep`, `gibbsChain`), couples Gibbs trajectories to
iterated uniform block averages (`avgBlock`, `avgBlockChain`) via `adjProj_avg_eq` and
`schwartz_zippel_half`, and extracts a good anchor `ω` and non-vanishing evaluation point `u`
(`exists_good_anchor_and_eval`).
-/

namespace Cslib.Tensor.LargeField.Internal

open scoped BigOperators Matrix

/-! ### Concrete slice matrices and fiberwise slice-zero sums -/

private abbrev modeZero {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨0, by omega⟩

private abbrev succStepOf {d : ℕ} (hd : 3 ≤ d) (t : Fin (d - 2)) : Fin (d - 1) :=
  ⟨t.val + 1, by omega⟩

private abbrev modeSub {d : ℕ} (hd : 3 ≤ d) (s : Fin (d - 1)) :
    {m : Fin d // m ≠ modeZero hd} :=
  ⟨⟨s.val + 1, by omega⟩, Fin.ne_of_val_ne (Nat.succ_ne_zero s.val)⟩

private abbrev SliceTuple (d N : ℕ) (F : Type*) (hd : 3 ≤ d) :=
  {m : Fin d // m ≠ modeZero hd} → Fin N → F

private lemma update_piSplitAt_symm {ι β : Type*} [DecidableEq ι]
    (i : ι) (v w : β) (u : {j : ι // j ≠ i} → β) :
    Function.update ((Equiv.piSplitAt i (fun _ => β)).symm (v, u)) i w =
      (Equiv.piSplitAt i (fun _ => β)).symm (w, u) := by
  funext m
  by_cases hm : m = i <;> simp [hm]

private def mkSliceTuple {F : Type*} {d N : ℕ} (hd : 3 ≤ d) (v₁ : Fin N → F) (ω : Anchor d N F) :
    SliceTuple d N F hd := fun m =>
  if h1 : m.val.val = 1 then v₁
  else ω ⟨m.val, have : m.val.val ≠ 0 := fun h => m.property (Fin.ext h); by omega⟩

private def anchorEquiv {F : Type*} {d N : ℕ} (hd : 3 ≤ d) :
    Anchor d N F ≃
      ({m : {k : Fin d // k ≠ modeZero hd} // m ≠ modeSub hd ⟨0, by omega⟩} → Fin N → F) where
  toFun ω m := ω ⟨m.val.val, by
    have : m.val.val.val ≠ 0 := fun h => m.val.property (Fin.ext h)
    have : m.val.val.val ≠ 1 := fun h => m.property (Subtype.ext (Fin.ext h))
    omega⟩
  invFun u m := u ⟨⟨m.val,
      Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two m.property))⟩,
    ne_of_apply_ne (fun x => x.val.val)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two m.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

section SliceCommRing

variable {F : Type*} [CommRing F] {d N : ℕ} (hd : 3 ≤ d) (T : (Fin d → Fin N → F) →ₘₗ[F] F)

private def concreteSliceMat (s : Fin (d - 1)) (z : SliceTuple d N F hd) :
    Matrix (Fin N) (Fin N) F :=
  fun i j => T fun m =>
    if h0 : m.val = 0 then Pi.single i 1
    else if _ : m.val = s.val + 1 then Pi.single j 1
    else z ⟨m, Fin.ne_of_val_ne h0⟩

private lemma concreteSliceMat_update_self (s : Fin (d - 1)) (z : SliceTuple d N F hd)
    (v : Fin N → F) :
    concreteSliceMat hd T s (Function.update z (modeSub hd s) v) = concreteSliceMat hd T s z := by
  ext i j
  refine congrArg T (funext fun m => ?_)
  split_ifs with h0 hs <;> try rfl
  exact Function.update_of_ne (ne_of_apply_ne (fun x => x.val.val) hs) _ _

private lemma mem_sliceZeroFinset_iff_concreteSliceMat [Fintype F] (s : Fin (d - 1))
    (z : SliceTuple d N F hd) :
    z ∈ sliceZeroFinset (modeZero hd) T ↔
      (concreteSliceMat hd T s z).mulVec (z (modeSub hd s)) = 0 := by
  have hT_eq : ∀ v₀ : Fin N → F,
      T ((Equiv.piSplitAt (modeZero hd) (fun _ => Fin N → F)).symm (v₀, z)) =
        ∑ i : Fin N, v₀ i * (concreteSliceMat hd T s z).mulVec (z (modeSub hd s)) i := fun v₀ => by
    set X := (Equiv.piSplitAt (modeZero hd) (fun _ => Fin N → F)).symm (v₀, z)
    set sFin : Fin d := (modeSub hd s).val
    have hsne : sFin ≠ modeZero hd := (modeSub hd s).property
    rw [multilinear_expand_two_modes T X hsne.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show X (modeZero hd) = v₀ by simp [X],
      show X sFin = z (modeSub hd s) by simp [X, hsne, sFin],
      mul_assoc, mul_comm (z (modeSub hd s) j)]
    congr 2
    refine congrArg T (funext fun m => ?_)
    by_cases hm0 : m = modeZero hd
    · simp [hm0, Function.update_of_ne hsne.symm]
    · by_cases hms : m = sFin
      · simp [hms, sFin]
      · simp [Function.update_of_ne hms, X, hm0,
          show m.val ≠ 0 from fun h => hm0 (Fin.ext h),
          show m.val ≠ s.val + 1 from fun h => hms (Fin.ext h)]
  rw [mem_sliceZeroFinset_iff]
  exact ⟨fun hz => funext fun i => by simpa [hT_eq, Pi.single_apply] using hz (Pi.single i 1),
    fun hmv v₀ => by simp [hT_eq, hmv]⟩

private lemma filter_update_mem_sliceZeroFinset [Fintype F] (s : Fin (d - 1))
    (z : SliceTuple d N F hd) :
    letI := Classical.decEq F
    (Finset.univ.filter fun v : Fin N → F =>
      Function.update z (modeSub hd s) v ∈ sliceZeroFinset (modeZero hd) T) =
      Finset.univ.filter fun v : Fin N → F => (concreteSliceMat hd T s z).mulVec v = 0 := by
  classical
  ext v
  simp [mem_sliceZeroFinset_iff_concreteSliceMat hd T s, concreteSliceMat_update_self]

private lemma sum_sliceZero_split [Fintype F] {β : Type*} [AddCommMonoid β]
    (sSub : {m : Fin d // m ≠ modeZero hd}) (g : SliceTuple d N F hd → β) :
    letI := Classical.decEq F
    let e := Equiv.piSplitAt sSub (fun _ => Fin N → F)
    ∑ z ∈ sliceZeroFinset (modeZero hd) T, g z =
      ∑ u : {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub} → Fin N → F,
        ∑ v ∈ Finset.univ.filter (fun v : Fin N → F =>
            e.symm (v, u) ∈ sliceZeroFinset (modeZero hd) T),
          g (e.symm (v, u)) := by
  classical
  let e := Equiv.piSplitAt sSub (fun _ => Fin N → F)
  rw [show ∑ z ∈ sliceZeroFinset (modeZero hd) T, g z =
      ∑ z : SliceTuple d N F hd, if z ∈ sliceZeroFinset (modeZero hd) T then g z else 0 by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter],
    Fintype.sum_equiv e _
      (fun p => if e.symm p ∈ sliceZeroFinset (modeZero hd) T then g (e.symm p) else 0)
      (fun _ => by simp),
    Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm

private noncomputable def anchorWeight [Fintype F] (ω : Anchor d N F) : ℕ :=
  open Classical in
  (Finset.univ.filter fun v₁ : Fin N → F =>
    mkSliceTuple hd v₁ ω ∈ sliceZeroFinset (modeZero hd) T).card

private lemma sum_anchorWeight_mul_eq [Fintype F] (g : SliceTuple d N F hd → ℚ)
    (hg : ∀ (z : SliceTuple d N F hd) (w : Fin N → F),
      g (Function.update z (modeSub hd ⟨0, by omega⟩) w) = g z) :
    ∑ ω : Anchor d N F, (anchorWeight hd T ω : ℚ) * g (mkSliceTuple hd 0 ω) =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, g z := by
  classical
  let m1 := modeSub hd ⟨0, by omega⟩
  have hmk : ∀ (v₁ : Fin N → F) (ω : Anchor d N F),
      (Equiv.piSplitAt m1 (fun _ => Fin N → F)).symm (v₁, anchorEquiv hd ω) =
        mkSliceTuple hd v₁ ω := fun v₁ ω => funext fun m => by
    by_cases hm : m = m1
    · simp [hm, mkSliceTuple, m1]
    · simp [hm, mkSliceTuple, show m.val.val ≠ 1 from fun h => hm (Subtype.ext (Fin.ext h)),
        anchorEquiv]
  rw [sum_sliceZero_split hd T m1 g, ← Fintype.sum_equiv (anchorEquiv hd)
      (fun ω => (anchorWeight hd T ω : ℚ) * g (mkSliceTuple hd 0 ω)) _ fun ω => ?_]
  have hconst : ∀ v₁, g (mkSliceTuple hd v₁ ω) = g (mkSliceTuple hd 0 ω) := fun v₁ => by
    rw [← hmk v₁ ω, ← hmk 0 ω, ← update_piSplitAt_symm m1 v₁ 0 (anchorEquiv hd ω), hg]
  simp_rw [hmk, hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

end SliceCommRing

/-! ### Iterated uniform block averaging on tower variables -/

section BlockAvg

variable {F : Type*} {d N : ℕ}

private def patchBlock (t : Fin (d - 2)) (u : TowerVar d N → F) (v : Fin N → F) :
    TowerVar d N → F :=
  fun x => if x.1 = t then v x.2 else u x

private lemma eval_patchBlock_of_vars_subset [Field F] {t : Fin (d - 2)}
    {p : MvPolynomial (TowerVar d N) F} (hvars : p.vars ⊆ varLt d N (t.val + 1))
    (u : TowerVar d N → F) (v : Fin N → F) :
    MvPolynomial.eval (patchBlock t u v) p = MvPolynomial.eval u p :=
  eval_eq_of_vars_subset hvars fun x hlt => by
    simp [patchBlock, Fin.ne_of_val_ne (by omega : x.1.val ≠ t.val)]

private noncomputable def avgBlock [Fintype F] (t : Fin (d - 2))
    (f : (TowerVar d N → F) → ℚ) (u : TowerVar d N → F) : ℚ :=
  ((Fintype.card F ^ N : ℕ) : ℚ)⁻¹ * ∑ w : Fin N → F, f (patchBlock t u w)

private lemma sum_avgBlock_eq [Fintype F] [Nonempty F] (t : Fin (d - 2))
    (f : (TowerVar d N → F) → ℚ) :
    ∑ u : TowerVar d N → F, avgBlock t f u = ∑ u : TowerVar d N → F, f u := by
  let swapFn (p : (TowerVar d N → F) × (Fin N → F)) : (TowerVar d N → F) × (Fin N → F) :=
    (patchBlock t p.1 p.2, fun i => p.1 (t, i))
  have hinv : Function.Involutive swapFn := fun ⟨u, w⟩ =>
    Prod.ext (funext fun x => by
      dsimp only [swapFn, patchBlock]
      split_ifs with h
      · exact congrArg u (Prod.ext h.symm rfl)
      · rfl) (funext fun _ => by simp [swapFn, patchBlock])
  have hsum : ∑ u : TowerVar d N → F, ∑ w : Fin N → F, f (patchBlock t u w) =
      ((Fintype.card F ^ N : ℕ) : ℚ) * ∑ u : TowerVar d N → F, f u := by
    rw [← Fintype.sum_prod_type',
      show (∑ p : (TowerVar d N → F) × (Fin N → F), f (patchBlock t p.1 p.2)) = ∑ p, f p.1 from
        Fintype.sum_equiv hinv.toPerm _ _ fun _ => rfl, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  rw [show ∑ u, avgBlock t f u = ((Fintype.card F ^ N : ℕ) : ℚ)⁻¹ *
      ∑ u, ∑ w, f (patchBlock t u w) from (Finset.mul_sum _ _ _).symm,
    hsum, inv_mul_cancel_left₀ (by exact_mod_cast (pow_pos Fintype.card_pos N).ne')]

private noncomputable def avgBlockChain [Fintype F] :
    (k : ℕ) → (s : Fin (d - 1)) → k ≤ s.val →
    ((TowerVar d N → F) → ℚ) → (TowerVar d N → F) → ℚ
  | 0, _, _, f => f
  | k + 1, s, hks, f =>
    avgBlock ⟨s.val - (k + 1), by omega⟩ (avgBlockChain k s (by omega) f)

private lemma sum_avgBlockChain_eq [Fintype F] [Nonempty F] :
    ∀ (k : ℕ) (s : Fin (d - 1)) (hks : k ≤ s.val) (f : (TowerVar d N → F) → ℚ),
      ∑ u : TowerVar d N → F, avgBlockChain (F := F) (d := d) (N := N) k s hks f u =
        ∑ u : TowerVar d N → F, f u
  | 0, _, _, _ => rfl
  | k + 1, s, hks, f => by
    rw [avgBlockChain, sum_avgBlock_eq, sum_avgBlockChain_eq k s (by omega) f]

private lemma avgBlockChain_eq_zero_of_vanish [Fintype F] {f : (TowerVar d N → F) → ℚ} :
    ∀ (k : ℕ) (s : Fin (d - 1)) (hks : k ≤ s.val) (u : TowerVar d N → F),
      (∀ u', (∀ x, x.1.val < s.val - k → u' x = u x) → f u' = 0) →
      avgBlockChain (F := F) (d := d) (N := N) k s hks f u = 0
  | 0, _, _, u, hf => hf u fun _ _ => rfl
  | k + 1, s, hks, u, hf => by
    simp only [avgBlockChain, avgBlock]
    rw [Finset.sum_eq_zero fun w _ => avgBlockChain_eq_zero_of_vanish k s (by omega) _
      fun u' hu' => hf u' fun x hx => (hu' x (by omega)).trans (by
        simp [patchBlock, (Fin.ne_of_val_ne (Nat.ne_of_lt hx) :
          x.1 ≠ ⟨s.val - (k + 1), by omega⟩)]), mul_zero]

end BlockAvg

/-! ### Gibbs resampling operator and coupling with block averaging -/

section GibbsCore

variable {F : Type*} [Field F] {d N : ℕ} (hd : 3 ≤ d) (T : (Fin d → Fin N → F) →ₘₗ[F] F)

private noncomputable def rankIndicator (A : ℕ) (s : Fin (d - 1)) (z : SliceTuple d N F hd) : ℚ :=
  open Classical in
  if A + 1 ≤ detRank (concreteSliceMat hd T s z) then 1 else 0

private lemma rankIndicator_nonneg (A : ℕ) (s : Fin (d - 1)) (z : SliceTuple d N F hd) :
    0 ≤ rankIndicator hd T A s z := by
  classical
  simp only [rankIndicator]
  split_ifs <;> norm_num

private lemma sum_rankIndicator_le [Fintype F] {A : ℕ}
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N)
    (s : Fin (d - 1)) :
    (Fintype.card F : ℚ) *
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s z ≤
        ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  let sSub := modeSub hd s
  let Rest := {m : {k : Fin d // k ≠ modeZero hd} // m ≠ sSub} → Fin N → F
  let e : SliceTuple d N F hd ≃ (Fin N → F) × Rest := Equiv.piSplitAt sSub (fun _ => Fin N → F)
  have hupd : ∀ (u : Rest) (v : Fin N → F),
      e.symm (v, u) = Function.update (e.symm (0, u)) sSub v := fun u v =>
    (update_piSplitAt_symm sSub 0 v u).symm
  set cnt : ℕ := ∑ z ∈ sliceZeroFinset (modeZero hd) T,
    if A + 1 ≤ detRank (concreteSliceMat hd T s z) then 1 else 0
  have hcnt_eq : cnt = ∑ u : Rest,
      if A + 1 ≤ detRank (concreteSliceMat hd T s (e.symm (0, u))) then
        Fintype.card F ^ (N - detRank (concreteSliceMat hd T s (e.symm (0, u)))) else 0 := by
    rw [show cnt = _ from sum_sliceZero_split hd T sSub _]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfilt : (Finset.univ.filter fun v : Fin N → F =>
          e.symm (v, u) ∈ sliceZeroFinset (modeZero hd) T) =
        Finset.univ.filter fun v : Fin N → F =>
          (concreteSliceMat hd T s (e.symm (0, u))).mulVec v = 0 := by
      rw [← filter_update_mem_sliceZeroFinset hd T s (e.symm (0, u))]
      exact Finset.filter_congr fun v _ => by rw [hupd u v]
    rw [Finset.sum_congr rfl fun v _ => by rw [hupd u v, concreteSliceMat_update_self],
      Finset.sum_const, smul_eq_mul, hfilt, card_ker_mulVec_eq]
    split_ifs <;> simp
  have hnat : Fintype.card F ^ (A + 1) * cnt ≤
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N := by
    rw [hcnt_eq, Finset.mul_sum,
      Fintype.prod_eq_mul_prod_subtype_ne (fun _ => Fintype.card F ^ N) sSub, mul_comm]
    refine (Finset.sum_le_sum (g := fun _ : Rest => Fintype.card F ^ N) fun u _ => ?_).trans_eq
      (by simp [Rest])
    split_ifs with hr
    · rw [← pow_add]
      have := detRank_le (concreteSliceMat hd T s (e.symm (0, u)))
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    · simp
  have hle_nat : Fintype.card F * cnt ≤ (sliceZeroFinset (modeZero hd) T).card :=
    Nat.le_of_mul_le_mul_left (by
        rw [← mul_assoc, ← pow_succ]
        exact hnat.trans hark)
      (pow_pos (Fintype.card_pos (α := F)) A)
  rw [show ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s z = (cnt : ℚ) by
    simp only [cnt, rankIndicator, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
  exact_mod_cast hle_nat

private noncomputable def gibbsStep [Fintype F] (s : Fin (d - 1))
    (f : SliceTuple d N F hd → ℚ) (z : SliceTuple d N F hd) : ℚ :=
  open Classical in
  let K := Finset.univ.filter fun v : Fin N → F =>
    Function.update z (modeSub hd s) v ∈ sliceZeroFinset (modeZero hd) T
  (K.card : ℚ)⁻¹ * ∑ v ∈ K, f (Function.update z (modeSub hd s) v)

private lemma gibbsStep_nonneg [Fintype F] (s : Fin (d - 1)) {f : SliceTuple d N F hd → ℚ}
    (hf : ∀ z, 0 ≤ f z) (z : SliceTuple d N F hd) : 0 ≤ gibbsStep hd T s f z := by
  classical
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => hf _)

private lemma gibbsStep_update_self [Fintype F] (s : Fin (d - 1)) (f : SliceTuple d N F hd → ℚ)
    (z : SliceTuple d N F hd) (w : Fin N → F) :
    gibbsStep hd T s f (Function.update z (modeSub hd s) w) = gibbsStep hd T s f z := by
  classical
  simp only [gibbsStep, Function.update_idem]

private lemma gibbsStep_sum_eq [Fintype F] (s : Fin (d - 1)) (f : SliceTuple d N F hd → ℚ) :
    ∑ z ∈ sliceZeroFinset (modeZero hd) T, gibbsStep hd T s f z =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, f z := by
  classical
  let sSub := modeSub hd s
  let e := Equiv.piSplitAt sSub (fun _ => Fin N → F)
  rw [sum_sliceZero_split hd T sSub (gibbsStep hd T s f), sum_sliceZero_split hd T sSub f]
  refine Finset.sum_congr rfl fun u _ => ?_
  set K_u := Finset.univ.filter fun v : Fin N → F =>
    e.symm (v, u) ∈ sliceZeroFinset (modeZero hd) T
  have hupd : ∀ v : Fin N → F, Function.update (e.symm (0, u)) sSub v = e.symm (v, u) := fun v =>
    update_piSplitAt_symm sSub 0 v u
  have hconst : ∀ v ∈ K_u, gibbsStep hd T s f (e.symm (v, u)) =
      (K_u.card : ℚ)⁻¹ * ∑ w ∈ K_u, f (e.symm (w, u)) := fun v _ => by
    rw [← hupd v, gibbsStep_update_self]
    simp only [gibbsStep, K_u, show ∀ w, Function.update (e.symm (0, u)) (modeSub hd s) w =
      e.symm (w, u) from hupd]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have h0mem : (0 : Fin N → F) ∈ K_u := by
    rw [show K_u = Finset.univ.filter (fun v : Fin N → F =>
        Function.update (e.symm (0, u)) sSub v ∈ sliceZeroFinset (modeZero hd) T) from
      Finset.filter_congr fun v _ => by rw [hupd v], filter_update_mem_sliceZeroFinset hd T s]
    simp
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩).ne'), one_mul]

private noncomputable def gibbsChain [Fintype F] :
    (k : ℕ) → (s : Fin (d - 1)) → k ≤ s.val →
    (SliceTuple d N F hd → ℚ) → SliceTuple d N F hd → ℚ
  | 0, _, _, f => f
  | k + 1, s, hks, f =>
    gibbsStep hd T ⟨s.val - (k + 1), by omega⟩ (gibbsChain k s (by omega) f)

private lemma gibbsChain_nonneg [Fintype F] :
    ∀ (k : ℕ) (s : Fin (d - 1)) (hks : k ≤ s.val) {f : SliceTuple d N F hd → ℚ},
      (∀ z, 0 ≤ f z) → ∀ z, 0 ≤ gibbsChain hd T k s hks f z
  | 0, _, _, _, hf, z => hf z
  | k + 1, s, hks, _, hf, z =>
    gibbsStep_nonneg hd T _ (gibbsChain_nonneg k s (by omega) hf) z

private lemma gibbsChain_sum_eq [Fintype F] :
    ∀ (k : ℕ) (s : Fin (d - 1)) (hks : k ≤ s.val) (f : SliceTuple d N F hd → ℚ),
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, gibbsChain hd T k s hks f z =
        ∑ z ∈ sliceZeroFinset (modeZero hd) T, f z
  | 0, _, _, _ => rfl
  | k + 1, s, hks, f => by
    rw [gibbsChain, gibbsStep_sum_eq, gibbsChain_sum_eq k s (by omega) f]

private lemma gibbsChain_update_first [Fintype F] (s : Fin (d - 1)) (hs1 : 1 ≤ s.val)
    (f : SliceTuple d N F hd → ℚ) (z : SliceTuple d N F hd) (w : Fin N → F) :
    gibbsChain hd T s.val s le_rfl f (Function.update z (modeSub hd ⟨0, by omega⟩) w) =
      gibbsChain hd T s.val s le_rfl f z := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ s.val), k = s.val →
      gibbsChain hd T k s hk f (Function.update z (modeSub hd ⟨0, by omega⟩) w) =
        gibbsChain hd T k s hk f z from h s.val le_rfl rfl
  rintro (_ | k) hk hkeq
  · omega
  · dsimp only [gibbsChain]
    rw [show (⟨s.val - (k + 1), by omega⟩ : Fin (d - 1)) = ⟨0, by omega⟩ from
      Fin.ext (Nat.sub_eq_zero_of_le (le_of_eq hkeq.symm))]
    exact gibbsStep_update_self hd T ⟨0, by omega⟩ _ z w

/-! ### Coupling Gibbs trajectories with iterated uniform block averages -/

private noncomputable def evalTowerTuple (ω : Anchor d N F) (t : ℕ) (u : TowerVar d N → F) :
    SliceTuple d N F hd := fun m =>
  if hlt : m.val.val < t then
    if hlt2 : m.val.val - 1 < d - 2 then
      fun ν => MvPolynomial.eval u (towerY hd T ω ⟨m.val.val - 1, hlt2⟩ ν)
    else 0
  else if h1 : m.val.val = 1 then 0
  else ω ⟨m.val, have : m.val.val ≠ 0 := fun h => m.property (Fin.ext h); by omega⟩

private lemma evalTowerTuple_one (ω : Anchor d N F) (u : TowerVar d N → F) :
    evalTowerTuple hd T ω 1 u = mkSliceTuple hd 0 ω := by
  funext m
  have h0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
  simp [evalTowerTuple, show ¬ (m.val.val < 1) by omega, mkSliceTuple]

private lemma towerMat_map_eval_eq (ω : Anchor d N F) (s : Fin (d - 1)) (u : TowerVar d N → F) :
    (towerMat hd T ω s).map (MvPolynomial.eval u) =
      concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val + 1) u) := by
  ext i j
  simp only [Matrix.map_apply, towerMat, towerSliceMat, concreteSliceMat]
  change (MvPolynomial.aeval u) (extendTensor T (towerSliceArgs hd ω (towerY hd T ω) s i j)) = _
  rw [extendTensor_map, extendTensor_self]
  refine congrArg T (funext fun m => ?_)
  simp only [towerSliceArgs]
  split_ifs with hm0 hms hlt
  · exact funext fun ν => map_piSingle_one (MvPolynomial.aeval u) i ν
  · exact funext fun ν => map_piSingle_one (MvPolynomial.aeval u) j ν
  · simp only [evalTowerTuple, hlt, show m.val - 1 < d - 2 by omega, ↓reduceDIte]
    rfl
  · simp only [evalTowerTuple, hlt, show m.val ≠ 1 by omega, ↓reduceDIte]
    exact funext fun _ => MvPolynomial.aeval_C u _

private lemma evalTowerTuple_patchBlock_succ (ω : Anchor d N F) (t : Fin (d - 2))
    (u : TowerVar d N → F) (v : Fin N → F) :
    evalTowerTuple hd T ω (t.val + 2) (patchBlock t u v) =
      Function.update (evalTowerTuple hd T ω (t.val + 1) u) (modeSub hd (stepOf hd t))
        (adjProj (concreteSliceMat hd T (stepOf hd t) (evalTowerTuple hd T ω (t.val + 1) u))
          (towerI hd T ω (stepOf hd t)) (towerJ hd T ω (stepOf hd t)) v) := by
  funext m
  by_cases hm : m = modeSub hd (stepOf hd t)
  · subst hm
    simp only [Function.update_self, evalTowerTuple, stepOf, show t.val + 1 < t.val + 2 by omega,
      show t.val + 1 - 1 < d - 2 by omega, ↓reduceDIte]
    funext ν
    rw [show (⟨t.val + 1 - 1, _⟩ : Fin (d - 2)) = t from Fin.ext (Nat.add_sub_cancel _ 1),
      congrFun (towerY_eq_adjProj hd T ω t) ν, adjProj_map,
      show (towerMat hd T ω (stepOf hd t)).map (MvPolynomial.eval (patchBlock t u v)) =
          concreteSliceMat hd T (stepOf hd t) (evalTowerTuple hd T ω (t.val + 1) u) by
        rw [← towerMat_map_eval_eq hd T ω (stepOf hd t) u]
        exact Matrix.ext fun i j => eval_patchBlock_of_vars_subset
          ((towerMat_and_Y_vars_subset hd T ω (stepOf hd t)).1 i j) u v]
    exact congrFun (congrArg (adjProj _ _ _) (funext fun _ => by simp [patchBlock])) ν
  · rw [Function.update_of_ne hm]
    have hm_ne : m.val.val ≠ t.val + 1 := fun h => hm (Subtype.ext (Fin.ext h))
    simp only [evalTowerTuple]
    by_cases hlt : m.val.val < t.val + 1
    · have h0 : m.val.val ≠ 0 := fun h => m.property (Fin.ext h)
      have htlt := t.isLt
      simp only [hlt, show m.val.val < t.val + 2 by omega, show m.val.val - 1 < d - 2 by omega,
        ↓reduceDIte]
      exact funext fun ν => eval_patchBlock_of_vars_subset
        (((towerMat_and_Y_vars_subset hd T ω ⟨m.val.val - 1, by omega⟩).2 (by
            change m.val.val - 1 < d - 2
            omega) ν).trans
          (varLt_mono (by
            change m.val.val - 1 + 2 ≤ t.val + 1
            omega))) u v
    · simp only [hlt, show ¬ (m.val.val < t.val + 2) by omega, ↓reduceDIte]

private lemma detRank_concreteSliceMat_evalTowerTuple (ω : Anchor d N F) (s : Fin (d - 1))
    (u : TowerVar d N → F) (hPt : MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) :
    detRank (concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val + 1) u)) =
      towerRank hd T ω s := by
  rw [← towerMat_map_eval_eq hd T ω s u]
  exact detRank_map_eq (MvPolynomial.eval u) (towerMat hd T ω s) hPt

private lemma submatrix_det_evalTowerTuple_ne_zero {r : ℕ} (ω : Anchor d N F) (s : Fin (d - 1))
    (I J : Fin r → Fin N) (u : TowerVar d N → F)
    (h : MvPolynomial.eval u ((towerMat hd T ω s).submatrix I J).det ≠ 0) :
    ((concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val + 1) u)).submatrix I J).det ≠ 0 := by
  have hsub : (concreteSliceMat hd T s (evalTowerTuple hd T ω (s.val + 1) u)).submatrix I J =
      (MvPolynomial.eval u).mapMatrix ((towerMat hd T ω s).submatrix I J) := by
    rw [← towerMat_map_eval_eq hd T ω s u]
    rfl
  rwa [hsub, ← RingHom.map_det]

private lemma gibbsStep_evalTowerTuple_eq [Fintype F] (ω : Anchor d N F) (t : Fin (d - 2))
    (u : TowerVar d N → F) (hPt : MvPolynomial.eval u (towerDet hd T ω (stepOf hd t)) ≠ 0)
    (f : SliceTuple d N F hd → ℚ) :
    gibbsStep hd T (stepOf hd t) f (evalTowerTuple hd T ω (t.val + 1) u) =
      avgBlock t (fun u' => f (evalTowerTuple hd T ω (t.val + 2) u')) u := by
  classical
  set s := stepOf hd t
  simp only [gibbsStep, avgBlock, filter_update_mem_sliceZeroFinset hd T s]
  rw [adjProj_avg_eq _ (detRank_concreteSliceMat_evalTowerTuple hd T ω s u hPt).symm
    (submatrix_det_evalTowerTuple_ne_zero hd T ω s _ _ u hPt)
    (fun w => f (Function.update (evalTowerTuple hd T ω (t.val + 1) u) (modeSub hd s) w))]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [evalTowerTuple_patchBlock_succ])

private lemma gibbsChain_ge_avgBlockChain [Fintype F] {A : ℕ} (ω : Anchor d N F)
    (s : Fin (d - 1)) (I' J' : Fin (A + 1) → Fin N) :
    letI := Classical.decEq F
    let Pprod : MvPolynomial (TowerVar d N) F :=
      ((towerMat hd T ω s).submatrix I' J').det *
        ∏ j : Fin s.val, towerDet hd T ω ⟨j.val, by omega⟩
    let ind : (TowerVar d N → F) → ℚ := fun u => if MvPolynomial.eval u Pprod ≠ 0 then 1 else 0
    ∀ (k : ℕ) (hks : k ≤ s.val) (u : TowerVar d N → F),
      avgBlockChain (F := F) (d := d) (N := N) k s hks ind u ≤
        gibbsChain hd T k s hks (rankIndicator hd T A s)
          (evalTowerTuple hd T ω (s.val - k + 1) u) := by
  classical
  intro Pprod ind k
  induction k with
  | zero =>
    intro hks u
    simp only [avgBlockChain, gibbsChain, ind, Nat.sub_zero]
    split_ifs with hPprod
    · have hdet := submatrix_det_evalTowerTuple_ne_zero hd T ω s I' J' u
        fun h0 => hPprod (by simp [Pprod, h0])
      simp [rankIndicator, (detMinor_colInj_and_le hdet).2]
    · exact rankIndicator_nonneg hd T A s _
  | succ k ih =>
    intro hks u
    set tFin : Fin (d - 2) := ⟨s.val - (k + 1), by omega⟩
    by_cases hPt : MvPolynomial.eval u (towerDet hd T ω (stepOf hd tFin)) = 0
    · rw [avgBlockChain_eq_zero_of_vanish (k + 1) s hks u fun u' hu' => ?_]
      · exact gibbsChain_nonneg hd T (k + 1) s hks (rankIndicator_nonneg hd T A s) _
      · have h0 : MvPolynomial.eval u' (towerDet hd T ω (stepOf hd tFin)) = 0 :=
          (eval_eq_of_vars_subset (vars_det_submatrix_subset
            (towerMat_and_Y_vars_subset hd T ω (stepOf hd tFin)).1 _ _)
            fun x hlt => hu' x (Nat.lt_of_succ_lt_succ hlt)).trans hPt
        have hP0 : MvPolynomial.eval u' Pprod = 0 := by
          simp only [Pprod, map_mul, map_prod]
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
            (Finset.mem_univ (⟨tFin.val, Nat.sub_lt (by omega) (Nat.succ_pos k)⟩ : Fin s.val)) h0)
        simp [ind, hP0]
    · change avgBlock tFin (avgBlockChain k s (by omega) ind) u ≤
        gibbsStep hd T (stepOf hd tFin) _ (evalTowerTuple hd T ω (tFin.val + 1) u)
      rw [gibbsStep_evalTowerTuple_eq hd T ω tFin u hPt, show tFin.val + 2 = s.val - k + 1 by
        dsimp only [tFin]
        omega]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun w _ => ih (by omega) (patchBlock tFin u w))
        (inv_nonneg.mpr (Nat.cast_nonneg _))

/-! ### Bad-anchor weight bounds and existence of a good anchor -/

private lemma bad_anchor_weight_le_one [Fintype F] {A : ℕ}
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N) :
    open Classical in
    (Fintype.card F : ℚ) *
      ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d N F =>
        A + 1 ≤ towerRank hd T ω ⟨0, by omega⟩), (anchorWeight hd T ω : ℚ) ≤
      ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  set s0 : Fin (d - 1) := ⟨0, by omega⟩
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d N F =>
      A + 1 ≤ towerRank hd T ω s0), (anchorWeight hd T ω : ℚ) =
      ∑ z ∈ sliceZeroFinset (modeZero hd) T, rankIndicator hd T A s0 z := by
    rw [← sum_anchorWeight_mul_eq hd T (rankIndicator hd T A s0) (fun _ _ => by
      simp only [rankIndicator, s0, concreteSliceMat_update_self]), Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hdet0 : MvPolynomial.eval 0 (towerDet hd T ω s0) ≠ 0 := by
      have hemp : (towerDet hd T ω s0).vars = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          Nat.not_lt_zero v.1.val (Nat.lt_of_succ_lt_succ (mem_varLt_iff.mp
            (vars_det_submatrix_subset (towerMat_and_Y_vars_subset hd T ω s0).1 _ _ hv)))
      have hc := MvPolynomial.vars_eq_empty_iff_eq_C.mp hemp
      intro h0
      rw [hc, MvPolynomial.eval_C] at h0
      exact towerDet_ne_zero hd T ω s0 (by rw [hc, h0, map_zero])
    have hr1 : detRank (concreteSliceMat hd T s0 (mkSliceTuple hd 0 ω)) = towerRank hd T ω s0 := by
      rw [← evalTowerTuple_one hd T ω 0]
      exact detRank_concreteSliceMat_evalTowerTuple hd T ω s0 0 hdet0
    simp only [rankIndicator, hr1]
    split_ifs <;> simp
  rw [h1]
  exact sum_rankIndicator_le hd T hark s0

private lemma schwartz_zippel_half [Fintype F] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : MvPolynomial σ F} (hP : P ≠ 0) {D : ℕ} (hdeg : P.totalDegree ≤ D)
    (hq : 2 * D ≤ Fintype.card F) :
    letI := Classical.decEq F
    Fintype.card F ^ Fintype.card σ ≤
      2 * (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P ≠ 0).card := by
  classical
  let e := Fintype.equivFin σ
  have hcard : (Finset.univ.filter fun v : Fin (Fintype.card σ) → F =>
      MvPolynomial.eval (fun i => id (v i)) (MvPolynomial.rename e P) ≠ 0).card =
      (Finset.univ.filter fun u : σ → F => MvPolynomial.eval u P ≠ 0).card :=
    Finset.card_equiv (Equiv.arrowCongr e.symm (Equiv.refl F)) fun v => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.eval_rename]
      rfl
  rw [← hcard]
  exact MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero
    (fun h => hP (MvPolynomial.rename_injective e e.injective (by rw [h, map_zero])))
    Function.injective_id
    ((Nat.mul_le_mul_left 2 ((MvPolynomial.totalDegree_rename_le e P).trans hdeg)).trans hq)

private lemma gibbsChain_ge_half_of_bad [Fintype F] {A : ℕ}
    (hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F)
    (ω : Anchor d N F) (s : Fin (d - 1)) (hs1 : 1 ≤ s.val)
    (hprev : ∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s.val → towerRank hd T ω t ≤ A)
    (hbad : A + 1 ≤ towerRank hd T ω s) :
    (1 : ℚ) / 2 ≤
      gibbsChain hd T s.val s le_rfl (rankIndicator hd T A s) (mkSliceTuple hd 0 ω) := by
  classical
  obtain ⟨I', J', hQne⟩ := exists_submatrix_det_ne_zero_of_le (towerMat hd T ω s) hbad
  set Pprod : MvPolynomial (TowerVar d N) F :=
    ((towerMat hd T ω s).submatrix I' J').det *
      ∏ j : Fin s.val, towerDet hd T ω ⟨j.val, by omega⟩
  have hPne : Pprod ≠ 0 := mul_ne_zero hQne (Finset.prod_ne_zero_iff.mpr fun j _ =>
    towerDet_ne_zero hd T ω ⟨j.val, by omega⟩)
  have hPdeg : Pprod.totalDegree ≤ (A + 2) * muSeq A (d - 1) - (d - 2) := by
    have hQdeg := Cslib.ForMathlib.MvPolynomial.totalDegree_det_le
      ((towerMat hd T ω s).submatrix I' J') (muSeq A (s.val + 1))
      (fun _ _ => (towerMat_and_Y_totalDegree_le hd T ω A s hprev).1 _ _)
    rw [Fintype.card_fin] at hQdeg
    have := totalDegree_prod_towerDet_le hd T ω A s.val (by omega) hprev
    have := delta_mono A (s₁ := s.val + 1) (s₂ := d - 1) (by omega)
    have := delta_eq_sum_deg A (s.val + 1)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  set LHS := gibbsChain hd T s.val s le_rfl (rankIndicator hd T A s) (mkSliceTuple hd 0 ω)
  have hsum_all : ((Finset.univ.filter fun u : TowerVar d N → F =>
        MvPolynomial.eval u Pprod ≠ 0).card : ℚ) ≤
      (Fintype.card (TowerVar d N → F) : ℚ) * LHS := by
    calc _ = ∑ u : TowerVar d N → F, avgBlockChain (F := F) (d := d) (N := N) s.val s le_rfl
              (fun u => if MvPolynomial.eval u Pprod ≠ 0 then (1 : ℚ) else 0) u := by
            rw [sum_avgBlockChain_eq, Finset.sum_boole]
      _ ≤ ∑ _u : TowerVar d N → F, LHS := Finset.sum_le_sum fun u _ => by
            simpa only [Nat.sub_self, zero_add, evalTowerTuple_one] using
              gibbsChain_ge_avgBlockChain hd T ω s I' J' s.val le_rfl u
      _ = _ := by simp
  have hsz_q : (Fintype.card (TowerVar d N → F) : ℚ) ≤
      2 * ((Finset.univ.filter fun u : TowerVar d N → F =>
        MvPolynomial.eval u Pprod ≠ 0).card : ℚ) := by
    rw [Fintype.card_fun]
    exact_mod_cast schwartz_zippel_half hPne hPdeg hq_2D
  nlinarith [show (0 : ℚ) < (Fintype.card (TowerVar d N → F) : ℚ) by
    exact_mod_cast Fintype.card_pos]

private lemma bad_anchor_weight_le_step [Fintype F] {A : ℕ}
    (hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N)
    (s : Fin (d - 1)) (hs1 : 1 ≤ s.val) :
    open Classical in
    (Fintype.card F : ℚ) *
      ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d N F =>
        (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s.val → towerRank hd T ω t ≤ A) ∧
          A + 1 ≤ towerRank hd T ω s), (anchorWeight hd T ω : ℚ) ≤
      2 * ((sliceZeroFinset (modeZero hd) T).card : ℚ) := by
  classical
  have hsum_le : ((1 : ℚ) / 2) * ∑ ω ∈ Finset.univ.filter (fun ω : Anchor d N F =>
        (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < s.val → towerRank hd T ω t ≤ A) ∧
          A + 1 ≤ towerRank hd T ω s), (anchorWeight hd T ω : ℚ) ≤
      ∑ ω : Anchor d N F, (anchorWeight hd T ω : ℚ) *
        gibbsChain hd T s.val s le_rfl (rankIndicator hd T A s) (mkSliceTuple hd 0 ω) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun ω hω => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun _ =>
      mul_nonneg (Nat.cast_nonneg _)
        (gibbsChain_nonneg hd T s.val s le_rfl (rankIndicator_nonneg hd T A s) _))
    have hω' := (Finset.mem_filter.mp hω).2
    rw [mul_comm ((1 : ℚ) / 2)]
    exact mul_le_mul_of_nonneg_left
      (gibbsChain_ge_half_of_bad hd T hq_2D ω s hs1 hω'.1 hω'.2) (Nat.cast_nonneg _)
  rw [sum_anchorWeight_mul_eq hd T _ (gibbsChain_update_first hd T s hs1 _),
    gibbsChain_sum_eq] at hsum_le
  nlinarith [sum_rankIndicator_le hd T hark s,
    show (0 : ℚ) ≤ (Fintype.card F : ℚ) from Nat.cast_nonneg _]

private lemma exists_good_anchor [Fintype F] {A : ℕ}
    (hq_2d : 2 * d - 2 ≤ Fintype.card F)
    (hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset (modeZero hd) T).card ≥
      ∏ _k : {k : Fin d // k ≠ modeZero hd}, Fintype.card F ^ N) :
    ∃ ω : Anchor d N F, ∀ s : Fin (d - 1), towerRank hd T ω s ≤ A := by
  classical
  set Z := sliceZeroFinset (modeZero hd) T
  have hZpos : (0 : ℚ) < (Z.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_sliceZeroFinset (by omega) _ T⟩
  set E1 : Finset (Anchor d N F) :=
    Finset.univ.filter fun ω => A + 1 ≤ towerRank hd T ω ⟨0, by omega⟩
  let badAt (j : Fin (d - 2)) : Finset (Anchor d N F) :=
    Finset.univ.filter fun ω =>
      (∀ t : Fin (d - 1), 1 ≤ t.val → t.val < j.val + 1 → towerRank hd T ω t ≤ A) ∧
        A + 1 ≤ towerRank hd T ω (succStepOf hd j)
  by_contra! hbad
  have hcover : (Finset.univ : Finset (Anchor d N F)) ⊆ E1 ∪ Finset.univ.biUnion badAt := by
    intro ω _
    let S := Finset.univ.filter fun s : Fin (d - 1) => A + 1 ≤ towerRank hd T ω s
    obtain ⟨s, hs⟩ := hbad ω
    have hSne : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    let s₀ := S.min' hSne
    have hs₀ : A + 1 ≤ towerRank hd T ω s₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    by_cases h0 : s₀.val = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rwa [show (⟨0, by omega⟩ : Fin (d - 1)) = s₀ from Fin.ext h0.symm]⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨s₀.val - 1, by omega⟩,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t _ htlt => ?_,
          by simpa only [succStepOf, show s₀.val - 1 + 1 = s₀.val by omega] using hs₀⟩⟩)
      by_contra! hgt
      have := S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      exact absurd this (not_le_of_gt (Fin.lt_def.mpr (by
        dsimp only at htlt
        omega)))
  have hmul_q : (Fintype.card F : ℚ) * (Z.card : ℚ) ≤ ((2 * d - 3 : ℕ) : ℚ) * (Z.card : ℚ) := by
    have hsum_all : (Z.card : ℚ) ≤ ∑ ω ∈ E1, (anchorWeight hd T ω : ℚ) +
        ∑ j : Fin (d - 2), ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) := by
      rw [show (Z.card : ℚ) = ∑ ω : Anchor d N F, (anchorWeight hd T ω : ℚ) by
        simpa only [mul_one, Finset.sum_const, nsmul_eq_mul] using
          (sum_anchorWeight_mul_eq hd T (fun _ => (1 : ℚ)) (fun _ _ => rfl)).symm]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)).trans
        ((Finset.sum_union_le_of_nonneg (fun _ _ => Nat.cast_nonneg _)).trans
          (add_le_add le_rfl (Finset.sum_biUnion_le_of_nonneg Finset.univ badAt
            (fun _ _ => Nat.cast_nonneg _))))
    have h2 : (Fintype.card F : ℚ) *
          ∑ j : Fin (d - 2), ∑ ω ∈ badAt j, (anchorWeight hd T ω : ℚ) ≤
        ((d - 2 : ℕ) : ℚ) * (2 * (Z.card : ℚ)) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun j _ =>
        bad_anchor_weight_le_step hd T hq_2D hark (succStepOf hd j) (Nat.succ_pos _)).trans_eq
        (by simp [Z])
    have h1 := mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg (Fintype.card F) : (0 : ℚ) ≤ _)
    rw [mul_add] at h1
    have hcoeff : (1 : ℚ) + ((d - 2 : ℕ) : ℚ) * 2 = ((2 * d - 3 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 1 + (d - 2) * 2 = 2 * d - 3)
    nlinarith [bad_anchor_weight_le_one hd T hark]
  have hq_nat : Fintype.card F ≤ 2 * d - 3 := by
    exact_mod_cast le_of_mul_le_mul_right hmul_q hZpos
  omega

end GibbsCore

public section

/-- Over a large finite field satisfying `2 * d - 2 ≤ |F|` and
`2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ |F|`, there exist an anchor `ω` whose tower ranks are
all at most `A` and an evaluation point `u` at which every tower determinant is nonzero. -/
theorem exists_good_anchor_and_eval {F : Type*} [Field F] [Fintype F] {d N : ℕ} (hd : 3 ≤ d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) {A : ℕ}
    (hq_2d : 2 * d - 2 ≤ Fintype.card F)
    (hq_2D : 2 * ((A + 2) * muSeq A (d - 1) - (d - 2)) ≤ Fintype.card F)
    (hark : Fintype.card F ^ A * (sliceZeroFinset ⟨0, by omega⟩ T).card ≥
      ∏ _k : {k : Fin d // k ≠ ⟨0, by omega⟩}, Fintype.card F ^ N) :
    ∃ (ω : Anchor d N F) (u : TowerVar d N → F),
      (∀ s : Fin (d - 1), towerRank hd T ω s ≤ A) ∧
      (∀ s : Fin (d - 1), MvPolynomial.eval u (towerDet hd T ω s) ≠ 0) := by
  classical
  obtain ⟨ω, hω_good⟩ := exists_good_anchor hd T hq_2d hq_2D hark
  set Pstar : MvPolynomial (TowerVar d N) F := ∏ j : Fin (d - 1), towerDet hd T ω j
  have hPstar_ne : Pstar ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => towerDet_ne_zero hd T ω j
  have hPstar_deg : Pstar.totalDegree < Fintype.card F := by
    have hdeg1 := totalDegree_prod_towerDet_le hd T ω A (d - 1) le_rfl (fun t _ _ => hω_good t)
    have hlt := sum_Ico_A_mul_muSeq_lt_delta A hd
    rw [show d - 1 + 1 = d by omega] at hdeg1
    have hPeq : Pstar = ∏ j : Fin (d - 1), towerDet hd T ω ⟨j.val, by omega⟩ := rfl
    rw [hPeq]
    omega
  obtain ⟨u, _, hu⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card
    hPstar_ne (S := (Finset.univ : Finset F)) (by simpa only [Finset.card_univ] using hPstar_deg)
  exact ⟨ω, u, hω_good, fun s h0 => hu (by
    simp only [Pstar, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ s) h0)⟩

end

end Cslib.Tensor.LargeField.Internal
