/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Internal variable, index, and feature definitions for boundary elimination

Shared internal types and feature maps imported privately by `Internal.LinearSystem`,
`Internal.Symmetry`, and `BoundaryElimination` (omitted from the public exports of
`BoundaryElimination`).
-/

namespace Cslib.BitString.BoundaryElimination.Internal

open Finset
open scoped BigOperators

/-! ### Variable, feature, and row index types -/

/-- The `2 * d * 2 ^ t + 8 * d` Boolean variables of the boundary-elimination construction:
blocks `X` and `U` each have `d` slots consisting of a dual-rail boundary coordinate `0` and
`2 ^ t` un-doubled interior coordinates, and block `S` has `4` bits per slot. -/
public inductive VarB (d t : ℕ) : Type
  | x0 (s : Fin d) (rail : Bool)
  | xInt (s : Fin d) (i : Fin (2 ^ t))
  | u0 (s : Fin d) (rail : Bool)
  | uInt (s : Fin d) (i : Fin (2 ^ t))
  | sBit (s : Fin d) (j : Fin 4)
  deriving DecidableEq

public instance (d t : ℕ) : Fintype (VarB d t) :=
  Fintype.ofEquiv
    (((Fin d × Bool) ⊕ (Fin d × Fin (2 ^ t))) ⊕
     ((Fin d × Bool) ⊕ (Fin d × Fin (2 ^ t))) ⊕
     (Fin d × Fin 4))
    { toFun := fun
        | Sum.inl (Sum.inl (s, rail)) => .x0 s rail
        | Sum.inl (Sum.inr (s, i)) => .xInt s i
        | Sum.inr (Sum.inl (Sum.inl (s, rail))) => .u0 s rail
        | Sum.inr (Sum.inl (Sum.inr (s, i))) => .uInt s i
        | Sum.inr (Sum.inr (s, j)) => .sBit s j
      invFun := fun
        | .x0 s rail => Sum.inl (Sum.inl (s, rail))
        | .xInt s i => Sum.inl (Sum.inr (s, i))
        | .u0 s rail => Sum.inr (Sum.inl (Sum.inl (s, rail)))
        | .uInt s i => Sum.inr (Sum.inl (Sum.inr (s, i)))
        | .sBit s j => Sum.inr (Sum.inr (s, j))
      left_inv := fun x => by
        rcases x with (⟨s, rail⟩ | ⟨s, i⟩) | ((⟨s, rail⟩ | ⟨s, i⟩) | ⟨s, j⟩) <;> rfl
      right_inv := fun v => by cases v <;> rfl }

private theorem card_varB (d t : ℕ) :
    Fintype.card (VarB d t) = 2 * d * 2 ^ t + 8 * d := by
  have h : Fintype.card (VarB d t) =
      Fintype.card (((Fin d × Bool) ⊕ (Fin d × Fin (2 ^ t))) ⊕
        ((Fin d × Bool) ⊕ (Fin d × Fin (2 ^ t))) ⊕ (Fin d × Fin 4)) :=
    Finset.card_map _
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Equivalence between `VarB d t` and `Fin (2 * d * 2 ^ t + 8 * d)`. -/
public noncomputable def varBEquivFin (d t : ℕ) :
    VarB d t ≃ Fin (2 * d * 2 ^ t + 8 * d) :=
  Fintype.equivFinOfCardEq (card_varB d t)

@[expose] public section

/-- Feature tuple index `{0, 1, ..., 2 ^ t} ^ d`, with `none` representing boundary coordinate `0`
and `some i` representing interior coordinate `i + 1`. -/
abbrev Idx (d t : ℕ) := Fin d → Option (Fin (2 ^ t))

/-- Interior tuple index `{1, ..., 2 ^ t} ^ d`. -/
abbrev IntIdx (d t : ℕ) := Fin d → Fin (2 ^ t)

/-- Embed an interior tuple into `Idx d t`. -/
def intEmbed {d t : ℕ} (a : IntIdx d t) : Idx d t :=
  fun s => some (a s)

/-- Boundary tuple index: tuples in `Idx d t` having at least one `none` coordinate. -/
abbrev BdyIdx (d t : ℕ) := {q : Idx d t // ∃ s : Fin d, q s = none}

/-- Number of interior tuples `M = (2 ^ t) ^ d`. -/
abbrev M (d t : ℕ) : ℕ := (2 ^ t) ^ d

/-- Positivity of the interior tuple count `M d t`. -/
theorem M_pos (d t : ℕ) : 0 < M d t :=
  pow_pos (pow_pos (by norm_num) t) d

/-- Canonical bijection between `Fin (M d t)` and `IntIdx d t`. -/
abbrev eInt (d t : ℕ) : Fin (M d t) ≃ IntIdx d t :=
  finFunctionFinEquiv.symm

/-- Last interior index `M d t - 1`. -/
def lastM (d t : ℕ) : Fin (M d t) :=
  ⟨M d t - 1, Nat.sub_lt (M_pos d t) zero_lt_one⟩

/-- Column index of the feature vector `Φ(Z)`: `X`-monomials, `U`-monomials, and `S`-feature. -/
abbrev ColB (d t : ℕ) := Idx d t ⊕ Idx d t ⊕ Unit

/-- Row index of the linear system `A`: `2 |∂|` boundary rows, `M` top interior rows,
`M` bottom interior rows, and `1` cyclic-break row. -/
inductive RowB (d t : ℕ) : Type
  | bdy (p : BdyIdx d t) (sign : Bool)
  | top (r : Fin (M d t))
  | bot (r : Fin (M d t))
  | cyc
  deriving DecidableEq

/-- Explicit sum decomposition of `RowB d t`. -/
def rowBEquivSum (d t : ℕ) :
    RowB d t ≃ (BdyIdx d t × Bool) ⊕ Fin (M d t) ⊕ Fin (M d t) ⊕ Unit where
  toFun
    | .bdy p s => Sum.inl (p, s)
    | .top r => Sum.inr (Sum.inl r)
    | .bot r => Sum.inr (Sum.inr (Sum.inl r))
    | .cyc => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (p, s) => .bdy p s
    | Sum.inr (Sum.inl r) => .top r
    | Sum.inr (Sum.inr (Sum.inl r)) => .bot r
    | Sum.inr (Sum.inr (Sum.inr ())) => .cyc
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨p, s⟩ | (r | (r | ⟨⟩)) <;> rfl

instance (d t : ℕ) : Fintype (RowB d t) :=
  Fintype.ofEquiv _ (rowBEquivSum d t).symm

/-- The distinguished target column `u_{lastM}` corresponding to a single un-doubled monomial. -/
noncomputable def targetCol (d t : ℕ) : ColB d t :=
  Sum.inr (Sum.inl (intEmbed (eInt d t (lastM d t))))

/-- The `d`-element set of un-doubled `U`-variables whose character equals `Φ(Z)_{targetCol}`. -/
noncomputable def targetSet (d t : ℕ) : Finset (VarB d t) :=
  Finset.univ.image fun s : Fin d => VarB.uInt s (eInt d t (lastM d t) s)

/-- The target variable set has cardinality `d`. -/
theorem card_targetSet (d t : ℕ) : #(targetSet d t) = d := by
  rw [targetSet, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro s₁ s₂ h
    cases h
    rfl

/-! ### Feature map `Φ` and non-vanishing PTF construction -/

/-- Rational sign of a Boolean bit: `(-1 : ℚ) ^ b.toNat` (`false ↦ 1`, `true ↦ -1`). -/
def sgnQ (b : Bool) : ℚ := (-1 : ℚ) ^ b.toNat

/-- Casting `sgnQ b` to `ℝ` equals `signVal b`. -/
theorem sgnQ_cast (b : Bool) : (sgnQ b : ℝ) = signVal b := by
  cases b <;> simp [sgnQ, signVal]

/-- Dual-rail block index (`X` or `U`). -/
inductive RailBlock : Type
  | X
  | U
  deriving DecidableEq

/-- Dual-rail boundary variable in block `blk`, slot `s`, rail `rail`. -/
def railVar0 {d t : ℕ} : RailBlock → Fin d → Bool → VarB d t
  | .X => VarB.x0
  | .U => VarB.u0

/-- Interior variable in block `blk`, slot `s`, coordinate `i`. -/
def railVarInt {d t : ℕ} : RailBlock → Fin d → Fin (2 ^ t) → VarB d t
  | .X => VarB.xInt
  | .U => VarB.uInt

/-- Unified slot-`s` feature vector for dual-rail block `blk` (`X` or `U`) over `ℚ`. -/
def railFeat {d t : ℕ} (blk : RailBlock) (Z : VarB d t → Bool) (s : Fin d) :
    Option (Fin (2 ^ t)) → ℚ
  | none => (sgnQ (Z (railVar0 blk s false)) + sgnQ (Z (railVar0 blk s true))) / 2
  | some i => sgnQ (Z (railVarInt blk s i))

/-- Slot-`s` average for block `S` over `ℚ`. -/
def sBar {d t : ℕ} (Z : VarB d t → Bool) (s : Fin d) : ℚ :=
  (∑ j : Fin 4, sgnQ (Z (.sBit s j))) / 4

/-- Rational feature vector `Φ(Z)` indexed by `ColB d t`. -/
def PhiQ {d t : ℕ} (Z : VarB d t → Bool) : ColB d t → ℚ
  | Sum.inl q => ∏ s : Fin d, railFeat .X Z s (q s)
  | Sum.inr (Sum.inl q) => ∏ s : Fin d, railFeat .U Z s (q s)
  | Sum.inr (Sum.inr ()) => ∏ s : Fin d, sBar Z s

/-- Real feature vector `Φ(Z)` obtained by casting `PhiQ` to `ℝ`. -/
def PhiR {d t : ℕ} (Z : VarB d t → Bool) (j : ColB d t) : ℝ :=
  (PhiQ Z j : ℝ)

end

private theorem exists_int_two_pow_mul_PhiQ {d t : ℕ} (Z : VarB d t → Bool) (j : ColB d t) :
    ∃ m : ℤ, (2 : ℚ) ^ d * PhiQ Z j = m := by
  have hrailInt (blk : RailBlock) (s : Fin d) (o : Option (Fin (2 ^ t))) :
      ∃ m : ℤ, railFeat blk Z s o = m := by
    cases o with
    | none =>
      refine ⟨if Z (railVar0 blk s false) = Z (railVar0 blk s true) then
        if Z (railVar0 blk s false) then -1 else 1 else 0, ?_⟩
      rcases h1 : Z (railVar0 blk s false) <;> rcases h2 : Z (railVar0 blk s true) <;>
        norm_num [railFeat, sgnQ, h1, h2]
    | some i =>
      refine ⟨if Z (railVarInt blk s i) then -1 else 1, ?_⟩
      rcases h1 : Z (railVarInt blk s i) <;> norm_num [railFeat, sgnQ, h1]
  have hrailProd (blk : RailBlock) (q : Idx d t) :
      ∃ m : ℤ, (2 : ℚ) ^ d * ∏ s : Fin d, railFeat blk Z s (q s) = m := by
    choose m hm using fun s => hrailInt blk s (q s)
    exact ⟨(2 : ℤ) ^ d * ∏ s : Fin d, m s, by simp [hm]⟩
  have hsInt (s : Fin d) : ∃ m : ℤ, (2 : ℚ) * sBar Z s = m := by
    refine ⟨2 - ∑ j : Fin 4, ((Z (.sBit s j)).toNat : ℤ), ?_⟩
    have hterm (j : Fin 4) : sgnQ (Z (.sBit s j)) = 1 - 2 * ((Z (.sBit s j)).toNat : ℚ) := by
      cases Z (.sBit s j) <;> norm_num [sgnQ]
    simp only [sBar, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    push_cast
    ring
  rcases j with q | (q | ⟨⟩)
  · exact hrailProd .X q
  · exact hrailProd .U q
  · choose m hm using hsInt
    refine ⟨∏ s : Fin d, m s, ?_⟩
    simp only [PhiQ, Int.cast_prod]
    rw [show (2 : ℚ) ^ d = ∏ _s : Fin d, (2 : ℚ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => hm s

private theorem PhiR_mem_lowDegree {d t : ℕ} (j : ColB d t) :
    (fun Z : VarB d t → Bool => PhiR Z j) ∈ lowDegree ℝ (VarB d t) d := by
  have hsign (v : VarB d t) :
      (fun Z : VarB d t → Bool => signVal (Z v)) ∈ lowDegree ℝ (VarB d t) 1 := by
    rw [show (fun Z : VarB d t → Bool => signVal (Z v)) = chi ℝ ({v} : Finset (VarB d t)) from
      funext fun Z => (chi_singleton v Z).symm]
    simpa only [Finset.card_singleton] using chi_mem_lowDegree (F := ℝ) ({v} : Finset (VarB d t))
  have hprod_deg (f : Fin d → (VarB d t → Bool) → ℝ)
      (hf : ∀ s : Fin d, f s ∈ lowDegree ℝ (VarB d t) 1) :
      (fun Z : VarB d t → Bool => ∏ s : Fin d, f s Z) ∈ lowDegree ℝ (VarB d t) d := by
    rw [show (fun Z : VarB d t → Bool => ∏ s : Fin d, f s Z) = ∏ s : Fin d, f s from
      funext fun Z => by simp only [Finset.prod_apply]]
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
      prod_mem_lowDegree (R := ℝ) (ι := VarB d t) (a := 1) Finset.univ fun s _ => hf s
  have hrail_deg (blk : RailBlock) (q : Idx d t) :
      (fun Z : VarB d t → Bool => ∏ s : Fin d, (railFeat blk Z s (q s) : ℝ)) ∈
        lowDegree ℝ (VarB d t) d :=
    hprod_deg (fun s Z => (railFeat blk Z s (q s) : ℝ)) fun s => by
      cases q s with
      | none =>
        rw [show (fun Z : VarB d t → Bool => (railFeat blk Z s none : ℝ)) =
            (2 : ℝ)⁻¹ • ((fun Z => signVal (Z (railVar0 blk s false))) +
              (fun Z => signVal (Z (railVar0 blk s true)))) from
          funext fun Z => by simp [railFeat, sgnQ_cast, div_eq_inv_mul]]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hsign _) (hsign _))
      | some i => simpa only [railFeat, sgnQ_cast] using hsign (railVarInt blk s i)
  rcases j with q | (q | ⟨⟩)
  · simpa only [PhiR, PhiQ, Rat.cast_prod] using hrail_deg .X q
  · simpa only [PhiR, PhiQ, Rat.cast_prod] using hrail_deg .U q
  · simp only [PhiR, PhiQ, Rat.cast_prod]
    refine hprod_deg (fun s Z => (sBar Z s : ℝ)) fun s => ?_
    rw [show (fun Z : VarB d t → Bool => (sBar Z s : ℝ)) =
        (4 : ℝ)⁻¹ • ∑ k : Fin 4, fun Z => signVal (Z (.sBit s k)) from
      funext fun Z => by simp [sBar, sgnQ_cast, div_eq_inv_mul]]
    exact Submodule.smul_mem _ _ (sum_mem_lowDegree _ fun k _ => hsign _)

/-- Perturbing any rational linear combination of `PhiQ` by `eps = 1 / (2 * 2^d * D)` yields a
nowhere-vanishing degree-`d` PTF with `0 < eps < 1`. -/
public theorem exists_nonvanishing_varB_ptf {d t : ℕ} (wStar : ColB d t → ℚ) :
    ∃ eps : ℚ, 0 < eps ∧ eps < 1 ∧
      IsPTF d (fun Z : VarB d t → Bool =>
        decide ((∑ j : ColB d t, wStar j * PhiQ Z j) + eps < 0)) := by
  obtain ⟨D1, hD1_pos, c, hc_eq⟩ := exists_pos_nat_mul_rat_eq_int wStar
  let eps : ℚ := 1 / (2 * (2 : ℚ) ^ d * (D1 : ℚ))
  have hD1Q : (0 : ℚ) < D1 := Nat.cast_pos.2 hD1_pos
  have heps_lt_one : eps < 1 := (div_lt_one (by positivity)).2 <| by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := d) (by norm_num : (1 : ℚ) ≤ 2))
      (Nat.one_le_cast.mpr hD1_pos)
    linarith
  let PQ : (VarB d t → Bool) → ℚ := fun Z => (∑ j : ColB d t, wStar j * PhiQ Z j) + eps
  have hPQ_ne (Z : VarB d t → Bool) : (PQ Z : ℝ) ≠ 0 := by
    intro hzeroR
    have hzero : PQ Z = 0 := by exact_mod_cast hzeroR
    choose mPhi hmPhi using fun j => exists_int_two_pow_mul_PhiQ Z j
    have hK : 2 * (2 : ℚ) ^ d * (D1 : ℚ) * ∑ j : ColB d t, wStar j * PhiQ Z j =
        ((2 * ∑ j : ColB d t, c j * mPhi j : ℤ) : ℚ) := by
      rw [Finset.mul_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 * (2 : ℚ) ^ d * (D1 : ℚ) * (wStar j * PhiQ Z j) =
          2 * (((D1 : ℚ) * wStar j) * ((2 : ℚ) ^ d * PhiQ Z j)) by ring, ← hc_eq j, hmPhi j]
      simp [Int.cast_mul]
    have hodd : 2 * (2 : ℚ) ^ d * (D1 : ℚ) * PQ Z =
        ((2 * ∑ j : ColB d t, c j * mPhi j + 1 : ℤ) : ℚ) := by
      simp only [PQ, eps, mul_add]
      rw [mul_one_div_cancel (by positivity : (2 : ℚ) * (2 : ℚ) ^ d * (D1 : ℚ) ≠ 0), hK]
      simp
    rw [hzero, mul_zero] at hodd
    have : (2 * ∑ j : ColB d t, c j * mPhi j + 1 : ℤ) = 0 :=
      Int.cast_injective (α := ℚ) (by simpa only [Int.cast_zero] using hodd.symm)
    omega
  have hdeg : (fun Z : VarB d t → Bool => (PQ Z : ℝ)) ∈ lowDegree ℝ (VarB d t) d := by
    rw [show (fun Z : VarB d t → Bool => (PQ Z : ℝ)) =
        (∑ j : ColB d t, (wStar j : ℝ) • fun Z => PhiR Z j) + fun _ => (eps : ℝ) from
      funext fun Z => by simp [PQ, PhiR]]
    exact Submodule.add_mem _
      (sum_mem_lowDegree _ fun j _ => Submodule.smul_mem _ _ (PhiR_mem_lowDegree j))
      (const_mem_lowDegree d _)
  have heq : (fun Z => decide (PQ Z < 0)) = fun Z => decide ((PQ Z : ℝ) < 0) :=
    funext fun Z => by simp only [Rat.cast_lt_zero]
  exact ⟨eps, by positivity, heps_lt_one,
    by simpa only [← heq] using isPTF_decide_lt_zero hdeg hPQ_ne⟩

end Cslib.BitString.BoundaryElimination.Internal
