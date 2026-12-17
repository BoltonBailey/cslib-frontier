/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.State
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction

/-!
# A catalyst from the absence of additive states

Let `S` be an ordered commutative semiring in which every element is nonnegative and below a
natural number. If no monotone additive state detects `T` with multiplicity `k` (see
`Cslib.SemiringSpectrum.stateSet`), then for some `m > 0` there are `D` and `s` with
`D + m + T * s ≤ D + k * s`. The element `D` is a *catalyst*: it is not cancelled, and the order
of `S` need not be cancellative.

This is the additive half of the proof of [OpenAI2026EuclideanSpectrum, Lemma 2.2]. The states lie
in a compact box,
so finitely many of the linear conditions defining them are already inconsistent on the box.
These finitely many conditions involve finitely many coordinates and form an infeasible system of
linear inequalities with integer coefficients. Farkas' lemma over `ℚ`
(`Matrix.not_exists_mulVec_le_iff`) gives a nonnegative rational, hence natural, combination of
the rows that reads `0 ≤ -m`. Each row is witnessed by an inequality of `S`, so evaluating the
combination in the Grothendieck group `Algebra.GrothendieckAddGroup S` of `(S, +)` gives an
equality there. Equality in the Grothendieck group holds after adding a common element, which
becomes the catalyst.

## Main results

* `Cslib.SemiringSpectrum.exists_catalyst_of_stateSet_eq_empty`.

## References

* [OpenAI2026EuclideanSpectrum], §2.4, proof of Lemma 2.2
-/

public section

namespace Cslib.SemiringSpectrum

open Set Finset Matrix

variable {S : Type*} [CommSemiring S]

/-- The embedding of `S` into the Grothendieck group of `(S, +)`. -/
private noncomputable def emb : S →+ Algebra.GrothendieckAddGroup S :=
  Algebra.GrothendieckAddGroup.of

private theorem emb_eq_emb_iff {x y : S} : emb x = emb y ↔ ∃ c : S, c + x = c + y := by
  simp [emb, AddSubmonoid.LocalizationMap.eq_iff_exists]

private theorem emb_natCast (n : ℕ) : emb (n : S) = (n : ℤ) • emb 1 := by
  rw [natCast_zsmul, ← map_nsmul, nsmul_one]

/-- A finite nonnegative rational vector becomes a natural vector after multiplication by a
positive natural number. -/
private theorem exists_nat_mul_eq {ι : Type*} [Finite ι] (y : ι → ℚ) (hy : 0 ≤ y) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : ι → ℕ, ∀ i, (c i : ℚ) = N * y i := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (y i).den, Finset.prod_pos fun i _ => (y i).den_pos,
    fun i => (∏ j, (y j).den) / (y i).den * (y i).num.toNat, fun i => ?_⟩
  have hd : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (mem_univ i)
  have hn : ((y i).num.toNat : ℚ) = (y i).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hy i))
  rw [Nat.cast_mul, Nat.cast_div hd (by exact_mod_cast (y i).den_ne_zero), hn]
  nth_rewrite 3 [← Rat.num_div_den (y i)]
  field_simp

variable [PartialOrder S]

/-- The linear inequalities on the coordinates of a function `f : S → ℝ` used below: the box
`0 ≤ f s ≤ R s` (`lower`, `upper`) and both halves of each equation defining a state. -/
private inductive Atom (S : Type*) [CommSemiring S] [PartialOrder S] where
  | lower (s : S)
  | upper (s : S)
  | zero (b : Bool)
  | one (b : Bool)
  | add (x y : S) (b : Bool)
  | order (x y : S) (h : x ≤ y)
  | detect (s : S)

namespace Atom

/-- The sign selecting one half of an equation. -/
private def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The coefficients of an atom: it reads `∑ u, coef u * f u ≤ const`. -/
private noncomputable def coef (T : S) (k : ℕ) : Atom S → S →₀ ℤ
  | lower s => -Finsupp.single s 1
  | upper s => Finsupp.single s 1
  | zero b => sgn b • Finsupp.single 0 1
  | one b => sgn b • Finsupp.single 1 1
  | add x y b => sgn b • (Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1)
  | order x y _ => Finsupp.single x 1 - Finsupp.single y 1
  | detect s => (k : ℤ) • Finsupp.single s 1 - Finsupp.single (T * s) 1

/-- The constant of an atom. -/
private def const (R : S → ℕ) : Atom S → ℤ
  | upper s => R s
  | one b => sgn b
  | _ => 0

/-- `f` satisfies the atom `a`. -/
private def Holds (T : S) (k : ℕ) (R : S → ℕ) (f : S → ℝ) (a : Atom S) : Prop :=
  Finsupp.linearCombination ℤ f (a.coef T k) ≤ a.const R

private theorem isClosed_holds (T : S) (k : ℕ) (R : S → ℕ) (a : Atom S) :
    IsClosed {f : S → ℝ | Holds T k R f a} := by
  have : (fun f : S → ℝ => Finsupp.linearCombination ℤ f (a.coef T k)) =
      fun f => ∑ u ∈ (a.coef T k).support, (a.coef T k u : ℝ) * f u := by
    ext f
    simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  refine isClosed_le ?_ continuous_const
  rw [this]
  exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_apply u)

/-- A function satisfying every atom is a state. -/
private theorem isState_of_holds {T : S} {k : ℕ} {R : S → ℕ} {f : S → ℝ}
    (h : ∀ a, Holds T k R f a) : IsState T k f := by
  have h' (a : Atom S) := h a
  simp only [Holds, coef, const, sgn] at h'
  refine ⟨?_, ?_, fun x y => ?_, fun x y hxy => ?_, fun s => ?_⟩
  · have := h' (zero false); have := h' (zero true); simp at *; linarith
  · have := h' (one false); have := h' (one true); simp at *; linarith
  · have := h' (add x y false); have := h' (add x y true); simp at *; linarith
  · have := h' (order x y hxy); simp at *; linarith
  · have := h' (detect s); simp at *; linarith

/-- Every atom is witnessed by an inequality of `S`, together with a detection term. -/
private theorem witness (T : S) (k : ℕ) (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x)
    (hR : ∀ x : S, x ≤ R x) (a : Atom S) : ∃ lo hi d : S, lo ≤ hi ∧
    a.const R • emb (1 : S) -
        Finsupp.linearCombination ℤ emb (a.coef T k) =
      emb hi - emb lo +
        (emb (T * d) - k • emb d) := by
  cases a with
  | lower s => exact ⟨0, s, 0, hzero s, by simp [coef, const]⟩
  | upper s => exact ⟨s, R s, 0, hR s, by simp [coef, const, emb_natCast]⟩
  | zero b => exact ⟨0, 0, 0, le_rfl, by simp [coef, const]⟩
  | one b => exact ⟨0, 0, 0, le_rfl, by simp [coef, const]⟩
  | add x y b => exact ⟨0, 0, 0, le_rfl, by simp [coef, const]⟩
  | order x y h => exact ⟨x, y, 0, h, by simp [coef, const]⟩
  | detect s => exact ⟨0, 0, s, le_rfl, by simp [coef, const]⟩

end Atom

/-- **Catalyst from the absence of states.** Let `S` be an ordered commutative semiring in which
every element is nonnegative and below a natural number. If no monotone additive state detects
`T` with multiplicity `k`, then `D + m + T * s ≤ D + k * s` for some `m > 0` and `D, s : S`. -/
theorem exists_catalyst_of_stateSet_eq_empty [IsOrderedAddMonoid S] (T : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, ∃ n : ℕ, x ≤ n) (hnone : stateSet T k = ∅) :
    ∃ m : ℕ, 0 < m ∧ ∃ D s : S, D + m + T * s ≤ D + k * s := by
  classical
  choose R hR using hbound
  -- Finitely many atoms are inconsistent on the box.
  have hbox := isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x)
  obtain ⟨F, hF⟩ := hbox.elim_finite_subfamily_closed (fun a => {f | Atom.Holds T k R f a})
      (Atom.isClosed_holds T k R) <| by
    refine Set.disjoint_left.mpr fun f _ hf => ?_
    have : f ∈ stateSet T k := Atom.isState_of_holds (mem_iInter.mp hf)
    simp [hnone] at this
  -- The finite system of these atoms and the box on their coordinates.
  let U : Finset S := F.biUnion fun a => (a.coef T k).support
  let rows : Finset (Atom S) := F ∪ (U.image .lower ∪ U.image .upper)
  have hsupp : ∀ a ∈ rows, (a.coef T k).support ⊆ U := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact subset_biUnion_of_mem (fun a => (a.coef T k).support) ha
    · rcases mem_union.mp ha with ha | ha <;> obtain ⟨u, hu, rfl⟩ := mem_image.mp ha <;>
        simpa [Atom.coef] using hu
  let A : Matrix rows U ℚ := fun a u => (a.val.coef T k u : ℚ)
  let b : rows → ℚ := fun a => (a.val.const R : ℚ)
  have hinf : ¬∃ x, A *ᵥ x ≤ b := by
    rintro ⟨x, hx⟩
    let f : S → ℝ := fun v => if h : v ∈ U then (x ⟨v, h⟩ : ℝ) else 0
    have hrow (a : Atom S) (ha : a ∈ rows) : Atom.Holds T k R f a := by
      have h := hx ⟨a, ha⟩
      simp only [mulVec, dotProduct, A, b] at h
      rw [Atom.Holds, Finsupp.linearCombination_apply_of_mem_supported ℤ
        ((Finsupp.mem_supported ℤ _).mpr (by exact_mod_cast hsupp a ha)), ← sum_coe_sort U]
      simpa [f, zsmul_eq_mul] using (Rat.cast_le (K := ℝ)).mpr h
    refine Set.disjoint_left.mp hF (show f ∈ Set.univ.pi _ from fun v _ => ?_) ?_
    · by_cases hv : v ∈ U
      · have h₁ := hrow _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hv)))
        have h₂ := hrow _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hv)))
        simp only [Atom.Holds, Atom.coef, Atom.const, map_neg, Finsupp.linearCombination_single,
          one_smul, Int.cast_zero, Int.cast_natCast] at h₁ h₂
        exact ⟨by linarith, by exact_mod_cast h₂⟩
      · simp [f, hv]
    · exact mem_iInter₂.mpr fun a ha => hrow a (mem_union_left _ ha)
  obtain ⟨y, hy, hyA, hyb⟩ := (not_exists_mulVec_le_iff A b).mp hinf
  obtain ⟨N, hN, c, hc⟩ := exists_nat_mul_eq y hy
  -- The cleared combination of the rows cancels every coordinate and has negative constant.
  have hcoef : ∑ a : rows, c a • a.val.coef T k = 0 := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, nsmul_eq_mul,
      FunLike.coe_zero, Pi.zero_apply]
    by_cases hv : v ∈ U
    · have h := congrFun hyA ⟨v, hv⟩
      simp only [vecMul, dotProduct, A, Pi.zero_apply] at h
      have : ((∑ a : rows, (c a : ℤ) * a.val.coef T k v : ℤ) : ℚ) = N * 0 := by
        sum_ring [← h, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hc]
      exact_mod_cast this.trans (mul_zero _)
    · exact sum_eq_zero fun a _ => by
        rw [Finsupp.notMem_support_iff.mp fun h => hv (hsupp a a.property h), mul_zero]
  have hconst : ∑ a : rows, (c a : ℤ) * a.val.const R < 0 := by
    have : ((∑ a : rows, (c a : ℤ) * a.val.const R : ℤ) : ℚ) = N * (y ⬝ᵥ b) := by
      sum_ring [dotProduct, b, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hc]
    exact_mod_cast this.trans_lt (mul_neg_of_pos_of_neg (by exact_mod_cast hN) hyb)
  -- Evaluate the combination in the Grothendieck group.
  choose lo hi d hle hw using Atom.witness T k R hzero hR
  let H := ∑ a : rows, c a • hi a
  let L := ∑ a : rows, c a • lo a
  let D := ∑ a : rows, c a • d a
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ a : rows, (c a : ℤ) * a.val.const R = -m :=
    ⟨(-∑ a : rows, (c a : ℤ) * a.val.const R).toNat, by omega⟩
  have hG : -((m : ℤ) • emb 1) = emb H - emb L + (emb (T * D) - k • emb D) := by
    calc -((m : ℤ) • emb 1)
        = (∑ a : rows, (c a : ℤ) * a.val.const R) • emb 1 -
            Finsupp.linearCombination ℤ emb (∑ a : rows, c a • a.val.coef T k) := by
          rw [hcoef, map_zero, sub_zero, hm, neg_smul]
      _ = ∑ a : rows, c a • (a.val.const R • emb 1 -
            Finsupp.linearCombination ℤ emb (a.val.coef T k)) := by
          simp only [smul_sub, sum_sub_distrib, map_sum, map_nsmul, sum_smul, mul_smul,
            natCast_zsmul]
      _ = _ := by
          simp only [hw, H, L, D, mul_sum, map_sum, map_nsmul, smul_add, smul_sub,
            sum_add_distrib, sum_sub_distrib, mul_smul_comm, smul_sum, smul_comm k]
  have hS : emb (H + T * D + m) = emb (L + k * D) := by
    rw [map_add, map_add, map_add, emb_natCast, ← nsmul_eq_mul, map_nsmul, ← sub_eq_zero,
      ← sub_eq_zero.mpr hG.symm]
    abel
  obtain ⟨e, he⟩ := emb_eq_emb_iff.mp hS
  refine ⟨m, by omega, e + H, D, ?_⟩
  calc (e : S) + H + m + T * D = e + (H + T * D + m) := by ring
    _ = e + (L + k * D) := he
    _ ≤ e + (H + k * D) := by
      gcongr
      exact sum_le_sum fun a _ => nsmul_le_nsmul_right (hle a) _
    _ = e + H + k * D := by ring

end Cslib.SemiringSpectrum
