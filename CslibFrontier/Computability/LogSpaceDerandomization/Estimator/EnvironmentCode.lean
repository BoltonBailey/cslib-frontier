/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironment
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Codes of environments

An environment of three frames over `ZMod P` has 24 coordinates: for each frame the four
coordinates of the constant column, then the four coordinates of the frame vector. The frame vectors
have to be nonzero. A number below `P ^ 24` gives 24 coordinates, its digits in base `P`, so that a
loop over the numbers below `P ^ 24` with a test of the frame vectors visits every environment
once.

## Main definitions

* `coord`: the coordinates of an environment.
* `environmentCode`: the list of the coordinates, as naturals.
* `ValidCoords`, `ofCoords`: the environment with given coordinates.
* `digit`: the digits of a number.

## Main results

* `countP_environments`: counting environments by a loop over numbers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability

variable {P : ℕ}

/-- The coordinates of an environment: `t = 8 j + i` is the coordinate `i` of the constant column of
the frame `j`, and `t = 8 j + 4 + i` is the coordinate `i` of its frame vector. -/
@[expose] def coord (σ : Environment P 3) (t : ℕ) : ZMod P :=
  if t / 4 % 2 = 0 then (σ (Fin.ofNat 3 (t / 8))).1 (Fin.ofNat 4 t)
  else (σ (Fin.ofNat 3 (t / 8))).2.val 0 (Fin.ofNat 4 t)

theorem coord_column (σ : Environment P 3) (j : Fin 3) (i : Fin 4) :
    coord σ (8 * j + i) = (σ j).1 i := by
  fin_cases j <;> fin_cases i <;> rfl

theorem coord_frame (σ : Environment P 3) (j : Fin 3) (i : Fin 4) :
    coord σ (8 * j + 4 + i) = (σ j).2.val 0 i := by
  fin_cases j <;> fin_cases i <;> rfl

theorem ext_coord {σ τ : Environment P 3} (h : ∀ t < 24, coord σ t = coord τ t) : σ = τ := by
  funext j
  refine Prod.ext (funext fun i => ?_) (Subtype.ext (funext fun r => funext fun i => ?_))
  · rw [← coord_column, ← coord_column, h _ (by omega)]
  · rw [Subsingleton.elim r 0, ← coord_frame, ← coord_frame, h _ (by omega)]

/-- The coordinates of an environment, as naturals below `P`. -/
@[expose] def environmentCode (σ : Environment P 3) : List ℕ :=
  (List.range 24).map fun t => (coord σ t).val

theorem getD_environmentCode (σ : Environment P 3) {t : ℕ} (ht : t < 24) :
    (environmentCode σ).getD t 0 = (coord σ t).val := by
  simp [environmentCode, List.getD_eq_getElem?_getD, ht]

theorem getD_environmentCode_column (σ : Environment P 3) (j : Fin 3) (i : Fin 4) :
    (environmentCode σ).getD (8 * j + i) 0 = ((σ j).1 i).val := by
  rw [getD_environmentCode σ (by omega), coord_column]

theorem getD_environmentCode_frame (σ : Environment P 3) (j : Fin 3) (i : Fin 4) :
    (environmentCode σ).getD (8 * j + 4 + i) 0 = ((σ j).2.val 0 i).val := by
  rw [getD_environmentCode σ (by omega), coord_frame]

theorem environmentCode_injective [NeZero P] :
    Function.Injective (environmentCode : Environment P 3 → List ℕ) := fun σ τ h =>
  ext_coord fun t ht => ZMod.val_injective P (by
    rw [← getD_environmentCode σ ht, ← getD_environmentCode τ ht, h])

/-- The frame vectors with these coordinates are not zero. -/
@[expose] def ValidCoords (w : ℕ → ZMod P) : Prop :=
  ∀ j : Fin 3, (fun i : Fin 4 => w (8 * j + 4 + i)) ≠ 0

instance (w : ℕ → ZMod P) : Decidable (ValidCoords w) :=
  inferInstanceAs (Decidable (∀ j : Fin 3, (fun i : Fin 4 => w (8 * j + 4 + i)) ≠ 0))

variable [Fact P.Prime]

/-- The environment with these coordinates; frame vectors that are zero are replaced. -/
@[expose] noncomputable def ofCoords (w : ℕ → ZMod P) : Environment P 3 := fun j =>
  (fun i => w (8 * j + i), Frame.ofVec fun i : Fin 4 => w (8 * j + 4 + i))

theorem coord_ofCoords {w : ℕ → ZMod P} (hw : ValidCoords w) {t : ℕ} (ht : t < 24) :
    coord (ofCoords w) t = w t := by
  have hj : t / 8 < 3 := by omega
  by_cases h : t % 8 < 4
  · have := coord_column (ofCoords w) ⟨t / 8, hj⟩ ⟨t % 8, h⟩
    rw [show 8 * (t / 8) + t % 8 = t by omega] at this
    rw [this]
    change w (8 * (t / 8) + t % 8) = w t
    rw [show 8 * (t / 8) + t % 8 = t by omega]
  · have hi : t % 8 - 4 < 4 := by omega
    have := coord_frame (ofCoords w) ⟨t / 8, hj⟩ ⟨t % 8 - 4, hi⟩
    rw [show 8 * (t / 8) + 4 + (t % 8 - 4) = t by omega] at this
    rw [this, ofCoords, Frame.ofVec_val (hw ⟨t / 8, hj⟩)]
    change w (8 * (t / 8) + 4 + (t % 8 - 4)) = w t
    rw [show 8 * (t / 8) + 4 + (t % 8 - 4) = t by omega]

theorem validCoords_coord (σ : Environment P 3) : ValidCoords (coord σ) := fun j h => by
  refine (Frame.equivNeZero (σ j).2).property (funext fun i => ?_)
  rw [← congrFun h i]
  exact (coord_frame σ j i).symm

theorem ofCoords_congr {w w' : ℕ → ZMod P} (hw : ValidCoords w) (hw' : ValidCoords w')
    (h : ∀ t < 24, w t = w' t) : ofCoords w = ofCoords w' :=
  ext_coord fun t ht => by rw [coord_ofCoords hw ht, coord_ofCoords hw' ht, h t ht]

theorem ofCoords_coord (σ : Environment P 3) : ofCoords (coord σ) = σ :=
  ext_coord fun _ ht => coord_ofCoords (validCoords_coord σ) ht

omit [Fact P.Prime] in
theorem validCoords_congr {w w' : ℕ → ZMod P} (h : ∀ t < 24, w t = w' t) :
    ValidCoords w ↔ ValidCoords w' :=
  forall_congr' fun j => by
    rw [show (fun i : Fin 4 => w (8 * j + 4 + i)) = fun i : Fin 4 => w' (8 * j + 4 + i) from
      funext fun i => h _ (by omega)]

variable (P) in
/-- The digits of a number in base `P`, in `ZMod P`. -/
@[expose] def digit (i t : ℕ) : ZMod P := ((i / P ^ t % P : ℕ) : ZMod P)

theorem val_digit (i t : ℕ) : (digit P i t).val = i / P ^ t % P :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (Fact.out : P.Prime).pos)

theorem environmentCode_ofCoords_digit {i : ℕ} (hi : ValidCoords (digit P i)) :
    environmentCode (ofCoords (digit P i)) = (List.range 24).map fun t => i / P ^ t % P :=
  List.map_congr_left fun t ht => by
    rw [coord_ofCoords hi (List.mem_range.1 ht), val_digit]

/-- The number with the coordinates of an environment as digits. -/
private theorem exists_digit (σ : Environment P 3) :
    ∃ i < P ^ 24, ∀ t < 24, digit P i t = coord σ t := by
  let f : Fin 24 → Fin P := fun t => ⟨(coord σ t).val, ZMod.val_lt _⟩
  refine ⟨finFunctionFinEquiv f, (finFunctionFinEquiv f).isLt, fun t ht => ?_⟩
  have h := congrFun (finFunctionFinEquiv.symm_apply_apply f) ⟨t, ht⟩
  apply ZMod.val_injective P
  rw [val_digit]
  exact congrArg Fin.val h

private theorem eq_of_digit {i i' : ℕ} (hi : i < P ^ 24) (hi' : i' < P ^ 24)
    (h : ∀ t < 24, digit P i t = digit P i' t) : i = i' := by
  have hs : finFunctionFinEquiv.symm (⟨i, hi⟩ : Fin (P ^ 24)) =
      finFunctionFinEquiv.symm (⟨i', hi'⟩ : Fin (P ^ 24)) := funext fun t => Fin.ext (by
    have := congrArg ZMod.val (h t t.isLt)
    rwa [val_digit, val_digit] at this)
  exact congrArg Fin.val (finFunctionFinEquiv.symm.injective hs)

/-- **Counting environments by a loop**: if a test of the numbers below `P ^ 24` accepts those whose
digits are the coordinates of an environment with the property `Q`, then it accepts as many numbers
as there are environments with this property. -/
theorem countP_environments (Q : Environment P 3 → Prop) [DecidablePred Q] (test : ℕ → Bool)
    (h : ∀ i < P ^ 24, test i = true ↔ ValidCoords (digit P i) ∧ Q (ofCoords (digit P i))) :
    (List.range (P ^ 24)).countP test = #{σ | Q σ} := by
  rw [List.countP_range_eq_card_filter]
  refine card_bij (fun i _ => ofCoords (digit P i.val)) (fun i hi => ?_)
    (fun i hi i' hi' hEq => ?_) (fun σ hσ => ?_)
  · exact mem_filter.2 ⟨mem_univ _, ((h i.val i.isLt).1 (mem_filter.1 hi).2).2⟩
  · have hv := ((h i.val i.isLt).1 (mem_filter.1 hi).2).1
    have hv' := ((h i'.val i'.isLt).1 (mem_filter.1 hi').2).1
    refine Fin.ext (eq_of_digit i.isLt i'.isLt fun t ht => ?_)
    rw [← coord_ofCoords hv ht, ← coord_ofCoords hv' ht, hEq]
  · obtain ⟨i, hi, hd⟩ := exists_digit σ
    have hv := (validCoords_congr hd).2 (validCoords_coord σ)
    have ho : ofCoords (digit P i) = σ := by
      rw [ofCoords_congr hv (validCoords_coord σ) hd, ofCoords_coord]
    exact ⟨⟨i, hi⟩, mem_filter.2 ⟨mem_univ _, (h i hi).2 ⟨hv, ho ▸ (mem_filter.1 hσ).2⟩⟩, ho⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
