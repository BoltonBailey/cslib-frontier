/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Basic
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.AltSeq
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.FlagGraph
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.VertexEncoding

/-!
# Flag Vertex Moves, Ridge Preservation, and Port Encoding

This module defines the four geometric pairing moves on `TuckerVertex` flags—adjacent swap
(`swapVertex`), boundary sign flip (`flipVertex`), dimension descent (`downVertex`), and dimension
ascent (`upVertex`)—proves their involution/round-trip identities, matches them to their bit-level
list implementations (`tuckerRidgePort`, `upPortList`), and proves how each move transforms the
underlying embedded flag vectors.

## Main definitions

* `Cslib.Complexity.OctahedralTucker.swapVertex`, `flipVertex`, `downVertex`, `upVertex`: the four
  Freund–Todd / Matoušek pairing moves on `TuckerVertex n`.
* `Cslib.Complexity.OctahedralTucker.vertexRidgePortStep`: single-ridge contribution to
  `tuckerFlagPortsBits`.

## Main results

* `Cslib.Complexity.OctahedralTucker.swapVertex_swapVertex`, `flipVertex_flipVertex`,
  `upVertex_downVertex`, `downVertex_upVertex`: involution and inverse laws for the four moves.
* `Cslib.Complexity.OctahedralTucker.swapVertex_ridge`, `flipVertex_ridge`,
  `downVertex_flagVec`, `upVertex_ridge_last`: geometric ridge preservation and antipodal sign
  transport under each move.
* `Cslib.Complexity.OctahedralTucker.tuckerRidgePort_eq_encode`, `upPortList_eq_encode`,
  `tuckerFlagPortsBits_eq_app`: exact correspondence between bit-level port lists and structured
  vertex moves.

## Implementation notes

Stating `tuckerRidgePort_eq_encode` directly for an arbitrary natural number `r : ℕ` (rather than
`r : Fin (v.m + 1)`) avoids wrapping and unwrapping `Fin` coercions across every graph-symmetry and
nodup proof in `OctahedralTucker.Reduction`.

## References

* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Lemma 1.
-/

public section

namespace Cslib.Complexity.OctahedralTucker

open Cslib Cslib.Combinatorics

/-! ### The four pairing moves on `TuckerVertex` -/

section Moves

variable {n : ℕ}

/-- Adjacent transposition move swapping positions `r` and `r + 1` in `v.perm`. -/
@[expose] def swapVertex (v : TuckerVertex n) {r : ℕ} (hr : r < v.m) : TuckerVertex n where
  m := v.m
  hm := v.hm
  perm := v.perm * Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩
  sgn := v.sgn
  hsgn := v.hsgn

/-- Boundary sign-flip move negating the sign at coordinate `v.perm (Fin.last v.m)`. -/
@[expose] def flipVertex (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) : TuckerVertex n where
  m := v.m
  hm := v.hm
  perm := v.perm
  sgn := Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m))))
  hsgn := by
    rw [Function.update_of_ne hne.symm]
    exact v.hsgn

/-- Dimension-descent move projecting a flag with `v.perm (Fin.last v.m) = Fin.last v.m` from
dimension `v.m` down to `v.m - 1` and re-normalizing the last active sign bit to `true`. -/
@[expose] noncomputable def downVertex (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) : TuckerVertex n where
  m := v.m - 1
  hm := by
    have := v.hm
    omega
  perm := Equiv.ofBijective
    (fun j : Fin (v.m - 1 + 1) => ⟨(v.perm ⟨j.val, by omega⟩).val, by
      have hjne : (⟨j.val, by omega⟩ : Fin (v.m + 1)) ≠ Fin.last v.m := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_last] at hval
        omega
      have hpne : v.perm ⟨j.val, by omega⟩ ≠ Fin.last v.m := fun h =>
        hjne (v.perm.injective (h.trans hlast.symm))
      have := (v.perm ⟨j.val, by omega⟩).isLt
      have : (v.perm ⟨j.val, by omega⟩).val ≠ v.m := fun h => hpne (Fin.ext h)
      omega⟩)
    (Finite.injective_iff_bijective.mp fun j₁ j₂ heq => by
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hp : v.perm ⟨j₁.val, by omega⟩ = v.perm ⟨j₂.val, by omega⟩ := Fin.ext hval
      have hval' : (⟨j₁.val, by omega⟩ : Fin (v.m + 1)).val =
          (⟨j₂.val, by omega⟩ : Fin (v.m + 1)).val := congrArg Fin.val (v.perm.injective hp)
      exact Fin.ext hval')
  sgn := fun j =>
    if v.sgn ⟨v.m - 1, by omega⟩ then v.sgn ⟨j.val, by omega⟩ else !(v.sgn ⟨j.val, by omega⟩)
  hsgn := by
    have hlast_eq : (Fin.last (v.m - 1) : Fin (v.m - 1 + 1)).val = v.m - 1 := rfl
    simp only [hlast_eq]
    cases v.sgn ⟨v.m - 1, by omega⟩ <;> simp

/-- Dimension-ascent move extending a flag from dimension `v.m` up to `v.m + 1`, fixing the new last
coordinate and flipping existing signs when `posAlt = false`. -/
@[expose] noncomputable def upVertex (v : TuckerVertex n) (hlt : v.m + 1 < n)
    (posAlt : Bool) : TuckerVertex n where
  m := v.m + 1
  hm := by omega
  perm := Equiv.ofBijective
    (fun j : Fin (v.m + 2) =>
      if h : j.val < v.m + 1 then ⟨(v.perm ⟨j.val, h⟩).val, by omega⟩ else Fin.last (v.m + 1))
    (Finite.injective_iff_bijective.mp fun j₁ j₂ heq => by
      by_cases h1 : j₁.val < v.m + 1 <;> by_cases h2 : j₂.val < v.m + 1
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have hval' : (⟨j₁.val, h1⟩ : Fin (v.m + 1)).val =
            (⟨j₂.val, h2⟩ : Fin (v.m + 1)).val := congrArg Fin.val (v.perm.injective (Fin.ext hval))
        exact Fin.ext hval'
      · simp only [h1, h2, ↓reduceDIte] at heq
        have := (v.perm ⟨j₁.val, h1⟩).isLt
        have hval := congrArg Fin.val heq
        simp only [Fin.val_last] at hval
        omega
      · simp only [h1, h2, ↓reduceDIte] at heq
        have := (v.perm ⟨j₂.val, h2⟩).isLt
        have hval := congrArg Fin.val heq
        simp only [Fin.val_last] at hval
        omega
      · exact Fin.ext (by omega))
  sgn := fun j =>
    if h : j.val < v.m + 1 then (if posAlt then v.sgn ⟨j.val, h⟩ else !(v.sgn ⟨j.val, h⟩))
    else true
  hsgn := by simp [Fin.last]

@[simp]
theorem swapVertex_m (v : TuckerVertex n) {r : ℕ} (hr : r < v.m) :
    (swapVertex v hr).m = v.m := rfl

@[simp]
theorem flipVertex_m (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) : (flipVertex v hne).m = v.m := rfl

@[simp]
theorem downVertex_m (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    (downVertex v hm hlast).m = v.m - 1 := rfl

theorem downVertex_m_add_one (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    (downVertex v hm hlast).m + 1 = v.m := by
  rw [downVertex_m]
  omega

private lemma downVertex_perm_val (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m)
    {i : ℕ} (hi1 : i < (downVertex v hm hlast).m + 1) (hi2 : i < v.m + 1) :
    ((downVertex v hm hlast).perm ⟨i, hi1⟩).val = (v.perm ⟨i, hi2⟩).val :=
  rfl

private lemma downVertex_sgn_apply (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m)
    {i : ℕ} (hi1 : i < (downVertex v hm hlast).m + 1) (hi2 : i < v.m + 1) :
    (downVertex v hm hlast).sgn ⟨i, hi1⟩ =
      if v.sgn ⟨v.m - 1, by omega⟩ then v.sgn ⟨i, hi2⟩ else !(v.sgn ⟨i, hi2⟩) := by
  dsimp [downVertex]

@[simp]
theorem upVertex_m (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    (upVertex v hlt posAlt).m = v.m + 1 := rfl

private lemma upVertex_perm_val (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool)
    {i : ℕ} (hi1 : i < (upVertex v hlt posAlt).m + 1) :
    ((upVertex v hlt posAlt).perm ⟨i, hi1⟩).val =
      if h : i < v.m + 1 then (v.perm ⟨i, h⟩).val else v.m + 1 := by
  change (if h : i < v.m + 1 then (⟨(v.perm ⟨i, h⟩).val, by omega⟩ : Fin (v.m + 2))
    else Fin.last (v.m + 1)).val = _
  split_ifs <;> rfl

private lemma upVertex_sgn_apply (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool)
    {i : ℕ} (hi1 : i < (upVertex v hlt posAlt).m + 1) :
    (upVertex v hlt posAlt).sgn ⟨i, hi1⟩ =
      if h : i < v.m + 1 then (if posAlt then v.sgn ⟨i, h⟩ else !(v.sgn ⟨i, h⟩)) else true := by
  dsimp [upVertex]

theorem upVertex_perm_last (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    (upVertex v hlt posAlt).perm (Fin.last (v.m + 1)) = Fin.last (v.m + 1) := by
  apply Fin.ext
  have hu : (Fin.last (v.m + 1)).val < (upVertex v hlt posAlt).m + 1 := by
    rw [upVertex_m]
    omega
  have hval := upVertex_perm_val v hlt posAlt hu
  have hnot : ¬ ((Fin.last (v.m + 1)).val < v.m + 1) := Nat.lt_irrefl _
  simp only [hnot, ↓reduceDIte] at hval
  exact hval

private lemma downVertex_perm_symm_val (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) {c : ℕ} (hc : c < v.m)
    (hc_d : c < (downVertex v hm hlast).m + 1) (hc_v : c < v.m + 1) :
    ((downVertex v hm hlast).perm.symm ⟨c, hc_d⟩).val = (v.perm.symm ⟨c, hc_v⟩).val := by
  have hne_l : v.perm.symm ⟨c, hc_v⟩ ≠ Fin.last v.m := fun h => by
    have := congrArg (fun x => (v.perm x).val) h
    rw [Equiv.apply_symm_apply, hlast] at this
    simp only [Fin.val_last] at this
    omega
  let u : Fin ((downVertex v hm hlast).m + 1) := ⟨(v.perm.symm ⟨c, hc_v⟩).val, by
    rw [downVertex_m]
    have := (v.perm.symm ⟨c, hc_v⟩).isLt
    have : (v.perm.symm ⟨c, hc_v⟩).val ≠ v.m := fun h => hne_l (Fin.ext h)
    omega⟩
  have happly : (downVertex v hm hlast).perm u = ⟨c, hc_d⟩ := by
    apply Fin.ext
    rw [downVertex_perm_val v hm hlast u.isLt (v.perm.symm ⟨c, hc_v⟩).isLt]
    exact congrArg Fin.val (v.perm.apply_symm_apply ⟨c, hc_v⟩)
  rw [(downVertex v hm hlast).perm.injective ((Equiv.apply_symm_apply _ _).trans happly.symm)]

private lemma upVertex_perm_symm_val (v : TuckerVertex n) (hlt : v.m + 1 < n)
    (posAlt : Bool) {c : ℕ} (hc : c < v.m + 1) (hc_u : c < (upVertex v hlt posAlt).m + 1) :
    ((upVertex v hlt posAlt).perm.symm ⟨c, hc_u⟩).val = (v.perm.symm ⟨c, hc⟩).val := by
  have hu_lt : (v.perm.symm ⟨c, hc⟩).val < (upVertex v hlt posAlt).m + 1 := by
    rw [upVertex_m]
    omega
  let u : Fin ((upVertex v hlt posAlt).m + 1) := ⟨(v.perm.symm ⟨c, hc⟩).val, hu_lt⟩
  have happly : (upVertex v hlt posAlt).perm u = ⟨c, hc_u⟩ := by
    apply Fin.ext
    rw [upVertex_perm_val v hlt posAlt u.isLt]
    simp only [u, (v.perm.symm ⟨c, hc⟩).isLt, ↓reduceDIte]
    exact congrArg Fin.val (v.perm.apply_symm_apply ⟨c, hc⟩)
  rw [(upVertex v hlt posAlt).perm.injective ((Equiv.apply_symm_apply _ _).trans happly.symm)]

/-! ### Involution and round-trip laws -/

theorem swapVertex_swapVertex (v : TuckerVertex n) {r : ℕ} (hr : r < v.m) :
    swapVertex (swapVertex v hr) hr = v := by
  refine tuckerVertex_ext rfl (fun i hi1 _ => ?_) (fun _ _ _ => rfl)
  change (v.perm (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩
    (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ ⟨i, hi1⟩))).val = (v.perm ⟨i, hi1⟩).val
  rw [Equiv.swap_apply_self]

theorem flipVertex_flipVertex (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) :
    flipVertex (flipVertex v hne) hne = v := by
  refine tuckerVertex_ext rfl (fun _ _ _ => rfl) (fun i hi1 _ => ?_)
  change Function.update
      (Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m)))))
      (v.perm (Fin.last v.m))
      (!(Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m))))
        (v.perm (Fin.last v.m))))
      ⟨i, hi1⟩ = v.sgn ⟨i, hi1⟩
  rw [Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]

theorem upVertex_downVertex (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    upVertex (downVertex v hm hlast)
      (by
        rw [downVertex_m_add_one]
        have := v.hm
        omega)
      (v.sgn ⟨v.m - 1, by omega⟩) = v := by
  refine tuckerVertex_ext (by
      rw [upVertex_m, downVertex_m]
      omega)
    (fun i hi1 hi2 => ?_) (fun i hi1 hi2 => ?_)
  · rw [upVertex_perm_val _ _ _ hi1]
    by_cases hil : i < (downVertex v hm hlast).m + 1
    · simp only [hil, ↓reduceDIte]
      exact downVertex_perm_val v hm hlast hil hi2
    · have hieq : i = v.m := by
        simp only [upVertex_m, downVertex_m] at hi1 hil
        omega
      subst hieq
      simp only [hil, ↓reduceDIte]
      have hval : (v.perm ⟨v.m, hi2⟩).val = v.m := by
        simpa [Fin.last] using congrArg Fin.val hlast
      rw [hval, downVertex_m]
      omega
  · rw [upVertex_sgn_apply _ _ _ hi1]
    by_cases hil : i < (downVertex v hm hlast).m + 1
    · simp only [hil, ↓reduceDIte]
      rw [downVertex_sgn_apply v hm hlast hil hi2]
      cases v.sgn ⟨v.m - 1, by omega⟩ <;> simp
    · have hieq : i = v.m := by
        simp only [upVertex_m, downVertex_m] at hi1 hil
        omega
      subst hieq
      simp only [hil, ↓reduceDIte]
      simpa [Fin.last] using v.hsgn.symm

theorem downVertex_upVertex (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    downVertex (upVertex v hlt posAlt)
      (by
        rw [upVertex_m]
        omega)
      (upVertex_perm_last v hlt posAlt) = v := by
  refine tuckerVertex_ext rfl (fun i hi1 hi2 => ?_) (fun i hi1 hi2 => ?_)
  · have hi_up : i < (upVertex v hlt posAlt).m + 1 := by
      rw [upVertex_m]
      omega
    rw [downVertex_perm_val _ _ _ hi1 hi_up, upVertex_perm_val]
    simp only [hi2, ↓reduceDIte]
  · have hi_up : i < (upVertex v hlt posAlt).m + 1 := by
      rw [upVertex_m]
      omega
    rw [downVertex_sgn_apply _ _ _ hi1 hi_up, upVertex_sgn_apply, upVertex_sgn_apply]
    have hlast_s : v.sgn ⟨v.m, by omega⟩ = true := v.hsgn
    simp only [upVertex_m, Nat.add_sub_cancel, lt_add_one, hi2, ↓reduceDIte, hlast_s]
    cases posAlt <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_not]

/-! ### List-level move correspondence -/

private lemma swapInList_psOfPerm (v : TuckerVertex n) {r : ℕ} (hr : r < v.m) :
    swapInList (psOfPerm n v.perm) r = psOfPerm n (swapVertex v hr).perm := by
  refine List.ext_getElem
    (by simp only [swapInList, List.length_map, List.length_range, length_psOfPerm])
    fun i hi _ => ?_
  have hi_n : i < n := by
    simpa only [swapInList, List.length_map, List.length_range, length_psOfPerm] using hi
  have hr_n : r < n := lt_of_lt_of_le (by omega) v.hm
  have hr1_n : r + 1 < n := lt_of_lt_of_le (by omega) v.hm
  unfold swapInList
  simp only [length_psOfPerm, List.getElem_map, List.getElem_range, getD_psOfPerm]
  simp only [psOfPerm, List.getElem_map, List.getElem_range, beq_iff_eq]
  change _ = if h : i < v.m + 1 then
      (v.perm (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ ⟨i, h⟩)).val else 0
  by_cases h1 : i = r
  · subst h1
    simp only [↓reduceIte, hr1_n, show i + 1 < v.m + 1 by omega, show i < v.m + 1 by omega,
      ↓reduceDIte, Equiv.swap_apply_left]
  · by_cases h2 : i = r + 1
    · subst h2
      simp only [h1, ↓reduceIte, hr_n, show r < v.m + 1 by omega, show r + 1 < v.m + 1 by omega,
        ↓reduceDIte, Equiv.swap_apply_right]
    · simp only [h1, h2, ↓reduceIte, hi_n, ↓reduceDIte]
      split_ifs with him
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))]
      · rfl

private lemma flipBitAt_sgsOfSgn (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) :
    flipBitAt (sgsOfSgn n v.sgn) (min n (v.perm (Fin.last v.m)).val) =
      sgsOfSgn n (flipVertex v hne).sgn := by
  have hpm : (v.perm (Fin.last v.m)).val < v.m + 1 := (v.perm _).isLt
  have hpn : (v.perm (Fin.last v.m)).val < n := lt_of_lt_of_le hpm v.hm
  rw [Nat.min_eq_right hpn.le]
  refine List.ext_getElem
    (by simp only [flipBitAt, List.length_map, List.length_range, length_sgsOfSgn]) fun i hi _ => ?_
  have hi_n : i < n := by
    simpa only [flipBitAt, List.length_map, List.length_range, length_sgsOfSgn] using hi
  unfold flipBitAt
  simp only [length_sgsOfSgn, List.getElem_map, List.getElem_range, getD_sgsOfSgn]
  simp only [sgsOfSgn, List.getElem_map, List.getElem_range, beq_iff_eq]
  change _ = if h : i < v.m + 1 then
      Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m)))) ⟨i, h⟩
    else false
  by_cases hieq : i = (v.perm (Fin.last v.m)).val
  · simp only [hieq, ↓reduceIte, hpn, hpm, ↓reduceDIte, Fin.eta, Function.update_self]
  · simp only [hieq, ↓reduceIte, hi_n, ↓reduceDIte]
    split_ifs with him
    · exact (Function.update_of_ne (fun h => hieq (congrArg Fin.val h)) _ _).symm
    · rfl

private lemma downPermList_psOfPerm (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    downPermList n (v.m + 1) (psOfPerm n v.perm) = psOfPerm n (downVertex v hm hlast).perm := by
  refine List.ext_getElem
    (by simp only [downPermList, List.length_map, List.length_range, length_psOfPerm])
    fun i hi _ => ?_
  have hi_n : i < n := by
    simpa only [downPermList, List.length_map, List.length_range] using hi
  unfold downPermList
  simp only [List.getElem_map, List.getElem_range, Nat.add_sub_cancel, getD_psOfPerm,
    hi_n, ↓reduceDIte]
  simp only [psOfPerm, List.getElem_map, List.getElem_range]
  by_cases hlt : i < v.m
  · have hdm : i < (downVertex v hm hlast).m + 1 := by
      rw [downVertex_m_add_one]
      exact hlt
    simp only [hlt, decide_true, ↓reduceIte, show i < v.m + 1 by omega, hdm, ↓reduceDIte]
    exact (downVertex_perm_val v hm hlast hdm (by omega)).symm
  · have hnot : ¬ i < (downVertex v hm hlast).m + 1 := by
      rw [downVertex_m_add_one]
      exact hlt
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]

private lemma downSignList_sgsOfSgn (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    downSignList n (v.m + 1) (sgsOfSgn n v.sgn) = sgsOfSgn n (downVertex v hm hlast).sgn := by
  refine List.ext_getElem
    (by simp only [downSignList, List.length_map, List.length_range, length_sgsOfSgn])
    fun i hi _ => ?_
  have hi_n : i < n := by
    simpa only [downSignList, List.length_map, List.length_range] using hi
  have hvm1_m : v.m - 1 < v.m + 1 := by omega
  have hvm1_n : v.m - 1 < n := lt_of_lt_of_le hvm1_m v.hm
  have hfl : v.m + 1 - 2 = v.m - 1 := by omega
  unfold downSignList
  dsimp only
  simp only [hfl, List.getElem_map, List.getElem_range, getD_sgsOfSgn, hvm1_n, hvm1_m, hi_n,
    ↓reduceDIte, Nat.add_sub_cancel]
  simp only [sgsOfSgn, List.getElem_map, List.getElem_range]
  by_cases hlt : i < v.m
  · have hdm : i < (downVertex v hm hlast).m + 1 := by
      rw [downVertex_m_add_one]
      exact hlt
    simp only [hlt, decide_true, ↓reduceIte, show i < v.m + 1 by omega, hdm, ↓reduceDIte]
    rw [downVertex_sgn_apply v hm hlast hdm (by omega)]
    by_cases hs : v.sgn ⟨v.m - 1, hvm1_m⟩ = true
    · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.eq_false_iff.2 hs, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have hnot : ¬ i < (downVertex v hm hlast).m + 1 := by
      rw [downVertex_m_add_one]
      exact hlt
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]

private lemma upList_map_eq {α : Type} {m m' : ℕ} (hm' : m' = m + 1) (d : α) (f : ℕ → α)
    (g : Fin (m' + 1) → α) (lastVal : α)
    (h1 : ∀ i (_ : i < m + 1) (hi' : i < m' + 1), i < n → f i = g ⟨i, hi'⟩)
    (h2 : ∀ (hi' : m + 1 < m' + 1), m + 1 < n → lastVal = g ⟨m + 1, hi'⟩) :
    (List.range n).map
        (fun i => if decide (i < m + 1) then f i else if i == m + 1 then lastVal else d) =
      (List.range n).map (fun i => if h : i < m' + 1 then g ⟨i, h⟩ else d) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rcases lt_trichotomy i (m + 1) with h | rfl | h
  · have hi' : i < m' + 1 := by omega
    simp only [h, decide_true, ↓reduceIte, hi', ↓reduceDIte, h1 i h hi' hi]
  · have hi' : m + 1 < m' + 1 := by omega
    simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      hi', ↓reduceDIte, h2 hi' hi]
  · have hnot : ¬ (i < m + 1) := by omega
    have hnot2 : ¬ (i < m' + 1) := by omega
    have hne : (i == m + 1) = false := beq_false_of_ne (by omega)
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hne, hnot2, ↓reduceDIte]

private lemma upPermList_psOfPerm (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    upPermList n (v.m + 1) (psOfPerm n v.perm) = psOfPerm n (upVertex v hlt posAlt).perm := by
  unfold upPermList psOfPerm
  exact upList_map_eq (upVertex_m v hlt posAlt) 0 _
    (fun i => ((upVertex v hlt posAlt).perm i).val) (v.m + 1)
    (fun i hik hi' hi => by
      change (psOfPerm n v.perm).getD i 0 = _
      rw [getD_psOfPerm, upVertex_perm_val v hlt posAlt hi']
      simp only [hi, hik, ↓reduceDIte])
    (fun hi' _ => by
      rw [upVertex_perm_val v hlt posAlt hi']
      simp only [lt_irrefl, ↓reduceDIte])

private lemma upSignList_sgsOfSgn (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    upSignList n (v.m + 1) (sgsOfSgn n v.sgn) posAlt =
      sgsOfSgn n (upVertex v hlt posAlt).sgn := by
  unfold upSignList sgsOfSgn
  exact upList_map_eq (upVertex_m v hlt posAlt) false _ (upVertex v hlt posAlt).sgn true
    (fun i hik hi' hi => by
      change (if posAlt then (sgsOfSgn n v.sgn).getD i false
        else !((sgsOfSgn n v.sgn).getD i false)) = _
      rw [getD_sgsOfSgn, upVertex_sgn_apply v hlt posAlt hi']
      simp only [hi, hik, ↓reduceDIte])
    (fun hi' _ => by
      rw [upVertex_sgn_apply v hlt posAlt hi']
      simp only [lt_irrefl, ↓reduceDIte])

/-- Exact encoding formula for a ridge port at any index `r : ℕ`. -/
theorem tuckerRidgePort_eq_encode (v : TuckerVertex n) (r : ℕ) :
    tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) r =
      if hr : r < v.m then
        [encodeTuckerVertex (swapVertex v hr)]
      else if hlast : v.perm (Fin.last v.m) = Fin.last v.m then
        if hm : 1 ≤ v.m then [encodeTuckerVertex (downVertex v hm hlast)] else []
      else
        [encodeTuckerVertex (flipVertex v hlast)] := by
  simp only [tuckerRidgePort]
  by_cases hr : r < v.m
  · have hlt : r + 1 < v.m + 1 := by omega
    simp only [hlt, decide_true, ↓reduceIte, hr, ↓reduceDIte, swapInList_psOfPerm v hr]
    rfl
  · have hnot : ¬ (r + 1 < v.m + 1) := by omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte]
    have hpn : v.m + 1 - 1 < n := by
      have := v.hm
      omega
    have hpm : v.m + 1 - 1 < v.m + 1 := by omega
    have heq_m : v.m + 1 - 1 = v.m := rfl
    rw [getD_psOfPerm]
    simp only [hpn, hpm, ↓reduceDIte]
    by_cases hlast : v.perm (Fin.last v.m) = Fin.last v.m
    · have heq : (v.perm ⟨v.m + 1 - 1, hpm⟩).val = v.m + 1 - 1 := by
        simpa [Fin.last, heq_m] using congrArg Fin.val hlast
      simp only [heq, decide_true, ↓reduceIte, hlast, ↓reduceDIte]
      by_cases hm : 1 ≤ v.m
      · have h2 : 2 ≤ v.m + 1 := by omega
        have hdim : v.m + 1 - 1 = (downVertex v hm hlast).m + 1 :=
          (downVertex_m_add_one v hm hlast).symm
        simp only [h2, decide_true, ↓reduceIte, hm, ↓reduceDIte,
          downPermList_psOfPerm v hm hlast, downSignList_sgsOfSgn v hm hlast]
        rw [hdim]
        rfl
      · have h2 : ¬ (2 ≤ v.m + 1) := by omega
        simp [h2, hm]
    · have hneq : (v.perm ⟨v.m + 1 - 1, hpm⟩).val ≠ v.m + 1 - 1 := fun h =>
        hlast (Fin.ext (by simpa [Fin.last, heq_m] using h))
      simp only [hneq, decide_false, Bool.false_eq_true, ↓reduceIte, hlast, ↓reduceDIte]
      have hfl_eq : (⟨v.m + 1 - 1, hpm⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext rfl
      rw [hfl_eq, flipBitAt_sgsOfSgn v hlast]
      rfl

end Moves

/-! ### Geometric ridge preservation and full port-list expansion -/

section RidgeAndPorts

variable (inst : OctahedralTuckerInstance)

theorem swapVertex_ridge {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) {r : ℕ} (hr : r < v.m) (j : Fin v.m) :
    embedVec (inst.dim + 2) (v.m + 1)
        (flagVec (swapVertex v hr).perm (swapVertex v hr).sgn
          ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j)) =
      embedVec (inst.dim + 2) (v.m + 1)
        (flagVec v.perm v.sgn ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j)) := by
  funext c
  dsimp only [embedVec]
  split_ifs with hck
  · simp only [swapVertex, flagVec_apply]
    have hsymm : ((v.perm * Equiv.swap (⟨r, by omega⟩ : Fin (v.m + 1)) ⟨r + 1, by omega⟩).symm
        ⟨c.val, hck⟩) =
        Equiv.swap (⟨r, by omega⟩ : Fin (v.m + 1)) ⟨r + 1, by omega⟩
          (v.perm.symm ⟨c.val, hck⟩) := by
      simp [Equiv.Perm.mul_def]
    rw [hsymm]
    have hneq : (⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j ≠ ⟨r, by omega⟩ :=
      Fin.succAbove_ne _ _
    have hneq_val : ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j).val ≠ r :=
      fun h => hneq (Fin.ext h)
    set q := ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j).val
    have hiff : (Equiv.swap (⟨r, by omega⟩ : Fin (v.m + 1)) ⟨r + 1, by omega⟩
        (v.perm.symm ⟨c.val, hck⟩)).val ≤ q ↔ (v.perm.symm ⟨c.val, hck⟩).val ≤ q := by
      by_cases h1 : v.perm.symm ⟨c.val, hck⟩ = ⟨r, by omega⟩
      · rw [h1, Equiv.swap_apply_left]
        dsimp
        omega
      · by_cases h2 : v.perm.symm ⟨c.val, hck⟩ = ⟨r + 1, by omega⟩
        · rw [h2, Equiv.swap_apply_right]
          dsimp
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  · rfl

theorem flipVertex_ridge {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) (j : Fin v.m) :
    embedVec (inst.dim + 2) (v.m + 1)
        (flagVec (flipVertex v hne).perm (flipVertex v hne).sgn
          ((Fin.last v.m).succAbove j)) =
      embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn ((Fin.last v.m).succAbove j)) := by
  funext c
  dsimp only [embedVec]
  split_ifs with hck
  · simp only [flipVertex, flagVec_apply]
    rw [Fin.succAbove_last]
    split_ifs with hi
    · congr 1
      have hne_c : (⟨c.val, hck⟩ : Fin (v.m + 1)) ≠ v.perm (Fin.last v.m) := fun heq => by
        rw [heq, Equiv.symm_apply_apply] at hi
        have := j.isLt
        simp only [Fin.last, Fin.val_castSucc] at hi
        omega
      exact Function.update_of_ne hne_c _ _
    · rfl
  · rfl

theorem downVertex_flagVec {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) (j : Fin (v.m - 1 + 1)) :
    embedVec (inst.dim + 2) (v.m - 1 + 1)
        (flagVec (downVertex v hm hlast).perm (downVertex v hm hlast).sgn j) =
      if v.sgn ⟨v.m - 1, by omega⟩ then
        embedVec (inst.dim + 2) (v.m + 1)
          (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩))
      else
        fun c => (embedVec (inst.dim + 2) (v.m + 1)
          (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩)) c).map (!·) := by
  funext c
  dsimp only [embedVec]
  by_cases hc : c.val < v.m
  · have hc_d' : c.val < v.m - 1 + 1 := by omega
    have hc_d : c.val < (downVertex v hm hlast).m + 1 := by
      rw [downVertex_m_add_one]
      exact hc
    have hc_v : c.val < v.m + 1 := by omega
    have hsymm_eq := downVertex_perm_symm_val v hm hlast hc hc_d hc_v
    have hj_d : j.val < (downVertex v hm hlast).m + 1 := by
      rw [downVertex_m]
      exact j.isLt
    have hfl : flagVec (downVertex v hm hlast).perm (downVertex v hm hlast).sgn ⟨j.val, hj_d⟩
        ⟨c.val, hc_d⟩ =
        if v.sgn ⟨v.m - 1, by omega⟩ then
          flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩) ⟨c.val, hc_v⟩
        else
          (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩)
            ⟨c.val, hc_v⟩).map (!·) := by
      simp only [flagVec_apply, Fin.succAbove_last, Fin.val_castSucc, hsymm_eq]
      rw [downVertex_sgn_apply v hm hlast hc_d hc_v]
      cases v.sgn ⟨v.m - 1, by omega⟩ <;> split_ifs <;> rfl
    cases hs : v.sgn ⟨v.m - 1, by omega⟩ <;>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, embedVec, hc_d', hc_v,
        ↓reduceDIte] at hfl ⊢ <;>
      exact hfl
  · have hnot1 : ¬ (c.val < v.m - 1 + 1) := by omega
    have hnone : (if h : c.val < v.m + 1 then
        flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩) ⟨c.val, h⟩
      else none) = none := by
      split_ifs with hc_last
      · have hsymm : v.perm.symm ⟨c.val, hc_last⟩ = Fin.last v.m := by
          apply v.perm.injective
          rw [Equiv.apply_symm_apply, hlast]
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        have hjnot : ¬ ((v.perm.symm ⟨c.val, hc_last⟩).val ≤ j.val) := by
          rw [hsymm]
          have := j.isLt
          simp only [Fin.last]
          omega
        simp only [flagVec_apply, Fin.succAbove_last, Fin.val_castSucc, hjnot, ↓reduceIte]
      · rfl
    cases v.sgn ⟨v.m - 1, by omega⟩ <;>
      simp only [hnot1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, embedVec,
        hnone, Option.map_none]

theorem upVertex_ridge_last {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) (hlt : v.m + 1 < inst.dim + 2) (posAlt : Bool)
    (j : Fin (v.m + 1)) :
    embedVec (inst.dim + 2) (v.m + 2)
        (flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn
          ((Fin.last (v.m + 1)).succAbove j)) =
      if posAlt then
        embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn j)
      else
        fun c => (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn j) c).map (!·) := by
  funext c
  dsimp only [embedVec]
  by_cases hc : c.val < v.m + 1
  · have hc2 : c.val < v.m + 2 := by omega
    have hc_u : c.val < (upVertex v hlt posAlt).m + 1 := by
      rw [upVertex_m]
      omega
    have hsymm_eq := upVertex_perm_symm_val v hlt posAlt hc hc_u
    have hj_u : j.val < (upVertex v hlt posAlt).m + 1 := by
      rw [upVertex_m]
      omega
    have hfl : flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn ⟨j.val, hj_u⟩
        ⟨c.val, hc_u⟩ =
        if posAlt then flagVec v.perm v.sgn j ⟨c.val, hc⟩
        else (flagVec v.perm v.sgn j ⟨c.val, hc⟩).map (!·) := by
      simp only [flagVec_apply, hsymm_eq]
      rw [upVertex_sgn_apply v hlt posAlt hc_u]
      simp only [hc, ↓reduceDIte]
      cases posAlt <;> split_ifs <;> rfl
    cases posAlt <;>
      simp only [Bool.false_eq_true, ↓reduceIte, embedVec, hc2, hc, ↓reduceDIte,
        Fin.succAbove_last] at hfl ⊢ <;>
      exact hfl
  · have hnone : (if h : c.val < v.m + 2 then
        flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn
          ((Fin.last (v.m + 1)).succAbove j) ⟨c.val, h⟩
      else none) = none := by
      split_ifs with hc2
      · have hc_u : c.val < (upVertex v hlt posAlt).m + 1 := by
          rw [upVertex_m]
          omega
        have hj_u : j.val < (upVertex v hlt posAlt).m + 1 := by
          rw [upVertex_m]
          omega
        have hsymm : (upVertex v hlt posAlt).perm.symm ⟨c.val, hc_u⟩ = Fin.last (v.m + 1) := by
          apply (upVertex v hlt posAlt).perm.injective
          rw [Equiv.apply_symm_apply, upVertex_perm_last]
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        have hjnot : ¬ (((upVertex v hlt posAlt).perm.symm ⟨c.val, hc_u⟩).val ≤ j.val) := by
          rw [hsymm]
          have := j.isLt
          simp only [Fin.last]
          omega
        rw [Fin.succAbove_last]
        change flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn
          ⟨j.val, hj_u⟩ ⟨c.val, hc_u⟩ = none
        simp only [flagVec_apply, hjnot, ↓reduceIte]
      · rfl
    cases posAlt <;>
      simp only [Bool.false_eq_true, ↓reduceIte, embedVec, hc, ↓reduceDIte, Option.map_none] <;>
      exact hnone

open Classical in
theorem upPortList_eq_encode (v : TuckerVertex (inst.dim + 2)) :
    upPortList inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn) =
      if hlt : v.m + 1 < inst.dim + 2 then
        if IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v) then
          [encodeTuckerVertex (upVertex v hlt
            (decide (IsAltSeq true (vertexFlagLam inst v))))]
        else []
      else [] := by
  simp only [upPortList]
  have hup_eq (b : Bool) :
      isAltSkipping b (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn)) (v.m + 1) =
        decide (IsAltSeq b (vertexFlagLam inst v)) :=
    Bool.eq_iff_iff.2 (by simpa only [decide_eq_true_eq] using isAltSkipping_iff_full inst v b)
  rw [hup_eq true, hup_eq false]
  by_cases hlt : v.m + 1 < inst.dim + 2
  · by_cases hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)
    · have hcond : (decide (v.m + 1 < inst.dim + 2) &&
          (decide (IsAltSeq true (vertexFlagLam inst v)) ||
            decide (IsAltSeq false (vertexFlagLam inst v)))) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨hlt, hor⟩
      simp only [hcond, ↓reduceIte]
      simp only [hlt, hor, ↓reduceDIte, ↓reduceIte]
      rw [upPermList_psOfPerm, upSignList_sgsOfSgn]
      rfl
    · have hcond : (decide (v.m + 1 < inst.dim + 2) &&
          (decide (IsAltSeq true (vertexFlagLam inst v)) ||
            decide (IsAltSeq false (vertexFlagLam inst v)))) = false := by
        simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr ⟨fun h => hor (Or.inl h), fun h => hor (Or.inr h)⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      simp only [hlt, ↓reduceDIte]
      have hor_f :
          ¬ (IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)) := hor
      simp only [hor_f, ↓reduceIte]
  · have hnot : ¬ (v.m + 1 < inst.dim + 2) := hlt
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

/-- Port list contributed by ridge index `r` of a structured `TuckerVertex`. -/
abbrev vertexRidgePortStep (v : TuckerVertex (inst.dim + 2)) (r : ℕ) : List (List Bool) :=
  if _ : r < v.m + 1 then
    if isAltSkipping true (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn)) r then
      tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn) r
    else []
  else []

theorem tuckerFlagPortsBits_eq_app (v : TuckerVertex (inst.dim + 2)) :
    tuckerFlagPortsBits inst (encodeTuckerVertex v) =
      (List.range (v.m + 1)).flatMap (vertexRidgePortStep inst v) ++
        upPortList inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn) := by
  simp only [tuckerFlagPortsBits, isValidFlagBits_encodeTuckerVertex, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, flagDim_encodeTuckerVertex, flagPerm_encodeTuckerVertex,
    flagSigns_encodeTuckerVertex]
  congr 1
  refine List.flatMap_congr fun r hr => ?_
  rw [List.mem_range] at hr
  simp [hr]

end RidgeAndPorts

end Cslib.Complexity.OctahedralTucker
