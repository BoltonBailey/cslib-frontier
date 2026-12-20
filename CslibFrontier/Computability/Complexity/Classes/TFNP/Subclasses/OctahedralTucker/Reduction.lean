/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Basic
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.VertexMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Degree-`≤ 2` Involution, Parity Analysis, and `PPA` Membership of `OctahedralTucker`

This module verifies that the bit-level flag graph `G_Tucker` is a loopless, symmetric,
degree-`≤ 2` graph whose canonical root has odd degree and whose every other odd-degree vertex
yields a complementary pair solving `OctahedralTucker`, thereby proving
`OctahedralTucker ∈ FNP`, `OctahedralTucker ∈ PPA`, `OctahedralTucker ≤_search Leaf`, and
`OctahedralTucker ∈ TFNP`.

## Main results

* `Cslib.Complexity.OctahedralTucker_mem_FNP`: `OctahedralTucker ∈ FNP encOctahedralTucker`.
* `Cslib.Complexity.OctahedralTucker_mem_PPA`: `OctahedralTucker ∈ PPA encOctahedralTucker`
  ([Papadimitriou1994PPAD]; [AisenbergBonetBuss2020]).
* `Cslib.Complexity.OctahedralTucker_searchReducible_Leaf`: polynomial-time search reduction from
  `OctahedralTucker` to the canonical `PPA`-complete problem `Leaf`.
* `Cslib.Complexity.OctahedralTucker_mem_TFNP`: `OctahedralTucker ∈ TFNP encOctahedralTucker`.

## Implementation notes

All internal flag-graph, vertex-encoding, and vertex-move modules are imported privately (`import`,
not `public import`), so this module exposes only the complexity-class membership and search
reduction theorems in `Cslib.Complexity`.

## References

* [J. Aisenberg, M. L. Bonet, and S. Buss, *2-D Tucker is PPA complete*][AisenbergBonetBuss2020].
* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Lemma 1.
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs
  of existence*][Papadimitriou1994PPAD].
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Combinatorics Cslib.Complexity.OctahedralTucker
  Turing.MultiTapeTM

/-! ### Degree `≤ 2`, looplessness, nodup, and symmetry of `G_Tucker` -/

section GraphProperties

variable (inst : OctahedralTuckerInstance)

open Classical in
private lemma isAltSkipping_succAbove_eq_decide
    (v : TuckerVertex (inst.dim + 2)) {r : ℕ} (hr : r < v.m + 1) :
    isAltSkipping true (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn)) r =
      decide (IsAltSeq true (vertexFlagLam inst v ∘ (⟨r, hr⟩ : Fin (v.m + 1)).succAbove)) :=
  Bool.eq_iff_iff.2
    (by simpa only [decide_eq_true_eq] using isAltSkipping_iff_succAbove inst v ⟨r, hr⟩)

private lemma flatMap_length_eq_filter_length {α β : Type} (l : List α)
    (f : α → List β) (p : α → Bool)
    (h : ∀ a ∈ l, (f a).length = if p a then 1 else 0) :
    (l.flatMap f).length = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.filter_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    cases hp : p a <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ha ⊢ <;>
      omega

open Classical in
private lemma tuckerRidgePorts_length_eq_card_of_pos
    (v : TuckerVertex (inst.dim + 2)) (hm_pos : 1 ≤ v.m) :
    ((List.range (v.m + 1)).flatMap (vertexRidgePortStep inst v)).length =
    (Finset.univ.filter fun r : Fin (v.m + 1) =>
      IsAltSeq true (vertexFlagLam inst v ∘ r.succAbove)).card := by
  let p : ℕ → Bool := fun r =>
    if hr : r < v.m + 1 then
      decide (IsAltSeq true (vertexFlagLam inst v ∘ (⟨r, hr⟩ : Fin (v.m + 1)).succAbove))
    else false
  refine (flatMap_length_eq_filter_length (List.range (v.m + 1)) _ p fun r hr => ?_).trans
    (list_filter_range_length_eq_finset_card p _ fun r => ?_)
  · rw [List.mem_range] at hr
    simp only [p, vertexRidgePortStep, hr, ↓reduceDIte, isAltSkipping_succAbove_eq_decide inst v hr]
    split_ifs
    · rw [tuckerRidgePort_eq_encode]
      split_ifs
      · exact List.length_singleton
      · exact List.length_singleton
      · exact List.length_singleton
    · rfl
  · simp only [p, r.isLt, ↓reduceDIte, decide_eq_true_eq, Fin.eta]

private lemma vertexRidgePorts_eq_nil_of_zero
    (v : TuckerVertex (inst.dim + 2)) (hm0 : v.m = 0) :
    (List.range (v.m + 1)).flatMap (vertexRidgePortStep inst v) = [] := by
  have hport0 : tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
      (sgsOfSgn (inst.dim + 2) v.sgn) 0 = [] := by
    rw [tuckerRidgePort_eq_encode]
    have hlast : v.perm (Fin.last v.m) = Fin.last v.m := Fin.ext (by
      have := (v.perm (Fin.last v.m)).isLt
      simp only [Fin.val_last]
      omega)
    have hnot_lt : ¬ (0 < v.m) := by omega
    have hnot_ge : ¬ (1 ≤ v.m) := by omega
    simp only [hnot_lt, ↓reduceDIte, hlast, hnot_ge]
  have hr1 : List.range (v.m + 1) = [0] := by
    rw [hm0]
    rfl
  have hpos : 0 < v.m + 1 := by omega
  rw [hr1, List.flatMap_singleton]
  dsimp only [vertexRidgePortStep]
  simp only [hpos, ↓reduceDIte, hport0]
  split_ifs <;> rfl

open Classical in
private lemma tuckerRidgePorts_length_le_card (v : TuckerVertex (inst.dim + 2)) :
    ((List.range (v.m + 1)).flatMap (vertexRidgePortStep inst v)).length ≤
    (Finset.univ.filter fun r : Fin (v.m + 1) =>
      IsAltSeq true (vertexFlagLam inst v ∘ r.succAbove)).card := by
  by_cases hm : 1 ≤ v.m
  · exact (tuckerRidgePorts_length_eq_card_of_pos inst v hm).le
  · rw [vertexRidgePorts_eq_nil_of_zero inst v (by omega)]
    exact Nat.zero_le _

open Classical in
private lemma tuckerFlagPortsBits_length_le_two (w : List Bool) :
    (tuckerFlagPortsBits inst w).length ≤ 2 := by
  by_cases hw : isValidFlagBits (inst.dim + 2) w = true
  · obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
    rw [tuckerFlagPortsBits_eq_app, List.length_append, upPortList_eq_encode]
    let g := vertexFlagLam inst v
    let S := Finset.univ.filter fun r : Fin (v.m + 1) => IsAltSeq true (g ∘ r.succAbove)
    have hridge_len : _ ≤ S.card := tuckerRidgePorts_length_le_card inst v
    have hS_le : S.card ≤ 2 := card_succAbove_IsAltSeq_le_two g
    split_ifs with hlt hor
    · -- When an up-port exists, `g` is alternating and hence complementary-free, forcing `S.card`
      -- to be odd (`1`), so total port count is `≤ 1 + 1 = 2`.
      have hnocomp : ∀ r₁ r₂ : Fin (v.m + 1), g r₁ + g r₂ ≠ 0 := by
        intro r₁ r₂ hsum
        have hinj : ∀ i j : Fin (v.m + 1), i ≠ j → (g i).natAbs ≠ (g j).natAbs := by
          rcases hor with hp | hn
          · exact ((isAltSeq_iff_rank true (vertexFlagLam_ne_zero inst v)).1 hp).1
          · exact ((isAltSeq_iff_rank false (vertexFlagLam_ne_zero inst v)).1 hn).1
        by_cases heq : r₁ = r₂
        · subst heq
          have hg0 : vertexFlagLam inst v r₁ = 0 := by
            dsimp only [g] at hsum
            omega
          exact vertexFlagLam_ne_zero inst v r₁ hg0
        · have hneg : g r₁ = -g r₂ := by omega
          exact hinj r₁ r₂ heq (by rw [hneg, Int.natAbs_neg])
      have hmod := card_succAbove_IsAltSeq_mod_two g hnocomp
      have hex := altSeq_indicator_sum_eq_one (g := g) hor
      change _ + ([encodeTuckerVertex _]).length ≤ 2
      rw [hex] at hmod
      change S.card % 2 = 1 % 2 at hmod
      simp only [List.length_singleton]
      omega
    · simp only [List.length_nil, Nat.add_zero]
      omega
    · simp only [List.length_nil, Nat.add_zero]
      omega
  · simp [tuckerFlagPortsBits, hw]

open Classical in
private lemma mem_tuckerFlagPortsBits_iff
    (v : TuckerVertex (inst.dim + 2)) (u : List Bool) :
    u ∈ tuckerFlagPortsBits inst (encodeTuckerVertex v) ↔
      (∃ r : Fin v.m,
        IsAltSeq true (vertexFlagLam inst v ∘ r.castSucc.succAbove) ∧
        u = encodeTuckerVertex (swapVertex v r.isLt)) ∨
      (∃ hne : v.perm (Fin.last v.m) ≠ Fin.last v.m,
        IsAltSeq true (vertexFlagLam inst v ∘ (Fin.last v.m).succAbove) ∧
        u = encodeTuckerVertex (flipVertex v hne)) ∨
      (∃ (hm : 1 ≤ v.m) (hlast : v.perm (Fin.last v.m) = Fin.last v.m),
        IsAltSeq true (vertexFlagLam inst v ∘ (Fin.last v.m).succAbove) ∧
        u = encodeTuckerVertex (downVertex v hm hlast)) ∨
      (∃ (hlt : v.m + 1 < inst.dim + 2),
        (IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)) ∧
        u = encodeTuckerVertex (upVertex v hlt
          (decide (IsAltSeq true (vertexFlagLam inst v))))) := by
  rw [tuckerFlagPortsBits_eq_app, List.mem_append, upPortList_eq_encode]
  constructor
  · rintro (hu | hu)
    · simp only [List.mem_flatMap, List.mem_range] at hu
      obtain ⟨r, hr, hru⟩ := hu
      simp only [vertexRidgePortStep, hr, ↓reduceDIte] at hru
      split_ifs at hru with halt
      · rw [isAltSkipping_iff_succAbove inst v ⟨r, hr⟩] at halt
        rw [tuckerRidgePort_eq_encode] at hru
        split_ifs at hru with hrm hlast hm
        · exact Or.inl ⟨⟨r, hrm⟩, halt, List.mem_singleton.1 hru⟩
        · have hr_last : (⟨r, hr⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext (by
            simp only [Fin.val_last]
            omega)
          rw [hr_last] at halt
          exact Or.inr (Or.inr (Or.inl ⟨hm, hlast, halt, List.mem_singleton.1 hru⟩))
        · simp at hru
        · have hr_last : (⟨r, hr⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext (by
            simp only [Fin.val_last]
            omega)
          rw [hr_last] at halt
          exact Or.inr (Or.inl ⟨hlast, halt, List.mem_singleton.1 hru⟩)
      · simp at hru
    · split_ifs at hu with hlt hor
      · exact Or.inr (Or.inr (Or.inr ⟨hlt, hor, List.mem_singleton.1 hu⟩))
      · simp at hu
      · simp at hu
  · have hmem_ridge (r : Fin (v.m + 1)) (halt : IsAltSeq true (vertexFlagLam inst v ∘ r.succAbove))
        (hu : u ∈ tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn) r.val) :
        u ∈ (List.range (v.m + 1)).flatMap (vertexRidgePortStep inst v) := by
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨r.val, r.isLt, ?_⟩
      have hs : isAltSkipping true (v.m + 1) _ _ r.val = true :=
        (isAltSkipping_iff_succAbove inst v r).2 halt
      simp only [vertexRidgePortStep, r.isLt, ↓reduceDIte, hs, ↓reduceIte]
      exact hu
    rintro (⟨r, halt, rfl⟩ | ⟨hne, halt, rfl⟩ | ⟨hm, hlast, halt, rfl⟩ | ⟨hlt, hor, rfl⟩)
    · refine Or.inl (hmem_ridge r.castSucc halt ?_)
      rw [tuckerRidgePort_eq_encode]
      simp [r.isLt]
    · refine Or.inl (hmem_ridge (Fin.last v.m) halt ?_)
      rw [tuckerRidgePort_eq_encode]
      simp [hne]
    · refine Or.inl (hmem_ridge (Fin.last v.m) halt ?_)
      rw [tuckerRidgePort_eq_encode]
      simp [hlast, hm]
    · refine Or.inr ?_
      simp [hlt, hor]

private lemma ne_flipVertex_of_sgn_eq {n : ℕ} {v u : TuckerVertex n}
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m)
    (hsgn : ∀ i (hi1 : i < u.m + 1) (hi2 : i < v.m + 1), u.sgn ⟨i, hi1⟩ = v.sgn ⟨i, hi2⟩) :
    u ≠ flipVertex v hne := by
  rintro rfl
  have h := hsgn (v.perm (Fin.last v.m)).val (v.perm _).isLt (v.perm _).isLt
  simp [flipVertex] at h

private lemma swapVertex_ne_swapVertex {n : ℕ} (v : TuckerVertex n)
    {a b : ℕ} (ha : a < v.m) (hb : b < v.m) (hne : a ≠ b) :
    swapVertex v ha ≠ swapVertex v hb := by
  intro heq
  have hperm : v.perm * Equiv.swap (⟨a, by omega⟩ : Fin (v.m + 1)) ⟨a + 1, by omega⟩ =
      v.perm * Equiv.swap ⟨b, by omega⟩ ⟨b + 1, by omega⟩ := by
    simpa only [swapVertex, TuckerVertex.mk.injEq, heq_eq_eq, true_and, and_true] using heq
  have hfa : a + 1 =
      (Equiv.swap (⟨b, by omega⟩ : Fin (v.m + 1)) ⟨b + 1, by omega⟩ ⟨a, by omega⟩).val := by
    have h0 := congrArg (fun p : Equiv.Perm (Fin (v.m + 1)) => (p ⟨a, by omega⟩).val)
      (mul_left_cancel hperm)
    simpa only [Equiv.swap_apply_left] using h0
  by_cases h1 : a = b + 1
  · have hab : (⟨a, by omega⟩ : Fin (v.m + 1)) = ⟨b + 1, by omega⟩ := Fin.ext h1
    rw [hab, Equiv.swap_apply_right] at hfa
    dsimp only at hfa
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hne (congrArg Fin.val h))
      (fun h => h1 (congrArg Fin.val h))] at hfa
    dsimp only at hfa
    omega

private lemma not_mem_tuckerFlagPortsBits (w : List Bool) :
    w ∉ tuckerFlagPortsBits inst w := by
  by_cases hw : isValidFlagBits (inst.dim + 2) w = true
  · obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
    rw [mem_tuckerFlagPortsBits_iff]
    rintro (⟨r, _, heq⟩ | ⟨hne, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩)
    · have hv := encodeTuckerVertex_injective heq
      rcases v with ⟨m, hm, perm, sgn, hsgn⟩
      simp [swapVertex] at hv
    · exact ne_flipVertex_of_sgn_eq hne (fun _ _ _ => rfl) (encodeTuckerVertex_injective heq)
    · have hm := congrArg TuckerVertex.m (encodeTuckerVertex_injective heq)
      simp only [downVertex_m] at hm
      omega
    · have hm := congrArg TuckerVertex.m (encodeTuckerVertex_injective heq)
      simp only [upVertex_m] at hm
      omega
  · simp [tuckerFlagPortsBits, hw]

private lemma tuckerRidgePort_disj {n : ℕ} (v : TuckerVertex n) {a b : ℕ}
    (ha : a < v.m + 1) (hb : b < v.m + 1) (hne : a ≠ b) (x : List Bool)
    (hxa : x ∈ tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) a)
    (hxb : x ∈ tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) b) : False := by
  have hcases : ∀ r (_ : r < v.m + 1) y,
      y ∈ tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) r →
      (∃ hr' : r < v.m, y = encodeTuckerVertex (swapVertex v hr')) ∨
      (r = v.m ∧
        ((∃ hne', y = encodeTuckerVertex (flipVertex v hne')) ∨
         (∃ hm hlast, y = encodeTuckerVertex (downVertex v hm hlast)))) := by
    intro r hr y hy
    rw [tuckerRidgePort_eq_encode] at hy
    split_ifs at hy with h1 h2 h3
    · exact Or.inl ⟨h1, List.mem_singleton.1 hy⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨h3, h2, List.mem_singleton.1 hy⟩⟩
    · exact absurd hy List.not_mem_nil
    · exact Or.inr ⟨by omega, Or.inl ⟨h2, List.mem_singleton.1 hy⟩⟩
  rcases hcases a ha x hxa with ⟨ha', rfl⟩ | ⟨rfl, ⟨hne', rfl⟩ | ⟨hm, hlast, rfl⟩⟩ <;>
    rcases hcases b hb _ hxb with ⟨hb', hEq⟩ | ⟨hbm, ⟨hne'', hEq⟩ | ⟨hm', hlast', hEq⟩⟩
  · exact swapVertex_ne_swapVertex v ha' hb' hne (encodeTuckerVertex_injective hEq)
  · exact ne_flipVertex_of_sgn_eq (u := swapVertex v ha') hne'' (fun _ _ _ => rfl)
      (encodeTuckerVertex_injective hEq)
  · have hm := congrArg TuckerVertex.m (encodeTuckerVertex_injective hEq)
    simp only [swapVertex_m, downVertex_m] at hm
    omega
  · exact ne_flipVertex_of_sgn_eq (u := swapVertex v hb') hne' (fun _ _ _ => rfl)
      (encodeTuckerVertex_injective hEq.symm)
  · exact hne hbm.symm
  · exact hne hbm.symm
  · have hm := congrArg TuckerVertex.m (encodeTuckerVertex_injective hEq)
    simp only [swapVertex_m, downVertex_m] at hm
    omega
  · exact hne hbm.symm
  · exact hne hbm.symm

open Classical in
private lemma tuckerRidgePorts_nodup (v : TuckerVertex (inst.dim + 2)) :
    ((List.range (v.m + 1)).flatMap (vertexRidgePortStep inst v)).Nodup := by
  have hgen : ∀ l : List ℕ, l.Nodup → (∀ r ∈ l, r < v.m + 1) →
      (l.flatMap (vertexRidgePortStep inst v)).Nodup := by
    intro l hnod hlt
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnod
      simp only [List.flatMap_cons, List.nodup_append]
      have ha_lt := hlt a (by simp)
      refine ⟨?_, ih hnod.2 fun b hb => hlt b (by simp [hb]), ?_⟩
      · dsimp only [vertexRidgePortStep]
        split_ifs
        · rw [tuckerRidgePort_eq_encode]
          split_ifs <;> simp
        · simp
      · intro x hx1 y hx2 hxy
        subst hxy
        simp only [vertexRidgePortStep, ha_lt, ↓reduceDIte] at hx1
        split_ifs at hx1
        · simp only [List.mem_flatMap] at hx2
          obtain ⟨b, hb, hbx⟩ := hx2
          have hb_lt := hlt b (by simp [hb])
          simp only [vertexRidgePortStep, hb_lt, ↓reduceDIte] at hbx
          split_ifs at hbx
          · exact tuckerRidgePort_disj v ha_lt hb_lt (fun h => hnod.1 (h ▸ hb)) x hx1 hbx
          · exact absurd hbx List.not_mem_nil
        · exact absurd hx1 List.not_mem_nil
  exact hgen _ List.nodup_range fun _ h => List.mem_range.1 h

open Classical in
private lemma tuckerFlagPortsBits_nodup (w : List Bool) :
    (tuckerFlagPortsBits inst w).Nodup := by
  by_cases hw : isValidFlagBits (inst.dim + 2) w = true
  · obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
    rw [tuckerFlagPortsBits_eq_app, List.nodup_append]
    refine ⟨tuckerRidgePorts_nodup inst v, ?_, fun x hx1 y hx2 hxy => ?_⟩
    · rw [upPortList_eq_encode]
      split_ifs <;> simp
    · subst hxy
      rw [upPortList_eq_encode] at hx2
      split_ifs at hx2 with hlt hor
      · simp only [List.mem_singleton] at hx2
        subst hx2
        simp only [List.mem_flatMap, List.mem_range] at hx1
        obtain ⟨r, hr, hrx⟩ := hx1
        simp only [vertexRidgePortStep, hr, ↓reduceDIte] at hrx
        split_ifs at hrx
        · rw [tuckerRidgePort_eq_encode] at hrx
          split_ifs at hrx <;> simp only [List.mem_singleton, List.not_mem_nil] at hrx <;>
            · have hm := congrArg TuckerVertex.m (encodeTuckerVertex_injective hrx)
              simp only [swapVertex_m, downVertex_m, flipVertex_m, upVertex_m] at hm
              omega
        · simp at hrx
      · simp at hx2
      · simp at hx2
  · simp [tuckerFlagPortsBits, hw]

open Classical in
private lemma mem_tuckerFlagPortsBits_comm_down
    (v : TuckerVertex (inst.dim + 2)) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m)
    (halt : IsAltSeq true (vertexFlagLam inst v ∘ (Fin.last v.m).succAbove)) :
    encodeTuckerVertex v ∈
      tuckerFlagPortsBits inst (encodeTuckerVertex (downVertex v hm hlast)) := by
  rw [mem_tuckerFlagPortsBits_iff]
  have hvm : (downVertex v hm hlast).m + 1 = v.m := downVertex_m_add_one v hm hlast
  -- Phase 1: relate labels on `downVertex v` to those on the last ridge of `v`.
  have hfn : vertexFlagLam inst (downVertex v hm hlast) = fun j =>
      if v.sgn ⟨v.m - 1, by omega⟩ then
        vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j))
      else
        -(vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j))) := by
    funext j
    have hj_lt : j.val < v.m - 1 + 1 := j.isLt
    change inst.label (embedVec (inst.dim + 2) (v.m - 1 + 1)
        (flagVec (downVertex v hm hlast).perm (downVertex v hm hlast).sgn ⟨j.val, hj_lt⟩)) = _
    rw [downVertex_flagVec v hm hlast ⟨j.val, hj_lt⟩]
    by_cases hs : v.sgn ⟨v.m - 1, by omega⟩ = true
    · simp only [hs, ↓reduceIte]
      rfl
    · have hsf : v.sgn ⟨v.m - 1, by omega⟩ = false := Bool.eq_false_iff.2 hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      exact inst.label_antipodal
        (embedVec_ne_zero v.hm (flagVec_ne_zero v.perm v.sgn _))
  -- Phase 2: transport `IsAltSeq` across the dimension cast `Fin ((downVertex v).m + 1) ≃ Fin v.m`.
  have hcast_alt : IsAltSeq true fun j : Fin ((downVertex v hm hlast).m + 1) =>
      vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j)) := by
    rw [isAltSeq_iff] at halt ⊢
    obtain ⟨hg, e, he, hsg⟩ := halt
    let e' : Fin ((downVertex v hm hlast).m + 1) ≃ Fin ((downVertex v hm hlast).m + 1) :=
      (finCongr hvm).trans (e.trans (finCongr hvm.symm))
    have hfx (x : Fin ((downVertex v hm hlast).m + 1)) :
        Fin.cast hvm (e' x) = e (Fin.cast hvm x) := by
      apply Fin.ext
      simp only [e', Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    refine ⟨fun _ => hg _, e', fun x y hxy => ?_, fun x => ?_⟩
    · rw [hfx x, hfx y]
      exact he _ _ hxy
    · change decide (0 < vertexFlagLam inst v
          ((Fin.last v.m).succAbove (Fin.cast hvm (e' x)))) = altSign true x.val
      rw [hfx x]
      exact hsg (Fin.cast hvm x)
  have hneg_alt : IsAltSeq false fun j : Fin ((downVertex v hm hlast).m + 1) =>
      -(vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j))) := by
    change IsAltSeq (!true) fun j =>
      -(vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j)))
    rw [IsAltSeq_neg true]
    exact hcast_alt
  -- Phase 3: emit `v` via the up-port of `downVertex v`.
  have hlt_down : (downVertex v hm hlast).m + 1 < inst.dim + 2 := by
    rw [hvm]
    have := v.hm
    omega
  refine Or.inr (Or.inr (Or.inr ⟨hlt_down, ?_, ?_⟩))
  · rw [hfn]
    cases hs : v.sgn ⟨v.m - 1, by omega⟩
    · exact Or.inr (by simpa [hs] using hneg_alt)
    · exact Or.inl (by simpa [hs] using hcast_alt)
  · have hpos_eq : decide (IsAltSeq true (vertexFlagLam inst (downVertex v hm hlast))) =
        v.sgn ⟨v.m - 1, by omega⟩ := by
      rw [hfn]
      cases hs : v.sgn ⟨v.m - 1, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        exact fun hpos_d => not_isAltSeq_both hpos_d hneg_alt
      · simp only [↓reduceIte, decide_eq_true_eq]
        exact hcast_alt
    rw [hpos_eq, upVertex_downVertex v hm hlast]

open Classical in
private lemma mem_tuckerFlagPortsBits_comm_up
    (v : TuckerVertex (inst.dim + 2)) (hlt : v.m + 1 < inst.dim + 2)
    (hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)) :
    encodeTuckerVertex v ∈ tuckerFlagPortsBits inst
      (encodeTuckerVertex (upVertex v hlt (decide (IsAltSeq true (vertexFlagLam inst v))))) := by
  rw [mem_tuckerFlagPortsBits_iff]
  have hm_up : 1 ≤ (upVertex v hlt (decide (IsAltSeq true (vertexFlagLam inst v)))).m := by
    rw [upVertex_m]
    omega
  refine Or.inr (Or.inr (Or.inl ⟨hm_up, upVertex_perm_last v hlt _, ?_, ?_⟩))
  · have hfn :
        (vertexFlagLam inst (upVertex v hlt (decide (IsAltSeq true (vertexFlagLam inst v)))) ∘
          (Fin.last (upVertex v hlt
            (decide (IsAltSeq true (vertexFlagLam inst v)))).m).succAbove) =
        fun j =>
          if IsAltSeq true (vertexFlagLam inst v) then vertexFlagLam inst v j
          else -(vertexFlagLam inst v j) := by
      funext j
      change inst.label (embedVec (inst.dim + 2) (v.m + 2)
          (flagVec (upVertex v hlt _).perm (upVertex v hlt _).sgn
            ((Fin.last (v.m + 1)).succAbove j))) = _
      rw [upVertex_ridge_last v hlt _ j]
      by_cases hp : IsAltSeq true (vertexFlagLam inst v)
      · simp only [hp, decide_true, ↓reduceIte]
        rfl
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact inst.label_antipodal
          (embedVec_ne_zero v.hm (flagVec_ne_zero v.perm v.sgn ⟨j.val, j.isLt⟩))
    rw [hfn]
    rcases hor with hp | hn
    · simp [hp]
    · have hnp : ¬ IsAltSeq true (vertexFlagLam inst v) := fun hp => not_isAltSeq_both hp hn
      simp only [hnp, ↓reduceIte]
      exact (IsAltSeq_neg false (vertexFlagLam inst v)).2 hn
  · rw [downVertex_upVertex v hlt]

open Classical in
private lemma mem_tuckerFlagPortsBits_comm {w u : List Bool}
    (hu : u ∈ tuckerFlagPortsBits inst w) :
    w ∈ tuckerFlagPortsBits inst u := by
  have hw : isValidFlagBits (inst.dim + 2) w = true := by
    by_contra h
    simp [tuckerFlagPortsBits, h] at hu
  obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
  rw [mem_tuckerFlagPortsBits_iff] at hu
  rcases hu with ⟨r, halt, rfl⟩ | ⟨hne, halt, rfl⟩ | ⟨hm, hlast, halt, rfl⟩ | ⟨hlt, hor, rfl⟩
  · rw [mem_tuckerFlagPortsBits_iff]
    refine Or.inl ⟨r, ?_, congrArg encodeTuckerVertex (swapVertex_swapVertex v r.isLt).symm⟩
    have hr_m : r.val < (swapVertex v r.isLt).m := r.isLt
    have hfn : vertexFlagLam inst (swapVertex v r.isLt) ∘
          ((⟨r.val, hr_m⟩ : Fin (swapVertex v r.isLt).m).castSucc.succAbove) =
        vertexFlagLam inst v ∘ r.castSucc.succAbove := by
      funext j
      change inst.label (embedVec (inst.dim + 2) (v.m + 1)
          (flagVec (swapVertex v r.isLt).perm (swapVertex v r.isLt).sgn
            ((⟨r.val, by omega⟩ : Fin (v.m + 1)).succAbove ⟨j.val, j.isLt⟩))) =
        inst.label (embedVec (inst.dim + 2) (v.m + 1)
          (flagVec v.perm v.sgn ((⟨r.val, by omega⟩ : Fin (v.m + 1)).succAbove ⟨j.val, j.isLt⟩)))
      rw [swapVertex_ridge v r.isLt ⟨j.val, j.isLt⟩]
    exact hfn.symm ▸ halt
  · rw [mem_tuckerFlagPortsBits_iff]
    refine Or.inr (Or.inl ⟨hne, ?_, congrArg encodeTuckerVertex (flipVertex_flipVertex v hne).symm⟩)
    have hfn : vertexFlagLam inst (flipVertex v hne) ∘ (Fin.last (flipVertex v hne).m).succAbove =
        vertexFlagLam inst v ∘ (Fin.last v.m).succAbove := by
      funext j
      change inst.label (embedVec (inst.dim + 2) (v.m + 1)
          (flagVec (flipVertex v hne).perm (flipVertex v hne).sgn
            ((Fin.last v.m).succAbove ⟨j.val, j.isLt⟩))) =
        inst.label (embedVec (inst.dim + 2) (v.m + 1)
          (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, j.isLt⟩)))
      rw [flipVertex_ridge v hne ⟨j.val, j.isLt⟩]
    rwa [hfn]
  · exact mem_tuckerFlagPortsBits_comm_down inst v hm hlast halt
  · exact mem_tuckerFlagPortsBits_comm_up inst v hlt hor

private lemma undirectedEdge_iff_mem (w u : List Bool) :
    undirectedEdge tuckerN₁ tuckerN₂ inst w u = true ↔ u ∈ tuckerFlagPortsBits inst w := by
  simp only [undirectedEdge, decide_eq_true_eq]
  have hmem_of_N {a b : List Bool} (hne : a ≠ b)
      (hor : tuckerN₁ (inst, a) = b ∨ tuckerN₂ (inst, a) = b) :
      b ∈ tuckerFlagPortsBits inst a := by
    rcases hor with h1 | h2
    · simp only [tuckerN₁] at h1
      split_ifs at h1 with hz
      · exact absurd h1 hne
      · have hpos : 0 < (tuckerFlagPortsBits inst a).length :=
          Nat.pos_of_ne_zero fun h => by simp [h] at hz
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some] at h1
        rw [← h1]
        exact List.getElem_mem hpos
    · simp only [tuckerN₂] at h2
      split_ifs at h2 with hle
      · exact absurd h2 hne
      · have hlt : 1 < (tuckerFlagPortsBits inst a).length := by
          simp only [decide_eq_true_eq] at hle
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h2
        rw [← h2]
        exact List.getElem_mem hlt
  constructor
  · rintro ⟨hne, hwu, _⟩
    exact hmem_of_N hne hwu
  · intro hu
    have hne : w ≠ u := fun h => not_mem_tuckerFlagPortsBits inst w (h ▸ hu)
    have hlen_w := tuckerFlagPortsBits_length_le_two inst w
    have hlen_u := tuckerFlagPortsBits_length_le_two inst u
    have hN_of_mem : ∀ {a b : List Bool}, b ∈ tuckerFlagPortsBits inst a →
        (tuckerFlagPortsBits inst a).length ≤ 2 →
        tuckerN₁ (inst, a) = b ∨ tuckerN₂ (inst, a) = b := by
      intro a b hb hlen
      rw [List.mem_iff_getElem] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · left
        simp only [tuckerN₁]
        have hz : ((tuckerFlagPortsBits inst a).length == 0) = false :=
          beq_false_of_ne (by omega)
        simp only [hz, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some]
      · right
        simp only [tuckerN₂]
        have hle : decide ((tuckerFlagPortsBits inst a).length ≤ 1) = false := by
          simp only [decide_eq_false_iff_not]
          omega
        simp only [hle, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨hne, hN_of_mem hu hlen_w, hN_of_mem (mem_tuckerFlagPortsBits_comm inst hu) hlen_u⟩

private lemma hasOddDegree_iff_odd_length (w : List Bool) :
    hasOddDegree tuckerN₁ tuckerN₂ inst w = true ↔ (tuckerFlagPortsBits inst w).length = 1 := by
  have hle := tuckerFlagPortsBits_length_le_two inst w
  have hnod := tuckerFlagPortsBits_nodup inst w
  simp only [hasOddDegree, bne_iff_ne]
  cases hports : tuckerFlagPortsBits inst w with
  | nil =>
    have hn1 : tuckerN₁ (inst, w) = w := by simp [tuckerN₁, hports]
    have hn2 : tuckerN₂ (inst, w) = w := by simp [tuckerN₂, hports]
    simp [hn1, hn2]
  | cons a rest =>
    cases rest with
    | nil =>
      have hn1 : tuckerN₁ (inst, w) = a := by simp [tuckerN₁, hports]
      have hn2 : tuckerN₂ (inst, w) = w := by simp [tuckerN₂, hports]
      have ha : a ∈ tuckerFlagPortsBits inst w := by simp [hports]
      have hw1 : undirectedEdge tuckerN₁ tuckerN₂ inst w a = true :=
        (undirectedEdge_iff_mem inst w a).2 ha
      simp [hn1, hn2, hw1]
    | cons b tail =>
      have hnil : tail = [] := by
        rw [hports] at hle
        simp only [List.length_cons] at hle
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hne_ab : b ≠ a := by
        rw [hports, List.nodup_cons, List.nodup_cons] at hnod
        exact fun h => hnod.1 (by simp [h])
      have hn1 : tuckerN₁ (inst, w) = a := by simp [tuckerN₁, hports]
      have hn2 : tuckerN₂ (inst, w) = b := by simp [tuckerN₂, hports]
      have ha : undirectedEdge tuckerN₁ tuckerN₂ inst w a = true :=
        (undirectedEdge_iff_mem inst w a).2 (by simp [hports])
      have hb : undirectedEdge tuckerN₁ tuckerN₂ inst w b = true :=
        (undirectedEdge_iff_mem inst w b).2 (by simp [hports])
      simp [hn1, hn2, ha, hb, hne_ab]

/-! ### Root parity, complementary-pair extraction, and `Leaf` reduction -/

open Classical in
/-- The zero vertex (dimension-`0` canonical flag) always has odd degree in `G_Tucker`. -/
private theorem root_hasOddDegree :
    hasOddDegree tuckerN₁ tuckerN₂ inst (zeroVertex (tuckerVertexWidth inst)) = true := by
  rw [hasOddDegree_iff_odd_length, zeroVertex_eq_encodeTuckerVertex, tuckerFlagPortsBits_eq_app]
  let v := rootTuckerVertex (inst.dim + 2) (by omega)
  have hridge : (List.range (v.m + 1)).flatMap (vertexRidgePortStep inst v) = [] :=
    vertexRidgePorts_eq_nil_of_zero inst v rfl
  rw [hridge, List.nil_append, upPortList_eq_encode]
  have hlt : v.m + 1 < inst.dim + 2 := by simp [v, rootTuckerVertex]
  have hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v) := by
    have h0 := vertexFlagLam_ne_zero inst v 0
    have hfin_eq : ∀ a b : Fin (v.m + 1), a = b := fun a b => Fin.ext (by
      have := a.isLt
      have := b.isLt
      dsimp [v, rootTuckerVertex] at *
      omega)
    have halt (b : Bool) (hb : decide (0 < vertexFlagLam inst v 0) = b) :
        IsAltSeq b (vertexFlagLam inst v) := by
      rw [isAltSeq_iff]
      refine ⟨fun r => ?_, Equiv.refl _,
        fun a b h => absurd (hfin_eq a b) (ne_of_lt h), fun a => ?_⟩
      · rw [hfin_eq r 0]
        exact h0
      · rw [hfin_eq a 0]
        simp only [Equiv.refl_apply, Fin.val_zero, Nat.zero_mod, ↓reduceIte]
        rw [← hb]
        congr 1
    cases hb : decide (0 < vertexFlagLam inst v 0)
    · exact Or.inr (halt false hb)
    · exact Or.inl (halt true hb)
  have hlt' : (rootTuckerVertex (inst.dim + 2) (by omega)).m + 1 < inst.dim + 2 := hlt
  have hor' : IsAltSeq true (vertexFlagLam inst (rootTuckerVertex (inst.dim + 2) (by omega))) ∨
      IsAltSeq false (vertexFlagLam inst (rootTuckerVertex (inst.dim + 2) (by omega))) := hor
  simp only [hlt', ↓reduceDIte, hor', ↓reduceIte, List.length_singleton]

open Classical in
private lemma tuckerCompPairs_ne_nil_of_odd_ports
    (v : TuckerVertex (inst.dim + 2)) (hm_pos : 1 ≤ v.m)
    (hlen1 : (tuckerFlagPortsBits inst (encodeTuckerVertex v)).length = 1) :
    tuckerCompPairs inst (inst.dim + 2) (v.m + 1)
      (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn) ≠ [] := by
  intro hemp
  -- Phase 1: an empty `tuckerCompPairs` list means `v` has no complementary pair of labels.
  have hnocomp : ∀ r₁ r₂ : Fin (v.m + 1),
      vertexFlagLam inst v r₁ + vertexFlagLam inst v r₂ ≠ 0 := by
    intro r₁ r₂ hsum
    have hne_r : r₁ ≠ r₂ := by
      rintro rfl
      exact vertexFlagLam_ne_zero inst v r₁ (by omega)
    have hp_mem : ∀ a b : Fin (v.m + 1), a.val < b.val →
        vertexFlagLam inst v a + vertexFlagLam inst v b = 0 →
        (a.val, b.val) ∈ tuckerCompPairs inst (inst.dim + 2) (v.m + 1)
          (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn) := by
      intro a b hab hsum_ab
      simp only [tuckerCompPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨a.val, a.isLt, b.val, ⟨b.isLt, ⟨⟨hab, ?_⟩, ?_⟩⟩, rfl⟩
      · rw [flagMags_getD, flagMags_getD]
        simp only [a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
        omega
      · rw [flagLabSigns_getD, flagLabSigns_getD]
        simp only [a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
        have ha0 := vertexFlagLam_ne_zero inst v a
        by_cases ha_pos : 0 < vertexFlagLam inst v a <;>
          by_cases hb_pos : 0 < vertexFlagLam inst v b
        · omega
        · simp only [ha_pos, hb_pos, decide_true, decide_false, Bool.bne_false]
        · simp only [ha_pos, hb_pos, decide_true, decide_false, Bool.bne_true, Bool.not_false]
        · omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_r) with hlt | hlt
    · exact List.ne_nil_of_mem (hp_mem r₁ r₂ hlt hsum) hemp
    · exact List.ne_nil_of_mem (hp_mem r₂ r₁ hlt (by omega)) hemp
  -- Phase 2: derive a parity contradiction from `card_succAbove_IsAltSeq_mod_two`.
  rw [tuckerFlagPortsBits_eq_app, List.length_append, upPortList_eq_encode,
    tuckerRidgePorts_length_eq_card_of_pos inst v hm_pos] at hlen1
  have hmod := card_succAbove_IsAltSeq_mod_two (vertexFlagLam inst v) hnocomp
  by_cases hlt : v.m + 1 < inst.dim + 2
  · by_cases hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)
    · have h1 := altSeq_indicator_sum_eq_one hor
      simp only [hlt, ↓reduceDIte, hor, ↓reduceIte, List.length_singleton] at hlen1
      rw [h1] at hmod
      omega
    · simp only [hlt, ↓reduceDIte, hor, ↓reduceIte, List.length_nil, Nat.add_zero] at hlen1
      have hnp : ¬ IsAltSeq true (vertexFlagLam inst v) := fun hp => hor (Or.inl hp)
      have hnf : ¬ IsAltSeq false (vertexFlagLam inst v) := fun hn => hor (Or.inr hn)
      simp only [hnp, hnf, ↓reduceIte] at hmod
      omega
  · have heq_n : v.m + 1 = inst.dim + 2 := Nat.le_antisymm v.hm (not_lt.mp hlt)
    have hnp : ¬ IsAltSeq true (vertexFlagLam inst v) := fun hp => by
      have := isAltSeq_length_le_of_natAbs_le hp fun r => inst.label_natAbs_le _
      omega
    have hnf : ¬ IsAltSeq false (vertexFlagLam inst v) := fun hn => by
      have := isAltSeq_length_le_of_natAbs_le hn fun r => inst.label_natAbs_le _
      omega
    simp only [hlt, ↓reduceDIte, List.length_nil, Nat.add_zero] at hlen1
    simp only [hnp, hnf, ↓reduceIte] at hmod
    omega

open Classical in
/-- Every solution of the degree-`≤ 2` parity graph `leafRel` lifts via
`tuckerExtractSolution` to a complementary pair solving `OctahedralTucker`. -/
private theorem OctahedralTucker_of_leafRel {inst : OctahedralTuckerInstance} {w : List Bool}
    (hw : leafRel tuckerVertexWidth tuckerN₁ tuckerN₂ inst w) :
    OctahedralTucker inst (tuckerExtractSolution (inst, w)) := by
  -- Phase 1: any `leafRel` witness is a valid non-root vertex with `1 ≤ v.m` and odd port count.
  obtain ⟨_, hleaf⟩ := hw
  have hne_root : w ≠ zeroVertex (tuckerVertexWidth inst) := by
    rintro rfl
    have hr := root_hasOddDegree inst
    simp [hr] at hleaf
  have hodd : hasOddDegree tuckerN₁ tuckerN₂ inst w = true := by
    simpa [hne_root] using hleaf
  have hlen1 : (tuckerFlagPortsBits inst w).length = 1 :=
    (hasOddDegree_iff_odd_length inst w).1 hodd
  have hvalid : isValidFlagBits (inst.dim + 2) w = true := by
    by_contra h
    have hf : isValidFlagBits (inst.dim + 2) w = false := Bool.eq_false_iff.2 h
    simp [tuckerFlagPortsBits, hf] at hlen1
  obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hvalid
  have hm_pos : 1 ≤ v.m := by
    by_contra hm0
    have hv_eq : encodeTuckerVertex v = zeroVertex (tuckerVertexWidth inst) := by
      rw [zeroVertex_eq_encodeTuckerVertex]
      exact congrArg encodeTuckerVertex (eq_rootTuckerVertex_of_m_eq_zero (by omega) v (by omega))
    exact hne_root hv_eq
  -- Phase 2: extract the first complementary pair `(a, b)` from `tuckerCompPairs`.
  set ps := psOfPerm (inst.dim + 2) v.perm
  set sgs := sgsOfSgn (inst.dim + 2) v.sgn
  have hne_pairs := tuckerCompPairs_ne_nil_of_odd_ports inst v hm_pos hlen1
  have hmem0 : (tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs).getD 0 (0, 0) ∈
      tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs := by
    have hpos : 0 < (tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs).length :=
      List.length_pos_of_ne_nil hne_pairs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  set ab := (tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs).getD 0 (0, 0)
  simp only [tuckerCompPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem0
  obtain ⟨a, ha, b, ⟨hb, ⟨⟨hab, hmag⟩, hsgn⟩⟩, hab_eq⟩ := hmem0
  have ha_eq : ab.1 = a := by rw [← hab_eq]
  have hb_eq : ab.2 = b := by rw [← hab_eq]
  -- Phase 3: verify that the concatenated flag vectors form a valid `OctahedralTucker` solution.
  simp only [tuckerExtractSolution, flagDim_encodeTuckerVertex, flagPerm_encodeTuckerVertex,
    flagSigns_encodeTuckerVertex]
  change OctahedralTucker inst
    (flagVecBits (inst.dim + 2) (v.m + 1) ab.1 ps sgs ++
      flagVecBits (inst.dim + 2) (v.m + 1) ab.2 ps sgs)
  rw [ha_eq, hb_eq, flagVecBits_eq_encodeSignVec v ha, flagVecBits_eq_encodeSignVec v hb]
  refine OctahedralTucker.of_encodeSignVec_append
    (embedVec_ne_zero v.hm (flagVec_ne_zero v.perm v.sgn ⟨a, ha⟩))
    (embedVec_ne_zero v.hm (flagVec_ne_zero v.perm v.sgn ⟨b, hb⟩))
    (embedVec_mono (flagVec_mono v.perm v.sgn (Nat.le_of_lt hab))) ?_
  rw [flagMags_getD, flagMags_getD] at hmag
  simp only [ha, hb, ↓reduceDIte] at hmag
  rw [bne_iff_ne, flagLabSigns_getD, flagLabSigns_getD] at hsgn
  simp only [ha, hb, ↓reduceDIte] at hsgn
  have ha0 := vertexFlagLam_ne_zero inst v ⟨a, ha⟩
  have hb0 := vertexFlagLam_ne_zero inst v ⟨b, hb⟩
  change vertexFlagLam inst v ⟨a, ha⟩ + vertexFlagLam inst v ⟨b, hb⟩ = 0
  by_cases hpa : 0 < vertexFlagLam inst v ⟨a, ha⟩ <;>
    by_cases hpb : 0 < vertexFlagLam inst v ⟨b, hb⟩ <;>
    simp [hpa, hpb] at hsgn <;> omega

end GraphProperties

/-! ### `FNP` verifier correctness and complexity-class theorems -/

section ComplexityResults

private lemma decodeSignVec_ne_none_iff (n : ℕ) (u : List Bool) :
    decodeSignVec n u ≠ (fun _ => none) ↔ (nonzeroIndices n u).length ≠ 0 := by
  constructor
  · intro h he
    apply h
    funext i
    have hemp : nonzeroIndices n u = [] := List.length_eq_zero_iff.1 he
    have hnot : i.val ∉ nonzeroIndices n u := by
      rw [hemp]
      simp
    simp only [nonzeroIndices, List.mem_filter, List.mem_range, i.isLt, true_and,
      Bool.not_eq_true] at hnot
    simp only [decodeSignVec_eq, hnot, Bool.false_eq_true, ↓reduceIte]
  · intro h he
    apply h
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro i hi
    simp only [nonzeroIndices, List.mem_filter, List.mem_range] at hi
    have hnone := congrFun he ⟨i, hi.1⟩
    simp only [decodeSignVec_eq, hi.2, ↓reduceIte] at hnone
    cases hnone

private lemma OctahedralTucker_label_decodeSignVec (inst : OctahedralTuckerInstance)
    (u : List Bool) :
    inst.label (decodeSignVec (inst.dim + 2) u) =
      if labelSignBits inst u then (labelMagUnary inst u : ℤ)
      else -(labelMagUnary inst u : ℤ) := by
  have hpos : posRepBits (inst.dim + 2)
      (encodeSignVec (inst.dim + 2) (decodeSignVec (inst.dim + 2) u)) =
      posRepBits (inst.dim + 2) u := by
    rw [← normSignBits_eq_encode, posRepBits_normSignBits]
  have hsgn : labelSignBits inst (encodeSignVec (inst.dim + 2) (decodeSignVec (inst.dim + 2) u)) =
      labelSignBits inst u := by
    rw [← normSignBits_eq_encode, labelSignBits_normSignBits]
  have hmag : labelMagUnary inst (encodeSignVec (inst.dim + 2) (decodeSignVec (inst.dim + 2) u)) =
      labelMagUnary inst u := by
    dsimp only [labelMagUnary, labelMagRaw]
    rw [hpos]
  rw [OctahedralTuckerInstance.label_eq, hmag, hsgn]

private lemma signSub_iff_all_bits (n : ℕ) (xb yb : List Bool) :
    (∀ i : Fin n, decodeSignVec n xb i ≠ none → decodeSignVec n xb i = decodeSignVec n yb i) ↔
      ((List.range n).all fun i =>
        if xb.getD (2 * i) false then
          yb.getD (2 * i) false && (xb.getD (2 * i + 1) false == yb.getD (2 * i + 1) false)
        else true) = true := by
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have h1 := h ⟨i, hi⟩
    simp only [decodeSignVec_eq] at h1
    by_cases hxb : xb.getD (2 * i) false = true
    · simp only [hxb, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
        forall_true_left] at h1
      by_cases hyb : yb.getD (2 * i) false = true
      · simp only [hyb, ↓reduceIte, Option.some.injEq] at h1
        simp only [hxb, hyb, h1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · have hybf : yb.getD (2 * i) false = false := Bool.eq_false_iff.2 hyb
        simp only [hybf, Bool.false_eq_true, ↓reduceIte] at h1
        cases h1
    · have hxbf : xb.getD (2 * i) false = false := Bool.eq_false_iff.2 hxb
      simp only [hxbf, Bool.false_eq_true, ↓reduceIte]
  · intro h i hi
    have h1 := h i.val i.isLt
    simp only [decodeSignVec_eq] at hi ⊢
    by_cases hxb : xb.getD (2 * i.val) false = true
    · simp only [hxb, ↓reduceIte] at h1 ⊢
      by_cases hyb : yb.getD (2 * i.val) false = true
      · simp only [hyb, Bool.true_and, beq_iff_eq] at h1
        simp only [hyb, h1, ↓reduceIte]
      · have hybf : yb.getD (2 * i.val) false = false := Bool.eq_false_iff.2 hyb
        simp only [hybf, Bool.false_and, Bool.false_eq_true] at h1
    · have hxbf : xb.getD (2 * i.val) false = false := Bool.eq_false_iff.2 hxb
      simp only [hxbf, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hi

private lemma OctahedralTucker_iff_verifyTucker (inst : OctahedralTuckerInstance)
    (w : List Bool) :
    OctahedralTucker inst w ↔ verifyTucker (inst, w) = true := by
  let n := inst.dim + 2
  let xb := w.take (2 * n)
  let yb := w.drop (2 * n)
  simp only [verifyTucker, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq]
  constructor
  · intro h
    have hx_pos := labelMagUnary_pos inst xb
    have hy_pos := labelMagUnary_pos inst yb
    have hsum := h.label_add_eq_zero
    rw [OctahedralTucker_label_decodeSignVec inst xb,
      OctahedralTucker_label_decodeSignVec inst yb] at hsum
    have hmag : labelMagUnary inst xb = labelMagUnary inst yb := by
      cases hx_l : labelSignBits inst xb <;> cases hy_l : labelSignBits inst yb <;>
        simp only [hx_l, hy_l, Bool.false_eq_true, ↓reduceIte] at hsum <;> omega
    have hlead : labelSignBits inst xb ≠ labelSignBits inst yb := by
      intro heq
      rw [heq] at hsum
      cases hy_l : labelSignBits inst yb <;>
        simp only [hy_l, Bool.false_eq_true, ↓reduceIte] at hsum <;> omega
    exact ⟨⟨⟨⟨⟨h.length_eq, (decodeSignVec_ne_none_iff n xb).1 h.fst_ne_zero⟩,
      (decodeSignVec_ne_none_iff n yb).1 h.snd_ne_zero⟩,
      (signSub_iff_all_bits n xb yb).1 h.fst_le_snd⟩, hmag⟩, hlead⟩
  · rintro ⟨⟨⟨⟨⟨hlen, hx⟩, hy⟩, hsub⟩, hmag⟩, hlead⟩
    refine
      { length_eq := hlen
        fst_ne_zero := (decodeSignVec_ne_none_iff n xb).2 hx
        snd_ne_zero := (decodeSignVec_ne_none_iff n yb).2 hy
        fst_le_snd := (signSub_iff_all_bits n xb yb).2 hsub
        label_add_eq_zero := ?_ }
    rw [OctahedralTucker_label_decodeSignVec inst xb,
      OctahedralTucker_label_decodeSignVec inst yb, hmag]
    dsimp only [xb, yb, n]
    cases hx_b : labelSignBits inst (w.take (2 * (inst.dim + 2))) <;>
      cases hy_b : labelSignBits inst (w.drop (2 * (inst.dim + 2)))
    · exfalso
      apply hlead
      rw [hx_b, hy_b]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · exfalso
      apply hlead
      rw [hx_b, hy_b]

/-- `OctahedralTucker` is an `FNP` search problem. -/
theorem OctahedralTucker_mem_FNP : OctahedralTucker ∈ FNP encOctahedralTucker := by
  have hn : ComputableInPolyTime (fun inst : OctahedralTuckerInstance => 4 * (inst.dim + 2))
      encOctahedralTucker encUnary := by fun_prop
  obtain ⟨p, hp⟩ := (ComputableInPolyTime.polyBounded hn).exists_polynomial
  refine mem_FNP.mpr ⟨⟨p, fun a w h => by
      rw [h.length_eq]
      exact hp a⟩,
    verifyTucker, computableInPolyTime_verifyTucker, OctahedralTucker_iff_verifyTucker⟩

/-- Polynomial-time search reduction from `OctahedralTucker` to the degree-`≤ 2` parity graph
`leafRel tuckerVertexWidth tuckerN₁ tuckerN₂`. -/
private theorem OctahedralTucker_searchReducible_leafRel :
    SearchReducible encOctahedralTucker encOctahedralTucker OctahedralTucker
      (leafRel tuckerVertexWidth tuckerN₁ tuckerN₂) :=
  SearchReducible.of_isTotalSearch (isTotalSearch_leafRel length_tuckerN₁ length_tuckerN₂)
    ComputableInPolyTime.id' computableInPolyTime_tuckerExtractSolution
    fun _ _ hw => OctahedralTucker_of_leafRel hw

/-- **`OctahedralTucker` belongs to `PPA`** ([Papadimitriou1994PPAD]; [AisenbergBonetBuss2020]). -/
theorem OctahedralTucker_mem_PPA : OctahedralTucker ∈ PPA encOctahedralTucker :=
  OctahedralTucker_searchReducible_leafRel.mem_PPA OctahedralTucker_mem_FNP
    (leafRel_mem_PPA computableInPolyTime_tuckerVertexWidth computableInPolyTime_tuckerN₁
      computableInPolyTime_tuckerN₂ length_tuckerN₁ length_tuckerN₂)

/-- Polynomial-time search reduction from `OctahedralTucker` to the canonical `PPA`-complete
circuit problem `Leaf` (composing the explicit `leafRel` reduction with
`leafRel_searchReducible_Leaf`, whose instance map uses `exists_endomorphismCodes`). -/
theorem OctahedralTucker_searchReducible_Leaf :
    SearchReducible encOctahedralTucker encLeaf OctahedralTucker Leaf :=
  OctahedralTucker_searchReducible_leafRel.trans
    (leafRel_searchReducible_Leaf computableInPolyTime_tuckerVertexWidth
      computableInPolyTime_tuckerN₁ computableInPolyTime_tuckerN₂ length_tuckerN₁ length_tuckerN₂)

/-- `OctahedralTucker` belongs to `TFNP`. -/
theorem OctahedralTucker_mem_TFNP : OctahedralTucker ∈ TFNP encOctahedralTucker :=
  PPA_subset_TFNP OctahedralTucker_mem_PPA

end ComplexityResults

end Cslib.Complexity
