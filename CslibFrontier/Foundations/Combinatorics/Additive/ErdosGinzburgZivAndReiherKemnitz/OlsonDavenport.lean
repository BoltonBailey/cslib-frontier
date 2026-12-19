/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.ReiherKemnitz
import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.ZeroSumCore
import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Olson's Exact `p`-Group and Rank-`2` Davenport Constants

Self-contained, zero-`Real` / zero-`Complex` formalization of J. E. Olson's (1969) alternating
zero-sum congruence and exact Davenport constants for finite abelian `p`-groups and rank-`2`
groups `ZMod m × ZMod n` with `m ∣ n`.

## Main definitions

* `Cslib.Combinatorics.Additive.IsExactDavenportConst`: exact Davenport constant specification
  `D(G) = D`.

## Main results

* `Cslib.Combinatorics.Additive.olson_pGroup_zero_sum_alt_congruence`
* `Cslib.Combinatorics.Additive.olson_pGroup_davenport_exists`
* `Cslib.Combinatorics.Additive.olson_pGroup_davenport_sharp`
* `Cslib.Combinatorics.Additive.isExactDavenportConst_pGroup`
* `Cslib.Combinatorics.Additive.olson_rankTwo_davenport_exists`
* `Cslib.Combinatorics.Additive.olson_rankTwo_davenport_sharp`
* `Cslib.Combinatorics.Additive.isExactDavenportConst_zmod_prod`
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.Additive

open Finset ZeroSumCore
open scoped BigOperators

universe u

/-- Exact (`sInf`-free) Davenport-constant specification `D(G) = D`: every length-`D` sequence has a
nonempty zero-sum subsequence, while some length-`(D - 1)` sequence is zero-sum-free. -/
@[expose] def IsExactDavenportConst (G : Type u) [AddCommMonoid G] (D : ℕ) : Prop :=
  1 ≤ D ∧ (∀ s : Fin D → G, ∃ I : Finset (Fin D), I.Nonempty ∧ ∑ i ∈ I, s i = 0) ∧
    ∃ s : Fin (D - 1) → G, ∀ I : Finset (Fin (D - 1)), I.Nonempty → ∑ i ∈ I, s i ≠ 0

private theorem fwdDiff_zero_fn {G : Type*} [AddCommGroup G] {p : ℕ} (g : G) :
    fwdDiff g (0 : G → ZMod p) = 0 :=
  fwdDiff_const g 0

private theorem fwdDiff_zero_step {G : Type*} [AddCommGroup G] {p : ℕ} (f : G → ZMod p) :
    fwdDiff (0 : G) f = 0 :=
  funext fun _ => by simp only [fwdDiff, add_zero, sub_self, Pi.zero_apply]

private theorem fwdDiff_comm {G : Type*} [AddCommGroup G] {p : ℕ} (g h : G) (f : G → ZMod p) :
    fwdDiff g (fwdDiff h f) = fwdDiff h (fwdDiff g f) :=
  funext fun _ => by
    simp only [fwdDiff, add_assoc, add_comm g h]
    ring

private theorem fwdDiff_add_step {G : Type*} [AddCommGroup G] {p : ℕ} (g h : G) (f : G → ZMod p) :
    fwdDiff (g + h) f = fwdDiff g f + fwdDiff h f + fwdDiff g (fwdDiff h f) :=
  funext fun _ => by
    simp only [fwdDiff, Pi.add_apply, add_assoc, add_comm g h]
    ring

private theorem fwdDiff_iter_comm {G : Type*} [AddCommGroup G] {p : ℕ} (g h : G) :
    ∀ (n : ℕ) (f : G → ZMod p), (fwdDiff g)^[n] (fwdDiff h f) = fwdDiff h ((fwdDiff g)^[n] f)
  | 0, _ => rfl
  | n + 1, f => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff_iter_comm g h n f,
      fwdDiff_comm]

private theorem fwdDiff_iter_zero_fn {G : Type*} [AddCommGroup G] {p : ℕ} (g : G) (n : ℕ) :
    (fwdDiff g)^[n] (0 : G → ZMod p) = 0 :=
  funext fun _ => by simp only [fwdDiff_iter_eq_sum_shift, Pi.zero_apply, smul_zero, sum_const_zero]

/-- Frobenius identity in `ZMod p`: `(fwdDiff g)^[p] = fwdDiff (p • g)` for every prime `p`. -/
private theorem fwdDiff_iter_prime {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (g : G) (f : G → ZMod p) : (fwdDiff g)^[p] f = fwdDiff (p • g) f := by
  have hp : p.Prime := Fact.out
  have hp1 := hp.one_le
  funext x
  rw [fwdDiff_iter_eq_sum_shift g f p x, sum_range_succ']
  have hmid : ∑ k ∈ range (p - 1),
      ((-1 : ℤ) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) • f (x + (k + 1) • g) = 0 :=
    sum_eq_zero fun k hk => by
      rw [mem_range] at hk
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
        (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self (by omega) (by omega)),
        mul_zero, zero_mul]
  have hm1_p : (-1 : ZMod p) ^ p = -1 := by
    by_cases hp2 : p = 2
    · subst hp2
      decide
    · exact (hp.odd_of_ne_two hp2).neg_one_pow
  rw [congrArg range (show p = (p - 1) + 1 by omega), sum_range_succ, hmid, zero_add,
    show p - 1 + 1 = p by omega, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    one_mul, one_smul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, hm1_p, zero_nsmul, add_zero, fwdDiff]
  ring

private theorem fwdDiff_iter_prime_pow {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime] :
    ∀ (d : ℕ) (g : G) (f : G → ZMod p), (fwdDiff g)^[p ^ d] f = fwdDiff (p ^ d • g) f
  | 0, g, f => by rw [pow_zero, Function.iterate_one, one_nsmul]
  | d + 1, g, f => by
    rw [pow_succ, Function.iterate_mul, show (fwdDiff g)^[p ^ d] = fwdDiff (p ^ d • g) from
      funext (fwdDiff_iter_prime_pow d g), fwdDiff_iter_prime, mul_nsmul]

private def iterBasisList {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    List (Fin r) → (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p
  | [] => f
  | i :: L => (fwdDiff (Pi.single i (1 : ZMod (p ^ e i))))^[a i] (iterBasisList e a f L)

private theorem iterBasisList_zero_fn {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ) :
    ∀ L : List (Fin r), iterBasisList e a (0 : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) L = 0
  | [] => rfl
  | _ :: L => by simp only [iterBasisList, iterBasisList_zero_fn e a L, fwdDiff_iter_zero_fn]

private theorem iterBasisList_add_fn {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (f₁ f₂ : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    ∀ L : List (Fin r),
      iterBasisList e a (f₁ + f₂) L = iterBasisList e a f₁ L + iterBasisList e a f₂ L
  | [] => rfl
  | _ :: L => by
    rw [iterBasisList, iterBasisList, iterBasisList, iterBasisList_add_fn e a f₁ f₂ L,
      fwdDiff_iter_add]

private theorem iterBasisList_fwdDiff_comm {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (g : ∀ i : Fin r, ZMod (p ^ e i)) (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    ∀ L : List (Fin r), iterBasisList e a (fwdDiff g f) L = fwdDiff g (iterBasisList e a f L)
  | [] => rfl
  | _ :: L => by
    rw [iterBasisList, iterBasisList, iterBasisList_fwdDiff_comm e a g f L, fwdDiff_iter_comm]

private theorem iterBasisList_eq_zero_of_mem_ge {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (a : Fin r → ℕ) (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    ∀ L : List (Fin r), ∀ i ∈ L, p ^ e i ≤ a i → iterBasisList e a f L = 0
  | [], _, hi, _ => nomatch hi
  | j :: L, i, hi, hle => by
    rcases List.mem_cons.mp hi with rfl | hiL
    · rw [iterBasisList, show a i = (a i - p ^ e i) + p ^ e i by omega,
        Function.iterate_add_apply, fwdDiff_iter_prime_pow]
      have hord : p ^ e i • (Pi.single i (1 : ZMod (p ^ e i)) :
          ∀ j : Fin r, ZMod (p ^ e j)) = 0 := funext fun j => by
        by_cases hj : j = i
        · subst hj
          simp [CharP.cast_eq_zero]
        · simp [Pi.single_eq_of_ne hj]
      simp only [hord, fwdDiff_zero_step, fwdDiff_iter_zero_fn]
    · simp only [iterBasisList, iterBasisList_eq_zero_of_mem_ge e a f L i hiL hle,
        fwdDiff_iter_zero_fn]

private theorem iterBasisList_congr {p r : ℕ} (e : Fin r → ℕ) (a₁ a₂ : Fin r → ℕ)
    (f : (∀ j : Fin r, ZMod (p ^ e j)) → ZMod p) :
    ∀ L : List (Fin r), (∀ j ∈ L, a₁ j = a₂ j) →
      iterBasisList e a₁ f L = iterBasisList e a₂ f L
  | [], _ => rfl
  | j :: L, h => by
    rw [iterBasisList, iterBasisList, h j (List.mem_cons_self ..),
      iterBasisList_congr e a₁ a₂ f L fun k hk => h k (List.mem_cons_of_mem _ hk)]

private theorem iterBasisList_update_succ {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (i : Fin r) (f : (∀ j : Fin r, ZMod (p ^ e j)) → ZMod p) :
    ∀ L : List (Fin r), L.Nodup → i ∈ L →
      iterBasisList e a (fwdDiff (Pi.single i (1 : ZMod (p ^ e i))) f) L =
        iterBasisList e (Function.update a i (a i + 1)) f L
  | [], _, hi => nomatch hi
  | j :: L, hnd, hi => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi with rfl | hiL
    · rw [iterBasisList, iterBasisList, Function.update_self, Function.iterate_succ_apply',
        iterBasisList_fwdDiff_comm, fwdDiff_iter_comm]
      congr 2
      exact iterBasisList_congr e a _ f L fun k hk => by
        have hki : k ≠ i := fun h => hnd.1 (h ▸ hk)
        exact (Function.update_of_ne hki _ _).symm
    · have hji : j ≠ i := fun h => hnd.1 (h ▸ hiL)
      rw [iterBasisList, iterBasisList, Function.update_of_ne hji,
        iterBasisList_update_succ e a i f L hnd.2 hiL]

private theorem iterBasisList_zero_exp {p r : ℕ} (e : Fin r → ℕ)
    (f : (∀ j : Fin r, ZMod (p ^ e j)) → ZMod p) :
    ∀ L : List (Fin r), iterBasisList e (fun _ => 0) f L = f
  | [] => rfl
  | _ :: L => by rw [iterBasisList, Function.iterate_zero, id_eq, iterBasisList_zero_exp e f L]

/-- Expansion of `L.foldr (fun j acc => fwdDiff (s j) acc) f x` as a signed powerset sum. -/
private theorem foldr_fwdDiff_apply {G : Type*} [AddCommGroup G] {p k : ℕ}
    (s : Fin k → G) (f : G → ZMod p) :
    ∀ (L : List (Fin k)), L.Nodup → ∀ x : G,
      L.foldr (fun j acc => fwdDiff (s j) acc) f x =
        ∑ I ∈ L.toFinset.powerset, (-1 : ZMod p) ^ (L.length - #I) * f (x + ∑ j ∈ I, s j)
  | [], _, x => by simp
  | a :: L, hnd, x => by
    rw [List.nodup_cons] at hnd
    rw [List.foldr_cons, fwdDiff, foldr_fwdDiff_apply s f L hnd.2 (x + s a),
      foldr_fwdDiff_apply s f L hnd.2 x, List.toFinset_cons, powerset_insert]
    have haNot : a ∉ L.toFinset := List.mem_toFinset.not.mpr hnd.1
    have hdisj : _root_.Disjoint L.toFinset.powerset (L.toFinset.powerset.image (insert a)) :=
      disjoint_left.mpr fun I hI hIimg =>
        let ⟨J, _, hJ⟩ := mem_image.mp hIimg
        haNot (mem_powerset.mp hI (hJ ▸ mem_insert_self a J))
    rw [sum_union hdisj, sum_image (fun I₁ hI₁ I₂ hI₂ heq => by
      have := congrArg (fun T => T.erase a) heq
      rwa [erase_insert fun hm => haNot (mem_powerset.mp hI₁ hm),
        erase_insert fun hm => haNot (mem_powerset.mp hI₂ hm)] at this)]
    have h1 : ∑ I ∈ L.toFinset.powerset,
        (-1 : ZMod p) ^ ((a :: L).length - #(insert a I)) * f (x + ∑ j ∈ insert a I, s j) =
        ∑ I ∈ L.toFinset.powerset, (-1 : ZMod p) ^ (L.length - #I) * f (x + s a + ∑ j ∈ I, s j) :=
      sum_congr rfl fun I hI => by
        have haI : a ∉ I := fun hm => haNot (mem_powerset.mp hI hm)
        rw [List.length_cons, card_insert_of_notMem haI, Nat.add_sub_add_right, sum_insert haI,
          add_assoc]
    have h2 : ∑ I ∈ L.toFinset.powerset,
        (-1 : ZMod p) ^ ((a :: L).length - #I) * f (x + ∑ j ∈ I, s j) =
        -(∑ I ∈ L.toFinset.powerset, (-1 : ZMod p) ^ (L.length - #I) * f (x + ∑ j ∈ I, s j)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun I hI => by
        have hIle : #I ≤ L.length :=
          (card_le_card (mem_powerset.mp hI)).trans (List.toFinset_card_le L)
        rw [show (a :: L).length - #I = (L.length - #I) + 1 by
          rw [List.length_cons]
          omega, pow_succ]
        ring
    rw [h1, h2]
    ring

private def VanishesAbove {p r : ℕ} (e : Fin r → ℕ) (d : ℕ)
    (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) : Prop :=
  ∀ a : Fin r → ℕ, d ≤ ∑ i : Fin r, a i → iterBasisList e a f (List.finRange r) = 0

private theorem vanishesAbove_fwdDiff {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ) (d : ℕ)
    (g : ∀ i : Fin r, ZMod (p ^ e i)) (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p)
    (hf : VanishesAbove e (d + 1) f) : VanishesAbove e d (fwdDiff g f) := by
  have hp : p.Prime := Fact.out
  let G := ∀ i : Fin r, ZMod (p ^ e i)
  have hstep : ∀ {g₁ g₂ : G}, VanishesAbove e d (fwdDiff g₁ f) → VanishesAbove e d (fwdDiff g₂ f) →
      VanishesAbove e d (fwdDiff (g₁ + g₂) f) := fun h1 h2 a ha => by
    rw [fwdDiff_add_step, iterBasisList_add_fn, iterBasisList_add_fn, h1 a ha, h2 a ha,
      iterBasisList_fwdDiff_comm, h2 a ha, fwdDiff_zero_fn, add_zero, add_zero]
  have hzero : VanishesAbove e d (fwdDiff (0 : G) f) := fun _ _ => by
    simp only [fwdDiff_zero_step, iterBasisList_zero_fn]
  have hbasis : ∀ (i : Fin r), VanishesAbove e d (fwdDiff (Pi.single i (1 : ZMod (p ^ e i))) f) :=
    fun i a ha => by
      rw [iterBasisList_update_succ e a i f (List.finRange r) (List.nodup_finRange r)
        (List.mem_finRange i)]
      refine hf (Function.update a i (a i + 1)) ?_
      rw [← add_sum_erase univ (Function.update a i (a i + 1)) (mem_univ i), Function.update_self,
        sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _]
      rw [← add_sum_erase univ a (mem_univ i)] at ha
      omega
  have hnsmul : ∀ (i : Fin r) (m : ℕ),
      VanishesAbove e d (fwdDiff (m • (Pi.single i (1 : ZMod (p ^ e i)) : G)) f) := fun i m => by
    induction m with
    | zero => simpa only [zero_nsmul] using hzero
    | succ m ih => exact succ_nsmul (Pi.single i (1 : ZMod (p ^ e i)) : G) m ▸ hstep ih (hbasis i)
  have hdecomp : g = ∑ i ∈ (univ : Finset (Fin r)),
      (g i).val • (Pi.single i (1 : ZMod (p ^ e i)) : G) := funext fun j => by
    have : NeZero (p ^ e j) := ⟨pow_ne_zero (e j) hp.ne_zero⟩
    rw [Finset.sum_apply, sum_eq_single j (fun i _ hij => by
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_zero])
      (fun hj => absurd (mem_univ j) hj), Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val]
  rw [hdecomp]
  suffices hsum : ∀ S : Finset (Fin r), VanishesAbove e d
      (fwdDiff (∑ i ∈ S, (g i).val • (Pi.single i (1 : ZMod (p ^ e i)) : G)) f) from hsum univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using hzero
  | insert i S hiS ih =>
    rw [sum_insert hiS]
    exact hstep (hnsmul i (g i).val) ih

/-- **Olson's Alternating Zero-Sum Congruence (1969):** in every finite abelian `p`-group
`∀ i : Fin r, ZMod (p ^ e i)`, whenever `k > ∑ i, (p ^ e i - 1)`, the alternating sum of `(-1)^#I`
over all zero-sum subsets `I ⊆ Fin k` vanishes in `ZMod p`. -/
theorem olson_pGroup_zero_sum_alt_congruence {p r k : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (hk : ∑ i : Fin r, (p ^ e i - 1) < k) (s : Fin k → ∀ i : Fin r, ZMod (p ^ e i)) :
    (∑ I ∈ univ.powerset.filter (fun I : Finset (Fin k) => ∑ j ∈ I, s j = 0),
      (-1 : ZMod p) ^ #I) = 0 := by
  have hp : p.Prime := Fact.out
  let G := ∀ i : Fin r, ZMod (p ^ e i)
  let δ₀ : G → ZMod p := fun x => if x = 0 then 1 else 0
  have hvan_top : VanishesAbove e k δ₀ := fun a ha => by
    obtain ⟨i, -, hi_lt⟩ := exists_lt_of_sum_lt (lt_of_lt_of_le hk ha)
    have hpow_pos : 1 ≤ p ^ e i := Nat.one_le_pow (e i) p hp.pos
    exact iterBasisList_eq_zero_of_mem_ge e a δ₀ (List.finRange r) i
      (List.mem_finRange i) (by omega)
  have hvan_fold : ∀ (L : List (Fin k)) (d : ℕ) (f : G → ZMod p),
      VanishesAbove e (d + L.length) f →
      VanishesAbove e d (L.foldr (fun j acc => fwdDiff (s j) acc) f) := fun L => by
    induction L with
    | nil => exact fun _ _ hf => by simpa only [List.length_nil, add_zero, List.foldr_nil] using hf
    | cons a L ih => exact fun d f hf => vanishesAbove_fwdDiff e d (s a) _ (ih (d + 1) f (by
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 L.length] using hf))
  have hfold_zero : (List.finRange k).foldr (fun j acc => fwdDiff (s j) acc) δ₀ = 0 := by
    have hvan0 := hvan_fold (List.finRange k) 0 δ₀ (by rwa [zero_add, List.length_finRange])
    simpa only [iterBasisList_zero_exp] using
      hvan0 (fun _ => 0) (by simp only [sum_const_zero, le_refl])
  have heval0 : ((List.finRange k).foldr (fun j acc => fwdDiff (s j) acc) δ₀) 0 = 0 := by
    rw [hfold_zero, Pi.zero_apply]
  rw [foldr_fwdDiff_apply s δ₀ (List.finRange k) (List.nodup_finRange k) 0, List.toFinset_finRange,
    List.length_finRange] at heval0
  have hrew :
      (∑ I ∈ (univ : Finset (Fin k)).powerset,
        (-1 : ZMod p) ^ (k - #I) * δ₀ (0 + ∑ j ∈ I, s j)) =
      (-1 : ZMod p) ^ k *
        ∑ I ∈ (univ : Finset (Fin k)).powerset.filter (fun I : Finset (Fin k) => ∑ j ∈ I, s j = 0),
          (-1 : ZMod p) ^ #I := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun I _ => ?_
    have hIle : #I ≤ k := (card_le_univ I).trans_eq (Fintype.card_fin k)
    have hpow : (-1 : ZMod p) ^ (k - #I) = (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ #I := by
      have h1 : (-1 : ZMod p) ^ (k - #I) * ((-1 : ZMod p) ^ #I * (-1 : ZMod p) ^ #I) =
          (-1 : ZMod p) ^ (k - #I) := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul #I), mul_one]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hIle] at h1
      exact h1.symm
    rw [hpow, zero_add]
    by_cases hsum : ∑ j ∈ I, s j = 0 <;> simp only [δ₀, hsum, ↓reduceIte, mul_one, mul_zero]
  rw [hrew] at heval0
  have hcancel := congrArg (fun x => (-1 : ZMod p) ^ k * x) heval0
  rwa [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k), one_mul, mul_zero]
    at hcancel

/-- **Olson's `p`-Group Davenport Upper Bound (1969):** every sequence of length
`1 + ∑ i : Fin r, (p ^ e i - 1)` in `∀ i : Fin r, ZMod (p ^ e i)` contains a nonempty zero-sum
subsequence (paired with `olson_pGroup_davenport_sharp` in `isExactDavenportConst_pGroup`). -/
theorem olson_pGroup_davenport_exists {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (s : Fin (1 + ∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i)) :
    ∃ I : Finset (Fin (1 + ∑ i : Fin r, (p ^ e i - 1))), I.Nonempty ∧ ∑ j ∈ I, s j = 0 := by
  by_contra hno
  have hcong := olson_pGroup_zero_sum_alt_congruence e (Nat.lt_add_of_pos_left Nat.one_pos) s
  rw [show (univ : Finset (Fin (1 + ∑ i : Fin r, (p ^ e i - 1)))).powerset.filter
        (fun I => ∑ j ∈ I, s j = 0) = {∅} by
      ext I
      simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_singleton]
      exact ⟨fun hsum => by_contra fun hne => hno ⟨I, Finset.ne_empty_iff_nonempty.mp hne, hsum⟩,
        fun h => h ▸ sum_empty⟩,
    sum_singleton, card_empty, pow_zero] at hcong
  exact one_ne_zero hcong

/-- Unit-exact lower bound for Olson's `p`-group Davenport constant: repeating each basis vector
`p ^ e i - 1` times yields a zero-sum-free sequence of length `∑ i, (p ^ e i - 1)`. -/
theorem olson_pGroup_davenport_sharp {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ) :
    ∃ s : Fin (∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i),
      ∀ I : Finset (Fin (∑ i : Fin r, (p ^ e i - 1))), I.Nonempty → ∑ j ∈ I, s j ≠ 0 := by
  have hp : p.Prime := Fact.out
  let Idx := Σ i : Fin r, Fin (p ^ e i - 1)
  have hcard : Fintype.card Idx = ∑ i : Fin r, (p ^ e i - 1) := by
    rw [Fintype.card_sigma]
    exact sum_congr rfl fun i _ => Fintype.card_fin _
  let eqv : Idx ≃ Fin (∑ i : Fin r, (p ^ e i - 1)) := Fintype.equivFinOfCardEq hcard
  let s : Fin (∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i) :=
    fun j => Pi.single (eqv.symm j).1 (1 : ZMod (p ^ e (eqv.symm j).1))
  refine ⟨s, fun I ⟨j₀, hj₀⟩ hsum => ?_⟩
  let i₀ : Fin r := (eqv.symm j₀).1
  let I₀ := I.filter fun j => (eqv.symm j).1 = i₀
  have hI₀_pos : 1 ≤ #I₀ := card_pos.mpr ⟨j₀, mem_filter.mpr ⟨hj₀, rfl⟩⟩
  have hI₀_le : #I₀ ≤ p ^ e i₀ - 1 := by
    have hsub : I₀ ⊆ univ.image fun b : Fin (p ^ e i₀ - 1) => eqv ⟨i₀, b⟩ := fun j hj => by
      have h1 : (eqv.symm j).1 = i₀ := (mem_filter.mp hj).2
      rcases hy : eqv.symm j with ⟨a, b⟩
      rw [hy] at h1
      dsimp only at h1
      subst h1
      exact mem_image.mpr ⟨b, mem_univ b, by rw [← hy, eqv.apply_symm_apply]⟩
    exact (card_le_card hsub).trans (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin]))
  have hcoord : (∑ j ∈ I, s j) i₀ = (#I₀ : ZMod (p ^ e i₀)) := by
    rw [Finset.sum_apply, sum_congr rfl fun j _ =>
      show s j i₀ = if (eqv.symm j).1 = i₀ then 1 else 0 by
        change (Pi.single (eqv.symm j).1 (1 : ZMod (p ^ e (eqv.symm j).1)) :
          ∀ k : Fin r, ZMod (p ^ e k)) i₀ = _
        rcases eqv.symm j with ⟨a, _⟩
        by_cases ha : a = i₀
        · subst ha
          simp only [↓reduceIte, Pi.single_eq_same]
        · simp only [ha, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm ha)], sum_boole]
  have hzero : (#I₀ : ZMod (p ^ e i₀)) = 0 := by rw [← hcoord, hsum, Pi.zero_apply]
  have hpow_pos : 1 ≤ p ^ e i₀ := Nat.one_le_pow (e i₀) p hp.pos
  have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff #I₀ _).mp hzero) (by omega)
  omega

/-- Complete exact Davenport constant characterization for every finite abelian `p`-group. -/
theorem isExactDavenportConst_pGroup {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ) :
    IsExactDavenportConst (∀ i : Fin r, ZMod (p ^ e i)) (1 + ∑ i : Fin r, (p ^ e i - 1)) := by
  refine ⟨Nat.le_add_right 1 _, olson_pGroup_davenport_exists e, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact olson_pGroup_davenport_sharp e

private theorem cyclic_davenport_fin {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ZMod n) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
  have : NeZero n := ⟨by omega⟩
  let P : Fin (n + 1) → ZMod n := fun k => ∑ j ∈ univ.filter (fun j : Fin n => j.val < k.val), s j
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt P (by
    rw [ZMod.card n, Fintype.card_fin]
    omega)
  have hex : ∀ u v : Fin (n + 1), u.val < v.val → P u = P v →
      ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, s i = 0 := fun u v huv hpuv => by
    let K : Finset (Fin n) := univ.filter fun j : Fin n => u.val ≤ j.val ∧ j.val < v.val
    refine ⟨K, ⟨⟨u.val, by
      have := v.isLt
      omega⟩, mem_filter.mpr ⟨mem_univ _, show u.val ≤ u.val ∧ u.val < v.val by omega⟩⟩, ?_⟩
    have hsub : univ.filter (fun j : Fin n => j.val < u.val) ⊆
        univ.filter (fun j : Fin n => j.val < v.val) :=
      fun j hj => mem_filter.mpr ⟨mem_univ j, lt_trans (mem_filter.mp hj).2 huv⟩
    rw [show K = (univ.filter fun j : Fin n => j.val < v.val) \
        (univ.filter fun j : Fin n => j.val < u.val) by
      ext j
      simp only [K, mem_sdiff, mem_filter, mem_univ, true_and]
      omega, sum_sdiff_eq_sub hsub]
    exact sub_eq_zero.mpr hpuv.symm
  exact (lt_or_gt_of_ne fun h => hab_ne (Fin.ext h)).elim (fun h => hex a b h hab_eq)
    (fun h => hex b a h hab_eq.symm)

private theorem olson_zmod_prime_sq_exists {p : ℕ} [Fact p.Prime]
    (s : Fin (2 * p - 1) → ZMod p × ZMod p) :
    ∃ I : Finset (Fin (2 * p - 1)), I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
  have hp1 := (Fact.out : p.Prime).one_le
  have hdim : 1 + ∑ _i : Fin 2, (p ^ (1 : ℕ) - 1) = 2 * p - 1 := by
    rw [Fin.sum_univ_two, pow_one]
    omega
  let toP1 : ZMod p →+* ZMod (p ^ (1 : ℕ)) := ZMod.castHom (by rw [pow_one]) (ZMod (p ^ (1 : ℕ)))
  let fromP1 : ZMod (p ^ (1 : ℕ)) →+* ZMod p := ZMod.castHom (by rw [pow_one]) (ZMod p)
  have hfrom_to : ∀ x : ZMod p, fromP1 (toP1 x) = x := fun x => by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  let e : Fin (1 + ∑ _i : Fin 2, (p ^ (1 : ℕ) - 1)) ≃ Fin (2 * p - 1) := finCongr hdim
  obtain ⟨J, hJne, hJsum⟩ := olson_pGroup_davenport_exists (p := p) (r := 2) (fun _ => 1)
    fun j i => if i = 0 then toP1 (s (e j)).1 else toP1 (s (e j)).2
  have hcoord : ∀ (f : ZMod p × ZMod p → ZMod p),
      (∑ j ∈ J, toP1 (f (s (e j)))) = 0 → ∑ i ∈ J.map e.toEmbedding, f (s i) = 0 := fun f h => by
    rw [← map_sum] at h
    have h0 := congrArg fromP1 h
    rw [hfrom_to, map_zero] at h0
    simpa only [sum_map, Equiv.coe_toEmbedding] using h0
  refine ⟨J.map e.toEmbedding, hJne.map, ?_⟩
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hcoord Prod.fst (by simpa [Finset.sum_apply] using congrFun hJsum 0),
    hcoord Prod.snd (by simpa [Finset.sum_apply] using congrFun hJsum 1)⟩

private theorem olson_rankTwo_davenport_finset {m : ℕ} (hm : 1 ≤ m) :
    ∀ {n : ℕ}, 1 ≤ n → m ∣ n → ∀ (α : Type u) (S : Finset α),
      m + n - 1 ≤ #S → ∀ s : α → ZMod m × ZMod n,
        ∃ I ⊆ S, I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hn hdvd α S hS s
    classical
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨I, hIsub, hIpos, hIsum⟩ :=
        lift_fin_subsequence (P := fun c v => 0 < c ∧ v = 0) (by omega : n ≤ #S)
          (fun i => (s i).2) fun t =>
            let ⟨J, hJne, hJsum⟩ := cyclic_davenport_fin hn t
            ⟨J, card_pos.mpr hJne, hJsum⟩
      refine ⟨I, hIsub, card_pos.mp hIpos, ?_⟩
      rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero]
      exact ⟨Subsingleton.elim _ _, hIsum⟩
    · obtain ⟨p, hp, ⟨m', rfl⟩⟩ := Nat.exists_prime_and_dvd hm1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, hq⟩ := hdvd
      have hm'1 : 1 ≤ m' := Nat.pos_of_mul_pos_left (by omega : 0 < p * m')
      let n' := m' * q
      have hn_eq : n = p * n' := by rw [hq, mul_assoc]
      subst hn_eq
      have hn'1 : 1 ≤ n' := Nat.pos_of_mul_pos_left (by omega : 0 < p * n')
      have hp1 := hp.one_le
      let π₁ : ZMod (p * m') →+* ZMod p := ZMod.castHom (dvd_mul_right p m') (ZMod p)
      let π₂ : ZMod (p * n') →+* ZMod p := ZMod.castHom (dvd_mul_right p n') (ZMod p)
      let s_p : α → ZMod p × ZMod p := fun i => (π₁ (s i).1, π₂ (s i).2)
      have hsub_pm : (m' + n' - 2) * p = p * m' + p * n' - 2 * p := by
        rw [Nat.sub_mul]
        ring_nf
      have hge2p : 2 * p ≤ p * m' + p * n' := by nlinarith
      obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
        (fun I => I.Nonempty ∧ #I ≤ p ∧ ∑ i ∈ I, s_p i = 0) p
        (fun _ hI => hI.1) (fun _ hI => hI.2.1) S (m' + n' - 2) (3 * p - 2)
        (fun R _ hR => by
          obtain ⟨I, hIsub, hIpos, hIle, hIsum⟩ :=
            lift_fin_subsequence (P := fun c v => 0 < c ∧ c ≤ p ∧ v = 0) hR s_p fun t =>
              let ⟨J, hJne, hJle, hJsum⟩ := short_zero_sum_zmod_prod hp1 t
              ⟨J, card_pos.mpr hJne, hJle, hJsum⟩
          exact ⟨I, hIsub, card_pos.mp hIpos, hIle, hIsum⟩)
        (by omega)
      have hbi_le : #(𝒜.biUnion id) ≤ (m' + n' - 2) * p :=
        card_biUnion_le.trans <| (sum_le_sum fun I hI => (h𝒜 I hI).2.2.1).trans_eq <| by
          rw [sum_const, smul_eq_mul, h𝒜card]
      have hrem_card : 2 * p - 1 ≤ #(S \ 𝒜.biUnion id) := by
        have := le_card_sdiff (𝒜.biUnion id) S
        omega
      obtain ⟨Ilast, hIlast_sub, hIlast_pos, hIlast_sum⟩ :=
        lift_fin_subsequence (P := fun c v => 0 < c ∧ v = 0) hrem_card s_p fun t =>
          let ⟨J, hJne, hJsum⟩ := olson_zmod_prime_sq_exists t
          ⟨J, card_pos.mpr hJne, hJsum⟩
      have hIlast_disj : ∀ I ∈ 𝒜, _root_.Disjoint Ilast I := fun I hI =>
        sdiff_disjoint.mono hIlast_sub (subset_biUnion_of_mem id hI)
      let 𝒜' := insert Ilast 𝒜
      have h𝒜'card : #𝒜' = m' + n' - 1 := by
        rw [card_insert_of_notMem
          (notMem_of_disjoint_nonempty (card_pos.mp hIlast_pos) hIlast_disj), h𝒜card]
        omega
      have h𝒜'prop : ∀ I ∈ 𝒜', I ⊆ S ∧ I.Nonempty ∧ ∑ i ∈ I, s_p i = 0 := fun I hI =>
        (mem_insert.mp hI).elim
          (fun h => h ▸ ⟨hIlast_sub.trans sdiff_subset, card_pos.mp hIlast_pos, hIlast_sum⟩)
          fun h => ⟨(h𝒜 I h).1, (h𝒜 I h).2.1, (h𝒜 I h).2.2.2⟩
      obtain ⟨ℬ, hℬsub, ⟨I₀, hI₀⟩, hℬsum⟩ :=
        ih m' (lt_mul_of_one_lt_left (by omega) hp.one_lt) hm'1 hn'1 (dvd_mul_right m' q)
          (Finset α) 𝒜' (by rw [h𝒜'card]) fun I =>
            ((((∑ i ∈ I, (s i).1.val) / p : ℕ) : ZMod m'),
             (((∑ i ∈ I, (s i).2.val) / p : ℕ) : ZMod n'))
      obtain ⟨x₀, hx₀⟩ := (h𝒜'prop I₀ (hℬsub hI₀)).2.1
      exact ⟨ℬ.biUnion id, biUnion_subset.mpr fun I hI => (h𝒜'prop I (hℬsub hI)).1,
        ⟨x₀, mem_biUnion.mpr ⟨I₀, hI₀, hx₀⟩⟩,
        zmod_prod_sum_biUnion_eq_zero hp1 hm'1 hn'1 ℬ
          ((pairwise_disjoint_insert h𝒜disj hIlast_disj).mono hℬsub) s
          (fun I hI => (h𝒜'prop I (hℬsub hI)).2.2) hℬsum⟩

/-- **Olson's Rank-`2` Davenport Upper Bound (1969):** whenever `1 ≤ m`, `1 ≤ n`, and `m ∣ n`,
every sequence of length `m + n - 1` in `ZMod m × ZMod n` contains a nonempty zero-sum subsequence
(paired with `olson_rankTwo_davenport_sharp` in `isExactDavenportConst_zmod_prod`). -/
theorem olson_rankTwo_davenport_exists {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n)
    (s : Fin (m + n - 1) → ZMod m × ZMod n) :
    ∃ I : Finset (Fin (m + n - 1)), I.Nonempty ∧ ∑ i ∈ I, s i = 0 :=
  let ⟨I, _, hI⟩ := olson_rankTwo_davenport_finset hm hn hdvd (Fin (m + n - 1)) univ
    (by simp only [card_univ, Fintype.card_fin, le_refl]) s
  ⟨I, hI⟩

/-- Unit-exact `(m + n - 2)` zero-sum-free witness in `ZMod m × ZMod n`: `(1, 0)^{m-1}` and
`(0, 1)^{n-1}`. -/
theorem olson_rankTwo_davenport_sharp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ s : Fin (m + n - 2) → ZMod m × ZMod n,
      ∀ I : Finset (Fin (m + n - 2)), I.Nonempty → ∑ i ∈ I, s i ≠ 0 := by
  let s : Fin (m + n - 2) → ZMod m × ZMod n := fun i => if i.val < m - 1 then (1, 0) else (0, 1)
  refine ⟨s, fun I hIne hsum => ?_⟩
  let I₁ := I.filter fun i => i.val < m - 1
  let I₂ := I.filter fun i => m - 1 ≤ i.val
  have hc₁ : #I₁ ≤ m - 1 :=
    (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq
      (Fin.card_filter_val_lt_of_le (by omega))
  have hc₂ : #I₂ ≤ n - 1 :=
    ((card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq
      (Cslib.ForMathlib.Fin.card_filter_le_val _)).trans (by omega)
  have hpart : #I₁ + #I₂ = #I := by
    have h := card_filter_add_card_filter_not (s := I) (fun i => i.val < m - 1)
    rwa [show (I.filter fun i => ¬ i.val < m - 1) = I₂ by
      ext i
      simp only [I₂, mem_filter, not_lt]] at h
  have hIpos : 1 ≤ #I := card_pos.mpr hIne
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hsum
  have hfst : ∑ i ∈ I, (s i).1 = (#I₁ : ZMod m) := by
    rw [sum_congr rfl fun i _ => show (s i).1 = if i.val < m - 1 then 1 else 0 by
      simp only [s]
      split_ifs <;> rfl, sum_boole]
  have hsnd : ∑ i ∈ I, (s i).2 = (#I₂ : ZMod n) := by
    rw [sum_congr rfl fun i _ => show (s i).2 = if m - 1 ≤ i.val then 1 else 0 by
      simp only [s]
      split_ifs <;> first | rfl | omega, sum_boole]
  rw [hfst, hsnd, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hsum
  have := Nat.eq_zero_of_dvd_of_lt hsum.1 (by omega)
  have := Nat.eq_zero_of_dvd_of_lt hsum.2 (by omega)
  omega

/-- Complete exact Davenport constant characterization for every rank-`2` finite abelian group
`ZMod m × ZMod n` with `1 ≤ m`, `1 ≤ n`, and `m ∣ n`. -/
theorem isExactDavenportConst_zmod_prod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n) :
    IsExactDavenportConst (ZMod m × ZMod n) (m + n - 1) := by
  refine ⟨by omega, olson_rankTwo_davenport_exists hm hn hdvd, ?_⟩
  rw [show m + n - 1 - 1 = m + n - 2 by omega]
  exact olson_rankTwo_davenport_sharp hm hn

end Cslib.Combinatorics.Additive
