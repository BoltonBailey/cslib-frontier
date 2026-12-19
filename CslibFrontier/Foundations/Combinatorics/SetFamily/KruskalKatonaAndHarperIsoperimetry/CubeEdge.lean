/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.Card

/-!
# Harper–Lindsey–Bernstein–Hart Discrete Hypercube Edge Isoperimetry

Strictly zero-`Real`, zero-`Complex`, zero-`ℚ`, and completely computable development of hypercube
edge isoperimetry on `Fin n → Bool`:

* `cubeEdge_handshake_and_binaryCubeSeg`: exact handshake identity and popcount-sum formula for
  `binaryCubeSeg n m`.
* `harper_cube_edge_isoperimetry`: Harper (1964) – Lindsey (1964) – Bernstein (1967) – Hart (1976)
  optimality of binary initial segments for internal edges and edge boundary.
* `harper_subcube_edgeBoundary_bound`: sharp `k`-subcube edge-boundary bound with strict gap for
  `0 < S.card < 2 ^ k` and exact attainment on `binaryCubeSeg n (2 ^ k)`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.KruskalKatonaAndHarper

open scoped BigOperators

/-- Flip coordinate `i` of a Boolean cube vertex `x : Fin n → Bool`. -/
@[expose] def flipCubeBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i !(x i)

/-- Number of undirected hypercube edges with both endpoints inside `S`. -/
@[expose] def cubeInternalEdges {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  ∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = false ∧ flipCubeBit x i ∈ S).card

/-- Hypercube edge boundary `|∂_e S|`: number of edges leaving `S`. -/
@[expose] def cubeEdgeBoundary {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  ∑ x ∈ S, (Finset.univ.filter fun i : Fin n => flipCubeBit x i ∉ S).card

/-- Computable binary-bit count (popcount) of a natural number `i`. -/
@[expose] def natPopcount (i : ℕ) : ℕ :=
  ((Finset.range i).filter fun b => i.testBit b).card

/-- Standard binary initial segment of the first `m` vertices of `Fin n → Bool`. -/
@[expose] def binaryCubeSeg (n m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => (∑ i : Fin n, if x i then 2 ^ i.val else 0) < m

@[local simp]
private theorem flipCubeBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCubeBit x i i = !(x i) := by
  unfold flipCubeBit
  exact Function.update_self i (!(x i)) x

@[local simp]
private theorem flipCubeBit_of_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : j ≠ i) :
    flipCubeBit x i j = x j := by
  unfold flipCubeBit
  exact Function.update_of_ne hij (!(x i)) x

@[local simp]
private theorem flipCubeBit_involutive {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCubeBit (flipCubeBit x i) i = x := funext fun j => by
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

private theorem natPopcount_eq_filter_range {i N : ℕ} (h : i ≤ N) :
    natPopcount i = ((Finset.range N).filter fun b => i.testBit b).card := by
  unfold natPopcount
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hb, htb⟩ => ⟨lt_of_lt_of_le hb h, htb⟩,
    fun ⟨_, htb⟩ => ⟨by_contra fun hge => ?_, htb⟩⟩
  have hfalse : i.testBit b = false :=
    Nat.testBit_lt_two_pow (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  rw [hfalse] at htb
  exact Bool.false_ne_true htb

private theorem natPopcount_two_mul_add (i : ℕ) {r : ℕ} (hr : r < 2) :
    natPopcount (2 * i + r) = natPopcount i + r := by
  rw [natPopcount_eq_filter_range (N := 2 * i + 1) (by omega),
    natPopcount_eq_filter_range (N := 2 * i) (by omega)]
  set S := (Finset.range (2 * i)).filter fun b => i.testBit b
  have hdiv : (2 * i + r) / 2 = i := by omega
  have hsucc : ∀ b, b + 1 ∈ (Finset.range (2 * i + 1)).filter (fun k => (2 * i + r).testBit k) ↔
      b + 1 ∈ S.image (· + 1) := fun b => by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, S, Nat.testBit_succ, hdiv]
    exact ⟨fun ⟨hb, htb⟩ => ⟨b, ⟨by omega, htb⟩, rfl⟩,
      fun ⟨c, ⟨hc, htc⟩, hEq⟩ => ⟨by omega, (by omega : c = b) ▸ htc⟩⟩
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · have hset : (Finset.range (2 * i + 1)).filter (fun k => (2 * i + 0).testBit k) =
        S.image (· + 1) := by
      ext b
      cases b with
      | zero => simp [Nat.testBit_zero]
      | succ b' => exact hsucc b'
    rw [hset, Finset.card_image_of_injective _ Nat.succ_injective, add_zero]
  · have hset : (Finset.range (2 * i + 1)).filter (fun k => (2 * i + 1).testBit k) =
        insert 0 (S.image (· + 1)) := by
      ext b
      cases b with
      | zero => simp [Nat.testBit_zero]
      | succ b' => simp [Finset.mem_insert, hsucc b']
    rw [hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Nat.succ_injective]

private def popSum (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, natPopcount i

private theorem popSum_two_mul (k : ℕ) : popSum (2 * k) = 2 * popSum k + k := by
  induction k with
  | zero => simp [popSum]
  | succ k ih =>
    have h0 := natPopcount_two_mul_add k (r := 0) (by decide)
    have h1 := natPopcount_two_mul_add k (r := 1) (by decide)
    rw [add_zero] at h0
    simp only [popSum] at ih ⊢
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, h0, h1]
    omega

private theorem popSum_two_mul_add_one (k : ℕ) :
    popSum (2 * k + 1) = popSum k + popSum (k + 1) + k := by
  have h1 : popSum (2 * k + 1) = popSum (2 * k) + natPopcount (2 * k + 0) :=
    Finset.sum_range_succ _ _
  have h2 : popSum (k + 1) = popSum k + natPopcount k := Finset.sum_range_succ _ _
  rw [h1, popSum_two_mul, natPopcount_two_mul_add k (by decide)]
  omega

private theorem popSum_add_le : ∀ s a b : ℕ, a + b = s → b ≤ a →
    popSum a + popSum b + b ≤ popSum (a + b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab hba
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · simp [popSum]
    · rcases Nat.even_or_odd' a with ⟨p, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨q, rfl | rfl⟩
      · have := ih (p + q) (by omega) p q rfl (by omega)
        rw [show 2 * p + 2 * q = 2 * (p + q) by omega, popSum_two_mul, popSum_two_mul,
          popSum_two_mul]
        omega
      · have := ih (p + q) (by omega) p q rfl (by omega)
        have h2 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
        rw [show p + (q + 1) = (p + q) + 1 by omega] at h2
        rw [show 2 * p + (2 * q + 1) = 2 * (p + q) + 1 by omega, popSum_two_mul,
          popSum_two_mul_add_one, popSum_two_mul_add_one]
        omega
      · have := ih (p + q) (by omega) p q rfl (by omega)
        have h2 := ih (p + 1 + q) (by omega) (p + 1) q rfl (by omega)
        rw [show p + 1 + q = (p + q) + 1 by omega] at h2
        rw [show (2 * p + 1) + 2 * q = 2 * (p + q) + 1 by omega, popSum_two_mul_add_one,
          popSum_two_mul, popSum_two_mul_add_one]
        omega
      · rcases (by omega : q ≤ p).eq_or_lt with rfl | hqp
        · rw [show (2 * q + 1) + (2 * q + 1) = 2 * (2 * q + 1) by omega, popSum_two_mul]
          omega
        · have h1 := ih (p + 1 + q) (by omega) (p + 1) q rfl (by omega)
          have h2 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
          rw [show p + 1 + q = p + q + 1 by omega] at h1
          rw [show p + (q + 1) = p + q + 1 by omega] at h2
          rw [show (2 * p + 1) + (2 * q + 1) = 2 * (p + q + 1) by omega, popSum_two_mul_add_one,
            popSum_two_mul_add_one, popSum_two_mul]
          omega

private def cubeCode {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

private theorem cubeCode_lt_two_pow {n : ℕ} (x : Fin n → Bool) : cubeCode x < 2 ^ n := by
  have hsum_lt : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  calc cubeCode x
      ≤ ∑ i : Fin n, 2 ^ i.val := Finset.sum_le_sum fun i _ => by cases x i <;> simp
    _ = ∑ j ∈ Finset.range n, 2 ^ j := Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) n
    _ < 2 ^ n := hsum_lt n

private theorem cubeCode_injective (n : ℕ) : Function.Injective (@cubeCode n) := fun x y h => by
  have hsum : ∀ z : Fin n → Bool,
      ∑ k ∈ (Finset.univ.filter fun i : Fin n => z i = true).image Fin.val, 2 ^ k =
        cubeCode z := fun z => by
    rw [Finset.sum_image (fun _ _ _ _ he => Fin.ext he), cubeCode, ← Finset.sum_filter]
  have h1 : (Finset.univ.filter fun i : Fin n => x i = true).image Fin.val =
      (Finset.univ.filter fun i : Fin n => y i = true).image Fin.val := by
    apply Finset.geomSum_injective (n := 2) le_rfl
    dsimp only
    rw [hsum x, hsum y, h]
  funext i
  have hmem := Finset.ext_iff.mp h1 i.val
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact Bool.eq_iff_iff.mpr
    ⟨fun hx => by
      obtain ⟨_, hj, hji⟩ := hmem.mp ⟨i, hx, rfl⟩
      exact Fin.ext hji ▸ hj,
     fun hy => by
      obtain ⟨_, hj, hji⟩ := hmem.mpr ⟨i, hy, rfl⟩
      exact Fin.ext hji ▸ hj⟩

private theorem cubeCode_equiv (n : ℕ) :
    ∃ e : (Fin n → Bool) ≃ Fin (2 ^ n), ∀ x, (e x).val = cubeCode x :=
  ⟨Equiv.ofBijective (fun x => ⟨cubeCode x, cubeCode_lt_two_pow x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => cubeCode_injective n (congrArg Fin.val h), by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]⟩),
    fun _ => rfl⟩

private theorem natPopcount_cubeCode {n : ℕ} (x : Fin n → Bool) :
    natPopcount (cubeCode x) = (Finset.univ.filter fun i : Fin n => x i = true).card := by
  induction n with
  | zero => simp [cubeCode, natPopcount]
  | succ n ih =>
    let x' : Fin n → Bool := fun i => x i.succ
    have hcode : cubeCode x = 2 * cubeCode x' + (if x 0 then 1 else 0) := by
      unfold cubeCode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => show (if x i.succ then 2 * 2 ^ i.val else 0) =
          2 * (if x' i then 2 ^ i.val else 0) by dsimp [x']; split_ifs <;> simp, add_comm]
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => x i = true).card =
        (Finset.univ.filter fun i : Fin n => x' i = true).card + (if x 0 then 1 else 0) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fin.sum_univ_succ, add_comm]
    rw [hcode, hcard, ← ih x']
    cases x 0
    · simpa using natPopcount_two_mul_add (cubeCode x') (r := 0) (by decide)
    · simpa using natPopcount_two_mul_add (cubeCode x') (r := 1) (by decide)

private theorem cubeInternalEdges_eq_true_dir {n : ℕ} (S : Finset (Fin n → Bool)) :
    cubeInternalEdges S =
      ∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S).card := by
  have hprod : ∀ b : Bool,
      (∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = b ∧ flipCubeBit x i ∈ S).card) =
        ((S ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p => p.fst p.snd = b ∧ flipCubeBit p.fst p.snd ∈ S).card := fun b => by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [cubeInternalEdges, hprod false, hprod true]
  refine Finset.card_bij (fun p _ => (flipCubeBit p.fst p.snd, p.snd))
    (fun ⟨x, i⟩ hp => by
      obtain ⟨hmem, hxf, hfl⟩ := Finset.mem_filter.mp hp
      change x i = false at hxf
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfl, Finset.mem_univ i⟩,
        by simp [hxf], by simpa using (Finset.mem_product.mp hmem).left⟩)
    (fun ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ hEq => by
      obtain ⟨hx, rfl⟩ := Prod.mk.inj hEq
      exact Prod.ext (by simpa using congrArg (flipCubeBit · i₁) hx) rfl)
    (fun ⟨y, i⟩ hp => by
      obtain ⟨hmem, hyt, hfl⟩ := Finset.mem_filter.mp hp
      change y i = true at hyt
      exact ⟨(flipCubeBit y i, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hfl, Finset.mem_univ i⟩,
          by simp [hyt], by simpa using (Finset.mem_product.mp hmem).left⟩,
        Prod.ext (flipCubeBit_involutive y i) rfl⟩)

private theorem cubeCode_flipCubeBit_true {n : ℕ} {y : Fin n → Bool} {i : Fin n}
    (hyi : y i = true) :
    cubeCode (flipCubeBit y i) + 2 ^ i.val = cubeCode y := by
  unfold cubeCode
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if flipCubeBit y i j then 2 ^ j.val else 0) =
      ∑ j ∈ Finset.univ.erase i, (if y j then 2 ^ j.val else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [flipCubeBit_of_ne y (Finset.ne_of_mem_erase hj)]
  simp [hyi, hrest, add_comm]

/-- Hypercube handshake identity, cardinality of `binaryCubeSeg n m`, and exact popcount-sum
formula for internal edges of `binaryCubeSeg n m`. -/
theorem cubeEdge_handshake_and_binaryCubeSeg (n : ℕ) (S : Finset (Fin n → Bool)) :
    2 * cubeInternalEdges S + cubeEdgeBoundary S = n * S.card ∧
      ∀ m : ℕ, m ≤ 2 ^ n →
        (binaryCubeSeg n m).card = m ∧
          cubeInternalEdges (binaryCubeSeg n m) = ∑ i ∈ Finset.range m, natPopcount i := by
  constructor
  · have h2 : 2 * cubeInternalEdges S =
        (∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S).card) +
        (∑ x ∈ S, (Finset.univ.filter fun i : Fin n =>
          x i = false ∧ flipCubeBit x i ∈ S).card) := by
      rw [two_mul, ← cubeInternalEdges_eq_true_dir S, cubeInternalEdges]
    rw [h2, cubeEdgeBoundary, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ S,
        (Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S).card +
        ((Finset.univ.filter fun i : Fin n => x i = false ∧ flipCubeBit x i ∈ S).card +
         (Finset.univ.filter fun i : Fin n => flipCubeBit x i ∉ S).card) = n := fun x _ => by
      let T := Finset.univ.filter fun i : Fin n => flipCubeBit x i ∈ S
      have ht : (Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S) =
          T.filter fun i => x i = true := by
        ext i
        simp [T, and_comm]
      have hf : (Finset.univ.filter fun i : Fin n => x i = false ∧ flipCubeBit x i ∈ S) =
          T.filter fun i => ¬ x i = true := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        cases x i <;> simp
      rw [← add_assoc, ht, hf, Finset.card_filter_add_card_filter_not,
        Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro m hm
    obtain ⟨e, he⟩ := cubeCode_equiv n
    have hsurj : ∀ i ∈ Finset.range m,
        ∃ x, ∃ (_ : x ∈ binaryCubeSeg n m), cubeCode x = i := fun i hi => by
      have him := Finset.mem_range.mp hi
      have hcode : cubeCode (e.symm ⟨i, lt_of_lt_of_le him hm⟩) = i := by
        rw [← he, e.apply_symm_apply]
      exact ⟨e.symm ⟨i, lt_of_lt_of_le him hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_eq_of_lt hcode him⟩, hcode⟩
    have hcard : (binaryCubeSeg n m).card = m :=
      (Finset.card_bij (fun x _ => cubeCode x)
        (fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).right)
        (fun _ _ _ _ h => cubeCode_injective n h) hsurj).trans (Finset.card_range m)
    refine ⟨hcard, ?_⟩
    rw [cubeInternalEdges_eq_true_dir]
    have hterm : ∀ y ∈ binaryCubeSeg n m,
        (Finset.univ.filter fun i : Fin n => y i = true ∧
          flipCubeBit y i ∈ binaryCubeSeg n m).card = natPopcount (cubeCode y) := fun y hy => by
      rw [natPopcount_cubeCode y]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hyi
      have hym : cubeCode y < m := (Finset.mem_filter.mp hy).right
      have hsub := cubeCode_flipCubeBit_true hyi
      have hpos : 0 < 2 ^ i.val := Nat.two_pow_pos _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change cubeCode (flipCubeBit y i) < m
      omega
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_bij (fun y _ => cubeCode y)
      (fun _ hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).right)
      (fun _ _ _ _ h => cubeCode_injective n h) hsurj (fun _ _ => rfl)

private theorem flipCubeBit_snoc_castSucc {n : ℕ} (x : Fin n → Bool) (b : Bool) (i : Fin n) :
    flipCubeBit (Fin.snoc x b) i.castSucc = Fin.snoc (flipCubeBit x i) b := funext fun j => by
  refine Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne.symm]) (fun k => ?_) j
  by_cases hki : k = i
  · subst hki
    simp
  · simp [hki]

private theorem flipCubeBit_snoc_last {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    flipCubeBit (Fin.snoc x b) (Fin.last n) = Fin.snoc x (!b) := funext fun j =>
  Fin.lastCases (by simp) (fun i => by simp [(Fin.castSucc_lt_last i).ne]) j

private theorem sum_slice_snoc {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → ℕ) :
    ∑ y ∈ S.filter (fun y => y (Fin.last n) = b), f y =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => Fin.snoc x b ∈ S), f (Fin.snoc x b) := by
  symm
  refine Finset.sum_bij (fun x _ => Fin.snoc x b)
    (fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).right, Fin.snoc_last (α := fun _ => Bool) b x⟩)
    (fun _ _ _ _ h => funext fun i => by simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc)
    (fun y hy => ?_) (fun _ _ => rfl)
  obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hy
  have hy_eq : Fin.snoc (Fin.init y) b = y := hyl ▸ Fin.snoc_init_self y
  exact ⟨Fin.init y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq.symm ▸ hyS⟩, hy_eq⟩

private theorem cubeInternalEdges_le_popSum : ∀ n : ℕ, ∀ S : Finset (Fin n → Bool),
    cubeInternalEdges S ≤ popSum S.card := fun n => by
  induction n with
  | zero =>
    intro S
    simp [cubeInternalEdges, popSum]
  | succ n ih =>
    intro S
    let S₀ : Finset (Fin n → Bool) := Finset.univ.filter fun x => Fin.snoc x false ∈ S
    let S₁ : Finset (Fin n → Bool) := Finset.univ.filter fun x => Fin.snoc x true ∈ S
    have hneg : (S.filter fun y => ¬ y (Fin.last n) = false) =
        S.filter fun y => y (Fin.last n) = true := by
      ext y
      simp only [Finset.mem_filter]
      cases y (Fin.last n) <;> simp
    have hcard_split : S.card = S₀.card + S₁.card := by
      have h0 := sum_slice_snoc S false (fun _ => 1)
      have h1 := sum_slice_snoc S true (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h0 h1
      rw [← h0, ← h1, ← hneg, Finset.card_filter_add_card_filter_not]
    have hedge_split : cubeInternalEdges S =
        cubeInternalEdges S₀ + cubeInternalEdges S₁ + (S₀ ∩ S₁).card := by
      unfold cubeInternalEdges
      have hsplit_inner : ∀ y : Fin (n + 1) → Bool,
          (Finset.univ.filter fun i : Fin (n + 1) => y i = false ∧ flipCubeBit y i ∈ S).card =
          (Finset.univ.filter fun i : Fin n =>
            y i.castSucc = false ∧ flipCubeBit y i.castSucc ∈ S).card +
          (if y (Fin.last n) = false ∧ flipCubeBit y (Fin.last n) ∈ S then 1 else 0) := fun y => by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc,
          Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [hsplit_inner, Finset.sum_add_distrib]
      have hcross : (∑ y ∈ S,
            if y (Fin.last n) = false ∧ flipCubeBit y (Fin.last n) ∈ S then 1 else 0) =
          (S₀ ∩ S₁).card := by
        rw [← Finset.sum_filter, ← Finset.filter_filter, Finset.filter_comm,
          sum_slice_snoc (S.filter _) false, Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp [S₀, S₁, flipCubeBit_snoc_last]
      have hhor : (∑ y ∈ S, (Finset.univ.filter fun i : Fin n =>
            y i.castSucc = false ∧ flipCubeBit y i.castSucc ∈ S).card) =
          (∑ x ∈ S₀, (Finset.univ.filter fun i : Fin n =>
            x i = false ∧ flipCubeBit x i ∈ S₀).card) +
          (∑ x ∈ S₁, (Finset.univ.filter fun i : Fin n =>
            x i = false ∧ flipCubeBit x i ∈ S₁).card) := by
        rw [← Finset.sum_filter_add_sum_filter_not S
          (fun y : Fin (n + 1) → Bool => y (Fin.last n) = false), hneg,
          sum_slice_snoc S false, sum_slice_snoc S true]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ => by
          congr 1
          ext i
          simp [S₀, S₁, flipCubeBit_snoc_castSucc]
      rw [hcross, hhor]
    have h0 := ih S₀
    have h1 := ih S₁
    have hinter0 : (S₀ ∩ S₁).card ≤ S₀.card := Finset.card_le_card Finset.inter_subset_left
    have hinter1 : (S₀ ∩ S₁).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_right
    rw [hedge_split, hcard_split]
    rcases le_total S₁.card S₀.card with hle | hle
    · have := popSum_add_le (S₀.card + S₁.card) S₀.card S₁.card rfl hle
      omega
    · have hsub := popSum_add_le (S₁.card + S₀.card) S₁.card S₀.card rfl hle
      rw [add_comm S₁.card S₀.card] at hsub
      omega

/-- **Harper–Lindsey–Bernstein–Hart hypercube edge isoperimetric theorem.** -/
theorem harper_cube_edge_isoperimetry {n : ℕ} (S : Finset (Fin n → Bool)) :
    cubeInternalEdges S ≤ cubeInternalEdges (binaryCubeSeg n S.card) ∧
      cubeInternalEdges (binaryCubeSeg n S.card) = ∑ i ∈ Finset.range S.card, natPopcount i ∧
      cubeEdgeBoundary (binaryCubeSeg n S.card) ≤ cubeEdgeBoundary S := by
  have hSle : S.card ≤ 2 ^ n :=
    calc S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ S
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨hhandS, hbin⟩ := cubeEdge_handshake_and_binaryCubeSeg n S
  obtain ⟨hcardB, hedgeB⟩ := hbin S.card hSle
  have hhandB := (cubeEdge_handshake_and_binaryCubeSeg n (binaryCubeSeg n S.card)).left
  rw [hcardB] at hhandB
  have hle : cubeInternalEdges S ≤ cubeInternalEdges (binaryCubeSeg n S.card) :=
    hedgeB.symm ▸ cubeInternalEdges_le_popSum n S
  exact ⟨hle, hedgeB, by omega⟩

private theorem two_mul_popSum_subcube_bound (k : ℕ) :
    (∀ m : ℕ, m ≤ 2 ^ k → 2 * popSum m ≤ k * m) ∧
      (∀ m : ℕ, 0 < m → m < 2 ^ k → 2 * popSum m < k * m) ∧
      2 * popSum (2 ^ k) = k * 2 ^ k := by
  induction k with
  | zero =>
    refine ⟨fun m hm => ?_, fun _ _ _ => by omega, by simp [popSum, natPopcount]⟩
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [popSum, natPopcount]
  | succ k ih =>
    obtain ⟨ih_le, ih_lt, ih_eq⟩ := ih
    have hodd_lt : ∀ q : ℕ, q + 1 ≤ 2 ^ k → 2 * popSum (2 * q + 1) < (k + 1) * (2 * q + 1) := by
      intro q hq
      have h1 := ih_le q (by omega)
      have h2 := ih_le (q + 1) hq
      rw [popSum_two_mul_add_one]
      grind
    refine ⟨fun m hm => ?_, fun m hm0 hm1 => ?_, ?_⟩
    · rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · have := ih_le q (by rw [pow_succ'] at hm; omega)
        rw [popSum_two_mul]
        grind
      · exact (hodd_lt q (by rw [pow_succ'] at hm; omega)).le
    · rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · have := ih_lt q (by omega) (by rw [pow_succ'] at hm1; omega)
        rw [popSum_two_mul]
        grind
      · exact hodd_lt q (by rw [pow_succ'] at hm1; omega)
    · rw [pow_succ', popSum_two_mul]
      grind

/-- **Sharp `k`-subcube edge-boundary bound and attainment.** -/
theorem harper_subcube_edgeBoundary_bound {n k : ℕ} (hkn : k ≤ n) :
    (∀ S : Finset (Fin n → Bool), S.card ≤ 2 ^ k →
      2 * cubeInternalEdges S ≤ k * S.card ∧
        (n - k) * S.card ≤ cubeEdgeBoundary S ∧
        (0 < S.card → S.card < 2 ^ k → (n - k) * S.card < cubeEdgeBoundary S)) ∧
      (binaryCubeSeg n (2 ^ k)).card = 2 ^ k ∧
      cubeEdgeBoundary (binaryCubeSeg n (2 ^ k)) = (n - k) * 2 ^ k := by
  obtain ⟨hle_pop, hlt_pop, heq_pop⟩ := two_mul_popSum_subcube_bound k
  obtain ⟨hcardK, hedgeK⟩ :=
    (cubeEdge_handshake_and_binaryCubeSeg n ∅).right (2 ^ k) (Nat.pow_le_pow_right (by decide) hkn)
  have hhandK := (cubeEdge_handshake_and_binaryCubeSeg n (binaryCubeSeg n (2 ^ k))).left
  rw [hcardK, hedgeK] at hhandK
  have hsub_mul : ∀ m : ℕ, (n - k) * m + k * m = n * m := fun m => by
    rw [← add_mul, Nat.sub_add_cancel hkn]
  refine ⟨fun S hS => ?_, hcardK, ?_⟩
  · have hhandS := (cubeEdge_handshake_and_binaryCubeSeg n S).left
    have hpop := cubeInternalEdges_le_popSum n S
    have h2e := (Nat.mul_le_mul_left 2 hpop).trans (hle_pop S.card hS)
    have hsm := hsub_mul S.card
    refine ⟨h2e, by omega, fun hpos hlt => ?_⟩
    have h2lt := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hpop) (hlt_pop S.card hpos hlt)
    omega
  · have hsm := hsub_mul (2 ^ k)
    change 2 * popSum (2 ^ k) + cubeEdgeBoundary (binaryCubeSeg n (2 ^ k)) = n * 2 ^ k at hhandK
    omega

end Cslib.Combinatorics.KruskalKatonaAndHarper
