/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.Additive.CyclicBasis
import CslibFrontier.Foundations.Combinatorics.Additive.CyclicLabels
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Cyclic bases near the counting bound

These are original bounds. A set of `d` residues has at most `(d + k - 1).choose k` sums
of `k` terms with repetition. For fixed `k` the leading coefficient in this count is `1/k!`.

## Main results

* `Cslib.CyclicBasis.exists_basis` loses a factor of at most `16 k (⌊log₂ k⌋ + 2)` in
  the leading coefficient, for every positive order `k`.
* `Cslib.CyclicBasis.exists_triple_basis` gives the sharper leading coefficient `5/54`
  at order three.
* `Cslib.CyclicBasis.exists_symmetric_triple_basis` gives `255/4096` for inverse-closed bases.
* `Cslib.CyclicBasis.exists_even_order_symmetric_triple_basis` gives `3/49` while also
  guaranteeing even group order. Both symmetric bases exclude self-inverse elements.

The group order may be chosen for each size budget. Using the nonzero elements of the
basis as directed jumps gives a circulant network of outdegree at most `d` and diameter
at most `k`. A zero summand simply omits a jump. All statements use the sumset formulation.
-/

open scoped Pointwise

namespace Cslib.CyclicBasis

/-- If a relative loss is at most `1 / (2k)`, raising to the `k`th power loses at most
a factor of two. -/
private theorem pow_le_twice {x y k : ℕ} (hk : 0 < k) (hxy : x ≤ y)
    (hgap : 2 * ((y - x) * k) ≤ y) : y ^ k ≤ 2 * x ^ k := by
  have h := (le_abs_self _).trans (abs_pow_sub_pow_le (y : ℤ) (x : ℤ) k)
  simp only [← Nat.cast_sub hxy, Nat.abs_cast, max_eq_left (Nat.cast_le.mpr hxy),
    sub_le_iff_le_add] at h
  have hle : y ^ k ≤ (y - x) * k * y ^ (k - 1) + x ^ k := by exact_mod_cast h
  have hmul : 2 * ((y - x) * k * y ^ (k - 1)) ≤ y ^ k := by
    simpa only [mul_assoc, mul_pow_sub_one hk.ne'] using Nat.mul_le_mul_right (y ^ (k - 1)) hgap
  omega

/-- With `8k²L` initial labels and `3kL` translates for `L = ⌊log₂ k⌋ + 2`, the `k`th power
of their total count is at most `16kL` times the counting benchmark `k! m`. -/
private theorem exists_parameters (k : ℕ) (hk : 0 < k) :
    ∃ r m t : ℕ, 0 < m ∧ m ≤ r.choose (k - 1) ∧ m < 2 ^ t ∧
      (r + t) ^ k ≤ 16 * k * (Nat.log 2 k + 2) * k.factorial * m := by
  let L := Nat.log 2 k + 1
  let r := 8 * k ^ 2 * (L + 1)
  let t := 3 * (k * (L + 1))
  have hkr : k ≤ r := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_right _ (by omega)))
  refine ⟨r, r.choose (k - 1), t, Nat.choose_pos (by omega), le_rfl, ?_, ?_⟩
  · have hr : r ≤ 2 ^ (3 * (L + 1)) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two k).le 2))
        (Nat.lt_two_pow_self (n := L))).trans_eq
        (by simp only [mul_add, pow_add, pow_mul', L, Nat.succ_eq_add_one]; ring)
    refine ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hr _)).trans_lt
      (pow_mul 2 (3 * (L + 1)) (k - 1) ▸ Nat.pow_lt_pow_right one_lt_two (by
        simpa only [t, ← mul_assoc, mul_right_comm 3 k] using
          Nat.mul_lt_mul_of_pos_left (by omega : k - 1 < k) (by omega : 0 < 3 * (L + 1))))
  · have := Nat.le_mul_of_pos_right k (by omega : 0 < L + 1)
    have hgap : 2 * ((r + t - (r - k)) * k) ≤ r + t :=
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right k
        (show r + t - (r - k) ≤ 4 * (k * (L + 1)) by omega))).trans
        ((le_of_eq (by dsimp only [r]; ring)).trans (Nat.le_add_right r t))
    have hdesc : (r - k) ^ (k - 1) ≤ (k - 1).factorial * r.choose (k - 1) :=
      Nat.descFactorial_eq_factorial_mul_choose r (k - 1) ▸
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial ..)
    calc (r + t) ^ k ≤ 2 * ((r - k) ^ (k - 1) * (r - k)) :=
          (pow_le_twice hk (by omega) hgap).trans_eq (by rw [pow_sub_one_mul hk.ne'])
      _ ≤ 2 * ((k - 1).factorial * r.choose (k - 1) * r) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hdesc (Nat.sub_le ..))
      _ = _ := by
          rw [← Nat.mul_factorial_pred hk.ne']
          dsimp only [r, L]; ring

/-- Every positive order admits cyclic bases within a logarithmic times linear factor
of the leading term of the multiset count. The additive loss `C` may depend on `k` alone.
The conclusion concerns every sufficiently large budget, including budgets between
successive moduli of the construction. -/
public theorem exists_basis (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧
      (d - C) ^ k ≤ 16 * k * (Nat.log 2 k + 2) * k.factorial * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ ∀ z, z ∈ k • A := by
  obtain ⟨r, m, t, hm, hchoose, ht, hratio⟩ := exists_parameters k hk
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, ha⟩ := exists_labels (G := ZMod m) (r := r) (k := k - 1) (t := t)
    (by rwa [ZMod.card]) (by rwa [ZMod.card])
  obtain ⟨C, hC⟩ := lift_labels a (Nat.sub_add_cancel hk ▸ ha)
  exact ⟨C, fun d hd => let ⟨n, hn, hbound, hA⟩ := hC d hd
    ⟨n, hn, Nat.le_of_mul_le_mul_left
      (hbound.trans ((Nat.mul_le_mul_right n hratio).trans_eq (by ac_rfl))) hm, hA⟩⟩


private theorem triple_labels :
    ∃ a : Fin 6 → ZMod 20, ∀ z : ZMod 20, ∃ s : Finset (Fin 6),
      s.card = 3 ∧ ∑ i ∈ s, a i = z :=
  (fun (a : Fin 6 → ZMod 20) (T : Fin 20 → Finset (Fin 6))
      (h : ∀ z : ZMod 20, (T z).card = 3 ∧ ∑ i ∈ T z, a i = z) => ⟨a, fun z => ⟨T z, h z⟩⟩)
    ![0, 1, 2, 4, 7, 13]
    ![{0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {0, 1, 2}, {3, 4, 5},
      {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4},
      {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}, {0, 1, 5},
      {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}]
    (by decide +kernel)

/-- The twenty triples of six labels give all residues modulo twenty. Lifting this
cover yields a cyclic triple basis with leading coefficient `20 / 6³ = 5 / 54`. -/
public theorem exists_triple_basis :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ 5 * (d - C) ^ 3 ≤ 54 * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ ∀ z, z ∈ 3 • A := by
  obtain ⟨a, ha⟩ := triple_labels
  obtain ⟨C, hC⟩ := lift_labels a ha
  exact ⟨C, fun d hd => let ⟨n, hn, hbound, hA⟩ := hC d hd
    ⟨n, hn, by omega, hA⟩⟩

open Finset

/-- Turn a table of three signed label indices per residue into a choice of
one label in each of three distinct directions. -/
private theorem triple_cover {r m t : ℕ} (a : Fin t → Fin r × ZMod m)
    (T : ZMod m → Fin 3 → Fin t)
    (h : ∀ z, (a (T z 0)).1 ≠ (a (T z 1)).1 ∧ (a (T z 0)).1 ≠ (a (T z 2)).1 ∧
      (a (T z 1)).1 ≠ (a (T z 2)).1 ∧
      (a (T z 0)).2 + (a (T z 1)).2 + (a (T z 2)).2 = z) :
    ∀ z : ZMod m, ∃ s : Finset (Fin r), ∃ b : Fin r → ZMod m,
      s.card = 3 ∧ (∀ i ∈ s, (i, b i) ∈ univ.image a) ∧ ∑ i ∈ s, b i = z := by
  intro z
  obtain ⟨hij, hik, hjk, hs⟩ := h z
  let p := a ∘ T z
  refine ⟨{(p 0).1, (p 1).1, (p 2).1},
    fun d => if d = (p 0).1 then (p 0).2 else if d = (p 1).1 then (p 1).2 else (p 2).2,
    by simp [p, hij, hik, hjk], fun d hd => ?_,
    by simpa [p, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, add_assoc] using hs⟩
  simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hd ⊢
  rcases hd with rfl | rfl | rfl
  · exact ⟨T z 0, by simp [p]⟩
  · exact ⟨T z 1, by simp [p, hij.symm]⟩
  · exact ⟨T z 2, by simp [p, hik.symm, hjk.symm]⟩

/-- Each block holds sixteen witnesses, one hexadecimal digit per index in each
of three columns. Read from low to high within a block. The fallback cannot
certify a missing block since the directions would coincide. -/
private def readRow {t : ℕ} [NeZero t] (rows : List (Fin 3 → ℕ)) (z : ℕ) (i : Fin 3) :
    Fin t :=
  Fin.ofNat t ((rows.getD (z / 16) (fun _ => 0) i >>> (4 * (z % 16))) % 16)

private theorem signed_labels_of_table {r m t : ℕ} [NeZero t] (a : Fin t → Fin r × ZMod m)
    (rows : List (Fin 3 → ℕ))
    (h : (univ.image a).card = t ∧
      (∀ p ∈ univ.image a, (p.1, -p.2) ∈ univ.image a ∧ p.2 ≠ -p.2) ∧
      ∀ z : ZMod m, (a (readRow rows z.val 0)).1 ≠ (a (readRow rows z.val 1)).1 ∧
        (a (readRow rows z.val 0)).1 ≠ (a (readRow rows z.val 2)).1 ∧
        (a (readRow rows z.val 1)).1 ≠ (a (readRow rows z.val 2)).1 ∧
        (a (readRow rows z.val 0)).2 + (a (readRow rows z.val 1)).2 +
          (a (readRow rows z.val 2)).2 = z) :
    ∃ L : Finset (Fin r × ZMod m), L.card = t ∧ (∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2) ∧
      ∀ z : ZMod m, ∃ s : Finset (Fin r), ∃ b : Fin r → ZMod m,
        s.card = 3 ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z :=
  ⟨univ.image a, h.1, h.2.1, triple_cover a (fun z => readRow rows z.val) h.2.2⟩

private theorem signed_labels_168 :
    ∃ L : Finset (Fin 7 × ZMod 168), L.card = 14 ∧ (∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2) ∧
      ∀ z : ZMod 168, ∃ s : Finset (Fin 7), ∃ b : Fin 7 → ZMod 168,
        s.card = 3 ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z :=
  signed_labels_of_table
    ![(0, 79), (0, 89), (1, 56), (1, 112), (2, 52), (2, 116), (3, 62), (3, 106),
      (4, 49), (4, 119), (5, 27), (5, 141), (6, 45), (6, 123)]
    [![0x1710315001010230, 0x88925574b3829475, 0xcabc9bdcdbcab69b],
     ![0x2401510530230010, 0x59267248467826b2, 0xaa6cb86aa8aa4cd8],
     ![0x9230253312531231, 0xb447784b2a694956, 0xd78a8ccd6dab6ab8],
     ![0x2001230430223024, 0x47a3449865596359, 0xdcda96ad8a8ccacc],
     ![0x1130020014001041, 0x43753b23ab439765, 0x7ca84c78dc7ca89a],
     ![0x1310200730060026, 0x3a26625a5238244b, 0x6d59bd6da96b59bc],
     ![0x1230113051011500, 0x8552b65476825ab6, 0xb78bcdcb89bd6dcd],
     ![0x2431238531233025, 0x596655a842784679, 0xdd9b96cddbdd9b9c],
     ![0x1040053023024202, 0x536738474858793a, 0x79ad5bb9ab7abd7c],
     ![0x4021060100123024, 0x64438993a5396359, 0xca8dabd9cd5bbdbb],
     ![0x23101011, 0x658392a5, 0x87abdacd]]
    (by decide +kernel)

private theorem signed_labels_255 :
    ∃ L : Finset (Fin 8 × ZMod 255), L.card = 16 ∧ (∀ p ∈ L, (p.1, -p.2) ∈ L ∧ p.2 ≠ -p.2) ∧
      ∀ z : ZMod 255, ∃ s : Finset (Fin 8), ∃ b : Fin 8 → ZMod 255,
        s.card = 3 ∧ (∀ i ∈ s, (i, b i) ∈ L) ∧ ∑ i ∈ s, b i = z :=
  signed_labels_of_table
    ![(0, 33), (0, 222), (1, 43), (1, 212), (2, 118), (2, 137), (3, 114), (3, 141),
      (4, 84), (4, 171), (5, 66), (5, 189), (6, 102), (6, 153), (7, 87), (7, 168)]
    [![0x032010212032001a, 0x877a3253a766754c, 0xd98feb88debc8e9e],
     ![0x2002212132011002, 0x785d5387da754d57, 0xcf6eccd9ffc9bece],
     ![0x2203413221005413, 0x496b63985349a8d7, 0x7edda4ff667eeefb],
     ![0x0310227020540500, 0x69364c836b8c8a4c, 0x9b5fdfeadeeebcdf],
     ![0x2201702052000210, 0xb532c367c6b54534, 0xcdeae89defcd977f],
     ![0x1120205400090205, 0x32536777754a5766, 0x98fcb9a8f9bcfdb8],
     ![0x6320347040520512, 0x8ad387a3d9a7d625, 0xfef4acd6edd9fce9],
     ![0x0731754052054211, 0x3da28d9b879a8532, 0x5ec6deeddbfffbbc],
     ![0x0035403405460261, 0x3249b968b8c83bc2, 0xdaaeebabfffb7df4],
     ![0x3041341516521327, 0x437c6b8c2b692cb9, 0x8fde8ccf7cdb5efe],
     ![0x4131811154130300, 0x7764b54666672432, 0x9aceda8e9b8aee98],
     ![0x1031103403160033, 0x52454a7d872d324a, 0xe668ceefa89fbccd],
     ![0x1140540316321021, 0xd5b8d9a729da7287, 0xecdeffccbfeee4a8],
     ![0x2054010332052133, 0x6c9b85249827a785, 0xaeffc677ee5bccf6],
     ![0x3010003203032113, 0x64c546bc68244496, 0xfefa8eee8bdda7ed],
     ![0x000320202101320, 0x54a77642532b667, 0x8cddace9aafe98a]]
    (by decide +kernel)

/-- Seven pairs of labels modulo 168 give an inverse-closed basis of even group
order with coefficient `168 / 14³ = 3 / 49`. There are no self-inverse jumps,
so one can add the unique involution for an odd degree. -/
public theorem exists_even_order_symmetric_triple_basis :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ 2 ∣ n ∧ 3 * (d - C) ^ 3 ≤ 49 * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ (∀ x ∈ A, -x ∈ A ∧ x ≠ -x) ∧
        ∀ z, z ∈ 3 • A := by
  obtain ⟨L, hcard, hneg, ha⟩ := signed_labels_168
  obtain ⟨C, hC⟩ := lift_symmetric_labels L hneg ha
  exact ⟨C, fun d hd => let ⟨n, hn, hdvd, hbound, hA⟩ := hC d hd
    ⟨n, hn, dvd_trans (by decide : 2 ∣ 168) hdvd, by simp only [hcard] at hbound; omega, hA⟩⟩

/-- Eight pairs of labels modulo 255 improve the coefficient to `255 / 16³`
when the group order need not be even. -/
public theorem exists_symmetric_triple_basis :
    ∃ C : ℕ, ∀ d ≥ C, ∃ n : ℕ, 0 < n ∧ 255 * (d - C) ^ 3 ≤ 4096 * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ (∀ x ∈ A, -x ∈ A ∧ x ≠ -x) ∧
        ∀ z, z ∈ 3 • A := by
  obtain ⟨L, hcard, hneg, ha⟩ := signed_labels_255
  obtain ⟨C, hC⟩ := lift_symmetric_labels L hneg ha
  exact ⟨C, fun d hd =>
    let ⟨n, hn, _, hbound, hA⟩ := hC d hd
    ⟨n, hn, by rwa [hcard] at hbound, hA⟩⟩

end Cslib.CyclicBasis
