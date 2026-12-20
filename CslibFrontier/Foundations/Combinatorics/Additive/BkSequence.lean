/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Data.List.GetD
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Explicit finite `B_k`-sequences

A subset `B` of a commutative additive monoid is a **`B_k`-set** (or `B_k`-sequence, also called a
Sidon set at `k = 2`) when every `k`-fold sum of elements of `B` determines its multiset of
summands (`Cslib.IsBkSet`). Any `B_k`-subset `B` of a finite commutative additive monoid `M`
satisfies `(|B| + k - 1).choose k ≤ |M|` (`Cslib.IsBkSet.choose_le_card`), giving
`(|B| + k - 1).choose k ≤ N` in `ZMod N`.

Following [Sergeev2023BkSequence], we construct an explicit size-`n` `B_k`-sequence `H[n, k]`
(`Cslib.sergeevBkSequence`) whose elements are bounded by `((n + 2) * (2 * ⌊log₂(n + 2)⌋ + 4)) ^ k`
(`= n ^ (k + o(k))`) and whose entries can be computed in time `(n + k) ^ O(1)` (certified in
`CslibFrontier.Computability.Complexity.BkSequencePolyTime`):

1. **2-adic unit decomposition and bit-by-bit discrete logarithm** (pp. 2–3): for `r ≥ 3`, every
   odd integer `x` has a unique representation `x ≡ (-1) ^ j · 5 ^ h (mod 2 ^ r)` with `j ∈ Fin 2`
   and `h < 2 ^ (r - 2)` (`Cslib.existsUnique_neg_one_pow_mul_five_pow_eq`). After normalizing `x`
   modulo `4`, the `r - 2` binary digits of `h` are extracted sequentially in the order-`2`
   subgroup `⟨5 ^ (2 ^ (r - 3))⟩ = {1, 2 ^ (r - 1) + 1}` (`Cslib.dlogFiveModTwoPow`,
   `Cslib.zmod_eq_neg_one_pow_mul_five_pow_dlogFiveModTwoPow`).
2. **Prime factor base and `B_k` correctness** (p. 2): taking `p₁ < ⋯ < pₙ` to be the first `n` odd
   primes (`Cslib.firstOddPrimes`, found below `Cslib.primeSearchBound n` via
   `Nat.le_card_primesLE_mul_log`) and `r = max 3 (1 + ⌈log₂(pₙ ^ k)⌉)`
   (`Cslib.sergeevModulusExp`), distinct `k`-multisets of odd primes have distinct products strictly
   below `2 ^ (r - 1)`. Hence any collision of `k`-sums modulo `2 ^ (r - 2)` would force `P ≡ ±Q
   (mod 2 ^ r)` with `0 < P, Q < 2 ^ (r - 1)`, forcing `P = Q` in `ℕ` and identical prime
   multisets (`Cslib.isBkSequence_map_zmod_sergeevBkSequence`,
   `Cslib.isBkSequence_sergeevBkSequence`).

## Main definitions

* `Cslib.IsBkSet`: `B_k`-sets in a commutative additive monoid (distinct `k`-multiset sums).
* `Cslib.IsBkSequence`: finite `B_k`-sequences (`List.Nodup` together with `IsBkSet` on entries).
* `Cslib.dlogFiveStep`, `Cslib.dlogFiveModTwoPow`: bit-by-bit discrete logarithm `log₅(±x)` modulo
  `2 ^ r`.
* `Cslib.primeSearchBound`, `Cslib.firstOddPrimes`: explicit search bound and list of the first `n`
  odd primes.
* `Cslib.sergeevModulusExp`, `Cslib.sergeevBkSequence`: modulus exponent `r` and Sergeev's explicit
  `B_k`-sequence `H[n, k]`.

## Main results

* `Cslib.IsBkSet.choose_le_card`: counting lower bound `(#B + k - 1).choose k ≤ Fintype.card M`.
* `Cslib.IsBkSet.of_injOn_map`, `Cslib.IsBkSequence.of_map`: homomorphic pullback of `B_k`-sets and
  `B_k`-sequences (modular lift from `ZMod m` to `ℕ`).
* `Cslib.dlogFiveModTwoPow_lt`, `Cslib.zmod_eq_neg_one_pow_mul_five_pow_dlogFiveModTwoPow`,
  `Cslib.existsUnique_neg_one_pow_mul_five_pow_eq`: range, correctness, and uniqueness of the
  `(-1) ^ j · 5 ^ h (mod 2 ^ r)` decomposition of odd residues for `r ≥ 3`.
* `Cslib.isBkSequence_map_zmod_sergeevBkSequence`, `Cslib.isBkSequence_sergeevBkSequence`:
  `sergeevBkSequence n k` is a `B_k`-sequence in `ZMod (2 ^ (r - 2))` and in `ℕ` for `1 ≤ k`.
* `Cslib.two_pow_sergeevModulusExp_sub_two_lt`, `Cslib.mem_sergeevBkSequence_lt`: explicit
  `((n + 2) * (2 * Nat.log 2 (n + 2) + 4)) ^ k` upper bound on `2 ^ (r - 2)` and on every element
  of `sergeevBkSequence n k`.

## References

* [I. S. Sergeev, *An Explicit Finite $B_k$-Sequence*][Sergeev2023BkSequence], arXiv:2304.03988v1,
  pp. 1–3.
-/

public section

namespace Cslib

open Finset

/-! ### `B_k`-sets and `B_k`-sequences -/

/-- A subset `B` of a commutative additive monoid is a **`B_k`-set** (or `B_k`-sequence; a Sidon
set when `k = 2`) if `k`-element sums from `B` uniquely determine their multiset of summands
([Sergeev2023BkSequence], p. 1). -/
@[expose] def IsBkSet {M : Type*} [AddCommMonoid M] (k : ℕ) (B : Set M) : Prop :=
  ∀ ⦃s t : Multiset M⦄,
    (∀ a ∈ s, a ∈ B) → (∀ b ∈ t, b ∈ B) → s.card = k → t.card = k → s.sum = t.sum → s = t

/-- A list `L` in a commutative additive monoid is a finite **`B_k`-sequence** if its entries are
pairwise distinct and form a `B_k`-set ([Sergeev2023BkSequence], p. 1). -/
@[expose] def IsBkSequence {M : Type*} [AddCommMonoid M] (k : ℕ) (L : List M) : Prop :=
  L.Nodup ∧ IsBkSet k {x | x ∈ L}

/-- Counting lower bound for finite `B_k`-sets ([Sergeev2023BkSequence], p. 1): the `k`-element
multisets drawn from `B` have pairwise distinct sums in `M`, so `(#B + k - 1).choose k ≤ |M|`.
Specializing `M = ZMod N` (`[NeZero N]`) gives `(#B + k - 1).choose k ≤ N`. -/
theorem IsBkSet.choose_le_card {M : Type*} [AddCommMonoid M] [Fintype M] {k : ℕ}
    {B : Finset M} (hB : IsBkSet k (B : Set M)) :
    (#B + k - 1).choose k ≤ Fintype.card M := by
  classical
  simpa only [Sym.card_sym_eq_choose, Fintype.card_coe] using
    Fintype.card_le_of_injective (fun s : Sym ↥B k => ((s : Multiset ↥B).map Subtype.val).sum)
      fun s₁ s₂ hsum => Sym.ext <| Multiset.map_injective Subtype.val_injective <| hB
        (Multiset.forall_mem_map_iff.mpr fun x _ => x.property)
        (Multiset.forall_mem_map_iff.mpr fun x _ => x.property)
        (by rw [Multiset.card_map, Sym.card_coe]) (by rw [Multiset.card_map, Sym.card_coe]) hsum

/-- Pulling back a `B_k`-set along an additive monoid homomorphism that is injective on `B` yields
a `B_k`-set. -/
theorem IsBkSet.of_injOn_map {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (φ : M →+ N) {k : ℕ} {B : Set M} (hinj : Set.InjOn φ B) (hB : IsBkSet k (φ '' B)) :
    IsBkSet k B := by
  intro s t hs ht hsc htc hsum
  have hval {u : Multiset M} (hu : ∀ a ∈ u, a ∈ B) : (u.pmap Subtype.mk hu).map Subtype.val = u :=
    by simp only [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
  have heq : s.pmap Subtype.mk hs = t.pmap Subtype.mk ht :=
    Multiset.map_injective (f := φ ∘ Subtype.val)
      (fun x y hxy => Subtype.ext (hinj x.property y.property hxy)) <| by
      simpa only [← Multiset.map_map, hval] using hB
        (Multiset.forall_mem_map_iff.mpr fun a ha => ⟨a, hs a ha, rfl⟩)
        (Multiset.forall_mem_map_iff.mpr fun b hb => ⟨b, ht b hb, rfl⟩)
        (by rw [Multiset.card_map, hsc]) (by rw [Multiset.card_map, htc])
        (by rw [← map_multiset_sum, ← map_multiset_sum, hsum])
  rw [← hval hs, heq, hval ht]

/-- If the homomorphic image `L.map φ` is a `B_k`-sequence, then `L` itself is a `B_k`-sequence
(since `(L.map φ).Nodup` already forces `φ` to be injective on the entries of `L`). -/
theorem IsBkSequence.of_map {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (φ : M →+ N) {k : ℕ} {L : List M} (hL : IsBkSequence k (L.map φ)) :
    IsBkSequence k L :=
  ⟨hL.1.of_map φ, IsBkSet.of_injOn_map φ ((List.nodup_map_iff_inj_on (hL.1.of_map φ)).mp hL.1)
    ((show φ '' {x | x ∈ L} = {y | y ∈ L.map φ} from Set.ext fun _ => by simp).symm ▸ hL.2)⟩

/-! ### 2-adic unit decomposition and bit-by-bit discrete logarithm -/

/-- One bit-extraction step of Sergeev's base-`5` discrete logarithm modulo `2 ^ r`
([Sergeev2023BkSequence], p. 3): given `(r, x')`, accumulator `a < 2 ^ i` with
`x' ≡ 5 ^ a (mod 2 ^ (i + 2))`, and bit index `i < r - 2`, test whether
`(5 ^ (-a) * x') ^ (2 ^ (r - 3 - i)) ≡ 2 ^ (r - 1) + 1 (mod 2 ^ r)` in the order-`2` subgroup. -/
@[expose] def dlogFiveStep (r x' a i : ℕ) : ℕ :=
  if Nat.powMod (Nat.powMod 5 (2 ^ (r - 2) - a) (2 ^ r) * x' % 2 ^ r) (2 ^ (r - 3 - i)) (2 ^ r) =
      2 ^ (r - 1) + 1 then
    a + 2 ^ i
  else
    a

/-- Base-`5` discrete logarithm of `±x` modulo `2 ^ r` ([Sergeev2023BkSequence], pp. 2–3):
normalizes `x` modulo `4` so that odd inputs satisfy `x' ≡ 1 (mod 4)`, then extracts the `r - 2`
binary digits of `h < 2 ^ (r - 2)` sequentially. -/
@[expose] def dlogFiveModTwoPow (r x : ℕ) : ℕ :=
  let x' := if x % 4 = 1 then x % 2 ^ r else (2 ^ r - x % 2 ^ r) % 2 ^ r
  (List.range (r - 2)).foldl (dlogFiveStep r x') 0

private lemma exists_five_pow_two_pow_eq (m : ℕ) :
    ∃ y : ℕ, 5 ^ (2 ^ m) = 1 + 2 ^ (m + 2) * (1 + 2 * y) :=
  let ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ) (u := 4) (v := 2)
    Nat.prime_two (by decide) (by decide) 1 m
  ⟨y, by simpa only [Nat.cast_id, show 1 + 4 * 1 = 5 from rfl,
    show 2 ^ (m + 2) = 2 ^ m * 4 by ring] using hy⟩

private lemma orderOf_five_zmod_two_pow {r : ℕ} (hr : 2 ≤ r) :
    orderOf (5 : ZMod (2 ^ r)) = 2 ^ (r - 2) :=
  Nat.sub_add_cancel hr ▸ ZMod.orderOf_five (r - 2)

private lemma five_pow_two_pow_sub_two_zmod {r : ℕ} (hr : 2 ≤ r) :
    (5 : ZMod (2 ^ r)) ^ (2 ^ (r - 2)) = 1 :=
  orderOf_five_zmod_two_pow hr ▸ pow_orderOf_eq_one (5 : ZMod (2 ^ r))

/-- After `j ≤ m` bit-extraction steps over `List.range m`, the base-`5` discrete-logarithm
accumulator is strictly less than `2 ^ j`. -/
theorem foldl_dlogFiveStep_take_lt (r x' m j : ℕ) (hj : j ≤ m) :
    ((List.range m).take j).foldl (dlogFiveStep r x') 0 < 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.take_add_one, List.getElem?_range (Nat.lt_of_succ_le hj), Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil, dlogFiveStep]
    have := ih (Nat.le_of_succ_le hj)
    split_ifs <;> rw [Nat.pow_succ] <;> omega

/-- `dlogFiveModTwoPow r x` always lies strictly below `2 ^ (r - 2)`. -/
theorem dlogFiveModTwoPow_lt (r x : ℕ) :
    dlogFiveModTwoPow r x < 2 ^ (r - 2) := by
  simpa only [dlogFiveModTwoPow, List.take_of_length_le List.length_range.le] using
    foldl_dlogFiveStep_take_lt r _ (r - 2) (r - 2) le_rfl

private lemma dlogFiveStep_preserves {r x' a i : ℕ} (hr : 3 ≤ r) (hi : i < r - 2) (ha : a < 2 ^ i)
    (hcong : (x' : ZMod (2 ^ (i + 2))) = (5 : ZMod (2 ^ (i + 2))) ^ a) :
    dlogFiveStep r x' a i < 2 ^ (i + 1) ∧
      (x' : ZMod (2 ^ (i + 3))) = (5 : ZMod (2 ^ (i + 3))) ^ dlogFiveStep r x' a i := by
  set w := 5 ^ (2 ^ (r - 2) - a) % 2 ^ r * x' % 2 ^ r
  have hw_zmod (k : ℕ) (hk : k ≤ r) :
      (w : ZMod (2 ^ k)) * (5 : ZMod (2 ^ k)) ^ a = (x' : ZMod (2 ^ k)) := by
    simpa only [map_mul, map_pow, map_ofNat, ZMod.castHom_apply,
      ZMod.cast_natCast (Nat.pow_dvd_pow 2 hk)] using
      congrArg (ZMod.castHom (Nat.pow_dvd_pow 2 hk) (ZMod (2 ^ k))) (by
        simp only [w, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_right_comm, ← pow_add,
          Nat.sub_add_cancel (ha.le.trans (Nat.pow_le_pow_right (by decide) (by omega))),
          five_pow_two_pow_sub_two_zmod (by omega), one_mul]
        : (w : ZMod (2 ^ r)) * (5 : ZMod (2 ^ r)) ^ a = (x' : ZMod (2 ^ r)))
  have hw_mod : w % 2 ^ (i + 2) = 1 :=
    ((ZMod.natCast_eq_natCast_iff' w 1 _).mp <|
      (((ZMod.isUnit_iff_coprime 5 _).mpr ((by decide : Nat.Coprime 5 2).pow_right _)).pow
        a).mul_right_cancel (by rw [Nat.cast_ofNat, hw_zmod (i + 2) (by omega), hcong,
          Nat.cast_one, one_mul])).trans (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega)))
  let s := w / 2 ^ (i + 2) / 2
  let b := w / 2 ^ (i + 2) % 2
  have hb : b = 0 ∨ b = 1 := Nat.mod_two_eq_zero_or_one _
  have hw_decomp : w = 1 + 2 ^ (i + 2) * (2 * s + b) :=
    (Nat.div_add_mod w _).symm.trans (by rw [hw_mod, Nat.div_add_mod _ 2, add_comm])
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ) (u := 2 ^ (i + 2)) (v := 2)
    Nat.prime_two (dvd_pow_self 2 (by omega))
    (show 2 * 2 ^ (i + 2) * 2 ∣ (2 ^ (i + 2)) ^ 2 from ⟨2 ^ i, by ring⟩) (2 * s + b) (r - 3 - i)
  have hb1 : b ≤ 1 := by omega
  have h1lt : 1 < 2 ^ (r - 1) := one_lt_pow₀ (by decide) (by omega)
  have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hstep : dlogFiveStep r x' a i = a + b * 2 ^ i := by
    have hpow_mod : w ^ (2 ^ (r - 3 - i)) % 2 ^ r = 1 + b * 2 ^ (r - 1) := by
      rw [hw_decomp, hy, Nat.cast_id, ← pow_add, show r - 3 - i + (i + 2) = r - 1 by omega,
        show 1 + 2 ^ (r - 1) * (2 * s + b + 2 * y) = (1 + b * 2 ^ (r - 1)) + 2 ^ r * (s + y) by
          rw [← h2r]
          ring,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by linarith [h1lt, h2r, Nat.mul_le_mul_right (2 ^ (r - 1)) hb1])]
    simp only [dlogFiveStep, Nat.powMod_def, w, hpow_mod]
    rcases hb with h | h
    · simp only [h, zero_mul, add_zero]
      exact ite_eq_right_iff.mpr fun hc => absurd hc (by omega)
    · simp only [h, one_mul]
      exact ite_eq_left_iff.mpr fun hc => absurd (add_comm 1 _) hc
  refine ⟨by linarith [hstep, pow_succ 2 i, Nat.mul_le_mul_right (2 ^ i) hb1], ?_⟩
  obtain ⟨y', hy'⟩ := exists_five_pow_two_pow_eq i
  rw [← hw_zmod (i + 3) (by omega), hstep, pow_add (5 : ZMod (2 ^ (i + 3))),
    show (5 : ZMod (2 ^ (i + 3))) ^ (b * 2 ^ i) =
        1 + 2 ^ (i + 2) * ((b : ℕ) * (1 + 2 * (y' : ℕ))) from
      hb.elim (fun h => by simp [h]) fun h => by
        simpa [h] using congrArg (Nat.cast : ℕ → ZMod (2 ^ (i + 3))) hy',
    show (w : ZMod (2 ^ (i + 3))) = 1 + 2 ^ (i + 2) * (2 * (s : ℕ) + (b : ℕ)) by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2 ^ (i + 3))) hw_decomp]
  linear_combination (5 : ZMod (2 ^ (i + 3))) ^ a * ((s : ℕ) - (b : ℕ) * (y' : ℕ)) *
    (by exact_mod_cast ZMod.natCast_self (2 ^ (i + 3)) : (2 : ZMod (2 ^ (i + 3))) ^ (i + 3) = 0)

private lemma foldl_dlogFiveStep_spec {r x' : ℕ} (hr : 3 ≤ r)
    (hx' : (x' : ZMod 4) = 1) (j : ℕ) (hj : j ≤ r - 2) :
    ((List.range (r - 2)).take j).foldl (dlogFiveStep r x') 0 < 2 ^ j ∧
      (x' : ZMod (2 ^ (j + 2))) =
        (5 : ZMod (2 ^ (j + 2))) ^ (((List.range (r - 2)).take j).foldl (dlogFiveStep r x') 0) := by
  induction j with
  | zero =>
    simpa only [List.take_zero, List.foldl_nil, Nat.zero_add, pow_zero, show 2 ^ 2 = 4 from rfl]
      using And.intro Nat.one_pos hx'
  | succ j ih =>
    rw [List.take_add_one, List.getElem?_range (Nat.lt_of_succ_le hj), Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact dlogFiveStep_preserves hr (Nat.lt_of_succ_le hj)
      (ih (Nat.le_of_succ_le hj)).1 (ih (Nat.le_of_succ_le hj)).2

/-- Correctness of Sergeev's bit-by-bit discrete logarithm ([Sergeev2023BkSequence], pp. 2–3):
for `r ≥ 3` and odd `x`, `x ≡ (-1) ^ j · 5 ^ (dlogFiveModTwoPow r x) (mod 2 ^ r)` where
`j = 0` when `x % 4 = 1` and `j = 1` when `x % 4 = 3`. -/
theorem zmod_eq_neg_one_pow_mul_five_pow_dlogFiveModTwoPow {r x : ℕ} (hr : 3 ≤ r) (hx : Odd x) :
    (x : ZMod (2 ^ r)) =
      (-1 : ZMod (2 ^ r)) ^ (if x % 4 = 1 then 0 else 1) *
        (5 : ZMod (2 ^ r)) ^ dlogFiveModTwoPow r x := by
  let x' := if x % 4 = 1 then x % 2 ^ r else (2 ^ r - x % 2 ^ r) % 2 ^ r
  have : NeZero (2 ^ r) := ⟨(Nat.two_pow_pos r).ne'⟩
  have hx_mod4 : x % 4 = 1 ∨ x % 4 = 3 := (fun (_ : x % 2 = 1) => by omega) (Nat.odd_iff.mp hx)
  have hx'_cast : (x' : ZMod (2 ^ r)) =
      (-1 : ZMod (2 ^ r)) ^ (if x % 4 = 1 then 0 else 1) * (x : ZMod (2 ^ r)) := by
    rcases hx_mod4 with h | h <;> simp [x', h, ZMod.natCast_sub_mod_eq_neg]
  have hx'_mod4 : (x' : ZMod 4) = 1 := by
    have h4 : 4 ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega : 2 ≤ r)
    have hmap := congrArg (ZMod.castHom h4 (ZMod 4)) hx'_cast
    simp only [map_mul, map_pow, map_neg, map_one, ZMod.castHom_apply, ZMod.cast_natCast h4] at hmap
    rw [hmap, ← ZMod.natCast_mod x 4]
    rcases hx_mod4 with h | h <;> rw [h] <;> decide
  have hfold := (foldl_dlogFiveStep_spec hr hx'_mod4 (r - 2) le_rfl).2
  rw [List.take_of_length_le List.length_range.le, Nat.sub_add_cancel (by omega : 2 ≤ r)] at hfold
  rw [← show (x' : ZMod (2 ^ r)) = (5 : ZMod (2 ^ r)) ^ dlogFiveModTwoPow r x from hfold,
    hx'_cast, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Unique `(-1) ^ j · 5 ^ h` representation of odd residues modulo `2 ^ r` for `r ≥ 3`
([Sergeev2023BkSequence], p. 2): every odd integer `x` has a unique pair
`(j, h) : Fin 2 × Fin (2 ^ (r - 2))` with `x ≡ (-1) ^ j · 5 ^ h (mod 2 ^ r)`. -/
theorem existsUnique_neg_one_pow_mul_five_pow_eq {r x : ℕ} (hr : 3 ≤ r) (hx : Odd x) :
    ∃! p : Fin 2 × Fin (2 ^ (r - 2)),
      (x : ZMod (2 ^ r)) = (-1) ^ (p.1 : ℕ) * (5 : ZMod (2 ^ r)) ^ (p.2 : ℕ) := by
  let p₀ : Fin 2 × Fin (2 ^ (r - 2)) :=
    (if x % 4 = 1 then 0 else 1, ⟨dlogFiveModTwoPow r x, dlogFiveModTwoPow_lt r x⟩)
  have hex : (x : ZMod (2 ^ r)) = (-1) ^ (p₀.1 : ℕ) * (5 : ZMod (2 ^ r)) ^ (p₀.2 : ℕ) := by
    simpa only [p₀, apply_ite Fin.val, Fin.val_zero, Fin.val_one] using
      zmod_eq_neg_one_pow_mul_five_pow_dlogFiveModTwoPow hr hx
  refine ⟨p₀, hex, fun ⟨j, h⟩ hjh => ?_⟩
  have heq := hjh.symm.trans hex
  obtain rfl : j = p₀.1 := (by decide : ∀ a b : Fin 2,
    (-1 : ZMod 4) ^ (a : ℕ) = (-1 : ZMod 4) ^ (b : ℕ) → a = b) j p₀.1 <| by
    simpa only [map_mul, map_pow, map_neg, map_one, map_ofNat, show (5 : ZMod 4) = 1 by decide,
      one_pow, mul_one] using
      congrArg (ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : 2 ≤ r)) (ZMod 4)) heq
  have hord := orderOf_five_zmod_two_pow (by omega : 2 ≤ r)
  exact Prod.ext rfl <| Fin.ext <| pow_injOn_Iio_orderOf (x := (5 : ZMod (2 ^ r)))
    (Set.mem_Iio.mpr (hord.symm ▸ h.isLt)) (Set.mem_Iio.mpr (hord.symm ▸ p₀.2.isLt))
    ((isUnit_one.neg.pow _).mul_left_cancel heq)

/-! ### Prime factor base -/

/-- Upper bound `(n + 2) * (2 * ⌊log₂(n + 2)⌋ + 4)` guaranteed by `Nat.le_card_primesLE_mul_log`
to exceed at least `n + 1` primes (and hence at least `n` odd primes). -/
@[expose] def primeSearchBound (n : ℕ) : ℕ :=
  (n + 2) * (2 * Nat.log 2 (n + 2) + 4)

/-- The first `n` odd prime numbers in strictly increasing order. -/
@[expose] def firstOddPrimes (n : ℕ) : List ℕ :=
  ((List.range (primeSearchBound n + 1)).filter fun p => decide (2 < p) && decide p.Prime).take n

/-- `firstOddPrimes n` has length `n` for every `n`. -/
@[simp]
theorem length_firstOddPrimes (n : ℕ) : (firstOddPrimes n).length = n := by
  let cand :=
    (List.range (primeSearchBound n + 1)).filter fun p => decide (2 < p) && decide p.Prime
  have hcard := (Nat.le_card_primesLE_mul_log (n + 1)).trans <|
    (Finset.card_le_card (t := insert 2 cand.toFinset) fun p hp => by
      rw [Nat.mem_primesLE] at hp
      rcases eq_or_lt_of_le hp.2.two_le with rfl | h2lt
      · exact Finset.mem_insert_self 2 _
      · exact mem_insert_of_mem <| by simpa [cand, primeSearchBound] using ⟨hp.1, h2lt, hp.2⟩).trans
      (Finset.card_insert_le 2 _)
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
  exact List.length_take_of_le (by omega)

/-- `firstOddPrimes n` is strictly increasing. -/
theorem pairwise_lt_firstOddPrimes (n : ℕ) : (firstOddPrimes n).Pairwise (· < ·) :=
  (List.pairwise_lt_range.filter _).take

/-- Every entry of `firstOddPrimes n` is an odd prime (`p.Prime ∧ 2 < p`). -/
theorem prime_and_two_lt_of_mem_firstOddPrimes {n p : ℕ} (hp : p ∈ firstOddPrimes n) :
    p.Prime ∧ 2 < p := by
  simpa [and_comm] using (List.mem_filter.mp (List.mem_of_mem_take hp)).2

/-- Every entry of `firstOddPrimes n` is bounded by `primeSearchBound n`. -/
theorem le_primeSearchBound_of_mem_firstOddPrimes {n p : ℕ} (hp : p ∈ firstOddPrimes n) :
    p ≤ primeSearchBound n :=
  Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hp)).1)

/-! ### Sergeev's `H[n, k]` construction, correctness, and density -/

/-- Modulus exponent `r = max 3 (1 + ⌈log₂(pₙ ^ k)⌉)` of Sergeev's construction
([Sergeev2023BkSequence], p. 2), using default base `3` when `n = 0`. -/
@[expose] def sergeevModulusExp (n k : ℕ) : ℕ :=
  max 3 (1 + Nat.clog 2 (((firstOddPrimes n).getD (n - 1) 3) ^ k))

/-- **Sergeev's explicit `B_k`-sequence `H[n, k]`** ([Sergeev2023BkSequence], p. 2): the base-`5`
discrete logarithms modulo `2 ^ r` of the first `n` odd primes. -/
@[expose] def sergeevBkSequence (n k : ℕ) : List ℕ :=
  let r := sergeevModulusExp n k
  (firstOddPrimes n).map (dlogFiveModTwoPow r)

/-- `sergeevBkSequence n k` has length `n`. -/
@[simp]
theorem length_sergeevBkSequence (n k : ℕ) : (sergeevBkSequence n k).length = n := by
  simp only [sergeevBkSequence, List.length_map, length_firstOddPrimes]

/-- Every element of `sergeevBkSequence n k` is strictly less than
`2 ^ (sergeevModulusExp n k - 2)`. -/
theorem mem_sergeevBkSequence_lt_two_pow (n k : ℕ) {h : ℕ} (hh : h ∈ sergeevBkSequence n k) :
    h < 2 ^ (sergeevModulusExp n k - 2) :=
  let ⟨p, _, hp⟩ := List.mem_map.mp hh
  hp ▸ dlogFiveModTwoPow_lt (sergeevModulusExp n k) p

private lemma lastPrime_properties (n : ℕ) :
    let pLast := (firstOddPrimes n).getD (n - 1) 3
    2 < pLast ∧ Odd pLast ∧ pLast ≤ primeSearchBound n ∧
      ∀ p ∈ firstOddPrimes n, p ≤ pLast := by
  intro pLast
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨by decide, by decide, by decide, fun _ h => by simp [firstOddPrimes] at h⟩
  · have hlen := length_firstOddPrimes n
    have hidx : n - 1 < (firstOddPrimes n).length := by omega
    have hp_eq : pLast = (firstOddPrimes n)[n - 1] := List.getD_eq_getElem _ _ hidx
    have hp_mem : pLast ∈ firstOddPrimes n := hp_eq ▸ List.getElem_mem hidx
    obtain ⟨hprime, h2lt⟩ := prime_and_two_lt_of_mem_firstOddPrimes hp_mem
    refine ⟨h2lt, hprime.odd_of_ne_two (by omega), le_primeSearchBound_of_mem_firstOddPrimes hp_mem,
      fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact hp_eq.symm ▸ (eq_or_lt_of_le (by omega : i ≤ n - 1)).elim (· ▸ le_rfl) fun hilt =>
      (List.pairwise_iff_getElem.mp (pairwise_lt_firstOddPrimes n) i (n - 1) hi hidx hilt).le

private lemma sergeevModulusExp_bounds (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let pLast := (firstOddPrimes n).getD (n - 1) 3
    let r := sergeevModulusExp n k
    3 ≤ r ∧ pLast ^ k < 2 ^ (r - 1) ∧ 2 ^ (r - 2) < pLast ^ k := by
  intro pLast r
  obtain ⟨h2lt, hodd, _, _⟩ := lastPrime_properties n
  have h1lt : 1 < Nat.clog 2 (pLast ^ k) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr
    (by simpa only [pow_one] using h2lt.trans_le (Nat.le_self_pow (by omega) pLast))
  have hr_eq : r = 1 + Nat.clog 2 (pLast ^ k) :=
    max_eq_right (Nat.succ_le_of_lt (Nat.add_lt_add_left h1lt 1))
  exact ⟨by omega, lt_of_le_of_ne
    ((show r - 1 = Nat.clog 2 (pLast ^ k) by omega).symm ▸ Nat.le_pow_clog (by decide) _)
    fun heq => (Nat.not_even_iff_odd.mpr hodd.pow)
      (heq.symm ▸ Even.pow_of_ne_zero even_two (by omega)),
    (show r - 2 = Nat.clog 2 (pLast ^ k) - 1 by omega).symm ▸
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)⟩

/-- Explicit upper bound on the modulus `2 ^ (r - 2)` of Sergeev's `B_k`-sequence
([Sergeev2023BkSequence], p. 2): `2 ^ (r - 2) < pₙ ^ k ≤ ((n + 2) * (2 * ⌊log₂(n + 2)⌋ + 4)) ^ k`
for all `n` and `1 ≤ k`. -/
theorem two_pow_sergeevModulusExp_sub_two_lt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (sergeevModulusExp n k - 2) < ((n + 2) * (2 * Nat.log 2 (n + 2) + 4)) ^ k :=
  (sergeevModulusExp_bounds n hk).2.2.trans_le
    (Nat.pow_le_pow_left (lastPrime_properties n).2.2.1 k)

/-- Every element of `sergeevBkSequence n k` (`1 ≤ k`) is strictly bounded by
`((n + 2) * (2 * Nat.log 2 (n + 2) + 4)) ^ k` (`= n ^ (k + o(k))`, [Sergeev2023BkSequence],
Abstract and p. 2). -/
theorem mem_sergeevBkSequence_lt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {h : ℕ}
    (hh : h ∈ sergeevBkSequence n k) :
    h < ((n + 2) * (2 * Nat.log 2 (n + 2) + 4)) ^ k :=
  (mem_sergeevBkSequence_lt_two_pow n k hh).trans (two_pow_sergeevModulusExp_sub_two_lt n hk)

private lemma multiset_primes_eq_of_dlog_sum_zmod_eq {n k : ℕ} (hk : 1 ≤ k)
    {s t : Multiset ℕ} (hs : ∀ p ∈ s, p ∈ firstOddPrimes n) (ht : ∀ q ∈ t, q ∈ firstOddPrimes n)
    (hsc : s.card = k) (htc : t.card = k)
    (hsum : ((s.map (dlogFiveModTwoPow (sergeevModulusExp n k))).sum :
        ZMod (2 ^ (sergeevModulusExp n k - 2))) =
      ((t.map (dlogFiveModTwoPow (sergeevModulusExp n k))).sum :
        ZMod (2 ^ (sergeevModulusExp n k - 2)))) :
    s = t := by
  let r := sergeevModulusExp n k
  obtain ⟨hr3, hpLast_pow_lt, _⟩ := sergeevModulusExp_bounds n hk
  obtain ⟨_, _, _, hle_pLast⟩ := lastPrime_properties n
  have hpr {u : Multiset ℕ} (hu : ∀ p ∈ u, p ∈ firstOddPrimes n) : ∀ p ∈ u, p.Prime :=
    fun p hp => (prime_and_two_lt_of_mem_firstOddPrimes (hu p hp)).1
  have hprod_dlog {u : Multiset ℕ} (hu : ∀ p ∈ u, p ∈ firstOddPrimes n) :
      (u.prod : ZMod (2 ^ r)) =
        (-1 : ZMod (2 ^ r)) ^ (u.map fun p => if p % 4 = 1 then 0 else 1).sum *
          (5 : ZMod (2 ^ r)) ^ (u.map (dlogFiveModTwoPow r)).sum := by
    induction u using Multiset.induction_on with
    | empty => simp
    | @cons p u ih =>
      have hp := prime_and_two_lt_of_mem_firstOddPrimes (hu p (Multiset.mem_cons_self p u))
      rw [Multiset.prod_cons, Nat.cast_mul, ih fun q hq => hu q (Multiset.mem_cons_of_mem hq),
        zmod_eq_neg_one_pow_mul_five_pow_dlogFiveModTwoPow hr3 (hp.1.odd_of_ne_two (by omega)),
        Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        pow_add, pow_add]
      ring
  have hpm : (s.prod : ZMod (2 ^ r)) = (t.prod : ZMod (2 ^ r)) ∨
      ((s.prod + t.prod : ℕ) : ZMod (2 ^ r)) = 0 := by
    rw [Nat.cast_add, hprod_dlog hs, hprod_dlog ht,
      ← pow_mod_orderOf (x := (5 : ZMod (2 ^ r))) (s.map (dlogFiveModTwoPow r)).sum,
      ← pow_mod_orderOf (x := (5 : ZMod (2 ^ r))) (t.map (dlogFiveModTwoPow r)).sum,
      orderOf_five_zmod_two_pow (by omega), (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsum]
    rcases neg_one_pow_eq_or (ZMod (2 ^ r)) _ with h1 | h1 <;>
      rcases neg_one_pow_eq_or (ZMod (2 ^ r)) _ with h2 | h2 <;> rw [h1, h2] <;>
      first | exact Or.inl rfl | exact Or.inr (by ring)
  have hlt {u : Multiset ℕ} (hu : ∀ p ∈ u, p ∈ firstOddPrimes n) (huc : u.card = k) :
      0 < u.prod ∧ u.prod < 2 ^ (r - 1) :=
    ⟨Multiset.prod_pos fun p hp => (hpr hu p hp).pos,
      (Multiset.prod_le_pow_card u _ fun p hp => hle_pLast p (hu p hp)).trans_lt
        (huc ▸ hpLast_pow_lt)⟩
  obtain ⟨_, _⟩ := hlt hs hsc
  obtain ⟨_, _⟩ := hlt ht htc
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [← Nat.factors_multiset_prod_of_irreducible (hpr hs),
    ← Nat.factors_multiset_prod_of_irreducible (hpr ht)]
  congr 1
  rcases hpm with heq | hsum0
  · simpa only [Nat.mod_eq_of_lt (by omega : s.prod < 2 ^ r),
      Nat.mod_eq_of_lt (by omega : t.prod < 2 ^ r)] using
      (ZMod.natCast_eq_natCast_iff' s.prod t.prod (2 ^ r)).mp heq
  · exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hsum0)) (by omega)

/-- **Sergeev's modular `B_k`-sequence theorem** ([Sergeev2023BkSequence], p. 2): for every `n`
and `1 ≤ k`, the residues of `sergeevBkSequence n k` form a size-`n` `B_k`-sequence in
`ZMod (2 ^ (sergeevModulusExp n k - 2))`. -/
theorem isBkSequence_map_zmod_sergeevBkSequence (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsBkSequence k ((sergeevBkSequence n k).map
      (Nat.cast : ℕ → ZMod (2 ^ (sergeevModulusExp n k - 2)))) := by
  let r := sergeevModulusExp n k
  let f : ℕ → ZMod (2 ^ (r - 2)) := Nat.cast ∘ dlogFiveModTwoPow r
  rw [show (sergeevBkSequence n k).map (Nat.cast : ℕ → ZMod (2 ^ (r - 2))) =
    (firstOddPrimes n).map f from List.map_map]
  refine ⟨(List.nodup_map_iff_inj_on (pairwise_lt_firstOddPrimes n).nodup).mpr fun p hp q hq hpq =>
    Multiset.eq_of_mem_replicate <| multiset_primes_eq_of_dlog_sum_zmod_eq hk
      (s := Multiset.replicate k p) (t := Multiset.replicate k q)
      (fun _ hx => Multiset.eq_of_mem_replicate hx ▸ hp)
      (fun _ hx => Multiset.eq_of_mem_replicate hx ▸ hq)
      (Multiset.card_replicate k p) (Multiset.card_replicate k q)
      (by
        simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, Nat.cast_mul]
        exact congrArg ((k : ZMod (2 ^ (r - 2))) * ·) hpq) ▸
      Multiset.mem_replicate.mpr ⟨by omega, rfl⟩,
    fun u v hu hv huc hvc hsum => ?_⟩
  choose pre hpre_mem hpre_eq using fun z : {z // z ∈ (firstOddPrimes n).map f} =>
    List.mem_map.mp z.property
  have hlift {w : Multiset (ZMod (2 ^ (r - 2)))} (hw : ∀ z ∈ w, z ∈ (firstOddPrimes n).map f) :
      ((w.pmap Subtype.mk hw).map pre).map f = w := by
    simp only [hpre_eq, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
  rw [← hlift hu, ← hlift hv]
  exact congrArg (·.map f) <| multiset_primes_eq_of_dlog_sum_zmod_eq hk
    (s := (u.pmap Subtype.mk hu).map pre) (t := (v.pmap Subtype.mk hv).map pre)
    (Multiset.forall_mem_map_iff.mpr fun z _ => hpre_mem z)
    (Multiset.forall_mem_map_iff.mpr fun z _ => hpre_mem z)
    (by simp only [Multiset.card_map, Multiset.card_pmap, huc])
    (by simp only [Multiset.card_map, Multiset.card_pmap, hvc])
    (by
      have hpre' (z) : (dlogFiveModTwoPow (sergeevModulusExp n k) (pre z) :
          ZMod (2 ^ (sergeevModulusExp n k - 2))) = z.val := hpre_eq z
      simpa only [Nat.cast_multiset_sum, Multiset.map_pmap, hpre', Multiset.pmap_eq_map,
        Multiset.map_id'] using hsum)

/-- **Sergeev's integer `B_k`-sequence theorem** ([Sergeev2023BkSequence], Abstract and p. 2):
for every `n` and `1 ≤ k`, `sergeevBkSequence n k` is a size-`n` `B_k`-sequence in `ℕ`. -/
theorem isBkSequence_sergeevBkSequence (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsBkSequence k (sergeevBkSequence n k) :=
  IsBkSequence.of_map (Nat.castAddMonoidHom (ZMod (2 ^ (sergeevModulusExp n k - 2))))
    (isBkSequence_map_zmod_sergeevBkSequence n hk)

end Cslib

end
