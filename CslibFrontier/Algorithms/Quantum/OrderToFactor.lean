/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Crypto.Computational.Factoring.SquareCongruence
import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.LinearCombination

/-!
# From order finding to a factor

The classical reduction of factoring to order finding in Shor's algorithm ([Shor][Shor1997], §5,
following Miller). For a unit `x` modulo `N` with even order `r` and `x ^ (r / 2) ≠ -1`,
`z = x ^ (r / 2)` is a square root of `1` other than `±1`, so `gcd(z - 1, N)` is a nontrivial
factor of `N` (`Cslib.Quantum.one_lt_gcd_pow_half_sub_one`, from
`Cslib.Crypto.gcd_sub_one_proper_of_sq_modEq_one`). If `N` is odd and not a prime power, at least
half of the units `x` have this property (`Cslib.Quantum.totient_le_two_mul_card_splitting`), so
a uniformly random unit together with its order yields a factor with probability at least `1 / 2`.

**The counting.** Write `N = A B` with `A = p ^ k` the full power of an odd prime `p ∣ N` and
`B > 2` odd and coprime to `A`. The Chinese remainder theorem on units
(`Cslib.ForMathlib.ZMod.unitsChineseRemainder`) gives `(ZMod N)ˣ ≃ (ZMod A)ˣ × (ZMod B)ˣ`,
sending `-1` to `(-1, -1)`. If `x = (u, y)` fails (odd order, or `x ^ (r / 2) = -1`), then the
orders of `u` and `y` have the same `2`-adic valuation. Since `(ZMod A)ˣ` is cyclic of even order,
for each fixed `y` at most half the `u` have that valuation: they all lie in the subgroup of
squares, of index `2`, or all outside it. For example, `N = 15` meets every hypothesis.

**Scope.** Shor states the sharper `1 - 1 / 2 ^ (j - 1)` for `j` distinct odd prime factors; the
bound `1 / 2` is its `j = 2` case and holds for all `j ≥ 2`. Even `N` and prime powers, which have
classical factoring algorithms, are excluded here, and no algorithm or running time is stated.

## Main results

* `Cslib.Quantum.one_lt_gcd_pow_half_sub_one`: factor extraction from a unit of even order `r`
  with `x ^ (r / 2) ≠ -1`.
* `Cslib.Quantum.totient_le_two_mul_card_splitting`: for odd `N` that is not a prime power, at
  least half the units modulo `N` have even order `r` and `x ^ (r / 2) ≠ -1`.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §5
-/

public section

namespace Cslib.Quantum

open Finset

/-- For `d ∣ m` with `m` even: `d ∣ m / 2` iff the `2`-adic valuation of `d` is below that of
`m`. -/
private theorem dvd_div_two_iff {d m : ℕ} (hm : Even m) (hm0 : m ≠ 0) (hd : d ∣ m) :
    d ∣ m / 2 ↔ d.factorization 2 < m.factorization 2 := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hd
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  have hm2 : m / 2 ≠ 0 := by omega
  have hfm : (m / 2).factorization = m.factorization - Finsupp.single 2 1 := by
    rw [Nat.factorization_div h2, Nat.Prime.factorization Nat.prime_two]
  have hpos : 1 ≤ m.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hm0).mp h2
  rw [← Nat.factorization_le_iff_dvd hd0 hm2, hfm]
  have hle := (Nat.factorization_le_iff_dvd hd0 hm0).mpr hd
  constructor
  · intro h
    have := h 2
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at this
    omega
  · intro h p
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    by_cases hp : p = 2
    · subst hp; simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hp, Nat.sub_zero]; exact hle p

/-- In a cyclic group of even order `n`, exactly half the elements have order dividing `n / 2`. -/
private theorem card_orderOf_dvd_half {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [IsCyclic G]
    (hn : Even (Fintype.card G)) :
    2 * #{g : G | g ^ (Fintype.card G / 2) = 1} = Fintype.card G := by
  have h := IsCyclic.card_powMonoidHom_ker (G := G) (Fintype.card G / 2)
  have hk : Nat.card (powMonoidHom (Fintype.card G / 2) : G →* G).ker =
      #{g : G | g ^ (Fintype.card G / 2) = 1} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := {g : G // _})]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp)
  rw [hk, Nat.card_eq_fintype_card,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp hn))] at h
  rw [h]; obtain ⟨k, hk⟩ := hn; omega

/-- In a cyclic group of even order, at most half the elements have a given `2`-adic order
valuation. -/
private theorem two_mul_card_factorization_orderOf_eq_le {G : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] (hn : Even (Fintype.card G)) (j : ℕ) :
    2 * #{g : G | (orderOf g).factorization 2 = j} ≤ Fintype.card G := by
  classical
  have hc := card_orderOf_dvd_half hn
  have hn0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have key (g : G) : g ^ (Fintype.card G / 2) = 1 ↔
      (orderOf g).factorization 2 < (Fintype.card G).factorization 2 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact dvd_div_two_iff hn hn0 orderOf_dvd_card
  by_cases hj : j < (Fintype.card G).factorization 2
  · calc 2 * #{g : G | (orderOf g).factorization 2 = j}
        ≤ 2 * #{g : G | g ^ (Fintype.card G / 2) = 1} := by
          gcongr with g; rw [key]; omega
      _ = Fintype.card G := hc
  · have hcompl : #{g : G | ¬ g ^ (Fintype.card G / 2) = 1} +
        #{g : G | g ^ (Fintype.card G / 2) = 1} = Fintype.card G := by
      rw [add_comm, card_filter_add_card_filter_not, card_univ]
    calc 2 * #{g : G | (orderOf g).factorization 2 = j}
        ≤ 2 * #{g : G | ¬ g ^ (Fintype.card G / 2) = 1} := by
          gcongr with g; rw [key]; omega
      _ ≤ Fintype.card G := by omega

/-- If `a ^ (r / 2) ≠ 1` for an even `r` that `orderOf a` divides, then `orderOf a` has the same
`2`-adic valuation as `r`. -/
private theorem factorization_orderOf_eq_of_pow_half_ne_one {G : Type*} [Monoid G] {a : G} {r : ℕ}
    (he : Even r) (hr0 : r ≠ 0) (ha : orderOf a ∣ r) (hpa : a ^ (r / 2) ≠ 1) :
    (orderOf a).factorization 2 = r.factorization 2 := by
  have hnd : ¬ orderOf a ∣ r / 2 := by rwa [orderOf_dvd_iff_pow_eq_one]
  rw [dvd_div_two_iff he hr0 ha] at hnd
  have hle := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hr0 ha) hr0).mpr ha 2
  omega

/-- If `(u, y)` has odd order, or its order `r` is even and `(u, y) ^ (r / 2) = (t₁, t₂)` with
`t₁ ≠ 1` and `t₂ ≠ 1`, then the orders of `u` and `y` have the same `2`-adic valuation. -/
private theorem factorization_orderOf_fst_eq {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    [Finite G₁] [Finite G₂] {t₁ : G₁} {t₂ : G₂} (ht₁ : t₁ ≠ 1) (ht₂ : t₂ ≠ 1) (g : G₁ × G₂)
    (hg : ¬ (Even (orderOf g) ∧ g ^ (orderOf g / 2) ≠ (t₁, t₂))) :
    (orderOf g.1).factorization 2 = (orderOf g.2).factorization 2 := by
  have hr0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have h1 : orderOf g.1 ∣ orderOf g := by rw [Prod.orderOf]; exact Nat.dvd_lcm_left _ _
  have h2 : orderOf g.2 ∣ orderOf g := by rw [Prod.orderOf]; exact Nat.dvd_lcm_right _ _
  by_cases he : Even (orderOf g)
  · have hpow : g ^ (orderOf g / 2) = (t₁, t₂) := by by_contra h; exact hg ⟨he, h⟩
    rw [factorization_orderOf_eq_of_pow_half_ne_one he hr0 h1
        (by rw [← Prod.pow_fst, hpow]; exact ht₁),
      factorization_orderOf_eq_of_pow_half_ne_one he hr0 h2
        (by rw [← Prod.pow_snd, hpow]; exact ht₂)]
  · have hodd (a : ℕ) (ha : a ∣ orderOf g) : a.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h2a =>
        he (even_iff_two_dvd.mpr (h2a.trans ha))
    rw [hodd _ h1, hodd _ h2]

/-- In `G₁ × G₂` with `G₁` cyclic of even order, at most half the elements `g` fail to have even
order `r` with `g ^ (r / 2) ≠ (t₁, t₂)`, when `t₁ ≠ 1` and `t₂ ≠ 1`. -/
private theorem two_mul_card_bad_prod_le {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂] [Fintype G₁]
    [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂] [IsCyclic G₁] (hn : Even (Fintype.card G₁))
    {t₁ : G₁} {t₂ : G₂} (ht₁ : t₁ ≠ 1) (ht₂ : t₂ ≠ 1) :
    2 * #{g : G₁ × G₂ | ¬ (Even (orderOf g) ∧ g ^ (orderOf g / 2) ≠ (t₁, t₂))} ≤
      Fintype.card G₁ * Fintype.card G₂ := by
  calc 2 * #{g : G₁ × G₂ | ¬ (Even (orderOf g) ∧ g ^ (orderOf g / 2) ≠ (t₁, t₂))}
      ≤ 2 * #{g : G₁ × G₂ | (orderOf g.1).factorization 2 = (orderOf g.2).factorization 2} := by
        gcongr with g; exact factorization_orderOf_fst_eq ht₁ ht₂ g
    _ = ∑ y : G₂, 2 * #{u : G₁ | (orderOf u).factorization 2 = (orderOf y).factorization 2} := by
        rw [← mul_sum]; congr 1
        rw [card_filter, Fintype.sum_prod_type_right]
        simp only [card_filter]
    _ ≤ ∑ _y : G₂, Fintype.card G₁ := sum_le_sum fun y _ =>
        two_mul_card_factorization_orderOf_eq_le hn _
    _ = Fintype.card G₁ * Fintype.card G₂ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- `-1 ≠ 1` among the units of `ZMod n` for `2 < n`. -/
private theorem units_neg_one_ne_one {n : ℕ} (hn : 2 < n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  have : Fact (2 < n) := ⟨hn⟩
  intro h
  exact ZMod.neg_one_ne_one (by simpa using congrArg Units.val h)

/-- The bound of `Cslib.Quantum.totient_le_two_mul_card_splitting` for `N = A * B` with coprime
`A, B > 2` and `(ZMod A)ˣ` cyclic. -/
private theorem two_mul_card_bad_le_of_mul {A B : ℕ} (hcop : A.Coprime B) (hA : 2 < A) (hB : 2 < B)
    [NeZero A] [NeZero B] [IsCyclic (ZMod A)ˣ] :
    2 * #{x : (ZMod (A * B))ˣ | ¬ (Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1)} ≤
      Nat.totient (A * B) := by
  let e := Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop
  have hneg : e (-1) = (-1, -1) := by
    ext <;> simp [e, Cslib.ForMathlib.ZMod.unitsChineseRemainder, MulEquiv.prodUnits]
  have hevenA : Even (Fintype.card (ZMod A)ˣ) := by
    rw [ZMod.card_units_eq_totient]; exact Nat.totient_even hA
  have h := two_mul_card_bad_prod_le hevenA (units_neg_one_ne_one hA) (units_neg_one_ne_one hB)
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    ← Nat.totient_mul hcop] at h
  refine le_trans ?_ h
  gcongr
  refine card_le_card_of_injOn e (fun x hx => ?_) e.injective.injOn
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
  rwa [MulEquiv.orderOf_eq, ← map_pow, ← hneg, Ne, e.apply_eq_iff_eq]

/-- **Factor extraction** ([Shor][Shor1997], §5): if a unit `x` modulo `N` has even order `r`
and `x ^ (r / 2) ≠ -1`, then `gcd(x ^ (r / 2) - 1, N)` is a nontrivial factor of `N`, computed on
the least nonnegative residue of `x ^ (r / 2)`. -/
theorem one_lt_gcd_pow_half_sub_one {N : ℕ} [NeZero N] {x : (ZMod N)ˣ} (he : Even (orderOf x))
    (hne : x ^ (orderOf x / 2) ≠ -1) :
    1 < Nat.gcd (((x ^ (orderOf x / 2) : (ZMod N)ˣ) : ZMod N).val - 1) N ∧
      Nat.gcd (((x ^ (orderOf x / 2) : (ZMod N)ˣ) : ZMod N).val - 1) N < N := by
  set z := x ^ (orderOf x / 2)
  have hr := orderOf_pos x
  have hz1 : z ≠ 1 := pow_ne_one_of_lt_orderOf (by obtain ⟨k, hk⟩ := he; omega)
    (Nat.div_lt_self hr (by norm_num))
  have hz2 : z ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp he), pow_orderOf_eq_one]
  have hval : (((z : ZMod N).val : ℕ) : ZMod N) = z := ZMod.natCast_zmod_val _
  refine Cslib.Crypto.gcd_sub_one_proper_of_sq_modEq_one ?_ ?_ ?_
  · rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    rw [hval, ← Units.val_pow_eq_pow_val, hz2, Units.val_one]
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, hval]
    exact fun h => hz1 (Units.ext h)
  · rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    rw [hval]
    exact fun h => hne (Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination h))

/-- **Miller's reduction** ([Shor][Shor1997], §5): if `N` is odd and not a prime power, then at
least half of the units `x` modulo `N` have even order `r` with `x ^ (r / 2) ≠ -1`. -/
theorem totient_le_two_mul_card_splitting {N : ℕ} [NeZero N] (hodd : Odd N) (h1 : 1 < N)
    (hpp : ¬ IsPrimePow N) :
    Nat.totient N ≤ 2 * #{x : (ZMod N)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime h1.ne'
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ≠ 2 := fun h => by
    rw [h] at hpN; exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hpN)
  have hN0 : N ≠ 0 := NeZero.ne N
  set k := N.factorization p
  have hk : 0 < k := hp.factorization_pos_of_dvd hN0 hpN
  set A := p ^ k
  set B := N / A
  have hAB : A * B = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcop : A.Coprime B := (Nat.coprime_ordCompl hp hN0).pow_left k
  have hA : 2 < A := lt_of_lt_of_le (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
    (Nat.le_self_pow hk.ne' p)
  have hBodd : Odd B := Odd.of_dvd_nat hodd ⟨A, by rw [mul_comm, hAB]⟩
  have hB1 : B ≠ 1 := fun h => hpp ⟨p, k, hp.prime, hk, by rw [← hAB, h, mul_one]⟩
  have hB : 2 < B := by
    have : B ≠ 0 := fun h => hN0 (by rw [← hAB, h, mul_zero])
    obtain ⟨j, hj⟩ := hBodd; omega
  have : IsCyclic (ZMod A)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  have : NeZero A := ⟨by omega⟩
  have : NeZero B := ⟨by omega⟩
  clear_value A B
  subst hAB
  have h := two_mul_card_bad_le_of_mul hcop hA hB
  have hsplit := card_filter_add_card_filter_not (s := univ)
    (fun x : (ZMod (A * B))ˣ => Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1)
  rw [card_univ, ZMod.card_units_eq_totient] at hsplit
  omega

end Cslib.Quantum
