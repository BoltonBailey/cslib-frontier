/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/` next to `FermatPsp`)

public import CslibFrontier.Foundations.NumberTheory.Primality.Witness
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
import CslibFrontier.Foundations.Algebra.Group.IteratedPowEqOne
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import Mathlib.FieldTheory.Finite.Basic

/-!
# Strong liars and the Miller–Rabin bound

Write `n - 1 = 2 ^ s * t` with `t` odd. The Miller–Rabin test [Rabin][Rabin1980] declares an odd
`n > 1` composite when a random base `a` has `a ^ t ≠ 1` and `a ^ (2 ^ i * t) ≠ -1` for every
`i < s` modulo `n`. The bases that pass are the **strong liars**. Modulo a prime every nonzero
residue is a strong liar, because the only square roots of `1` are `±1`. Modulo an odd composite
`n`, the strong liars lie in a proper subgroup of `(ZMod n)ˣ`: for the largest `j < s` such that
some unit has `b ^ (2 ^ j * t) = -1`, the units whose `2 ^ j * t`-th power is `±1`. Hence at most
half of the units are strong liars. The sharper Rabin–Monier bound `φ(n) / 4` for `n ≠ 9` is in
`CslibFrontier.Foundations.NumberTheory.Primality.RabinMonier`.

## Main definitions

* `ZMod.IsStrongLiar n a`: `a` passes the Miller–Rabin test modulo `n`.
* `ZMod.powEqOneOrNegOne n m`: the subgroup of units whose `m`-th power is `±1`.

## Main results

* `ZMod.isStrongLiar_of_prime`: modulo a prime, every nonzero residue is a strong liar.
* `ZMod.IsStrongLiar.isUnit`: for `n > 1`, a strong liar is a unit.
* `ZMod.one_isStrongLiar`: `(1 : ZMod n)` is a strong liar for every `n`.
* `ZMod.neg_one_isStrongLiar`: for every odd `n`, `(-1 : ZMod n)` is a strong liar.
* `ZMod.exists_pow_eq_neg_one_forall_isStrongLiar`: for odd `n > 1`, there is an `m` with
  `2 m ∣ n - 1` and a unit `b` with `b ^ m = -1` such that every strong liar lies in
  `powEqOneOrNegOne n m`.
* `ZMod.card_isStrongLiar_le_card`: the strong liars number at most the elements of any subgroup
  of the units that contains them.
* `ZMod.exists_subgroup_ne_top_isStrongLiar`: modulo an odd composite, the strong liars lie in a
  proper subgroup of the units.
* `ZMod.two_mul_card_isStrongLiar_le`: modulo an odd composite `n`, twice the number of strong
  liars is at most `φ(n)`.

## References

* [M. O. Rabin, *Probabilistic algorithm for testing primality*][Rabin1980]
* [R. Motwani, P. Raghavan, *Randomized Algorithms*][MotwaniRaghavan95]
-/

public section

namespace ZMod

open Cslib.ForMathlib.ZMod

/-- `a` is a **strong liar** for `n`: writing `n - 1 = 2 ^ s * t` with `t` odd, `a ^ t = 1` or
`a ^ (2 ^ i * t) = -1` for some `i < s`. -/
def IsStrongLiar (n : ℕ) (a : ZMod n) : Prop :=
  a ^ ordCompl[2] (n - 1) = 1 ∨
    ∃ i < (n - 1).factorization 2, a ^ (2 ^ i * ordCompl[2] (n - 1)) = -1

theorem isStrongLiar_iff {n : ℕ} {a : ZMod n} :
    IsStrongLiar n a ↔ a ^ ordCompl[2] (n - 1) = 1 ∨
      ∃ i < (n - 1).factorization 2, a ^ (2 ^ i * ordCompl[2] (n - 1)) = -1 :=
  Iff.rfl

instance (n : ℕ) : DecidablePred (IsStrongLiar n) := fun _ =>
  decidable_of_iff' _ isStrongLiar_iff

/-- For `n > 1`, a strong liar is a unit. -/
theorem IsStrongLiar.isUnit {n : ℕ} (h1 : 1 < n) {a : ZMod n} (h : IsStrongLiar n a) :
    IsUnit a := by
  have ht : ordCompl[2] (n - 1) ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
  rcases h with h | ⟨i, _, h⟩
  · exact IsUnit.of_pow_eq_one h ht
  · exact (isUnit_pow_iff (by positivity)).1 (h ▸ isUnit_one.neg)

private theorem neg_one_pow_ordCompl {n : ℕ} (hodd : Odd n) (h1 : 1 < n) :
    0 < (n - 1).factorization 2 ∧ (-1 : ZMod n) ^ ordCompl[2] (n - 1) = -1 := by
  have hs0 : 0 < (n - 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) (Nat.Odd.sub_odd hodd odd_one).two_dvd
  have htodd : ¬ 2 ∣ ordCompl[2] (n - 1) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  exact ⟨hs0, Odd.neg_one_pow (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 htodd))⟩

/-- `(1 : ZMod n)` is a strong liar for every `n : ℕ`. -/
theorem one_isStrongLiar {n : ℕ} : IsStrongLiar n (1 : ZMod n) :=
  Or.inl (one_pow _)

/-- For every odd `n`, `(-1 : ZMod n)` is a strong liar (`n = 1` reduces to `one_isStrongLiar`). -/
theorem neg_one_isStrongLiar {n : ℕ} (hodd : Odd n) :
    IsStrongLiar n (-1 : ZMod n) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with h1 | h1
  · rw [← h1]
    simpa [Subsingleton.elim (-1 : ZMod 1) 1] using (one_isStrongLiar (n := 1))
  · obtain ⟨hs0, hneg1⟩ := neg_one_pow_ordCompl hodd h1
    exact Or.inr ⟨0, hs0, by rwa [pow_zero, one_mul]⟩

/-- **Strong liars modulo a prime**: modulo a prime, every nonzero residue is a strong liar. Going
down from `a ^ (p - 1) = 1` by square roots, each is `1` or `-1`. -/
theorem isStrongLiar_of_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    IsStrongLiar p a := by
  by_cases hx : a ^ ordCompl[2] (p - 1) = 1
  · exact Or.inl hx
  · have hpow : (a ^ ordCompl[2] (p - 1)) ^ (2 ^ (p - 1).factorization 2) = 1 := by
      rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      exact ZMod.pow_card_sub_one_eq_one ha
    obtain ⟨j, hj, hjne, hjsq⟩ := exists_pow_pow_ne_one_pow_eq_one hx hpow
    refine Or.inr ⟨j, hj, ?_⟩
    rw [mul_comm, pow_mul]
    exact (sq_eq_one_iff.mp hjsq).resolve_left hjne

/-- The units whose `m`-th power is `1` or `-1`. -/
def powEqOneOrNegOne (n m : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {a | a ^ m = 1 ∨ a ^ m = -1}
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;> simp [mul_pow, ha, hb]
  one_mem' := by simp
  inv_mem' := by
    rintro a (ha | ha) <;> simp [inv_pow, ha]

theorem mem_powEqOneOrNegOne {n m : ℕ} {a : (ZMod n)ˣ} :
    a ∈ powEqOneOrNegOne n m ↔ a ^ m = 1 ∨ a ^ m = -1 :=
  Iff.rfl

/-- **The exponent of the strong-liar test.** For odd `n > 1`, write `n - 1 = 2 ^ s * t` with `t`
odd and take the largest `j < s` such that some unit `b` has `b ^ (2 ^ j * t) = -1` (`j = 0` works
with `b = -1`). Then `m = 2 ^ j * t` has `2 m ∣ n - 1`, `b ^ m = -1`, and every strong liar `a`
has `a ^ m = ±1`. -/
theorem exists_pow_eq_neg_one_forall_isStrongLiar {n : ℕ} (hodd : Odd n) (h1 : 1 < n) :
    ∃ m, 2 * m ∣ n - 1 ∧ (∃ b : (ZMod n)ˣ, b ^ m = -1) ∧
      ∀ a : (ZMod n)ˣ, IsStrongLiar n a → a ∈ powEqOneOrNegOne n m := by
  classical
  have hst : 2 ^ (n - 1).factorization 2 * ordCompl[2] (n - 1) = n - 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2
  obtain ⟨hs0, hneg1⟩ := neg_one_pow_ordCompl hodd h1
  set s := (n - 1).factorization 2 with hs
  set t := ordCompl[2] (n - 1) with ht
  obtain ⟨j, -, hj_le, ⟨b, hb⟩, hj_max⟩ := Nat.exists_greatest_between
    (P := fun i => ∃ b : (ZMod n)ˣ, b ^ (2 ^ i * t) = -1) (Nat.zero_le (s - 1))
    ⟨-1, Units.ext (by simpa [pow_zero, one_mul] using hneg1)⟩
  refine ⟨2 ^ j * t, ?_, ⟨b, hb⟩, fun a ha => ?_⟩
  · rw [← mul_assoc, ← pow_succ', ← hst]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) t
  · rcases ha with ha | ⟨i, his, hi⟩
    · left
      have : a ^ t = 1 := Units.ext (by simpa using ha)
      rw [mul_comm, pow_mul, this, one_pow]
    · have hi' : a ^ (2 ^ i * t) = -1 := Units.ext (by simpa using hi)
      have hij : i ≤ j :=
        Nat.not_lt.mp fun hlt => hj_max i hlt (Nat.le_sub_one_of_lt his) ⟨a, hi'⟩
      rcases hij.lt_or_eq with hlt | rfl
      · left
        obtain ⟨d, hd⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
        rw [hd, show 2 ^ (i + 1 + d) * t = (2 ^ i * t) * (2 * 2 ^ d) by ring, pow_mul, hi',
          pow_mul]
        simp
      · exact Or.inr hi'

/-- **Strong liars of a composite**: modulo an odd composite `n`, the strong liars lie in a proper
subgroup of the units, namely `powEqOneOrNegOne n m` for the exponent `m` of
`exists_pow_eq_neg_one_forall_isStrongLiar`, which contains every strong liar. If `p ^ 2 ∣ n` for
an odd prime `p`, the unit `1 + n / p` is outside it. Otherwise `n = p q` with `p` an odd prime
coprime to `q > 1`, and the unit that agrees with `b` modulo `p` and is `1` modulo `q` is outside
it. -/
theorem exists_subgroup_ne_top_isStrongLiar {n : ℕ} (hodd : Odd n) (h1 : 1 < n)
    (hn : ¬ n.Prime) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧ ∀ a : (ZMod n)ˣ, IsStrongLiar n a → a ∈ H := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm2, ⟨b, hb⟩, hliar⟩ := exists_pow_eq_neg_one_forall_isStrongLiar hodd h1
  refine ⟨powEqOneOrNegOne n m, ?_, hliar⟩
  have hm : m ∣ n - 1 := (Dvd.intro_left 2 rfl).trans hm2
  intro htop
  rcases Cslib.ForMathlib.Nat.exists_sq_dvd_or_eq_mul_coprime hodd h1 hn with ⟨p, hp, hp2, hpn⟩ |
    ⟨p, q, rfl, hp, hp2, hpq, hqodd, hq1⟩
  · obtain ⟨c, hc1, hcn⟩ := exists_unit_pow_of_sq_dvd hp hp2 (NeZero.ne n) hpn
    have hc : c ∈ powEqOneOrNegOne n m := htop ▸ Subgroup.mem_top c
    rcases hc with hc | hc
    · have hpm := (hc1 _ (by simpa using congrArg Units.val hc)).trans hm
      have hpn' : p ∣ n := (Dvd.intro_left _ rfl : p ∣ p ^ 2).trans hpn
      exact hp.not_dvd_one (Nat.sub_sub_self h1.le ▸ Nat.dvd_sub hpn' hpm)
    · exact hcn _ (by simpa using congrArg Units.val hc)
  · have : NeZero q := ⟨by omega⟩
    obtain ⟨c, hcp, hcq⟩ := exists_unit_castHom_eq hpq
      (Units.map (castHom (dvd_mul_right p q) (ZMod p)).toMonoidHom b) 1
    have hc : c ∈ powEqOneOrNegOne (p * q) m := htop ▸ Subgroup.mem_top c
    rcases hc with hc | hc
    · have h' := congrArg (fun u : (ZMod (p * q))ˣ =>
        castHom (dvd_mul_right p q) (ZMod p) (u : ZMod (p * q))) hc
      have hb' := congrArg (fun u : (ZMod (p * q))ˣ =>
        castHom (dvd_mul_right p q) (ZMod p) (u : ZMod (p * q))) hb
      simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one, Units.val_neg,
        map_neg] at h' hb'
      rw [hcp, Units.coe_map] at h'
      simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at h'
      exact neg_one_ne_one_of_odd (hp.odd_of_ne_two hp2) hp.one_lt (hb'.symm.trans h')
    · have h' := congrArg (fun u : (ZMod (p * q))ˣ =>
        castHom (dvd_mul_left q p) (ZMod q) (u : ZMod (p * q))) hc
      simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one, Units.val_neg,
        map_neg, hcq, one_pow] at h'
      exact neg_one_ne_one_of_odd hqodd hq1 h'.symm

/-- The strong liars modulo `n > 1` number at most the elements of any subgroup of the units that
contains them. -/
theorem card_isStrongLiar_le_card {n : ℕ} [NeZero n] (h1 : 1 < n) {H : Subgroup (ZMod n)ˣ}
    (hsub : ∀ a : (ZMod n)ˣ, IsStrongLiar n a → a ∈ H) :
    (Finset.univ.filter (IsStrongLiar n)).card ≤ Nat.card H := by
  classical
  let f : {a // IsStrongLiar n a} → H := fun a =>
    ⟨(a.property.isUnit h1).unit, hsub _ (by simpa using a.property)⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (by
    simpa [f] using congrArg (fun x : H => ((x : (ZMod n)ˣ) : ZMod n)) h)
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hle
  convert hle using 2

/-- **The Miller–Rabin bound**: modulo an odd composite `n`, at most half of the units are strong
liars. -/
theorem two_mul_card_isStrongLiar_le {n : ℕ} [NeZero n] (hodd : Odd n) (h1 : 1 < n)
    (hn : ¬ n.Prime) : 2 * (Finset.univ.filter (IsStrongLiar n)).card ≤ n.totient := by
  obtain ⟨H, hH, hsub⟩ := exists_subgroup_ne_top_isStrongLiar hodd h1 hn
  have hle := card_isStrongLiar_le_card h1 hsub
  have := Cslib.ForMathlib.Subgroup.two_mul_card_le_of_ne_top hH
  rw [Nat.card_eq_fintype_card (α := (ZMod n)ˣ), ZMod.card_units_eq_totient] at this
  omega

end ZMod
