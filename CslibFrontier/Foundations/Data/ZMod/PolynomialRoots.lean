/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Polynomial/Roots.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Foundations.Data.ZMod.Multiples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Root counts of polynomials over `ZMod n`

Over a field, a nonzero polynomial has at most `natDegree` roots (`Polynomial.card_roots'`). Over
`ZMod n` with composite `n` it can have many more: `(n / p) * X` vanishes on every multiple of a
prime `p ∣ n`. This file proves the general bound: a nonzero `f : (ZMod n)[X]` has at most
`f.natDegree * (n / n.minFac)` roots. The proof writes an integer lift of `f` as `p ^ j * G` for a
prime `p ∣ n` such that `G` is nonzero modulo `p`, and counts the residues of `ZMod n` above the at
most `f.natDegree` roots of `G` in `ZMod p`.

## Main results

* `Cslib.ForMathlib.ZMod.card_filter_castHom_eq`: every fibre of the reduction `ZMod n → ZMod d`,
  for `d ∣ n`, has `n / d` elements.
* `ZMod.card_filter_eval_eq_zero_le`: the root bound `f.natDegree * (n / n.minFac)`.
* `Cslib.ForMathlib.Nat.minFac_mul_pow`: for primes `p < q` and `ζ ≠ 0`, the smallest prime factor
  of `(p * q) ^ ζ` is `p`, which evaluates the bound for the moduli of Damgård–Jurik encryption. Its
  Mathlib destination is `Mathlib/Data/Nat/Prime/Pow.lean`, beside `Nat.pow_minFac`.
-/

public section

open Finset Polynomial

section

open _root_.ZMod

namespace Cslib.ForMathlib.ZMod

/-- Reducing `ZMod n` modulo a divisor `d` has fibres of size exactly `n / d`. The fibre over `0`
is `ZMod.card_filter_dvd_val`; the others are its translates. -/
theorem card_filter_castHom_eq {n d : ℕ} [NeZero n] (hd : d ∣ n) (r : ZMod d) :
    #{x : ZMod n | castHom hd (ZMod d) x = r} = n / d := by
  have : NeZero d := ⟨fun h0 => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))⟩
  rw [← card_filter_dvd_val hd]
  refine card_equiv (Equiv.addRight (-(r.val : ZMod n))) fun x => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
  rw [← natCast_eq_zero_iff, ← cast_eq_val, ← castHom_apply (h := hd), map_add, map_neg,
    map_natCast, natCast_zmod_val, add_neg_eq_zero]

end Cslib.ForMathlib.ZMod

end

namespace ZMod

/-- An integer not divisible by `n ≠ 0` is not divisible by some prime power dividing `n`. -/
private theorem exists_prime_pow_dvd_not_dvd {n : ℕ} {c : ℤ} (hn0 : n ≠ 0) (hc : ¬(n : ℤ) ∣ c) :
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ n ∧ ¬(p : ℤ) ^ e ∣ c := by
  have hc0 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h => hc (h ▸ dvd_zero _)
  have hm : ¬n ∣ c.natAbs := fun h => hc (Int.natCast_dvd.mpr h)
  rw [← Nat.factorization_le_iff_dvd hn0 hc0, Finsupp.le_def] at hm
  push Not at hm
  obtain ⟨p, hp⟩ := hm
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸
    Finsupp.mem_support_iff.mpr (Nat.ne_zero_of_lt hp))
  exact ⟨p, n.factorization p, hpp, Nat.ordProj_dvd n p, fun h => hp.not_ge
    ((hpp.pow_dvd_iff_le_factorization hc0).mp (Int.natCast_dvd.1 (by exact_mod_cast h)))⟩

/-- **Root bound over `ZMod n`.** A nonzero polynomial `f` over `ZMod n` has at most
`f.natDegree * (n / n.minFac)` roots. For prime `n` this is the usual bound `f.natDegree`. -/
theorem card_filter_eval_eq_zero_le {n : ℕ} [NeZero n] {f : (ZMod n)[X]} (hf : f ≠ 0) :
    #{x : ZMod n | f.eval x = 0} ≤ f.natDegree * (n / n.minFac) := by
  classical
  obtain ⟨F, hFmap, hFdeg⟩ : ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod n)) = f ∧
      F.degree = f.degree :=
    exists_degree_eq_of_mem_lifts ((lifts_iff_coeff_lifts f).2 fun k =>
      ZMod.intCast_surjective (f.coeff k))
  obtain ⟨i, hi⟩ : ∃ i, ¬(n : ℤ) ∣ F.coeff i := by
    by_contra! h
    apply hf
    rw [← hFmap]
    ext i
    rw [coeff_map, coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h i
  obtain ⟨p, e, hp, hpe, hnot⟩ := exists_prime_pow_dvd_not_dvd (NeZero.ne n) hi
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, -, hme, ⟨G, hG⟩, hndvd⟩ :=
    Nat.exists_and_not_succ (P := fun k => C ((p : ℤ) ^ k) ∣ F) (Nat.zero_le e) (by simp)
      fun h => hnot ((C_dvd_iff_dvd_coeff _ _).1 h i)
  have hpow0 : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hGmap : G.map (Int.castRingHom (ZMod p)) ≠ 0 := fun h0 =>
    hndvd <| by
      rw [hG, pow_succ, C_mul]
      exact mul_dvd_mul_left _ <| (C_dvd_iff_dvd_coeff _ _).2 fun j =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 <| by
          simpa only [coeff_map, eq_intCast, coeff_zero] using congrArg (·.coeff j) h0
  have hGdeg : (G.map (Int.castRingHom (ZMod p))).natDegree ≤ f.natDegree := by
    rw [← natDegree_eq_of_degree_eq hFdeg, hG, natDegree_C_mul hpow0]
    exact natDegree_map_le
  have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by omega)) hpe
  set g := ZMod.castHom hpn (ZMod p)
  set s : Finset (ZMod n) := {x : ZMod n | f.eval x = 0}
  have hfib : s.image g ⊆ (G.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    refine Finset.image_subset_iff.2 fun x hx => ?_
    rw [Multiset.mem_toFinset, mem_roots hGmap, IsRoot, ZMod.castHom_apply, ZMod.cast_eq_val,
      ← Int.cast_natCast, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx' : (n : ℤ) ∣ F.eval (x.val : ℤ) := by
      have h := congrArg (Polynomial.eval ((x.val : ℤ) : ZMod n)) hFmap
      simp only [eval_intCast_map, eq_intCast] at h
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, (Finset.mem_filter.mp hx).2,
        ZMod.intCast_zmod_eq_zero_iff_dvd] using h
    have h1 : (p : ℤ) ^ m * p ∣ (p : ℤ) ^ m * G.eval (x.val : ℤ) := by
      rw [← pow_succ, ← eval_C (a := (p : ℤ) ^ m) (x := (x.val : ℤ)), ← eval_mul, ← hG]
      exact dvd_trans (pow_dvd_pow (p : ℤ) hme) (dvd_trans (Int.natCast_dvd_natCast.mpr hpe) hx')
    exact (mul_dvd_mul_iff_left hpow0).1 h1
  have h1 : s.card ≤ n / p * (s.image g).card :=
    Finset.card_le_mul_card_image s _ fun a _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))).trans
        (Cslib.ForMathlib.ZMod.card_filter_castHom_eq hpn a).le
  have h2 : (s.image g).card ≤ f.natDegree :=
    (Finset.card_le_card hfib).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans hGdeg))
  have h3 : n / p ≤ n / n.minFac :=
    Nat.div_le_div_left (Nat.minFac_le_of_dvd hp.two_le hpn) (Nat.minFac_pos n)
  exact (h1.trans (Nat.mul_le_mul h3 h2)).trans_eq (mul_comm _ _)

end ZMod

/-- For primes `p < q` and `ζ ≠ 0`, the smallest prime factor of `(p * q) ^ ζ` is `p`. -/
theorem Cslib.ForMathlib.Nat.minFac_mul_pow {p q ζ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hζ : ζ ≠ 0) :
    ((p * q) ^ ζ).minFac = p := by
  rw [Nat.pow_minFac hζ]
  have hmin := Nat.minFac_prime (one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le).ne'
  rcases hmin.dvd_mul.1 (Nat.minFac_dvd _) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hmin hp).1 h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hmin hq).1 h ▸
      Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)) hpq.not_ge
