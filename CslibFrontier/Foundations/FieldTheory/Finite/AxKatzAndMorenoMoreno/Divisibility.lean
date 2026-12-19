/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.PWeightDegree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Nat.DigitSum
import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.Internal
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Ax–Katz and Moreno–Moreno Divisibility Theorems Over All Finite Fields

Proves sharp `q`-adic and `p`-adic zero-count and Hamming-weight divisibility theorems for
multivariate polynomial systems over every finite field `F` (`|F| = q = p ^ f`), via X.-D. Hou's
cyclic base-`q` digit-shift weights and the Teichmüller-lift multinomial method, strictly without
`Real` or `p`-adic completion imports.

## Main results

* `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_common_zeros`: Katz's theorem (1971).
* `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_eq_zero`: Ax's theorem (1964).
* `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_ne_zero`: Ax–McEliece Hamming-weight
  divisibility.
* `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`: Moreno–Moreno's
  `p`-weight theorem (1995).
* `Cslib.FieldTheory.Finite.zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`: `ZMod p`
  specialization of Moreno–Moreno's theorem.
* `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le`: `p`-weight
  Hamming-weight divisibility.
* `Cslib.FieldTheory.Finite.prime_pow_max_dvd_ncard_common_zeros`: unified maximum of Katz and
  Moreno–Moreno valuations.

## References

* J. Ax, *Zeroes of polynomials over finite fields*, Amer. J. Math. 86 (1964), 255–261.
* N. M. Katz, *On a theorem of Ax*, Amer. J. Math. 93 (1971), 485–499.
* O. Moreno and C. J. Moreno, *Improvements of the Chevalley–Warning and the Ax–Katz theorems*,
  Amer. J. Math. 117 (1995), 241–244.
* X.-D. Hou, *A note on the proof of a theorem of Katz*, Finite Fields Appl. 11 (2005), 316–319.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

universe u

section DivisibilityHelpers

/-! ### Base-`p` digit-sum carry bounds -/

private theorem sum_digits_add_le (p a b : ℕ) :
    (Nat.digits p (a + b)).sum ≤ (Nat.digits p a).sum + (Nat.digits p b).sum := by
  simpa [Fin.sum_univ_two] using Nat.sum_digits_sum_le p (univ : Finset (Fin 2)) ![a, b]

private theorem sum_digits_mul_le {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∀ b : ℕ, (Nat.digits p (a * b)).sum ≤ (Nat.digits p a).sum * (Nat.digits p b).sum := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have hb_eq : a * b = (b % p) * a + (a * (b / p)) * p ^ 1 := by
        have := Nat.mod_add_div b p
        calc a * b = a * (b % p + p * (b / p)) := by rw [this]
          _ = (b % p) * a + (a * (b / p)) * p ^ 1 := by ring
      have hmul_nat : (Nat.digits p ((b % p) * a)).sum ≤ (b % p) * (Nat.digits p a).sum := by
        simpa [sum_const, card_range, smul_eq_mul] using
          Nat.sum_digits_sum_le p (range (b % p)) (fun _ => a)
      calc (Nat.digits p (a * b)).sum
          ≤ (Nat.digits p ((b % p) * a)).sum + (Nat.digits p ((a * (b / p)) * p ^ 1)).sum :=
            hb_eq ▸ sum_digits_add_le p _ _
        _ ≤ (b % p) * (Nat.digits p a).sum + (Nat.digits p a).sum * (Nat.digits p (b / p)).sum := by
            rw [Nat.sum_digits_mul_pow (by omega)]
            exact Nat.add_le_add hmul_nat (ih (b / p) (Nat.div_lt_self hb (by omega)))
        _ = (Nat.digits p a).sum * (Nat.digits p b).sum := by
            rw [Nat.sum_digits_eq_mod_add_div p b]
            ring

private theorem mul_sub_one_le_sum_digits_of_pow_sub_one_dvd {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) :
    ∀ {u : ℕ}, 0 < u → (p ^ f - 1) ∣ u → f * (p - 1) ≤ (Nat.digits p u).sum := by
  have hpf2 : 2 ≤ p ^ f := hp.trans (Nat.le_self_pow (by omega) p)
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu hdvd
    by_cases hlt : u < p ^ f
    · have hge := Nat.le_of_dvd hu hdvd
      rw [show u = p ^ f - 1 by omega, sum_digits_pow_sub_one hp f]
    · set b := u % p ^ f
      set a := u / p ^ f
      have hb_lt : b < p ^ f := Nat.mod_lt u (by omega)
      have ha_pos : 0 < a := Nat.div_pos (by omega) (by omega)
      have hu_eq : b + p ^ f * a = u := Nat.mod_add_div u (p ^ f)
      rw [← hu_eq, sum_digits_add_mul_pow hp f a b hb_lt]
      have hu'_lt : b + a < u := by
        have := Nat.mul_le_mul_right a hpf2
        omega
      have hu'_dvd : (p ^ f - 1) ∣ (b + a) := by
        have hsplit : (b + a) + (p ^ f - 1) * a = u := by
          rw [Nat.sub_mul, one_mul, ← hu_eq]
          have : 1 * a ≤ p ^ f * a := Nat.mul_le_mul_right a (by omega)
          omega
        exact (Nat.dvd_add_left ⟨a, rfl⟩).mp (hsplit.symm ▸ hdvd)
      exact (ih (b + a) hu'_lt (Nat.add_pos_right b ha_pos) hu'_dvd).trans
        (sum_digits_add_le p b a)

/-! ### Hou's cyclic base-`q` shifted weights -/

private def houWeight (p f : ℕ) (ℓ : Fin f) (k : ℕ) : ℕ :=
  ((Nat.digits (p ^ f) k).map fun a => redExp (p ^ f) (p ^ ℓ.val * a)).sum

private theorem houWeight_eq_mod_add_div {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (k : ℕ) :
    houWeight p f ℓ k =
      redExp (p ^ f) (p ^ ℓ.val * (k % p ^ f)) + houWeight p f ℓ (k / p ^ f) := by
  have hq : 2 ≤ p ^ f := hp.trans (Nat.le_self_pow (by omega) p)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [houWeight]
  · rw [houWeight, Nat.digits_def' (by omega) hk, List.map_cons, List.sum_cons, ← houWeight]

private theorem houWeight_eq_zero_iff {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (k : ℕ) : houWeight p f ℓ k = 0 ↔ k = 0 := by
  have hq : 2 ≤ p ^ f := hp.trans (Nat.le_self_pow (by omega) p)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight]
    · rw [houWeight_eq_mod_add_div hp hf ℓ k]
      refine ⟨fun h0 => ?_, fun hk0 => by omega⟩
      have hdiv0 : k / p ^ f = 0 := (ih (k / p ^ f) (Nat.div_lt_self hk (by omega))).mp (by omega)
      have hmod0 : p ^ ℓ.val * (k % p ^ f) = 0 := by
        by_contra hne
        have h1 : redExp (p ^ f) (p ^ ℓ.val * (k % p ^ f)) = 0 := by omega
        simp only [redExp, hne, ↓reduceIte] at h1
        omega
      have hrem0 : k % p ^ f = 0 :=
        (mul_eq_zero.mp hmod0).resolve_left (Nat.pow_pos (by omega)).ne'
      have := Nat.mod_add_div k (p ^ f)
      rw [hrem0, hdiv0] at this
      omega

private theorem houWeight_mod_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) : ∀ k : ℕ, houWeight p f ℓ k % (p ^ f - 1) = (p ^ ℓ.val * k) % (p ^ f - 1) := by
  have hq : 2 ≤ p ^ f := hp.trans (Nat.le_self_pow (by omega) p)
  set m := p ^ f - 1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight]
    · rw [houWeight_eq_mod_add_div hp hf ℓ k, Nat.add_mod, redExp_mod_eq,
        ih (k / p ^ f) (Nat.div_lt_self hk (by omega)), ← Nat.add_mod]
      have hk_decomp : p ^ ℓ.val * k =
          (p ^ ℓ.val * (k % p ^ f) + p ^ ℓ.val * (k / p ^ f)) +
            m * (p ^ ℓ.val * (k / p ^ f)) := by
        set r := k % p ^ f
        set qk := k / p ^ f
        have hmd : r + p ^ f * qk = k := Nat.mod_add_div k (p ^ f)
        rw [← hmd, show p ^ f = m + 1 by omega]
        ring
      conv_rhs => rw [hk_decomp]
      rw [Nat.add_mul_mod_self_left]

private theorem sum_houWeight_mul_mod_eq {ι : Type*} {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (s : Finset ι) (a b : ι → ℕ) :
    (∑ x ∈ s, houWeight p f ℓ (a x) * b x) % (p ^ f - 1) =
      (p ^ ℓ.val * ∑ x ∈ s, a x * b x) % (p ^ f - 1) := by
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.mul_sum, Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.mul_mod, houWeight_mod_eq hp hf ℓ (a x), ← Nat.mul_mod, mul_assoc]

private theorem base_p_decomp {p : ℕ} (hp : 2 ≤ p) :
    ∀ (f a : ℕ), a < p ^ f →
      a = (∑ t ∈ range f, ((a / p ^ t) % p) * p ^ t) ∧
      (Nat.digits p a).sum = ∑ t ∈ range f, ((a / p ^ t) % p)
  | 0, a, ha => by
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp
  | f + 1, a, ha => by
    have hdiv_lt : a / p < p ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa only [pow_succ] using ha
    obtain ⟨heq, hds⟩ := base_p_decomp hp f (a / p) hdiv_lt
    rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hshift (t : ℕ) : (a / p ^ (t + 1)) % p = ((a / p) / p ^ t) % p := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [(Nat.mod_add_div a p).symm, add_comm, heq, Finset.mul_sum]
      exact congrArg (· + a % p) <| Finset.sum_congr rfl fun t _ => by
        rw [hshift t, pow_succ']
        ring
    · rw [Nat.sum_digits_eq_mod_add_div p a, hds, add_comm]
      exact congrArg (· + a % p) (Finset.sum_congr rfl fun t _ => (hshift t).symm)

/-- Hou's (P3) identity on a single base-`q` digit `a < p ^ f`. -/
private theorem sum_redExp_mul_pow_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    {a : ℕ} (ha : a < p ^ f) :
    (p - 1) * (∑ ℓ : Fin f, redExp (p ^ f) (p ^ ℓ.val * a)) =
      (p ^ f - 1) * (Nat.digits p a).sum := by
  have : NeZero f := ⟨by omega⟩
  have hq2 : 2 ≤ p ^ f := hp.trans (Nat.le_self_pow (by omega) p)
  set m := p ^ f - 1
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp
  · by_cases ha_max : a = m
    · subst ha_max
      have hterm (ℓ : Fin f) : redExp (p ^ f) (p ^ ℓ.val * m) = m :=
        redExp_eq_of_le_of_mod_eq (by omega) le_rfl
          (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (by rw [Nat.mul_mod_left, Nat.mod_self])
      simp only [hterm, sum_const, card_fin, smul_eq_mul, m, sum_digits_pow_sub_one hp f]
      ring
    · obtain ⟨ha_eq, ha_ds⟩ := base_p_decomp hp f a ha
      let c (t : Fin f) : ℕ := (a / p ^ t.val) % p
      have hc_lt (t : Fin f) : c t < p := Nat.mod_lt _ (by omega)
      have ha_fin : a = ∑ t : Fin f, c t * p ^ t.val :=
        (Fin.sum_univ_eq_sum_range (fun t => ((a / p ^ t) % p) * p ^ t) f).symm ▸ ha_eq
      have hds_fin : (Nat.digits p a).sum = ∑ t : Fin f, c t :=
        (Fin.sum_univ_eq_sum_range (fun t => (a / p ^ t) % p) f).symm ▸ ha_ds
      have hgeom_m : (p - 1) * ∑ u : Fin f, p ^ u.val = m := by
        rw [Fin.sum_univ_eq_sum_range (fun u => p ^ u) f, mul_comm,
          geom_sum_mul_of_one_le (by omega) f]
      let r (ℓ : Fin f) : ℕ := ∑ t : Fin f, c t * p ^ (t + ℓ).val
      have hex_pos : ∃ t₀ : Fin f, 1 ≤ c t₀ := by
        obtain ⟨t₀, _, ht₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha_fin ▸ ha_pos.ne')
        exact ⟨t₀, Nat.pos_of_ne_zero (left_ne_zero_of_mul ht₀)⟩
      have hex_lt : ∃ t₁ : Fin f, c t₁ < p - 1 := by
        by_contra hall
        push Not at hall
        apply ha_max
        rw [ha_fin, Finset.sum_congr rfl fun t _ => by
            have := hc_lt t; have := hall t; rw [show c t = p - 1 by omega],
          ← Finset.mul_sum, hgeom_m]
      have hr_pos (ℓ : Fin f) : 1 ≤ r ℓ := by
        obtain ⟨t₀, ht₀⟩ := hex_pos
        exact Nat.succ_le_of_lt <| (Nat.mul_pos ht₀ (Nat.pow_pos (by omega : 0 < p))).trans_le
          (Finset.single_le_sum (f := fun t => c t * p ^ (t + ℓ).val)
            (fun _ _ => Nat.zero_le _) (mem_univ t₀))
      have hr_lt_m (ℓ : Fin f) : r ℓ < m := by
        obtain ⟨t₁, ht₁⟩ := hex_lt
        dsimp only [r]
        refine (Finset.sum_lt_sum (fun t _ =>
          Nat.mul_le_mul_right (p ^ (t + ℓ).val) (by have := hc_lt t; omega))
          ⟨t₁, mem_univ t₁,
            Nat.mul_lt_mul_of_pos_right ht₁ (Nat.pow_pos (by omega : 0 < p))⟩).trans_eq ?_
        rw [show (∑ i : Fin f, (p - 1) * p ^ (i + ℓ).val) = ∑ u : Fin f, (p - 1) * p ^ u.val from
            Equiv.sum_comp (Equiv.addRight ℓ) (fun u : Fin f => (p - 1) * p ^ u.val),
          ← Finset.mul_sum, hgeom_m]
      have hp_pow_mod (k : ℕ) : p ^ k ≡ p ^ (k % f) [MOD m] := by
        have hpf1 : p ^ f ≡ 1 [MOD m] := by
          rw [Nat.ModEq, show p ^ f = 1 + m * 1 by omega, Nat.add_mul_mod_self_left]
        conv_lhs => rw [← Nat.div_add_mod k f, pow_add, pow_mul]
        simpa only [one_pow, one_mul] using (hpf1.pow (k / f)).mul_right (p ^ (k % f))
      have hr_mod (ℓ : Fin f) : (p ^ ℓ.val * a) % m = r ℓ % m := by
        conv_lhs => rw [ha_fin, Finset.mul_sum, Finset.sum_nat_mod]
        conv_rhs => dsimp only [r]; rw [Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show p ^ ℓ.val * (c t * p ^ t.val) = c t * p ^ (t.val + ℓ.val) by rw [pow_add]; ring,
          Fin.val_add]
        exact (hp_pow_mod (t.val + ℓ.val)).mul_left (c t)
      have hredExp_eq (ℓ : Fin f) : redExp (p ^ f) (p ^ ℓ.val * a) = r ℓ :=
        redExp_eq_of_le_of_mod_eq (hr_pos ℓ) (hr_lt_m ℓ).le
          (Nat.mul_pos (Nat.pow_pos (by omega : 0 < p)) ha_pos) (hr_mod ℓ)
      have hswap : (∑ ℓ : Fin f, r ℓ) = (∑ t : Fin f, c t) * (∑ u : Fin f, p ^ u.val) := by
        dsimp only [r]
        rw [Finset.sum_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by
          rw [← Finset.mul_sum]
          exact congrArg (c t * ·) (Equiv.sum_comp (Equiv.addLeft t) (fun u : Fin f => p ^ u.val))
      simp_rw [hredExp_eq]
      rw [hswap, ← mul_assoc, mul_comm (p - 1), mul_assoc, hgeom_m, mul_comm, hds_fin]

private theorem sum_houWeight_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) :
    ∀ k : ℕ, (p - 1) * (∑ ℓ : Fin f, houWeight p f ℓ k) =
      (p ^ f - 1) * (Nat.digits p k).sum := by
  have hq : 2 ≤ p ^ f := hp.trans (Nat.le_self_pow (by omega) p)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight]
    · simp_rw [houWeight_eq_mod_add_div hp hf _ k]
      rw [Finset.sum_add_distrib, mul_add,
        sum_redExp_mul_pow_eq hp hf (Nat.mod_lt k (by omega)),
        ih (k / p ^ f) (Nat.div_lt_self hk (by omega)), ← mul_add]
      congr 1
      conv_rhs => rw [← Nat.mod_add_div k (p ^ f)]
      exact (sum_digits_add_mul_pow hp f (k / p ^ f) (k % p ^ f) (Nat.mod_lt k (by omega))).symm

/-! ### Combinatorial double-counting and complement-counting helpers -/

private theorem card_zero_add_card_pos_eq_n {n : ℕ} (g : Fin n → ℕ) :
    (univ.filter fun v : Fin n => g v = 0).card +
      (univ.filter fun v : Fin n => 0 < g v).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v : Fin n => g v = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rwa [show (univ.filter fun v : Fin n => ¬ (g v = 0)) = univ.filter fun v : Fin n => 0 < g v by
    ext v; simp only [mem_filter, mem_univ, true_and]; omega] at h

private theorem card_mul_le_sum_mul_sum {α β γ : Type*} (s : Finset α) (I : Finset β)
    (t : β → Finset γ) (a : β → γ → ℕ) (b : γ → α → ℕ) {c : ℕ} {d : β → ℕ}
    (hc : ∀ v ∈ s, c ≤ ∑ i ∈ I, ∑ m ∈ t i, a i m * b m v)
    (hd : ∀ i ∈ I, ∀ m ∈ t i, ∑ v ∈ s, b m v ≤ d i) :
    s.card * c ≤ ∑ i ∈ I, d i * ∑ m ∈ t i, a i m := by
  calc s.card * c
      = ∑ _v ∈ s, c := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ s, ∑ i ∈ I, ∑ m ∈ t i, a i m * b m v := Finset.sum_le_sum hc
    _ = ∑ i ∈ I, ∑ m ∈ t i, a i m * ∑ v ∈ s, b m v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ i ∈ I, ∑ m ∈ t i, a i m * d i :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m hm =>
          Nat.mul_le_mul_left _ (hd i hi m hm)
    _ = ∑ i ∈ I, d i * ∑ m ∈ t i, a i m :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, mul_comm]

private theorem div_le_add_div_of_le {x y z d : ℕ} (hd : 1 ≤ d) (hxy : x ≤ y + z) :
    (x + d - 1) / d ≤ y + (z + d - 1) / d := by
  rw [show y + (z + d - 1) / d = (z + d - 1 + d * y) / d by
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < d), add_comm]]
  have hy : y ≤ d * y := Nat.le_mul_of_pos_left y hd
  exact Nat.div_le_div_right (by omega)

private theorem sub_sum_mul_le_of_mul_le_sum_mul {ι : Type*} (I : Finset ι)
    {n b D : ℕ} {d s : ι → ℕ} (hd : ∀ i ∈ I, d i ≤ D)
    (h : n * b ≤ ∑ i ∈ I, d i * s i) :
    (n - ∑ i ∈ I, d i) * b ≤ D * ∑ i ∈ I, (s i - b) := by
  have hbound : ∑ i ∈ I, d i * s i ≤ (∑ i ∈ I, d i) * b + D * ∑ i ∈ I, (s i - b) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi =>
      (Nat.mul_le_mul_left _ (by omega : s i ≤ b + (s i - b))).trans <|
        (Nat.mul_add (d i) b (s i - b)).le.trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hd i hi)) _)
  rw [Nat.sub_mul]
  omega

private theorem houWeight_multinomial_lower_bound {F : Type u} [Field F]
    {p f n r D t : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) (hD : 1 ≤ D)
    (P : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i) (hdD : ∀ i : Fin r, d i ≤ D)
    (I : Finset (Fin r)) (k : Fin r → (Fin n →₀ ℕ) → ℕ)
    (hk_sum : ∀ i ∈ I, ∑ m ∈ (P i).support, k i m = (p ^ f) ^ t * (p ^ f - 1))
    (hu_dvd : ∀ v : Fin n, (p ^ f - 1) ∣ ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v)
    (ℓ : Fin f) :
    let V₁ := univ.filter fun v : Fin n => 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
    ((V₁.card - ∑ i ∈ I, d i + D - 1) / D + I.card) * (p ^ f - 1) ≤
      ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) := by
  classical
  set q := p ^ f
  have hq2 : 2 ≤ q := hp.trans (Nat.le_self_pow (by omega) p)
  set V₁ := univ.filter fun v : Fin n => 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  let S_i (i : Fin r) : ℕ := ∑ m ∈ (P i).support, houWeight p f ℓ (k i m)
  let K_i (i : Fin r) : ℕ := S_i i / (q - 1)
  have hSK (i : Fin r) (hi : i ∈ I) : S_i i = K_i i * (q - 1) :=
    (Nat.div_mul_cancel <| Nat.dvd_iff_mod_eq_zero.mpr <| by
      have hcong := sum_houWeight_mul_mod_eq hp hf ℓ (P i).support (k i) (fun _ => 1)
      simp only [mul_one] at hcong
      rw [hcong, hk_sum i hi,
        show p ^ ℓ.val * (q ^ t * (q - 1)) = (q - 1) * (p ^ ℓ.val * q ^ t) by ring,
        Nat.mul_mod_right]).symm
  have hK_pos (i : Fin r) (hi : i ∈ I) : 1 ≤ K_i i :=
    Nat.pos_of_mul_pos_right <| hSK i hi ▸
      (Nat.pos_of_ne_zero fun h0 =>
        (Nat.mul_pos (Nat.pow_pos (by omega : 0 < q)) (by omega : 0 < q - 1)).ne' <|
        (hk_sum i hi).symm.trans <| Finset.sum_eq_zero fun m hm =>
          (houWeight_eq_zero_iff hp hf ℓ _).mp (Finset.sum_eq_zero_iff.mp h0 m hm) : 0 < S_i i)
  have hv_ge (v : Fin n) (hv : v ∈ V₁) :
      q - 1 ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v := by
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => (mem_filter.mp hv).right.ne' <|
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun m hm => by
        rcases mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp
          (Finset.sum_eq_zero_iff.mp h0 i hi) m hm) with hw | hm0
        · rw [(houWeight_eq_zero_iff hp hf ℓ _).mp hw, zero_mul]
        · rw [hm0, mul_zero]) (Nat.dvd_iff_mod_eq_zero.mpr ?_)
    have hmod := sum_houWeight_mul_mod_eq hp hf ℓ
      (I.sigma fun i => (P i).support) (fun x => k x.fst x.snd) (fun x => x.snd v)
    rw [Finset.sum_sigma, Finset.sum_sigma] at hmod
    rw [hmod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp (hu_dvd v), mul_zero, Nat.zero_mod]
  have hsum_V1 : V₁.card * (q - 1) ≤ (q - 1) * ∑ i ∈ I, d i * K_i i :=
    (card_mul_le_sum_mul_sum V₁ I (fun i => (P i).support)
      (fun i m => houWeight p f ℓ (k i m)) (fun m v => m v) hv_ge fun i _ m hm =>
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans <|
          (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl) ▸
            MvPolynomial.le_totalDegree hm).trans (hdeg i)).trans_eq <| by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        change d i * S_i i = _
        rw [hSK i hi, mul_comm (K_i i), mul_left_comm]
  have hdiff_le := sub_sum_mul_le_of_mul_le_sum_mul I (n := V₁.card) (b := 1) (fun i _ => hdD i) <|
    by simpa only [mul_one] using
      le_of_mul_le_mul_left (mul_comm V₁.card (q - 1) ▸ hsum_V1) (by omega : 0 < q - 1)
  have hceil_le : (V₁.card - ∑ i ∈ I, d i + D - 1) / D ≤ ∑ i ∈ I, (K_i i - 1) :=
    (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D)).mpr (by omega)
  have hK_sum : (∑ i ∈ I, (K_i i - 1)) + I.card = ∑ i ∈ I, K_i i := by
    rw [Finset.sum_tsub_distrib I hK_pos, sum_const, smul_eq_mul, mul_one]
    exact Nat.sub_add_cancel <| by
      simpa only [sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hK_pos
  exact (Nat.mul_le_mul_right (q - 1) (by omega : _ ≤ ∑ i ∈ I, K_i i)).trans_eq <|
    (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun i hi => (hSK i hi).symm)

private theorem dvd_ncard_eval_ne_zero_of_dvd_zero (F : Type u) [Field F] [Fintype F]
    {n m : ℕ} (P : MvPolynomial (Fin n) F)
    (h0 : m ∣ Set.ncard {x : Fin n → F | eval x P = 0}) (hall : m ∣ Fintype.card F ^ n) :
    m ∣ Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  classical
  have hpart : Set.ncard {x : Fin n → F | eval x P = 0} +
      Set.ncard {x : Fin n → F | eval x P ≠ 0} = Fintype.card F ^ n := by
    rw [← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
      (fun x : Fin n → F => eval x P = 0)
    rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.dvd_add_right h0).mp (hpart.symm ▸ hall)

end DivisibilityHelpers

/-! ### Katz (1971), Ax (1964), and Moreno–Moreno (1995) theorems -/

/-- **Katz's theorem (1971):** over every finite field `F` (`q = Fintype.card F`), for any `r`
polynomials `P i : MvPolynomial (Fin n) F` with `(P i).totalDegree ≤ d i ≤ D` (`1 ≤ D`), the
prime-power `q ^ ⌈(n - ∑ i, d i) / D⌉` divides the number of common zeros in `Fⁿ`. -/
theorem card_pow_dvd_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {n r D : ℕ} (hD : 1 ≤ D) (P : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i) (hdD : ∀ i : Fin r, d i ≤ D) :
    Fintype.card F ^ ((n - ∑ i : Fin r, d i + D - 1) / D) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨f, hp, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ (f : ℕ)
  have hq2 : 2 ≤ q := hcard ▸ Fintype.one_lt_card
  rw [hcard, ← pow_mul]
  refine prime_pow_dvd_ncard_common_zeros_of_multinomial_bound F hcard P ?_
  intro I k hk_sum hu_dvd V_mult hV_mult
  set V₀ := univ.filter fun v : Fin n => (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0
  set V₁ := univ.filter fun v : Fin n => 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  have hn_part : V₀.card + V₁.card = n :=
    card_zero_add_card_pos_eq_n fun v => ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  have hmul_p1 := calc
    (q - 1) * ((p - 1) * ((f : ℕ) * ((V₁.card - ∑ i ∈ I, d i + D - 1) / D)) +
        I.card * ((f : ℕ) * (p - 1)))
      = (p - 1) * ∑ _ℓ : Fin f, (((V₁.card - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1)) := by
          rw [sum_const, card_fin, smul_eq_mul]
          ring
    _ ≤ (p - 1) * ∑ ℓ : Fin f, ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun ℓ _ =>
            houWeight_multinomial_lower_bound hp.two_le f.pos hD P d hdeg hdD I k hk_sum hu_dvd ℓ)
    _ = ∑ i ∈ I, ∑ m ∈ (P i).support, (p - 1) * ∑ ℓ : Fin f, houWeight p f ℓ (k i m) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ m ∈ (P i).support, (q - 1) * (Nat.digits p (k i m)).sum :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
            sum_houWeight_eq hp.two_le f.pos (k i m)
    _ = (q - 1) * ((p - 1) * V_mult + I.card * ((f : ℕ) * (p - 1))) := by
          simp_rw [← Finset.mul_sum]
          rw [hV_mult]
  have hV_lb := le_of_mul_le_mul_left (Nat.le_of_add_le_add_right
    (le_of_mul_le_mul_left hmul_p1 (by omega : 0 < q - 1))) (Nat.sub_pos_of_lt hp.one_lt)
  have hsumI_le := Finset.sum_le_univ_sum_of_nonneg (s := I) (f := d) fun _ => Nat.zero_le _
  exact (mul_add (f : ℕ) V₀.card _ ▸ Nat.mul_le_mul_left (f : ℕ) (div_le_add_div_of_le hD
    (by omega : n - ∑ i : Fin r, d i ≤ V₀.card + (V₁.card - ∑ i ∈ I, d i)))).trans
    (Nat.add_le_add_left hV_lb _)

/-- **Ax's theorem (1964):** over every finite field `F` (`q = Fintype.card F`), for every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` (`1 ≤ d`),
`q ^ (⌈n / d⌉ - 1)` divides the number of zeros of `P` in `Fⁿ`. -/
theorem card_pow_dvd_ncard_eval_eq_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d) :
    Fintype.card F ^ ((n + d - 1) / d - 1) ∣
      Set.ncard {x : Fin n → F | eval x P = 0} := by
  have hkatz := card_pow_dvd_ncard_common_zeros F (r := 1) hd (fun _ => P) (fun _ => d)
    (fun _ => hdeg) (fun _ => le_rfl)
  have hexp : (n - ∑ _i : Fin 1, d + d - 1) / d = (n + d - 1) / d - 1 := by
    rw [sum_const, card_fin, smul_eq_mul, one_mul]
    rcases le_or_gt n d with hle | hgt
    · have h1 : (n - d + d - 1) / d = 0 := by
        rw [Nat.sub_eq_zero_of_le hle, zero_add]
        exact Nat.div_eq_of_lt (by omega)
      have h2 : (n + d - 1) / d ≤ 1 := (Nat.div_le_iff_le_mul_add_pred hd).mpr (by omega)
      omega
    · rw [show n + d - 1 = (n - d + d - 1) + d * 1 by omega, Nat.add_mul_div_left _ _ hd,
        Nat.add_sub_cancel]
  simpa only [Fin.forall_fin_one, hexp] using hkatz

/-- **Ax–McEliece `q`-ary Reed–Muller weight divisibility:** over every finite field `F`, for every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` (`1 ≤ d`),
`Fintype.card F ^ (⌈n / d⌉ - 1)` divides the Hamming weight `#{x : Fin n → F | eval x P ≠ 0}`. -/
theorem card_pow_dvd_ncard_eval_ne_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d) :
    Fintype.card F ^ ((n + d - 1) / d - 1) ∣
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  refine dvd_ncard_eval_ne_zero_of_dvd_zero F P (card_pow_dvd_ncard_eval_eq_zero F hd P hdeg)
    (pow_dvd_pow _ ?_)
  have hnd : n ≤ d * n := Nat.le_mul_of_pos_left n hd
  have hle1 : (n + d - 1) / d ≤ n + 1 :=
    (Nat.div_le_iff_le_mul_add_pred hd).mpr (by rw [mul_add, mul_one]; omega)
  omega

/-- **Moreno–Moreno's `p`-weight theorem (1995):** over every finite field `F` of cardinality
`p ^ f` (`p` prime), for any `r` polynomials `P i : MvPolynomial (Fin n) F` with
`pWeightDegree p (P i) ≤ w i ≤ W` (`1 ≤ W`),
`p ^ ⌈f * (n - ∑ i, w i) / W⌉` divides the number of common zeros in `Fⁿ`. -/
theorem prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (F : Type u) [Field F] [Fintype F]
    {p f n r W : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hW : 1 ≤ W)
    (P : Fin r → MvPolynomial (Fin n) F) (w : Fin r → ℕ)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf1 : 1 ≤ f := Nat.pos_of_ne_zero fun hf0 =>
    Fintype.one_lt_card.ne' (by simpa [hf0] using hcard)
  refine prime_pow_dvd_ncard_common_zeros_of_multinomial_bound F hcard P ?_
  intro I k hk_sum hu_dvd V_mult hV_mult
  set V₀ := univ.filter fun v : Fin n => (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0
  set V₁ := univ.filter fun v : Fin n => 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  have hn_part : V₀.card + V₁.card = n :=
    card_zero_add_card_pos_eq_n fun v => ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  let S_i (i : Fin r) : ℕ := ∑ m ∈ (P i).support, (Nat.digits p (k i m)).sum
  have hSi_ge (i : Fin r) (hi : i ∈ I) : f * (p - 1) ≤ S_i i := by
    rw [← sum_digits_pow_mul_pow_sub_one (k := (f * (n - ∑ i : Fin r, w i) + W - 1) / W) hp2,
      ← hk_sum i hi]
    exact Nat.sum_digits_sum_le p (P i).support (k i)
  have hv_carry (v : Fin n) (hv : v ∈ V₁) :
      f * (p - 1) ≤ ∑ i ∈ I, ∑ m ∈ (P i).support,
        (Nat.digits p (k i m)).sum * (Nat.digits p (m v)).sum :=
    (mul_sub_one_le_sum_digits_of_pow_sub_one_dvd hp2 hf1 (mem_filter.mp hv).right (hu_dvd v)).trans
      ((Nat.sum_digits_sum_le p I _).trans <|
        (Finset.sum_le_sum fun i _ => Nat.sum_digits_sum_le p (P i).support _).trans <|
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => sum_digits_mul_le hp2 _ _)
  have hsum_V1 : V₁.card * (f * (p - 1)) ≤ ∑ i ∈ I, w i * S_i i :=
    card_mul_le_sum_mul_sum V₁ I (fun i => (P i).support)
      (fun i m => (Nat.digits p (k i m)).sum) (fun m v => (Nat.digits p (m v)).sum) hv_carry
      fun i _ m hm => (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans <| by
        rw [← Finsupp.sum_fintype m (fun _ e => (Nat.digits p e).sum) (fun _ => by simp)]
        exact (Finset.le_sup hm).trans (hw i)
  have hexcess : ∑ i ∈ I, (S_i i - f * (p - 1)) = (p - 1) * V_mult := by
    rw [Finset.sum_tsub_distrib I hSi_ge, sum_const, smul_eq_mul]
    change (p - 1) * V_mult + I.card * (f * (p - 1)) = ∑ i ∈ I, S_i i at hV_mult
    omega
  have hw_bound := sub_sum_mul_le_of_mul_le_sum_mul I (fun i _ => hwW i) hsum_V1
  rw [hexcess, show (V₁.card - ∑ i ∈ I, w i) * (f * (p - 1)) =
      (p - 1) * (f * (V₁.card - ∑ i ∈ I, w i)) by ring,
    show W * ((p - 1) * V_mult) = (p - 1) * (W * V_mult) by ring] at hw_bound
  have hV_lb : (f * (V₁.card - ∑ i ∈ I, w i) + W - 1) / W ≤ V_mult :=
    (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < W)).mpr <| by
      have := le_of_mul_le_mul_left hw_bound (by omega : 0 < p - 1)
      omega
  have hsumI_le := Finset.sum_le_univ_sum_of_nonneg (s := I) (f := w) fun _ => Nat.zero_le _
  exact (div_le_add_div_of_le hW <| by
    rw [← mul_add]
    exact Nat.mul_le_mul_left f (by omega)).trans (Nat.add_le_add_left hV_lb _)

/-- **Prime-field Moreno–Moreno specialization (`F = ZMod p`):**
`p ^ ⌈(n - ∑ i, w i) / W⌉` divides the number of common zeros in `(ZMod p)ⁿ`. -/
theorem zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le
    {p n r W : ℕ} [Fact p.Prime] (hW : 1 ≤ W)
    (P : Fin r → MvPolynomial (Fin n) (ZMod p)) (w : Fin r → ℕ)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ ((n - ∑ i : Fin r, w i + W - 1) / W) ∣
      Set.ncard {x : Fin n → ZMod p | ∀ i : Fin r, eval x (P i) = 0} := by
  have hcard : Fintype.card (ZMod p) = p ^ 1 := by rw [ZMod.card, pow_one]
  simpa only [one_mul] using
    prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (ZMod p) hcard hW P w hw hwW

/-- **`p`-weight Hamming-weight divisibility:** over every finite field `F` of cardinality `p ^ f`,
if `pWeightDegree p P ≤ w` (`1 ≤ w`), then `p ^ ⌈f * (n - w) / w⌉` divides
`Set.ncard {x : Fin n → F | eval x P ≠ 0}`. -/
theorem prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le (F : Type u) [Field F] [Fintype F]
    {p f n w : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hw1 : 1 ≤ w)
    (P : MvPolynomial (Fin n) F) (hw : pWeightDegree p P ≤ w) :
    p ^ ((f * (n - w) + w - 1) / w) ∣
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  have h0 := prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F (r := 1) hcard hw1
    (fun _ => P) (fun _ => w) (fun _ => hw) (fun _ => le_rfl)
  simp only [Fin.forall_fin_one, sum_const, card_fin, smul_eq_mul, one_mul] at h0
  refine dvd_ncard_eval_ne_zero_of_dvd_zero F P h0 ?_
  rw [hcard, ← pow_mul]
  refine pow_dvd_pow p ((Nat.div_le_iff_le_mul_add_pred (by omega : 0 < w)).mpr ?_)
  have h1 : f * (n - w) ≤ f * n := Nat.mul_le_mul_left f (Nat.sub_le _ _)
  have h2 : f * n ≤ w * (f * n) := Nat.le_mul_of_pos_left _ hw1
  omega

/-- **Unified Katz–Moreno–Moreno divisibility:** `p` raised to the maximum of the Katz `q`-power
exponent `f * ⌈(n - ∑ i, d i) / D⌉` and the Moreno–Moreno `p`-weight exponent
`⌈f * (n - ∑ i, w i) / W⌉` divides the common zero count in `Fⁿ`. -/
theorem prime_pow_max_dvd_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {p f n r D W : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (P : Fin r → MvPolynomial (Fin n) F) (d w : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i) (hdD : ∀ i : Fin r, d i ≤ D)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ max (f * ((n - ∑ i : Fin r, d i + D - 1) / D))
        ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  rcases max_choice (f * ((n - ∑ i : Fin r, d i + D - 1) / D))
      ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) with hmax | hmax
  · rw [hmax, pow_mul, ← hcard]
    exact card_pow_dvd_ncard_common_zeros F hD P d hdeg hdD
  · rw [hmax]
    exact prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F hcard hW P w hw hwW

end Cslib.FieldTheory.Finite
