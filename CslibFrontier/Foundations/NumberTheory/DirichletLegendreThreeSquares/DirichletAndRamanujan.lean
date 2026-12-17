/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.TypeStar

/-!
# Computable Dirichlet Inversion, Jordan Totient, Liouville, and Ramanujan Sums

Strictly computable (`0 noncomputable`), zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization extending Mathlib's `ArithmeticFunction`:

1. **Multiplicative Dirichlet inversion, Jordan totient `J_k`, Liouville `λ`, & `μ²`:** closure of
   `ArithmeticFunction.IsMultiplicative` under Dirichlet inversion (`f * g = 1`), computable
   Jordan totient `jordanTotient k` (`J_k = μ ⋆ id^k`, `∑_{d ∣ n} J_k(d) = n^k`, `J_1 = φ`,
   multiplicativity), Liouville's (1857) square indicator `∑_{d ∣ n} λ(d) = [IsSquare n]`, and
   `∑_{d ∣ n} μ(d)^2 = 2 ^ n.primeFactors.card`.
2. **Ramanujan's pure-integer cyclotomic sums (Kluyver 1906, Ramanujan 1918, Hölder 1936):**
   `ramanujanSum q n := ∑_{d ∣ gcd(q, n)} d * μ(q / d)`, special evaluations, multiplicativity in
   `q`, the Kluyver–Hölder identity `c_q(n) * φ(q / gcd(q, n)) = μ(q / gcd(q, n)) * φ(q)`,
   divisor-sum orthogonality `∑_{d ∣ q} c_d(n) = if q ∣ n then q else 0`, and the universal
   cyclotomic trace identity `∑_{a < q, gcd(a, q) = 1} ζ^{a n} = c_q(n)` over any commutative ring.

## Main definitions

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.jordanTotient`, `ramanujanSum`.

## Main results

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.isMultiplicative_of_mul_eq_one`,
  `jordanTotient_isMultiplicative`, `jordanTotient_one`, `jordanTotient_identities`,
  `sum_liouville_divisors`, `sum_moebius_sq_divisors`.
* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.ramanujanSum_of_coprime_and_of_dvd`,
  `ramanujanSum_mul_of_coprime`, `ramanujanSum_kluyver_holder`, `sum_ramanujanSum_divisors`,
  `sum_coprime_pow_eq_ramanujanSum`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.RamanujanSumsAndThreeSquares

open scoped BigOperators ArithmeticFunction.Moebius Pointwise

universe u

/-! ### 1. Multiplicative Dirichlet inversion, Jordan totient, Liouville, and `μ²` -/

private theorem div_mul_div_of_dvd {a b d₁ d₂ : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : d₁ ∣ a) (h2 : d₂ ∣ b) : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
  have hpos1 : 0 < d₁ := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero ha)
  have hpos2 : 0 < d₂ := Nat.pos_of_dvd_of_pos h2 (Nat.pos_of_ne_zero hb)
  exact Nat.div_eq_of_eq_mul_left (Nat.mul_pos hpos1 hpos2) (by
    calc a * b = (a / d₁ * d₁) * (b / d₂ * d₂) := by
          rw [Nat.div_mul_cancel h1, Nat.div_mul_cancel h2]
      _ = (a / d₁) * (b / d₂) * (d₁ * d₂) := by ring)

private theorem sum_divisors_mul_of_coprime {M : Type*} [AddCommMonoid M] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) (F : ℕ → M) :
    ∑ d ∈ (a * b).divisors, F d = ∑ p ∈ a.divisors ×ˢ b.divisors, F (p.fst * p.snd) := by
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.fst * p.snd) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.mem_divisors.mp hp1).left (Nat.mem_divisors.mp hp2).left,
        mul_ne_zero ha hb⟩
  · intro p hp q hq heq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have hd1 : p.fst ∣ a := (Nat.mem_divisors.mp hp1).left
    have hd2 : p.snd ∣ b := (Nat.mem_divisors.mp hp2).left
    have he1 : q.fst ∣ a := (Nat.mem_divisors.mp hq1).left
    have he2 : q.snd ∣ b := (Nat.mem_divisors.mp hq2).left
    have hfst : p.fst = q.fst := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left hd1).coprime_dvd_right he2).dvd_of_dvd_mul_right ⟨p.snd, heq.symm⟩)
      (((hcop.coprime_dvd_left he1).coprime_dvd_right hd2).dvd_of_dvd_mul_right ⟨q.snd, heq⟩)
    have hp1_pos : 0 < p.fst := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero ha)
    dsimp only at heq
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp1_pos (hfst ▸ heq))
  · intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdab, _⟩
    refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩, ?_⟩
    dsimp only
    rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hdab]

private theorem div_mul_lt_of_ne_one {m n d₁ d₂ : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hd1 : d₁ ∣ m) (hd2 : d₂ ∣ n) (hne : (d₁, d₂) ≠ (1, 1)) :
    (m / d₁) * (n / d₂) < m * n := by
  have hle1 : m / d₁ ≤ m := Nat.div_le_self m d₁
  have hle2 : n / d₂ ≤ n := Nat.div_le_self n d₂
  have hpos1 : 0 < d₁ := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hm)
  have hpos2 : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hn)
  by_cases h1 : d₁ = 1
  · have h2 : 1 < d₂ := by have : d₂ ≠ 1 := fun h => hne (Prod.ext h1 h); omega
    calc (m / d₁) * (n / d₂) ≤ m * (n / d₂) := Nat.mul_le_mul_right _ hle1
      _ < m * n := Nat.mul_lt_mul_of_pos_left (Nat.div_lt_self (Nat.pos_of_ne_zero hn) h2)
          (Nat.pos_of_ne_zero hm)
  · calc (m / d₁) * (n / d₂) ≤ (m / d₁) * n := Nat.mul_le_mul_left _ hle2
      _ < m * n := Nat.mul_lt_mul_of_pos_right
          (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)) (Nat.pos_of_ne_zero hn)

private theorem dirichlet_inv_step {R : Type u} [CommRing R] {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hinv : f * g = 1) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm1 : m ≠ 1) (hn1 : n ≠ 1) (hcop : Nat.Coprime m n)
    (ih : ∀ a b : ℕ, a * b < m * n → a ≠ 0 → b ≠ 0 → Nat.Coprime a b → g (a * b) = g a * g b) :
    g (m * n) = g m * g n := by
  have hmn_gt1 : 1 < m * n := by
    have : 2 ≤ m := by omega
    have : 2 ≤ n := by omega
    nlinarith
  have hfg_mn : (f * g) (m * n) = 0 := by rw [hinv, ArithmeticFunction.one_apply_ne (by omega)]
  have hfg_m : (f * g) m = 0 := by rw [hinv, ArithmeticFunction.one_apply_ne hm1]
  have hsum_conv : ∀ k : ℕ, (f * g) k = ∑ d ∈ k.divisors, f d * g (k / d) := fun k => by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y)]
  rw [hsum_conv (m * n), sum_divisors_mul_of_coprime hm hn hcop] at hfg_mn
  have hprod0 : ∑ p ∈ m.divisors ×ˢ n.divisors,
      f (p.fst * p.snd) * (g (m / p.fst) * g (n / p.snd)) = 0 := by
    have hmul0 : (f * g) m * (f * g) n = 0 := by rw [hfg_m, zero_mul]
    rw [hsum_conv m, hsum_conv n, Finset.sum_mul_sum, ← Finset.sum_product'] at hmul0
    rw [← hmul0]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hcp : Nat.Coprime p.fst p.snd :=
      (hcop.coprime_dvd_left (Nat.mem_divisors.mp hp1).left).coprime_dvd_right
        (Nat.mem_divisors.mp hp2).left
    rw [hf.map_mul_of_coprime hcp]; ring
  have h11 : (1, 1) ∈ m.divisors ×ˢ n.divisors :=
    Finset.mem_product.mpr ⟨Nat.one_mem_divisors.mpr hm, Nat.one_mem_divisors.mpr hn⟩
  have hrest : ∑ p ∈ (m.divisors ×ˢ n.divisors).erase (1, 1),
      f (p.fst * p.snd) * g (m * n / (p.fst * p.snd)) =
    ∑ p ∈ (m.divisors ×ˢ n.divisors).erase (1, 1),
      f (p.fst * p.snd) * (g (m / p.fst) * g (n / p.snd)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_mem⟩
    rcases Finset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
    have hd1 : p.fst ∣ m := (Nat.mem_divisors.mp hp1).left
    have hd2 : p.snd ∣ n := (Nat.mem_divisors.mp hp2).left
    have hq1_ne : m / p.fst ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd1)
      (Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hm))).ne'
    have hq2_ne : n / p.snd ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd2)
      (Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hn))).ne'
    have hcop_q : Nat.Coprime (m / p.fst) (n / p.snd) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
    rw [div_mul_div_of_dvd hm hn hd1 hd2,
      ih _ _ (div_mul_lt_of_ne_one hm hn hd1 hd2 hp_ne) hq1_ne hq2_ne hcop_q]
  rw [← Finset.add_sum_erase _ _ h11] at hfg_mn hprod0
  simp only [mul_one, Nat.div_one, hf.map_one, one_mul] at hfg_mn hprod0
  rw [hrest] at hfg_mn
  linear_combination hfg_mn - hprod0

/-- Multiplicative arithmetic functions are closed under Dirichlet inversion: if `f` is
multiplicative and `f * g = 1` in `ArithmeticFunction R`, then `g` is multiplicative. -/
theorem isMultiplicative_of_mul_eq_one {R : Type u} [CommRing R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hinv : f * g = 1) :
    g.IsMultiplicative := by
  have hg1 : g 1 = 1 := by
    have h1 : (f * g) 1 = (1 : ArithmeticFunction R) 1 := congrArg (fun h => h 1) hinv
    rw [ArithmeticFunction.mul_apply_one, hf.map_one, one_mul,
      ArithmeticFunction.one_one] at h1
    exact h1
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨hg1, ?_⟩
  suffices hmain : ∀ s : ℕ, ∀ m n : ℕ, m * n = s → m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      g (m * n) = g m * g n by
    intro m n hm hn hcop
    exact hmain (m * n) m n rfl hm hn hcop
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro m n hmn hm hn hcop
    by_cases hm1 : m = 1
    · subst hm1; rw [one_mul, hg1, one_mul]
    by_cases hn1 : n = 1
    · subst hn1; rw [mul_one, hg1, mul_one]
    exact dirichlet_inv_step hf hinv hm hn hm1 hn1 hcop fun a b hab ha hb hcab =>
      ih (a * b) (hmn ▸ hab) a b rfl ha hb hcab

/-- Computable Jordan totient function `J_k(n)` as a Mathlib `ArithmeticFunction ℕ`: counts
`k`-tuples in `(Fin n)^k` whose entries together with `n` have greatest common divisor `1`
(`0` at `n = 0`, `[n = 1]` at `k = 0`, and `Nat.totient n` at `k = 1`). -/
@[expose] def jordanTotient (k : ℕ) : ArithmeticFunction ℕ where
  toFun n :=
    if n = 0 then 0
    else
      (∑ d ∈ n.divisors,
        if d.primeFactorsList.Nodup ∧ Even d.primeFactorsList.length then (n / d) ^ k else 0) -
      (∑ d ∈ n.divisors,
        if d.primeFactorsList.Nodup ∧ Odd d.primeFactorsList.length then (n / d) ^ k else 0)
  map_zero' := rfl

/-- Computable count of `k`-tuples in `Fin n` whose entries together with `n` have gcd `1`. -/
private def coprimeTupleCount (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin k → Fin n =>
    Finset.univ.fold Nat.gcd n (fun i => (t i).val) = 1).card

private theorem fold_gcd_dvd_seed {ι : Type} (s : Finset ι) (b : ℕ) (f : ι → ℕ) :
    s.fold Nat.gcd b f ∣ b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    exact (Nat.gcd_dvd_right (f a) (s.fold Nat.gcd b f)).trans ih

private theorem fold_gcd_dvd_mem {ι : Type} (s : Finset ι) (b : ℕ) (f : ι → ℕ)
    {i : ι} (hi : i ∈ s) : s.fold Nat.gcd b f ∣ f i := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    rcases Finset.mem_cons.mp hi with hia | his
    · rw [hia]; exact Nat.gcd_dvd_left (f a) _
    · exact (Nat.gcd_dvd_right (f a) _).trans (ih his)

private theorem fold_gcd_mul_left {ι : Type} (s : Finset ι) (g b : ℕ) (f : ι → ℕ) :
    s.fold Nat.gcd (g * b) (fun i => g * f i) = g * s.fold Nat.gcd b f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons ha, Finset.fold_cons ha, ih, Nat.gcd_mul_left]

private theorem sum_coprimeTupleCount_divisors (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, coprimeTupleCount k d = n ^ k := by
  have hcard_all : (Finset.univ : Finset (Fin k → Fin n)).card = n ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [← hcard_all, ← Nat.sum_div_divisors (f := coprimeTupleCount k)]
  have hpart : (Finset.univ : Finset (Fin k → Fin n)).card =
      ∑ g ∈ n.divisors,
        ((Finset.univ : Finset (Fin k → Fin n)).filter
          (fun t => Finset.univ.fold Nat.gcd n (fun i => (t i).val) = g)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨Finset.univ.fold Nat.gcd n (fun i => (t i).val),
        Nat.mem_divisors.mpr ⟨fold_gcd_dvd_seed _ _ _, hn⟩, rfl⟩
    · intro g₁ _ g₂ _ hne
      exact Finset.disjoint_left.mpr fun t h1 h2 =>
        hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
  rw [hpart]
  refine Finset.sum_congr rfl fun g hg => ?_
  rcases Nat.mem_divisors.mp hg with ⟨hg_dvd, _⟩
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd (Nat.pos_of_ne_zero hn)
  unfold coprimeTupleCount
  refine Finset.card_bij
    (fun (t : Fin k → Fin (n / g)) _ (i : Fin k) =>
      (⟨g * (t i).val, by
        calc g * (t i).val < g * (n / g) := Nat.mul_lt_mul_of_pos_left (t i).isLt hg_pos
          _ = n := Nat.mul_div_cancel' hg_dvd⟩ : Fin n)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfold := fold_gcd_mul_left (Finset.univ : Finset (Fin k)) g (n / g) (fun i => (t i).val)
    rw [Nat.mul_div_cancel' hg_dvd] at hfold
    rw [hfold, ht.right, mul_one]
  · intro t₁ _ t₂ _ heq
    funext i
    have hval := congrArg (fun f : Fin k → Fin n => (f i).val) heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hg_pos hval)
  · intro u hu
    have hfold_u : Finset.univ.fold Nat.gcd n (fun i => (u i).val) = g :=
      (Finset.mem_filter.mp hu).right
    have hdvd_i : ∀ i : Fin k, g ∣ (u i).val := fun i =>
      hfold_u ▸ fold_gcd_dvd_mem Finset.univ n (fun j => (u j).val) (Finset.mem_univ i)
    let t : Fin k → Fin (n / g) := fun i =>
      ⟨(u i).val / g, Nat.div_lt_div_of_lt_of_dvd hg_dvd (u i).isLt⟩
    have ht_eq : ∀ i, g * (t i).val = (u i).val := fun i => Nat.mul_div_cancel' (hdvd_i i)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hmul := fold_gcd_mul_left (Finset.univ : Finset (Fin k)) g (n / g) (fun i => (t i).val)
      have hfun : (fun i => g * (t i).val) = (fun i => (u i).val) := funext ht_eq
      rw [Nat.mul_div_cancel' hg_dvd, hfun, hfold_u] at hmul
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul.symm)
    · funext i; exact Fin.ext (ht_eq i)

private theorem moebius_eq_of_primeFactorsList {d : ℕ} (hd : d ≠ 0) :
    μ d = if d.primeFactorsList.Nodup then (-1 : ℤ) ^ d.primeFactorsList.length else 0 := by
  by_cases hsf : Squarefree d
  · have hnodup : d.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hd).mp hsf
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, ite_eq_left hnodup]
    rfl
  · have hnot : ¬ d.primeFactorsList.Nodup := fun hn =>
      hsf ((Nat.squarefree_iff_nodup_primeFactorsList hd).mpr hn)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, ite_eq_right hnot]

private theorem coprimeTupleCount_eq_moebius_sum (j : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (coprimeTupleCount j m : ℤ) = ∑ d ∈ m.divisors, μ d * ((m / d : ℕ) : ℤ) ^ j := by
  have hsumZ : ∀ r : ℕ, r > 0 → ∑ d ∈ r.divisors, (coprimeTupleCount j d : ℤ) = (r : ℤ) ^ j :=
    fun r hr => by exact_mod_cast sum_coprimeTupleCount_divisors j (Nat.pos_iff_ne_zero.mp hr)
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsumZ m (Nat.pos_of_ne_zero hm)
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal (fun x y => μ x * (y : ℤ) ^ j)] at hinv
  exact hinv.symm

private theorem jordanTotient_eq_coprimeTupleCount (j : ℕ) {m : ℕ} (hm : m ≠ 0) :
    jordanTotient j m = coprimeTupleCount j m := by
  set P := ∑ d ∈ m.divisors,
    if d.primeFactorsList.Nodup ∧ Even d.primeFactorsList.length then (m / d) ^ j else 0
  set N := ∑ d ∈ m.divisors,
    if d.primeFactorsList.Nodup ∧ Odd d.primeFactorsList.length then (m / d) ^ j else 0
  have hPN : (P : ℤ) - (N : ℤ) = ∑ d ∈ m.divisors, μ d * ((m / d : ℕ) : ℤ) ^ j := by
    simp only [P, N, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [moebius_eq_of_primeFactorsList (Nat.pos_of_mem_divisors hd).ne']
    by_cases hnd : d.primeFactorsList.Nodup
    · rcases Nat.even_or_odd d.primeFactorsList.length with hev | hodd
      · have hnot : ¬ Odd d.primeFactorsList.length := Nat.not_odd_iff_even.mpr hev
        simp only [hnd, hev, hnot, and_true, and_false, ↓reduceIte, Nat.cast_pow, Nat.cast_zero,
          sub_zero, hev.neg_one_pow, one_mul]
      · have hnot : ¬ Even d.primeFactorsList.length := Nat.not_even_iff_odd.mpr hodd
        simp only [hnd, hodd, hnot, and_true, and_false, ↓reduceIte, Nat.cast_pow, Nat.cast_zero,
          zero_sub, hodd.neg_one_pow, neg_one_mul]
    · simp only [hnd, false_and, ↓reduceIte, Nat.cast_zero, sub_self, zero_mul]
  have hle : N ≤ P := by
    have hge0 : (0 : ℤ) ≤ (P : ℤ) - (N : ℤ) := by
      rw [hPN, ← coprimeTupleCount_eq_moebius_sum j hm]; exact Nat.cast_nonneg _
    omega
  have heqZ : ((jordanTotient j m : ℕ) : ℤ) = (coprimeTupleCount j m : ℤ) := by
    change ((if m = 0 then 0 else P - N : ℕ) : ℤ) = (coprimeTupleCount j m : ℤ)
    rw [ite_eq_right hm, Int.ofNat_sub hle, hPN, coprimeTupleCount_eq_moebius_sum j hm]
  exact Int.ofNat.inj heqZ

/-- Multiplicativity of the Jordan totient function `jordanTotient k`. -/
theorem jordanTotient_isMultiplicative (k : ℕ) : (jordanTotient k).IsMultiplicative := by
  have heqZ : ((jordanTotient k : ArithmeticFunction ℤ)) =
      μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ArithmeticFunction.natCoe_apply, jordanTotient_eq_coprimeTupleCount k hm,
        coprimeTupleCount_eq_moebius_sum k hm, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun x y =>
          μ x * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) y)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hq : m / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.mem_divisors.mp hd).left)
          (Nat.pos_of_mem_divisors hd)).ne'
      simp [ArithmeticFunction.pow_apply, hq]
  have hmultZ : (jordanTotient k : ArithmeticFunction ℤ).IsMultiplicative := by
    rw [heqZ]
    exact ArithmeticFunction.isMultiplicative_moebius.mul
      ArithmeticFunction.isMultiplicative_pow.natCast
  refine ⟨Int.ofNat.inj (by simpa using hmultZ.map_one), fun {a b} hcop => ?_⟩
  exact Int.ofNat.inj (by simpa using hmultZ.map_mul_of_coprime hcop)

/-- At `k = 1`, Jordan's totient function agrees with Euler's totient function for every `n : ℕ`. -/
theorem jordanTotient_one (n : ℕ) : jordanTotient 1 n = Nat.totient n := by
  by_cases hn : n = 0
  · subst hn; simp
  have hsum1 : ∀ r : ℕ, r > 0 → ∑ d ∈ r.divisors, (jordanTotient 1 d : ℤ) = (r : ℤ) :=
    fun r hr => by
      have h := sum_coprimeTupleCount_divisors 1 (Nat.pos_iff_ne_zero.mp hr)
      rw [pow_one] at h
      have h' : ∑ d ∈ r.divisors, jordanTotient 1 d = r := by
        conv_rhs => rw [← h]
        exact Finset.sum_congr rfl fun d hd =>
          jordanTotient_eq_coprimeTupleCount 1 (Nat.pos_of_mem_divisors hd).ne'
      exact_mod_cast h'
  have hsumPhi : ∀ r : ℕ, r > 0 → ∑ d ∈ r.divisors, (Nat.totient d : ℤ) = (r : ℤ) :=
    fun r _ => by exact_mod_cast Nat.sum_totient r
  have hinv1 := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum1 n (Nat.pos_of_ne_zero hn)
  have hinvPhi := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsumPhi n
    (Nat.pos_of_ne_zero hn)
  exact Int.ofNat.inj (hinv1.symm.trans hinvPhi)

/-- Exact Jordan totient identities for `n ≥ 1`: Möbius expansion
`J_k(n) = ∑_{d ∣ n} μ(d) (n / d)^k` and Gauss–Jordan divisor sum `∑_{d ∣ n} J_k(d) = n^k`. -/
theorem jordanTotient_identities (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (jordanTotient k n : ℤ) = ∑ d ∈ n.divisors, μ d * ((n / d : ℕ) : ℤ) ^ k ∧
      ∑ d ∈ n.divisors, jordanTotient k d = n ^ k := by
  refine ⟨?_, ?_⟩
  · rw [jordanTotient_eq_coprimeTupleCount k hn, coprimeTupleCount_eq_moebius_sum k hn]
  · rw [← sum_coprimeTupleCount_divisors k hn]
    exact Finset.sum_congr rfl fun d hd =>
      jordanTotient_eq_coprimeTupleCount k (Nat.pos_of_mem_divisors hd).ne'

/-- **Liouville square-indicator identity (1857):** for every `n ≥ 1`,
`∑_{d ∣ n} λ(d) = 1` if `IsSquare n`, and `0` otherwise. -/
theorem sum_liouville_divisors {n : ℕ} (hn : n ≠ 0) :
    (IsSquare n → ∑ d ∈ n.divisors, ArithmeticFunction.liouville d = 1) ∧
      (¬ IsSquare n → ∑ d ∈ n.divisors, ArithmeticFunction.liouville d = 0) := by
  let F : ArithmeticFunction ℤ :=
    ArithmeticFunction.liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hF_apply : ∀ m, F m = ∑ d ∈ m.divisors, ArithmeticFunction.liouville d := fun m => by
    simp only [F, ArithmeticFunction.coe_mul_zeta_apply]
  have hF_mult : F.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_liouville.mul
      ArithmeticFunction.isMultiplicative_zeta.natCast
  have hF_pp : ∀ {p e : ℕ}, p.Prime →
      F (p ^ e) = if Even e then 1 else 0 := fun {p e} hp => by
    rw [hF_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    have hsum : (∑ i ∈ Finset.range (e + 1), ArithmeticFunction.liouville (p ^ i)) =
        ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ArithmeticFunction.liouville_apply (pow_ne_zero i hp.ne_zero),
        ArithmeticFunction.cardFactors_apply_prime_pow hp]
    change (∑ i ∈ Finset.range (e + 1), ArithmeticFunction.liouville (p ^ i)) = _
    rw [hsum]
    clear hsum
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd e with hev | hodd
      · have hnot : ¬ Even (e + 1) := by rcases hev with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
        have hodd' : Odd (e + 1) := by rcases hev with ⟨t, rfl⟩; exact ⟨t, by omega⟩
        simp only [hev, hnot, ↓reduceIte, hodd'.neg_one_pow]; ring
      · have hev' : Even (e + 1) := by rcases hodd with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
        have hnot : ¬ Even e := Nat.not_even_iff_odd.mpr hodd
        simp only [hnot, hev', ↓reduceIte, hev'.neg_one_pow]; ring
  have hsq_iff : IsSquare n ↔ ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    constructor
    · rintro ⟨r, rfl⟩ p hp
      have hr0 : r ≠ 0 := fun h0 => hn (by simp [h0])
      rw [Nat.factorization_mul hr0 hr0, add_apply]
      exact ⟨r.factorization p, rfl⟩
    · intro hev
      refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_add]; rcases hev p hp with ⟨k, hk⟩; congr 1; omega
  have hF_fac : F n = ∏ p ∈ n.primeFactors, F (p ^ n.factorization p) := by
    rw [hF_mult.multiplicative_factorization F hn, Finsupp.prod, Nat.support_factorization]
  rw [← hF_apply n, hF_fac]
  refine ⟨fun hsq => Finset.prod_eq_one fun p hp => by
      rw [hF_pp (Nat.prime_of_mem_primeFactors hp), ite_eq_left (hsq_iff.mp hsq p hp)],
    fun hnsq => ?_⟩
  have hex : ∃ p ∈ n.primeFactors, ¬ Even (n.factorization p) := by
    by_contra hall; push Not at hall; exact hnsq (hsq_iff.mpr hall)
  obtain ⟨p, hp, hne⟩ := hex
  exact Finset.prod_eq_zero hp (by rw [hF_pp (Nat.prime_of_mem_primeFactors hp), ite_eq_right hne])

/-- Squarefree divisor count identity: for every `n ≥ 1`,
`∑_{d ∣ n} μ(d)^2 = 2 ^ n.primeFactors.card`. -/
theorem sum_moebius_sq_divisors {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d) ^ 2 = (2 : ℤ) ^ n.primeFactors.card := by
  let sqMu : ArithmeticFunction ℤ := ⟨fun m => (μ m) ^ 2, by simp⟩
  have hsqMu_mult : sqMu.IsMultiplicative := by
    refine ⟨by simp [sqMu], fun {a b} hcop => ?_⟩
    simp only [sqMu, ArithmeticFunction.coe_mk,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, mul_pow]
  let F : ArithmeticFunction ℤ := sqMu * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hF_mult : F.IsMultiplicative :=
    hsqMu_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hF_apply : ∀ m, F m = ∑ d ∈ m.divisors, (μ d) ^ 2 := fun m => by
    rw [show F m = ∑ d ∈ m.divisors, sqMu d from ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [← hF_apply n, hF_mult.multiplicative_factorization F hn, Finsupp.prod,
    Nat.support_factorization, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he_ne : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [hF_apply, Nat.divisors_prime_pow hp_prime, Finset.sum_map]
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he_ne
  rw [he', Finset.sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, pow_zero, ArithmeticFunction.moebius_apply_one, one_pow]
  rw [Finset.sum_range_succ']
  simp only [zero_add, pow_one, ArithmeticFunction.moebius_apply_prime hp_prime, even_two,
    Even.neg_pow, one_pow]
  have hrest : (∑ x ∈ Finset.range e', (μ (p ^ (x + 1 + 1))) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ArithmeticFunction.moebius_apply_prime_pow hp_prime (by omega), ite_eq_right (by omega),
      zero_pow (by decide)]
  rw [hrest, zero_add]
  norm_num

/-! ### 2. Ramanujan's pure-`ℤ` cyclotomic sums and Kluyver–Hölder formula -/

/-- **Ramanujan's sum (1918)** `c_q(n) := ∑_{d ∣ gcd(q, n)} d * μ(q / d)` for `q ≥ 1` (`0` at
`q = 0`), defined computably in pure `ℤ` using Mathlib's `ArithmeticFunction.moebius`. -/
@[expose] def ramanujanSum (q n : ℕ) : ℤ :=
  if q = 0 then 0 else ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * μ (q / d)

/-- Special evaluations: `c_q(n) = μ(q)` when `gcd(q, n) = 1`, and `c_q(n) = φ(q)` when `q ∣ n`
(holding unconditionally for all `q n : ℕ`, including `q = 0` and `n = 0`). -/
theorem ramanujanSum_of_coprime_and_of_dvd (q n : ℕ) :
    (Nat.Coprime q n → ramanujanSum q n = μ q) ∧
      (q ∣ n → ramanujanSum q n = (Nat.totient q : ℤ)) := by
  by_cases hq : q = 0
  · subst hq; simp [ramanujanSum]
  constructor
  · intro hcop
    unfold ramanujanSum
    rw [ite_eq_right hq, hcop.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton, Nat.div_one,
      Nat.cast_one, one_mul]
  · intro hdvd
    unfold ramanujanSum
    rw [ite_eq_right hq, Nat.gcd_eq_left hdvd, ← jordanTotient_one q,
      (jordanTotient_identities 1 hq).left,
      ← Nat.sum_div_divisors (f := fun d => (d : ℤ) * μ (q / d))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdd : q / (q / d) = d := Nat.div_div_self (Nat.mem_divisors.mp hd).left hq
    rw [hdd, pow_one, mul_comm]

/-- Multiplicativity of `ramanujanSum q n` in the modulus `q` for every fixed `n : ℕ` (including
`n = 0`). -/
theorem ramanujanSum_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (n : ℕ) :
    ramanujanSum (q₁ * q₂) n = ramanujanSum q₁ n * ramanujanSum q₂ n := by
  by_cases h1 : q₁ = 0
  · subst h1; simp [ramanujanSum]
  by_cases h2 : q₂ = 0
  · subst h2; simp [ramanujanSum]
  unfold ramanujanSum
  rw [ite_eq_right (mul_ne_zero h1 h2), ite_eq_right h1, ite_eq_right h2, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hgcd_mul : Nat.gcd (q₁ * q₂) n = Nat.gcd q₁ n * Nat.gcd q₂ n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n hcop, Nat.gcd_comm n q₁, Nat.gcd_comm n q₂]
  have hcop_g : Nat.Coprime (Nat.gcd q₁ n) (Nat.gcd q₂ n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left q₁ n)).coprime_dvd_right (Nat.gcd_dvd_left q₂ n)
  have hg1 : Nat.gcd q₁ n ≠ 0 := (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero h1)).ne'
  have hg2 : Nat.gcd q₂ n ≠ 0 := (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero h2)).ne'
  rw [hgcd_mul, sum_divisors_mul_of_coprime hg1 hg2 hcop_g]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  have hd1 : p.fst ∣ q₁ := (Nat.mem_divisors.mp hp1).left.trans (Nat.gcd_dvd_left q₁ n)
  have hd2 : p.snd ∣ q₂ := (Nat.mem_divisors.mp hp2).left.trans (Nat.gcd_dvd_left q₂ n)
  have hcop_q : Nat.Coprime (q₁ / p.fst) (q₂ / p.snd) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
  rw [div_mul_div_of_dvd h1 h2 hd1 hd2,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q, Nat.cast_mul]
  ring

private theorem ramanujanSum_kluyver_holder_prime_pow {p k : ℕ} (hp : p.Prime) (n : ℕ) :
    ramanujanSum (p ^ k) n * (Nat.totient (p ^ k / Nat.gcd (p ^ k) n) : ℤ) =
      μ (p ^ k / Nat.gcd (p ^ k) n) * (Nat.totient (p ^ k) : ℤ) := by
  by_cases hk : k = 0
  · subst hk; simp [ramanujanSum]
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  obtain ⟨r, hr_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) n)
  rw [hgcd_eq, Nat.pow_div hr_le hp.pos]
  by_cases hrk : r = k
  · subst hrk
    rw [Nat.sub_self, pow_zero, Nat.totient_one, ArithmeticFunction.moebius_apply_one,
      Nat.cast_one, mul_one, one_mul]
    exact (ramanujanSum_of_coprime_and_of_dvd (p ^ r) n).right (hgcd_eq ▸ Nat.gcd_dvd_right _ n)
  · unfold ramanujanSum
    rw [ite_eq_right hpk0, hgcd_eq, Nat.divisors_prime_pow hp, Finset.sum_map]
    by_cases hrk1 : r + 1 = k
    · have hsub1 : k - r = 1 := by omega
      rw [hsub1, pow_one, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hk)]
      have hsum : (∑ i ∈ Finset.range (r + 1),
          ((p ^ i : ℕ) : ℤ) * μ (p ^ k / p ^ i)) = -(p ^ r : ℤ) := by
        rw [Finset.sum_range_succ]
        have hprev : (∑ i ∈ Finset.range r, ((p ^ i : ℕ) : ℤ) * μ (p ^ k / p ^ i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi_lt : i < r := Finset.mem_range.mp hi
            rw [Nat.pow_div (by omega) hp.pos,
              ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
              mul_zero]
        rw [hprev, zero_add, Nat.pow_div hr_le hp.pos, hsub1, pow_one,
          ArithmeticFunction.moebius_apply_prime hp]
        push_cast; ring
      change (∑ i ∈ Finset.range (r + 1), ((p ^ i : ℕ) : ℤ) * μ (p ^ k / p ^ i)) * _ = _
      rw [hsum, show k - 1 = r by omega]; push_cast; ring
    · rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul]
      have hsum0 : (∑ i ∈ Finset.range (r + 1), ((p ^ i : ℕ) : ℤ) * μ (p ^ k / p ^ i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.pow_div (by omega) hp.pos,
            ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
            mul_zero]
      change (∑ i ∈ Finset.range (r + 1), ((p ^ i : ℕ) : ℤ) * μ (p ^ k / p ^ i)) * _ = 0
      rw [hsum0, zero_mul]

/-- **Kluyver (1906) and Hölder's (1936) closed formula for Ramanujan sums:** for every `q n : ℕ`
(including `q = 0` and `n = 0`), `c_q(n) * φ(q / gcd(q, n)) = μ(q / gcd(q, n)) * φ(q)`. -/
theorem ramanujanSum_kluyver_holder (q n : ℕ) :
    ramanujanSum q n * (Nat.totient (q / Nat.gcd q n) : ℤ) =
      μ (q / Nat.gcd q n) * (Nat.totient q : ℤ) := by
  let L : ArithmeticFunction ℤ :=
    ⟨fun m => ramanujanSum m n * (Nat.totient (m / Nat.gcd m n) : ℤ), by simp [ramanujanSum]⟩
  let R : ArithmeticFunction ℤ :=
    ⟨fun m => μ (m / Nat.gcd m n) * (Nat.totient m : ℤ), by simp⟩
  have hdiv_gcd_mul : ∀ {a b : ℕ}, Nat.Coprime a b → a ≠ 0 → b ≠ 0 →
      (a * b) / Nat.gcd (a * b) n = (a / Nat.gcd a n) * (b / Nat.gcd b n) ∧
        Nat.Coprime (a / Nat.gcd a n) (b / Nat.gcd b n) := fun {a b} hcop ha hb => by
    have hgm : Nat.gcd (a * b) n = Nat.gcd a n * Nat.gcd b n := by
      rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n hcop, Nat.gcd_comm n a, Nat.gcd_comm n b]
    have hd1 : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
    have hd2 : Nat.gcd b n ∣ b := Nat.gcd_dvd_left b n
    refine ⟨hgm ▸ div_mul_div_of_dvd ha hb hd1 hd2,
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)⟩
  have hL_mult : L.IsMultiplicative := by
    refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [L, ramanujanSum],
      fun {a b} ha hb hcop => ?_⟩
    obtain ⟨hdiv, hcop_d⟩ := hdiv_gcd_mul hcop ha hb
    simp only [L, ArithmeticFunction.coe_mk, ramanujanSum_mul_of_coprime hcop, hdiv,
      Nat.totient_mul hcop_d, Nat.cast_mul]; ring
  have hR_mult : R.IsMultiplicative := by
    refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [R],
      fun {a b} ha hb hcop => ?_⟩
    obtain ⟨hdiv, hcop_d⟩ := hdiv_gcd_mul hcop ha hb
    simp only [R, ArithmeticFunction.coe_mk, hdiv,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d,
      Nat.totient_mul hcop, Nat.cast_mul]; ring
  have heq : L = R :=
    (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers L hL_mult R hR_mult).mpr
      fun _ _ hp => ramanujanSum_kluyver_holder_prime_pow hp n
  exact congrArg (fun h : ArithmeticFunction ℤ => h q) heq

private theorem sum_divisors_gcd_swap {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (∑ d ∈ q.divisors, ∑ e ∈ (Nat.gcd d n).divisors, (e : ℤ) * μ (d / e)) =
      ∑ e ∈ (Nat.gcd q n).divisors, (e : ℤ) * ∑ k ∈ (q / e).divisors, μ k := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun x : Σ _ : ℕ, ℕ => (⟨x.snd, x.fst / x.snd⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, e⟩ hmem
    rcases Finset.mem_sigma.mp hmem with ⟨hd, he⟩
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).left
    have hedn : e ∣ Nat.gcd d n := (Nat.mem_divisors.mp he).left
    have hed : e ∣ d := hedn.trans (Nat.gcd_dvd_left d n)
    have hen : e ∣ n := hedn.trans (Nat.gcd_dvd_right d n)
    have heq : e ∣ q := hed.trans hdq
    have hqe_ne : q / e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) heq)
      (Nat.pos_of_dvd_of_pos heq (Nat.pos_of_ne_zero hq))).ne'
    refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd heq hen,
      (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hq)).ne'⟩,
      Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd heq).mpr
        (by rw [Nat.mul_div_cancel' hed]; exact hdq), hqe_ne⟩⟩
  · rintro ⟨d₁, e₁⟩ h1 ⟨d₂, e₂⟩ h2 heq
    have hed1 : e₁ ∣ d₁ :=
      (Nat.mem_divisors.mp (Finset.mem_sigma.mp h1).right).left.trans (Nat.gcd_dvd_left d₁ n)
    have hed2 : e₂ ∣ d₂ :=
      (Nat.mem_divisors.mp (Finset.mem_sigma.mp h2).right).left.trans (Nat.gcd_dvd_left d₂ n)
    have he_eq : e₁ = e₂ := congrArg Sigma.fst heq
    subst he_eq
    have hdiv_eq : d₁ / e₁ = d₂ / e₁ := by simpa using congrArg Sigma.snd heq
    have hd_eq : d₁ = d₂ := by
      rw [← Nat.mul_div_cancel' hed1, ← Nat.mul_div_cancel' hed2, hdiv_eq]
    subst hd_eq; rfl
  · rintro ⟨e, k⟩ hmem
    rcases Finset.mem_sigma.mp hmem with ⟨he, hk⟩
    have hegn : e ∣ Nat.gcd q n := (Nat.mem_divisors.mp he).left
    have hkqe : k ∣ q / e := (Nat.mem_divisors.mp hk).left
    have heq : e ∣ q := hegn.trans (Nat.gcd_dvd_left q n)
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos heq (Nat.pos_of_ne_zero hq)
    have hek_dvd : e * k ∣ q := (Nat.dvd_div_iff_mul_dvd heq).mp hkqe
    have hek_ne : e * k ≠ 0 := (Nat.pos_of_dvd_of_pos hek_dvd (Nat.pos_of_ne_zero hq)).ne'
    refine ⟨⟨e * k, e⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hek_dvd, hq⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (dvd_mul_right e k) (hegn.trans (Nat.gcd_dvd_right q n)),
        (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hek_ne)).ne'⟩⟩,
      Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left k he_pos))⟩

/-- **Ramanujan divisor-sum orthogonality (1918):** for every `q ≥ 1` and `n : ℕ`,
`∑_{d ∣ q} c_d(n) = if q ∣ n then q else 0`. -/
theorem sum_ramanujanSum_divisors {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    ∑ d ∈ q.divisors, ramanujanSum d n = if q ∣ n then (q : ℤ) else 0 := by
  have h1 : ∑ d ∈ q.divisors, ramanujanSum d n =
      ∑ d ∈ q.divisors, ∑ e ∈ (Nat.gcd d n).divisors, (e : ℤ) * μ (d / e) :=
    Finset.sum_congr rfl fun d hd => by
      unfold ramanujanSum; rw [ite_eq_right (Nat.pos_of_mem_divisors hd).ne']
  rw [h1, sum_divisors_gcd_swap hq n]
  have hsum_mu : ∀ m : ℕ, ∑ k ∈ m.divisors, μ k = if m = 1 then 1 else 0 := fun m => by
    have h := congrArg (fun h : ArithmeticFunction ℤ => h m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  have hterm : ∑ e ∈ (Nat.gcd q n).divisors, (e : ℤ) * ∑ k ∈ (q / e).divisors, μ k =
      ∑ e ∈ (Nat.gcd q n).divisors, if e = q then (q : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    have heq : e ∣ q := (Nat.mem_divisors.mp he).left.trans (Nat.gcd_dvd_left q n)
    rw [hsum_mu (q / e)]
    by_cases heq' : e = q
    · subst heq'
      rw [Nat.div_self (Nat.pos_of_ne_zero hq), ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · have hqe1 : q / e ≠ 1 := fun h1 => heq' (by
        have := Nat.mul_div_cancel' heq; rw [h1, mul_one] at this; exact this)
      rw [ite_eq_right hqe1, ite_eq_right heq', mul_zero]
  rw [hterm, Finset.sum_ite_eq']
  by_cases hqn : q ∣ n
  · have hmem : q ∈ (Nat.gcd q n).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd dvd_rfl hqn,
        (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hq)).ne'⟩
    rw [ite_eq_left hmem, ite_eq_left hqn]
  · have hnmem : q ∉ (Nat.gcd q n).divisors := fun hmem =>
      hqn ((Nat.mem_divisors.mp hmem).left.trans (Nat.gcd_dvd_right q n))
    rw [ite_eq_right hnmem, ite_eq_right hqn]

private theorem sum_divisors_coprime_pow_partition {S : Type u} [CommRing S] {q d : ℕ}
    (hq : q ≠ 0) (hdq : d ∣ q) (ζ : S) (n : ℕ) :
    ∑ e ∈ d.divisors,
        ∑ b ∈ (Finset.range e).filter (fun b => Nat.Coprime b e), (ζ ^ (q / e)) ^ (b * n) =
      ∑ k ∈ Finset.range d, (ζ ^ (q / d)) ^ (k * n) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero hq)
  rw [← Nat.sum_div_divisors (f := fun e =>
    ∑ b ∈ (Finset.range e).filter (fun b => Nat.Coprime b e), (ζ ^ (q / e)) ^ (b * n)),
    Finset.sum_sigma']
  refine Finset.sum_nbij (fun x : Σ _ : ℕ, ℕ => x.fst * x.snd) ?_ ?_ ?_ ?_
  · rintro ⟨g, b⟩ hmem
    rcases Finset.mem_sigma.mp hmem with ⟨hg, hb⟩
    have hgd : g ∣ d := (Nat.mem_divisors.mp hg).left
    have hbr : b < d / g := Finset.mem_range.mp (Finset.mem_filter.mp hb).left
    exact Finset.mem_range.mpr (by
      calc g * b < g * (d / g) := Nat.mul_lt_mul_of_pos_left hbr (Nat.pos_of_dvd_of_pos hgd hd_pos)
        _ = d := Nat.mul_div_cancel' hgd)
  · rintro ⟨g₁, b₁⟩ h1 ⟨g₂, b₂⟩ h2 heq
    rcases Finset.mem_sigma.mp h1 with ⟨hg1, hb1⟩
    rcases Finset.mem_sigma.mp h2 with ⟨hg2, hb2⟩
    have hgd1 : g₁ ∣ d := (Nat.mem_divisors.mp hg1).left
    have hgd2 : g₂ ∣ d := (Nat.mem_divisors.mp hg2).left
    have hgcd1 : Nat.gcd (g₁ * b₁) d = g₁ := by
      conv_lhs => rw [← Nat.mul_div_cancel' hgd1, Nat.gcd_mul_left,
        (Finset.mem_filter.mp hb1).right.gcd_eq_one, mul_one]
    have hgcd2 : Nat.gcd (g₂ * b₂) d = g₂ := by
      conv_lhs => rw [← Nat.mul_div_cancel' hgd2, Nat.gcd_mul_left,
        (Finset.mem_filter.mp hb2).right.gcd_eq_one, mul_one]
    dsimp only at heq
    have hg_eq : g₁ = g₂ := by rw [← hgcd1, heq, hgcd2]
    subst hg_eq
    have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hgd1 hd_pos) heq
    subst hb_eq; rfl
  · intro k hk
    let g := Nat.gcd k d
    have hgd : g ∣ d := Nat.gcd_dvd_right k d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hd_pos
    refine ⟨⟨g, k / g⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hgd, hd_pos.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.div_lt_div_of_lt_of_dvd hgd (Finset.mem_range.mp hk)),
        Nat.coprime_div_gcd_div_gcd hg_pos⟩⟩, Nat.mul_div_cancel' (Nat.gcd_dvd_left k d)⟩
  · rintro ⟨g, b⟩ hmem
    have hgd : g ∣ d := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hmem).left).left
    have hdg_pos : 0 < d / g :=
      Nat.div_pos (Nat.le_of_dvd hd_pos hgd) (Nat.pos_of_dvd_of_pos hgd hd_pos)
    have hqdg : q / (d / g) = q / d * g := Nat.div_eq_of_eq_mul_left hdg_pos (by
      calc q = q / d * d := (Nat.div_mul_cancel hdq).symm
        _ = q / d * (d / g * g) := by rw [Nat.div_mul_cancel hgd]
        _ = q / d * g * (d / g) := by ring)
    rw [hqdg, ← pow_mul, ← pow_mul]; congr 1; ring

private theorem sum_range_mul_blocks {M : Type*} [AddCommMonoid M] {r d' : ℕ} (hd' : 0 < d')
    (f : ℕ → M) :
    ∑ k ∈ Finset.range (r * d'), f k =
      ∑ b ∈ Finset.range r, ∑ j ∈ Finset.range d', f (b * d' + j) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.fst * d' + p.snd) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b, j⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨hb, hj⟩
    rw [Finset.mem_range] at hb hj ⊢
    calc b * d' + j < b * d' + d' := Nat.add_lt_add_left hj _
      _ = (b + 1) * d' := by ring
      _ ≤ r * d' := Nat.mul_le_mul_right d' hb
  · rintro ⟨b₁, j₁⟩ h1 ⟨b₂, j₂⟩ h2 heq
    have hj1 : j₁ < d' := Finset.mem_range.mp (Finset.mem_product.mp h1).right
    have hj2 : j₂ < d' := Finset.mem_range.mp (Finset.mem_product.mp h2).right
    have hdiv : (b₁ * d' + j₁) / d' = (b₂ * d' + j₂) / d' := congrArg (· / d') heq
    have hmod : (b₁ * d' + j₁) % d' = (b₂ * d' + j₂) % d' := congrArg (· % d') heq
    rw [mul_comm b₁ d', mul_comm b₂ d', Nat.mul_add_div hd', Nat.mul_add_div hd',
      Nat.div_eq_of_lt hj1, Nat.div_eq_of_lt hj2, add_zero, add_zero] at hdiv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at hmod
    exact Prod.ext hdiv hmod
  · intro k hk
    have hlt : k < r * d' := Finset.mem_range.mp hk
    refine ⟨(k / d', k % d'), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
       Finset.mem_range.mpr (Nat.mod_lt k hd')⟩, ?_⟩
    dsimp only; rw [mul_comm, Nat.div_add_mod]

private theorem sum_range_mul_mod_coprime {M : Type*} [AddCommMonoid M] {d' n₀ : ℕ}
    (hd' : 0 < d') (hcop : Nat.Coprime d' n₀) (f : ℕ → M) :
    ∑ j ∈ Finset.range d', f ((j * n₀) % d') = ∑ m ∈ Finset.range d', f m := by
  refine Finset.sum_nbij (fun j => (j * n₀) % d') ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd')
  · intro j₁ hj₁ j₂ hj₂ heq
    have hjmod : j₁ ≡ j₂ [MOD d'] := Nat.ModEq.cancel_right_of_coprime hcop heq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hj₁),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj₂)] at hjmod
  · intro m hm
    have hmlt : m < d' := Finset.mem_range.mp hm
    have : NeZero d' := ⟨hd'.ne'⟩
    let u := ZMod.unitOfCoprime n₀ hcop.symm
    let j := ((m : ZMod d') * (u⁻¹ : (ZMod d')ˣ).val).val
    refine ⟨j, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    have hcast : ((j * n₀ : ℕ) : ZMod d') = (m : ZMod d') := by
      push_cast
      simp only [j, ZMod.natCast_zmod_val, mul_assoc]
      have hu : (u⁻¹ : (ZMod d')ˣ).val * (n₀ : ZMod d') = 1 := by
        change (u⁻¹ : (ZMod d')ˣ).val * u.val = 1
        exact_mod_cast u.inv_mul
      rw [hu, mul_one]
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmlt] at hval

private theorem sum_range_pow_eq_ite_dvd {S : Type u} [CommRing S] {q d : ℕ} (hq : q ≠ 0)
    (hdq : d ∣ q) (ζ : S) (hζq : ζ ^ q = 1)
    (hgeom : ∀ e ∈ q.divisors, e ≠ 1 → ∑ k ∈ Finset.range e, (ζ ^ (q / e)) ^ k = 0) (n : ℕ) :
    ∑ k ∈ Finset.range d, (ζ ^ (q / d)) ^ (k * n) = if d ∣ n then (d : S) else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero hq)
  by_cases hdn : d ∣ n
  · rw [ite_eq_left hdn]
    rcases hdn with ⟨m, rfl⟩
    have hone : ∀ k : ℕ, (ζ ^ (q / d)) ^ (k * (d * m)) = 1 := fun k => by
      rw [← pow_mul, show q / d * (k * (d * m)) = q * (k * m) by
        calc q / d * (k * (d * m)) = (q / d * d) * (k * m) := by ring
          _ = q * (k * m) := by rw [Nat.div_mul_cancel hdq],
        pow_mul, hζq, one_pow]
    simp only [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdn]
    let r := Nat.gcd d n
    have hrd : r ∣ d := Nat.gcd_dvd_left d n
    have hrn : r ∣ n := Nat.gcd_dvd_right d n
    have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left n hd_pos
    let d' := d / r; let n₀ := n / r
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hrd) hr_pos
    have hd'_ne1 : d' ≠ 1 := fun h1 => hdn (by
      have : d = r := by
        rw [← Nat.mul_div_cancel' hrd]
        change r * d' = r
        rw [h1, mul_one]
      exact this ▸ hrn)
    have hd'_dvd_q : d' ∣ q := (Nat.div_dvd_of_dvd hrd).trans hdq
    have hcop_dn : Nat.Coprime d' n₀ := Nat.coprime_div_gcd_div_gcd hr_pos
    let ω : S := ζ ^ (q / d')
    have hω_pow : ω ^ d' = 1 := by
      dsimp only [ω]; rw [← pow_mul, Nat.div_mul_cancel hd'_dvd_q, hζq]
    have hterm_eq : ∀ k : ℕ, (ζ ^ (q / d)) ^ (k * n) = ω ^ ((k * n₀) % d') := fun k => by
      have hqd' : q / d' = q / d * r := Nat.div_eq_of_eq_mul_left hd'_pos (by
        calc q = q / d * d := (Nat.div_mul_cancel hdq).symm
          _ = q / d * (d' * r) := by rw [Nat.div_mul_cancel hrd]
          _ = q / d * r * d' := by ring)
      have hexp : q / d * (k * n) = (q / d') * (k * n₀) := by
        rw [hqd']
        calc q / d * (k * n) = q / d * (k * (r * n₀)) := by rw [Nat.mul_div_cancel' hrn]
          _ = q / d * r * (k * n₀) := by ring
      rw [← pow_mul, hexp, pow_mul]
      change ω ^ (k * n₀) = ω ^ ((k * n₀) % d')
      conv_lhs => rw [← Nat.div_add_mod (k * n₀) d']
      rw [pow_add, pow_mul, hω_pow, one_pow, one_mul]
    rw [show Finset.range d = Finset.range (r * d') from
        congrArg Finset.range (Nat.mul_div_cancel' hrd).symm,
      sum_range_mul_blocks hd'_pos]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hstep : ∑ j ∈ Finset.range d', (ζ ^ (q / d)) ^ ((b * d' + j) * n) =
        ∑ j ∈ Finset.range d', ω ^ ((j * n₀) % d') :=
      Finset.sum_congr rfl fun j _ => by
        rw [hterm_eq (b * d' + j), show (b * d' + j) * n₀ = j * n₀ + d' * (b * n₀) by ring,
          Nat.add_mul_mod_self_left]
    rw [hstep, sum_range_mul_mod_coprime hd'_pos hcop_dn (fun m => ω ^ m)]
    exact hgeom d' (Nat.mem_divisors.mpr ⟨hd'_dvd_q, hq⟩) hd'_ne1

/-- Pure-algebraic primitive `q`-th cyclotomic root trace equality over ANY commutative ring `S`:
if `ζ ^ q = 1` and all nontrivial divisor geometric sub-sums vanish, then
`∑_{a < q, gcd(a, q) = 1} ζ ^ (a * n) = (ramanujanSum q n : S)`. -/
theorem sum_coprime_pow_eq_ramanujanSum {S : Type u} [CommRing S] {q : ℕ} (hq : q ≠ 0)
    (ζ : S) (hζq : ζ ^ q = 1)
    (hgeom : ∀ d ∈ q.divisors, d ≠ 1 → ∑ k ∈ Finset.range d, (ζ ^ (q / d)) ^ k = 0) (n : ℕ) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ζ ^ (a * n) =
      (ramanujanSum q n : S) := by
  let F : ℕ → S := fun d =>
    ∑ b ∈ (Finset.range d).filter (fun b => Nat.Coprime b d), (ζ ^ (q / d)) ^ (b * n)
  let G : ℕ → S := fun d => if d ∣ n then (d : S) else 0
  have hFG : ∀ d > 0, d ∈ (q.divisors : Set ℕ) → ∑ e ∈ d.divisors, F e = G d := fun d _ hd => by
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).left
    rw [sum_divisors_coprime_pow_partition hq hdq ζ n,
      sum_range_pow_eq_ite_dvd hq hdq ζ hζq hgeom n]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on (R := S) (q.divisors : Set ℕ)
    (fun a b hab hb => Nat.mem_divisors.mpr ⟨hab.trans (Nat.mem_divisors.mp hb).left, hq⟩)).mp
    hFG q (Nat.pos_of_ne_zero hq) (Nat.mem_divisors.mpr ⟨dvd_rfl, hq⟩)
  have hFq : F q = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ζ ^ (a * n) := by
    simp only [F, Nat.div_self (Nat.pos_of_ne_zero hq), pow_one]
  rw [← hFq, ← hinv, Nat.sum_divisorsAntidiagonal' (fun x y => μ x • G y)]
  unfold ramanujanSum
  rw [ite_eq_right hq, Int.cast_sum,
    ← Finset.sum_subset (Nat.divisors_subset_of_dvd hq (Nat.gcd_dvd_left q n))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).left.trans (Nat.gcd_dvd_right q n)
    simp only [G, ite_eq_left hdn, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_comm]
  · intro d hd hnmem
    have hndn : ¬ d ∣ n := fun hdn => hnmem
      (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hd).left hdn,
        (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hq)).ne'⟩)
    simp only [G, ite_eq_right hndn, smul_zero]

end Cslib.NumberTheory.RamanujanSumsAndThreeSquares
