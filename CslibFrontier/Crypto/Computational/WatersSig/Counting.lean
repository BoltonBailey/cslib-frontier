/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Waters (2005) Standard-Model Signatures: Integer-Programming Counting Bounds

This module establishes the combinatorial and probabilistic core of Waters' abort-free CDH
reduction (Waters, EUROCRYPT 2005): for query bound `Q`, modulus `m ≥ 2 * Q`, and range `K > n`,
evaluating `F(M) = x' + ∑_{M[i]=true} x_i - k * m` over uniform
`(k, x', x) : Fin K × Fin m × (Fin n → Fin m)` satisfies `F(M*) = 0` and `∀ M ∈ queried, F(M) ≠ 0`
with probability at least `1 / (2 * K * m)`, and `F(M) = 0` in `ℤ` agrees with `0` modulo `p`
whenever `K * m ≤ p`.

## Main definitions

* `Cslib.Crypto.Waters.watersFNatSum`, `Cslib.Crypto.Waters.watersF`: unsigned sum and signed
  Waters integer-programming exponent `F(M)`.
* `Cslib.Crypto.Waters.watersJ`, `Cslib.Crypto.Waters.watersJMod`: field-level and natural
  modular Waters mask sums `J(M)`.

## Main results

* `Cslib.Crypto.Waters.watersFNatSum_lt`, `Cslib.Crypto.Waters.watersF_intCast_eq_zero_iff`:
  magnitude bound `< (n + 1) * m` and zero-equivalence modulo `p ≥ K * m`.
* `Cslib.Crypto.Waters.prob_watersF_eq_zero`, `Cslib.Crypto.Waters.prob_watersF_pair_eq_zero_le`:
  exact single-message hit probability `1 / (K * m)` and pairwise collision bound `1 / (K * m * m)`.
* `Cslib.Crypto.Waters.inv_le_prob_watersGood`: union-bound lower bound `1 / (2 * K * m)` on the
  abort-free good event `F(M*) = 0 ∧ ∀ M ∈ queried, F(M) ≠ 0`.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005 (not yet verified
  against PDF; tracking in #5293).
-/

public section

namespace Cslib.Crypto.Waters

open Cslib.Probability
open scoped ENNReal

/-- Unsigned Waters sum `x' + ∑_{M[i]=true} x_i` on natural coefficients. -/
@[expose] def watersFNatSum (x' : ℕ) (xs : List ℕ) (msg : List Bool) : ℕ :=
  x' + (msg.zip xs).foldl (fun acc p => if p.1 then acc + p.2 else acc) 0

/-- Signed Waters exponent `F(M) = x' + ∑_{M[i]=true} x_i - k * m` in `ℤ`. -/
@[expose] def watersF (m k x' : ℕ) (xs : List ℕ) (msg : List Bool) : ℤ :=
  (watersFNatSum x' xs msg : ℤ) - (k : ℤ) * (m : ℤ)

/-- Waters field mask `J(M) = y' + ∑_{M[i]=true} y_i` in `ZMod p`. -/
@[expose] def watersJ {p : ℕ} (y' : ZMod p) (ys : List (ZMod p)) (msg : List Bool) : ZMod p :=
  (msg.zip ys).foldl (fun acc t => if t.1 then acc + t.2 else acc) y'

/-- Natural Waters mask sum `(y' + ∑_{M[i]=true} y_i) % p`. -/
@[expose] def watersJMod (y' : ℕ) (ys : List ℕ) (p : ℕ) (msg : List Bool) : ℕ :=
  (msg.zip ys).foldl (fun acc t => if t.1 then (acc + t.2) % p else acc) (y' % p)

/-- Congruence connecting natural `watersJMod` to `ZMod p` arithmetic in `watersJ`. -/
theorem watersJMod_cast_eq {p : ℕ} (y' : ℕ) (ys : List ℕ) (msg : List Bool) :
    (watersJMod y' ys p msg : ZMod p) =
      watersJ (y' : ZMod p) (ys.map (Nat.cast : ℕ → ZMod p)) msg := by
  suffices ∀ (acc : ℕ) (msg : List Bool) (ys : List ℕ),
      (((msg.zip ys).foldl (fun a t => if t.1 then (a + t.2) % p else a) acc : ℕ) : ZMod p) =
        (msg.zip (ys.map (Nat.cast : ℕ → ZMod p))).foldl
          (fun a t => if t.1 then a + t.2 else a) (acc : ZMod p) by
    simpa [watersJMod, watersJ, ZMod.natCast_mod] using this (y' % p) msg ys
  intro acc msg ys
  induction msg generalizing acc ys with
  | nil => simp
  | cons b msg ih =>
    cases ys with
    | nil => simp
    | cons v ys => cases b <;> simp [ih, ZMod.natCast_mod]

private theorem watersFNatSum_eq_sum (x' : ℕ) (xs : List ℕ) (msg : List Bool) :
    watersFNatSum x' xs msg = x' + ((msg.zip xs).map fun p => if p.1 then p.2 else 0).sum := by
  suffices ∀ (l : List (Bool × ℕ)) (init : ℕ),
      l.foldl (fun acc p => if p.1 then acc + p.2 else acc) init =
        init + (l.map fun p => if p.1 then p.2 else 0).sum by
    simpa [watersFNatSum] using congrArg (x' + ·) (this (msg.zip xs) 0)
  intro l init
  induction l generalizing init with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨b, v⟩
    cases b <;> simp [ih, add_assoc]

/-- Every prefix/total value of `watersFNatSum` on coefficients below `m` is `< (n + 1) * m`. -/
theorem watersFNatSum_lt {m n x' : ℕ} (hx' : x' < m) (xs : List ℕ)
    (hlen : xs.length = n) (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    watersFNatSum x' xs msg < (n + 1) * m := by
  rw [watersFNatSum_eq_sum]
  have hle : ((msg.zip xs).map fun p => if p.1 then p.2 else 0).sum ≤ (msg.zip xs).length * m := by
    simpa [List.length_map] using
      List.sum_le_length_nsmul ((msg.zip xs).map fun p => if p.1 then p.2 else 0) m fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        split_ifs
        · exact (hxs p.2 (List.of_mem_zip hp).2).le
        · exact Nat.zero_le _
  have hmin : (msg.zip xs).length ≤ n := by simp [hlen]
  nlinarith

/-- When `K * m ≤ p`, modular vanishing `(watersF m k x' xs msg : ZMod p) = 0` is equivalent to
exact integer vanishing `watersF m k x' xs msg = 0`. -/
theorem watersF_intCast_eq_zero_iff {p n K m k x' : ℕ} (hp : K * m ≤ p)
    (hk : k < K) (hnK : n < K) (hx' : x' < m) (xs : List ℕ) (hlen : xs.length = n)
    (hxs : ∀ x ∈ xs, x < m) (msg : List Bool) :
    (watersF m k x' xs msg : ZMod p) = 0 ↔ watersF m k x' xs msg = 0 := by
  refine ⟨fun hz => ?_, fun h => by simp [h]⟩
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  have hsum := watersFNatSum_lt hx' xs hlen hxs msg
  have hkm : (n + 1) * m ≤ p := (Nat.mul_le_mul_right m hnK).trans hp
  have hkm' : (k + 1) * m ≤ p := (Nat.mul_le_mul_right m hk).trans hp
  have hbounds : -(p : ℤ) < (p : ℤ) * c ∧ (p : ℤ) * c < p := by
    rw [← hc, watersF]
    have hm : 0 < m := Nat.zero_lt_of_lt hx'
    constructor <;> nlinarith
  have hlt1 : c < 1 := by nlinarith
  have hgt1 : -1 < c := by nlinarith
  have hc0 : c = 0 := by omega
  simp [hc, hc0]

private theorem watersF_eq_zero_unique {n K m : ℕ} (k₁ k₂ : Fin K) (x'₁ x'₂ : Fin m)
    (x : Fin n → Fin m) (msg : List Bool)
    (h1 : watersF m k₁.val x'₁.val (List.ofFn fun i => (x i).val) msg = 0)
    (h2 : watersF m k₂.val x'₂.val (List.ofFn fun i => (x i).val) msg = 0) :
    k₁ = k₂ ∧ x'₁ = x'₂ := by
  simp only [watersF, watersFNatSum, sub_eq_zero, ← Nat.cast_mul, Nat.cast_inj] at h1 h2
  have hk : k₁.val = k₂.val := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt <;> nlinarith [x'₁.isLt, x'₂.isLt]
  exact ⟨Fin.ext hk, Fin.ext (by nlinarith)⟩

/-- Single-message zero-hit probability: `Pr[F(msg) = 0] = 1 / (K * m)`. -/
theorem prob_watersF_eq_zero (n K m : ℕ) [NeZero K] [NeZero m] (hnK : n < K)
    (msg : List Bool) :
    ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
          PMF.pure (decide (watersF m k.val x'.val
            (List.ofFn fun i => (x i).val) msg = 0))) true =
      (1 : ℝ≥0∞) / (K * m) := by
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Fin m)) (PMF.uniformOfFintype (Fin n → Fin m))]
  rw [PMF.bind_comm]
  suffices ∀ x : Fin n → Fin m,
      ((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          PMF.pure (decide (watersF m k.val x'.val
            (List.ofFn fun i => (x i).val) msg = 0))) true = (1 : ℝ≥0∞) / (K * m) by
    simp only [PMF.bind_apply, this]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  intro x
  let R := watersFNatSum 0 (List.ofFn fun i => (x i).val) msg
  let x'0 : Fin m := ⟨(-(R : ZMod m)).val, ZMod.val_lt _⟩
  have hdvd : m ∣ x'0.val + R := (ZMod.natCast_eq_zero_iff _ _).mp (by simp [x'0])
  have hsum : x'0.val + R < (n + 1) * m := by
    simpa [watersFNatSum, R] using watersFNatSum_lt x'0.isLt _ List.length_ofFn
      (fun _ hv => (List.mem_ofFn.mp hv).elim fun i hi => hi ▸ (x i).isLt) msg
  have hk0 : (x'0.val + R) / m < K := by
    have := Nat.div_mul_cancel hdvd
    nlinarith [NeZero.pos m]
  let k0 : Fin K := ⟨(x'0.val + R) / m, hk0⟩
  have ht0 : watersF m k0.val x'0.val (List.ofFn fun i => (x i).val) msg = 0 := by
    simp only [watersF, watersFNatSum, sub_eq_zero, ← Nat.cast_mul, Nat.cast_inj]
    simpa [watersFNatSum, R, k0] using (Nat.div_mul_cancel hdvd).symm
  have hiff : ∀ t : Fin K × Fin m,
      watersF m t.1.val t.2.val (List.ofFn fun i => (x i).val) msg = 0 ↔ t = (k0, x'0) :=
    fun t => ⟨fun h => Prod.ext (watersF_eq_zero_unique t.1 k0 t.2 x'0 x msg h ht0).1
      (watersF_eq_zero_unique t.1 k0 t.2 x'0 x msg h ht0).2, fun h => h ▸ ht0⟩
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply,
    tsum_fintype, eq_comm (a := true), decide_eq_true_eq, ← Finset.mul_sum,
    ← Fintype.sum_prod_type', hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  rw [← ENNReal.mul_inv (Or.inl (NeZero.natCast_ne K ℝ≥0∞)) (Or.inl (ENNReal.natCast_ne_top K)),
    one_div]

private theorem watersFNatSum_piSplitAt {n m : ℕ} (x' : ℕ) (i₀ : Fin n)
    (y : {i : Fin n // i ≠ i₀} → Fin m) (v : Fin m) {msg : List Bool} (hmlen : msg.length = n) :
    watersFNatSum x' (List.ofFn fun i =>
        ((Equiv.piSplitAt i₀ fun _ : Fin n => Fin m).symm (v, y) i).val) msg =
      x' + ((if msg[i₀.val] then v.val else 0) +
        ∑ i : Fin n, if h : i = i₀ then 0
          else if msg[i.val]'(hmlen.symm ▸ i.isLt) then (y ⟨i, h⟩).val else 0) := by
  let x := (Equiv.piSplitAt i₀ fun _ : Fin n => Fin m).symm (v, y)
  change watersFNatSum x' (List.ofFn fun i => (x i).val) msg = _
  rw [watersFNatSum_eq_sum]
  congr 1
  have hzip : msg.zip (List.ofFn fun i => (x i).val) =
      (List.finRange n).map fun i : Fin n => (msg[i.val]'(hmlen.symm ▸ i.isLt), (x i).val) :=
    List.ext_getElem (by simp [hmlen]) fun k hk1 _ => by simp
  rw [hzip, List.map_map, ← Fin.sum_univ_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (f := fun i : Fin n =>
      if h : i = i₀ then 0 else if msg[i.val]'(hmlen.symm ▸ i.isLt) then (y ⟨i, h⟩).val else 0)
      _ (Finset.mem_univ i₀)]
  simp only [Function.comp_def, ↓reduceDIte, zero_add, x, Equiv.piSplitAt_symm_apply]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]

/-- Pairwise collision bound for distinct `n`-bit messages:
`Pr[F(m1) = 0 ∧ F(m2) = 0] ≤ 1 / (K * m^2)`. -/
theorem prob_watersF_pair_eq_zero_le (n K m : ℕ) [NeZero K] [NeZero m]
    {m1 m2 : List Bool} (hm1 : m1.length = n) (hm2 : m2.length = n) (hne : m1 ≠ m2) :
    ((PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
          PMF.pure (decide (watersF m k.val x'.val (List.ofFn fun i => (x i).val) m1 = 0 ∧
            watersF m k.val x'.val (List.ofFn fun i => (x i).val) m2 = 0))) true ≤
      (1 : ℝ≥0∞) / (K * m * m) := by
  have ⟨i₀, hdiff⟩ : ∃ i₀ : Fin n, m1[i₀.val] ≠ m2[i₀.val] := by
    by_contra h
    push Not at h
    exact hne (List.ext_getElem (hm1.trans hm2.symm) fun i hi _ => h ⟨i, hm1 ▸ hi⟩)
  let split := (Equiv.piSplitAt i₀ fun _ : Fin n => Fin m).symm
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (Fin m)) (PMF.uniformOfFintype (Fin n → Fin m))]
  rw [PMF.bind_comm, ← PMF.uniformOfFintype_bind_bind_equiv split, PMF.bind_comm]
  simp only [PMF.bind_apply]
  refine (tsum_le_tsum (fun y => mul_le_mul' le_rfl (?_ : _ ≤ (1 : ℝ≥0∞) / (K * m * m)))).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  let P : Fin m × Fin K × Fin m → Prop := fun t =>
    watersF m t.2.1.val t.2.2.val (List.ofFn fun i => (split (t.1, y) i).val) m1 = 0 ∧
      watersF m t.2.1.val t.2.2.val (List.ofFn fun i => (split (t.1, y) i).val) m2 = 0
  have huniq : ∀ t₁ t₂, P t₁ → P t₂ → t₁ = t₂ := by
    rintro ⟨v₁, k₁, x'₁⟩ ⟨v₂, k₂, x'₂⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have hv : v₁ = v₂ := by
      have ha := ha1
      have hb := hb1
      simp only [watersF, sub_eq_zero, ← Nat.cast_mul, Nat.cast_inj, split,
        watersFNatSum_piSplitAt _ i₀ y _ hm1, watersFNatSum_piSplitAt _ i₀ y _ hm2] at ha ha2 hb hb2
      cases hb1' : m1[i₀.val] <;> cases hb2' : m2[i₀.val] <;>
        simp_all only [↓reduceIte, Bool.false_eq_true, ne_eq, not_true_eq_false,
          not_false_eq_true]
      all_goals exact Fin.ext (by omega)
    subst hv
    obtain ⟨hk, hx'⟩ := watersF_eq_zero_unique k₁ k₂ x'₁ x'₂ (split (v₁, y)) m1 ha1 hb1
    simp [hk, hx']
  classical
  have hcard : (∑ t : Fin m × Fin K × Fin m, if P t then (1 : ℝ≥0∞) else 0) ≤ 1 := by
    by_cases hex : ∃ t₀, P t₀
    · obtain ⟨t₀, ht₀⟩ := hex
      have hiff : ∀ t, P t ↔ t = t₀ := fun t => ⟨fun ht => huniq t t₀ ht ht₀, fun h => h ▸ ht₀⟩
      simp [hiff]
    · simp [not_exists.mp hex]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply, tsum_fintype,
    eq_comm (a := true), decide_eq_true_eq, ← Finset.mul_sum, ← Fintype.sum_prod_type']
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcard))).trans_eq ?_
  rw [mul_one, one_div,
    ENNReal.mul_inv (Or.inl (mul_ne_zero (NeZero.natCast_ne K ℝ≥0∞) (NeZero.natCast_ne m ℝ≥0∞)))
      (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (ENNReal.natCast_ne_top m))),
    ENNReal.mul_inv (Or.inl (NeZero.natCast_ne K ℝ≥0∞)) (Or.inl (ENNReal.natCast_ne_top K))]
  ac_rfl

/-- **Abort-free Waters union bound**: for any `M*` of length `n` and any query list `queried` of
`n`-bit messages disjoint from `M*` with `2 * queried.length ≤ m`, the event
`F(M*) = 0 ∧ ∀ M ∈ queried, F(M) ≠ 0` occurs with probability at least `1 / (2 * K * m)`. -/
theorem inv_le_prob_watersGood {n K m : ℕ} [NeZero K] [NeZero m] (hnK : n < K)
    {Mstar : List Bool} (hMstar : Mstar.length = n)
    {queried : List (List Bool)} (hqLen : ∀ M ∈ queried, M.length = n)
    (hfresh : Mstar ∉ queried) (hqBound : 2 * queried.length ≤ m) :
    (1 : ℝ) / (2 * K * m) ≤
      (((PMF.uniformOfFintype (Fin K)).bind fun k =>
        (PMF.uniformOfFintype (Fin m)).bind fun x' =>
          (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x =>
            PMF.pure (decide (watersF m k.val x'.val (List.ofFn fun i => (x i).val) Mstar = 0 ∧
              ∀ M ∈ queried,
                watersF m k.val x'.val (List.ofFn fun i => (x i).val) M ≠ 0))) true).toReal := by
  let μ : PMF (Fin K × Fin m × (Fin n → Fin m)) :=
    (PMF.uniformOfFintype (Fin K)).bind fun k =>
      (PMF.uniformOfFintype (Fin m)).bind fun x' =>
        (PMF.uniformOfFintype (Fin n → Fin m)).bind fun x => PMF.pure (k, x', x)
  let f (t : Fin K × Fin m × (Fin n → Fin m)) (M : List Bool) : Prop :=
    watersF m t.1.val t.2.1.val (List.ofFn fun i => (t.2.2 i).val) M = 0
  let prob (P : Fin K × Fin m × (Fin n → Fin m) → Prop) [DecidablePred P] : ℝ≥0∞ :=
    (μ.bind fun t => PMF.pure (decide (P t))) true
  suffices (1 : ℝ) / (2 * K * m) ≤ (prob (fun t => f t Mstar ∧ ∀ M ∈ queried, ¬ f t M)).toReal by
    simpa only [prob, μ, f, PMF.bind_bind, PMF.pure_bind, ne_eq] using this
  have hunion : ∀ l : List (List Bool),
      prob (fun t => f t Mstar) ≤ prob (fun t => f t Mstar ∧ ∀ M ∈ l, ¬ f t M) +
        (l.map fun M => prob (fun t => f t Mstar ∧ f t M)).sum := by
    intro l
    induction l with
    | nil => simp [prob]
    | cons M l ih =>
      simp only [List.map_cons, List.sum_cons, ← add_assoc]
      refine ih.trans (add_le_add ?_ le_rfl)
      simp only [prob, PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq,
        tsum_fintype, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_le_sum fun t _ => mul_le_mul' le_rfl ?_
      by_cases h1 : f t Mstar <;> by_cases h2 : f t M <;> simp [h1, h2]
      split_ifs <;> simp
  have hbound : (1 : ℝ≥0∞) / (K * m) ≤ prob (fun t => f t Mstar ∧ ∀ M ∈ queried, ¬ f t M) +
      queried.length * ((1 : ℝ≥0∞) / (K * m * m)) := by
    have hstar : prob (fun t => f t Mstar) = (1 : ℝ≥0∞) / (K * m) := by
      simpa only [prob, μ, f, PMF.bind_bind, PMF.pure_bind] using
        prob_watersF_eq_zero n K m hnK Mstar
    have hqsum : (queried.map fun M => prob (fun t => f t Mstar ∧ f t M)).sum ≤
        queried.length * ((1 : ℝ≥0∞) / (K * m * m)) := by
      simpa [List.length_map, nsmul_eq_mul] using
        List.sum_le_length_nsmul (queried.map fun M => prob (fun t => f t Mstar ∧ f t M))
          ((1 : ℝ≥0∞) / (K * m * m)) fun r hr => by
            obtain ⟨M, hMq, rfl⟩ := List.mem_map.mp hr
            simpa only [prob, μ, f, PMF.bind_bind, PMF.pure_bind] using
              prob_watersF_pair_eq_zero_le n K m hMstar (hqLen M hMq)
                (fun heq => hfresh (heq ▸ hMq))
    exact hstar ▸ (hunion queried).trans (add_le_add le_rfl hqsum)
  have _ : (1 : ℝ≥0∞) / (K * m * m) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top
    (mul_ne_zero (mul_ne_zero (NeZero.natCast_ne K ℝ≥0∞) (NeZero.natCast_ne m ℝ≥0∞))
      (NeZero.natCast_ne m ℝ≥0∞))
  ennreal_to_real at hbound
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hkm : (0 : ℝ) < K * m := by positivity
  have hqR : 2 * (queried.length : ℝ) ≤ m := by exact_mod_cast hqBound
  have harith : (1 : ℝ) / (2 * K * m) ≤
      (1 : ℝ) / (K * m) - queried.length * ((1 : ℝ) / (K * m * m)) := by
    rw [show (1 : ℝ) / (K * m) - queried.length * ((1 : ℝ) / (K * m * m)) =
      (m - queried.length : ℝ) / (K * m * m) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end Cslib.Crypto.Waters
