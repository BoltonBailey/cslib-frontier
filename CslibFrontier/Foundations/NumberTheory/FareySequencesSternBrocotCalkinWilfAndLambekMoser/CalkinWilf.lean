/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.FareySequencesSternBrocotCalkinWilfAndLambekMoser.SternBrocot
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stern's Diatomic Sequence, Hyperbinary Representations, and the Calkin–Wilf–Newman Bijection

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` formalization of M. A.
Stern's (1858) diatomic sequence `sternFusc`, canonical hyperbinary representations
`HyperbinaryRep n` with exact count `Fintype.card (HyperbinaryRep n) = sternFusc (n + 1)`, N.
Calkin and H. S. Wilf's (2000) bijection `calkinWilfEquiv : ℕ ≃ PosRat`, and M. Newman's (2003)
closed one-step rational enumeration `calkinWilfStep` / `calkinWilfNext`.

## Main definitions

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.hyperbinaryEval`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.HyperbinaryRep`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.instDecidableEqHyperbinaryRep`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.instFintypeHyperbinaryRep`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilfEquiv`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilfStep`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilfNext`

## Main results

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc_recurrence_and_coprime`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternFusc_eq_card_hyperbinaryRep`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.calkinWilf_and_newman_next_spec`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.FareySternBrocotAndCalkinWilf

/-! ### 2b. Stern's diatomic `fusc` (1858), hyperbinary reps, & Calkin–Wilf–Newman (2000/2003) -/

/-- **M. A. Stern's (1858) Computable Diatomic Sequence `sternFusc : ℕ → ℕ`:**
`sternFusc 0 = 0`, `sternFusc 1 = 1`, `sternFusc (2 n) = sternFusc n`,
`sternFusc (2 n + 1) = sternFusc n + sternFusc (n + 1)`. -/
def sternFusc (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n % 2 = 0 then sternFusc (n / 2)
  else sternFusc (n / 2) + sternFusc (n / 2 + 1)
termination_by n
decreasing_by all_goals omega

private lemma sternFusc_zero : sternFusc 0 = 0 := by
  rw [sternFusc]
  decide

private lemma sternFusc_one : sternFusc 1 = 1 := by
  rw [sternFusc]
  decide

private lemma sternFusc_two_mul (n : ℕ) : sternFusc (2 * n) = sternFusc n := by
  cases n with
  | zero => simp only [mul_zero]
  | succ k =>
    rw [sternFusc]
    have h1 : ¬ 2 * (k + 1) ≤ 1 := by omega
    have h2 : (2 * (k + 1)) % 2 = 0 := by omega
    have h3 : (2 * (k + 1)) / 2 = k + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]

private lemma sternFusc_two_mul_add_one (n : ℕ) :
    sternFusc (2 * n + 1) = sternFusc n + sternFusc (n + 1) := by
  cases n with
  | zero => simp only [mul_zero, zero_add, sternFusc_zero, sternFusc_one]
  | succ k =>
    rw [sternFusc]
    have h1 : ¬ 2 * (k + 1) + 1 ≤ 1 := by omega
    have h2 : ¬ (2 * (k + 1) + 1) % 2 = 0 := by omega
    have h3 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]

private lemma sternFusc_two : sternFusc 2 = 1 := by
  change sternFusc (2 * 1) = 1
  simp only [sternFusc_two_mul, sternFusc_one]

private lemma sternFusc_pos_and_coprime :
    ∀ n : ℕ, 1 ≤ sternFusc (n + 1) ∧ Nat.Coprime (sternFusc n) (sternFusc (n + 1)) := by
  intro n
  refine Nat.strongRecOn n fun m ih => ?_
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp only [mul_zero, zero_add, sternFusc_zero, sternFusc_one, le_refl,
        Nat.coprime_zero_left, and_self]
    | succ j =>
      have hprev := ih (j + 1) (by omega)
      rw [sternFusc_two_mul, sternFusc_two_mul_add_one]
      exact ⟨by omega, Nat.coprime_self_add_right.mpr hprev.2⟩
  · have hprev := ih k (by omega)
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, sternFusc_two_mul_add_one, sternFusc_two_mul]
    exact ⟨hprev.1, (Nat.coprime_add_self_right.mpr hprev.2.symm).symm⟩

private lemma sternFusc_succ_pos (n : ℕ) : 1 ≤ sternFusc (n + 1) :=
  (sternFusc_pos_and_coprime n).1

private lemma sternFusc_succ_cast_ne_zero (n : ℕ) : (sternFusc (n + 1) : ℚ) ≠ 0 := by
  have := sternFusc_succ_pos n
  positivity

/-- Defining binary recurrences, strict positivity for `n ≥ 1`, and consecutive coprimality
`Nat.Coprime (sternFusc n) (sternFusc (n + 1))` of Stern's diatomic sequence. -/
theorem sternFusc_recurrence_and_coprime (n : ℕ) :
    sternFusc 0 = 0 ∧
      sternFusc 1 = 1 ∧
      sternFusc (2 * n) = sternFusc n ∧
      sternFusc (2 * n + 1) = sternFusc n + sternFusc (n + 1) ∧
      1 ≤ sternFusc (n + 1) ∧
      Nat.Coprime (sternFusc n) (sternFusc (n + 1)) :=
  ⟨sternFusc_zero, sternFusc_one, sternFusc_two_mul n, sternFusc_two_mul_add_one n,
    (sternFusc_pos_and_coprime n).1, (sternFusc_pos_and_coprime n).2⟩

/-- Little-endian base-`2` evaluation `∑_i d_i 2^i` of a hyperbinary digit list
with digits `d_i ∈ {0, 1, 2}`. -/
@[expose] def hyperbinaryEval : List (Fin 3) → ℕ
  | [] => 0
  | d :: ds => d.val + 2 * hyperbinaryEval ds

/-- Canonical (no trailing zero) hyperbinary representations `n = ∑_i d_i 2^i`
with digits `d_i ∈ Fin 3`. -/
@[expose] def HyperbinaryRep (n : ℕ) : Type :=
  {ds : List (Fin 3) // hyperbinaryEval ds = n ∧ ∀ h : ds ≠ [], ds.getLast h ≠ 0}

/-- Computable `DecidableEq` on `HyperbinaryRep n`. -/
instance instDecidableEqHyperbinaryRep (n : ℕ) : DecidableEq (HyperbinaryRep n) :=
  fun x y => decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

private lemma hyperbinaryEval_append (xs ys : List (Fin 3)) :
    hyperbinaryEval (xs ++ ys) = hyperbinaryEval xs + 2 ^ xs.length * hyperbinaryEval ys := by
  induction xs with
  | nil => simp only [List.nil_append, hyperbinaryEval, List.length_nil, pow_zero, one_mul,
      zero_add]
  | cons d xs ih =>
    simp only [List.cons_append, hyperbinaryEval, List.length_cons, pow_succ, ih]
    ring

private lemma hyperbinaryRep_length_le {n : ℕ} {ds : List (Fin 3)}
    (heval : hyperbinaryEval ds = n) (hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0) :
    ds.length ≤ n := by
  cases ds with
  | nil => exact Nat.zero_le n
  | cons d rest =>
    have hne : d :: rest ≠ [] := List.cons_ne_nil d rest
    have hdl : ((d :: rest).dropLast).length + 1 = (d :: rest).length := by
      simp only [List.length_dropLast, List.length_cons]
      omega
    have hlast_pos : 1 ≤ ((d :: rest).getLast hne).val :=
      Nat.pos_of_ne_zero fun hv => hlast hne (Fin.ext hv)
    have hge : 2 ^ ((d :: rest).dropLast).length ≤ hyperbinaryEval (d :: rest) := by
      conv_rhs => rw [← List.dropLast_append_getLast hne, hyperbinaryEval_append]
      simp only [hyperbinaryEval, mul_zero, add_zero]
      nlinarith [Nat.one_le_two_pow (n := ((d :: rest).dropLast).length)]
    have hpow := Nat.lt_two_pow_self (n := ((d :: rest).dropLast).length)
    omega

private lemma getLast_ne_zero_iff_getLast? (ds : List (Fin 3)) :
    (∀ h : ds ≠ [], ds.getLast h ≠ 0) ↔ ds.getLast? ≠ some 0 := by
  cases ds with
  | nil => simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, List.getLast?_nil,
      reduceCtorEq, not_false_eq_true]
  | cons d rest =>
    have hne : d :: rest ≠ [] := List.cons_ne_nil d rest
    rw [List.getLast?_eq_some_getLast hne]
    exact ⟨fun h heq => h hne (Option.some.inj heq), fun h _ heq => h (congrArg some heq)⟩

/-- Computable `Fintype` structure on `HyperbinaryRep n` (via length bound `ds.length ≤ n`). -/
instance instFintypeHyperbinaryRep (n : ℕ) : Fintype (HyperbinaryRep n) :=
  let allLists : Finset (List (Fin 3)) :=
    (Finset.univ : Finset (Σ len : Fin (n + 1), Fin len.val → Fin 3)).image
      fun p => List.ofFn p.snd
  let validLists : Finset (List (Fin 3)) :=
    allLists.filter fun ds => hyperbinaryEval ds = n ∧ ds.getLast? ≠ some 0
  Fintype.subtype validLists fun ds => by
    simp only [validLists, allLists, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, getLast_ne_zero_iff_getLast?]
    refine ⟨fun ⟨_, h⟩ => h, fun ⟨heval, hlast⟩ => ⟨?_, heval, hlast⟩⟩
    have hlen : ds.length < n + 1 := Nat.lt_succ_of_le
      (hyperbinaryRep_length_le heval ((getLast_ne_zero_iff_getLast? ds).mpr hlast))
    exact ⟨⟨⟨ds.length, hlen⟩, fun i => ds[i.val]⟩, List.ofFn_getElem⟩

private def hyperbinaryRepZeroEquiv : HyperbinaryRep 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl, fun h => absurd rfl h⟩
  left_inv x := Subtype.ext <|
    (List.eq_nil_of_length_eq_zero
      (Nat.le_zero.mp (hyperbinaryRep_length_le x.property.1 x.property.2))).symm
  right_inv _ := rfl

private lemma getLast_cons_ne_zero (d : Fin 3) (hd : d ≠ 0) (ds : List (Fin 3))
    (hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0) :
    ∀ h : d :: ds ≠ [], (d :: ds).getLast h ≠ 0 := fun _ => by
  cases ds with
  | nil => exact hd
  | cons a rest =>
    rw [List.getLast_cons (List.cons_ne_nil a rest)]
    exact hlast (List.cons_ne_nil a rest)

private lemma getLast_tail_ne_zero {d : Fin 3} {ds : List (Fin 3)}
    (hlast : ∀ h : d :: ds ≠ [], (d :: ds).getLast h ≠ 0) :
    ∀ h : ds ≠ [], ds.getLast h ≠ 0 := fun hne => by
  have hl := hlast (List.cons_ne_nil d ds)
  rwa [List.getLast_cons hne] at hl

private def hyperbinaryRepOddEquiv (k : ℕ) : HyperbinaryRep (2 * k + 1) ≃ HyperbinaryRep k where
  toFun
    | ⟨[], h⟩ => absurd h.1 (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ =>
      ⟨ds, by
        have hev := h.1
        rw [hyperbinaryEval] at hev
        have := d.isLt
        omega,
        getLast_tail_ne_zero h.2⟩
  invFun y :=
    ⟨(1 : Fin 3) :: y.val,
      by
        simp only [hyperbinaryEval, Fin.val_one, y.property.1]
        omega,
      getLast_cons_ne_zero 1 (by decide) y.val y.property.2⟩
  left_inv
    | ⟨[], h⟩ => absurd h.1 (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ => Subtype.ext <| by
      have hev := h.1
      rw [hyperbinaryEval] at hev
      have := d.isLt
      have hd1 : d = 1 := Fin.ext (by omega)
      subst hd1
      rfl
  right_inv _ := Subtype.ext rfl

private def hyperbinaryRepEvenSuccEquiv (k : ℕ) :
    HyperbinaryRep (2 * (k + 1)) ≃ HyperbinaryRep (k + 1) ⊕ HyperbinaryRep k where
  toFun
    | ⟨[], h⟩ => absurd h.1 (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ =>
      if hd0 : d.val = 0 then
        Sum.inl ⟨ds, by
          have hev := h.1
          rw [hyperbinaryEval, hd0] at hev
          omega,
          getLast_tail_ne_zero h.2⟩
      else
        Sum.inr ⟨ds, by
          have hev := h.1
          rw [hyperbinaryEval] at hev
          have := d.isLt
          omega,
          getLast_tail_ne_zero h.2⟩
  invFun
    | Sum.inl y =>
      ⟨(0 : Fin 3) :: y.val,
        by simp only [hyperbinaryEval, Fin.val_zero, zero_add, y.property.1],
        fun _ => by
          have hne : y.val ≠ [] := fun hnil => by
            have hev := y.property.1
            rw [hnil, hyperbinaryEval] at hev
            omega
          rw [List.getLast_cons hne]
          exact y.property.2 hne⟩
    | Sum.inr y =>
      ⟨(2 : Fin 3) :: y.val,
        by
          simp only [hyperbinaryEval, y.property.1]
          change 2 + 2 * k = 2 * (k + 1)
          omega,
        getLast_cons_ne_zero 2 (by decide) y.val y.property.2⟩
  left_inv
    | ⟨[], h⟩ => absurd h.1 (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ => Subtype.ext <| by
      have hev := h.1
      rw [hyperbinaryEval] at hev
      have := d.isLt
      by_cases hd0 : d.val = 0
      · have : d = 0 := Fin.ext hd0
        subst this
        rfl
      · have : d = 2 := Fin.ext (by omega)
        subst this
        rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- **Hyperbinary Representation Theorem:** for every `n : ℕ`, the exact number of canonical
hyperbinary representations of `n` equals `sternFusc (n + 1)`. -/
theorem sternFusc_eq_card_hyperbinaryRep (n : ℕ) :
    Fintype.card (HyperbinaryRep n) = sternFusc (n + 1) := by
  refine Nat.strongRecOn n fun m ih => ?_
  cases m with
  | zero =>
    rw [Fintype.card_congr hyperbinaryRepZeroEquiv, Fintype.card_unique, sternFusc_one]
  | succ r =>
    rcases Nat.even_or_odd' (r + 1) with ⟨k, hk | hk⟩
    · cases k with
      | zero => omega
      | succ j =>
        rw [hk, Fintype.card_congr (hyperbinaryRepEvenSuccEquiv j), Fintype.card_sum,
          ih (j + 1) (by omega), ih j (by omega), sternFusc_two_mul_add_one]
        omega
    · have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hk, h2, Fintype.card_congr (hyperbinaryRepOddEquiv k), ih k (by omega), sternFusc_two_mul]

private def cwEncode (n : ℕ) : PosRat :=
  let q : ℚ :=
    { num := (sternFusc (n + 1) : ℤ)
      den := sternFusc (n + 2)
      den_nz := Nat.ne_of_gt (sternFusc_succ_pos (n + 1))
      reduced := by
        simpa only [Int.natAbs_natCast] using (sternFusc_pos_and_coprime (n + 1)).2 }
  ⟨q, by
    rw [← Rat.num_div_den q]
    have h1 := sternFusc_succ_pos n
    have h2 := sternFusc_succ_pos (n + 1)
    change (0 : ℚ) < ((sternFusc (n + 1) : ℤ) : ℚ) / (sternFusc (n + 2) : ℚ)
    rw [Int.cast_natCast]
    positivity⟩

private def cwDecode (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : ℕ :=
  if hEq : a = b then 0
  else if hLt : a < b then 2 * cwDecode a (b - a) ha (by omega) + 1
  else 2 * cwDecode (a - b) b (by omega) hb + 2
termination_by a + b
decreasing_by all_goals omega

private lemma cwDecode_left_inv (n : ℕ) :
    cwDecode (sternFusc (n + 1)) (sternFusc (n + 2))
      (sternFusc_succ_pos n) (sternFusc_succ_pos (n + 1)) = n := by
  refine Nat.strongRecOn n fun m ih => ?_
  cases m with
  | zero =>
    rw [cwDecode]
    simp only [Nat.zero_add, sternFusc_one, sternFusc_two, ↓reduceDIte]
  | succ r =>
    rcases Nat.even_or_odd' (r + 1) with ⟨k, hk | hk⟩
    · cases k with
      | zero => omega
      | succ j =>
        have ha : sternFusc (r + 1 + 1) = sternFusc (j + 1) + sternFusc (j + 2) := by
          rw [show r + 1 + 1 = 2 * (j + 1) + 1 by omega, sternFusc_two_mul_add_one]
        have hb : sternFusc (r + 1 + 2) = sternFusc (j + 2) := by
          rw [show r + 1 + 2 = 2 * (j + 2) by omega, sternFusc_two_mul]
        have h1 : 1 ≤ sternFusc (j + 1) := sternFusc_succ_pos j
        rw [cwDecode]
        simp only [ha, hb,
          show ¬ sternFusc (j + 1) + sternFusc (j + 2) = sternFusc (j + 2) by omega,
          show ¬ sternFusc (j + 1) + sternFusc (j + 2) < sternFusc (j + 2) by omega,
          ↓reduceDIte, Nat.add_sub_cancel, ih j (by omega)]
        omega
    · have ha : sternFusc (r + 1 + 1) = sternFusc (k + 1) := by
        rw [show r + 1 + 1 = 2 * (k + 1) by omega, sternFusc_two_mul]
      have hb : sternFusc (r + 1 + 2) = sternFusc (k + 1) + sternFusc (k + 2) := by
        rw [show r + 1 + 2 = 2 * (k + 1) + 1 by omega, sternFusc_two_mul_add_one]
      have h2 : 1 ≤ sternFusc (k + 2) := sternFusc_succ_pos (k + 1)
      rw [cwDecode]
      simp only [ha, hb,
        show ¬ sternFusc (k + 1) = sternFusc (k + 1) + sternFusc (k + 2) by omega,
        show sternFusc (k + 1) < sternFusc (k + 1) + sternFusc (k + 2) by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, ih k (by omega)]
      omega

private lemma cwDecode_right_inv (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    let n := cwDecode a b ha hb
    sternFusc (n + 1) = a ∧ sternFusc (n + 2) = b := by
  rw [cwDecode]
  split_ifs with hEq hLt
  · subst hEq
    have ha1 : a = 1 := by rwa [Nat.coprime_self] at hcop
    simp only [ha1, Nat.zero_add, sternFusc_one, sternFusc_two, and_self]
  · have ih := cwDecode_right_inv a (b - a) ha (by omega)
      ((Nat.coprime_sub_self_right (le_of_lt hLt)).mpr hcop)
    dsimp only at ih ⊢
    set k := cwDecode a (b - a) ha (by omega)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      sternFusc_two_mul, sternFusc_two_mul_add_one, ih.1, ih.2]
    omega
  · have ih := cwDecode_right_inv (a - b) b (by omega) hb
      ((Nat.coprime_sub_self_left (by omega)).mpr hcop)
    dsimp only at ih ⊢
    set k := cwDecode (a - b) b (by omega) hb
    rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega,
      show 2 * k + 2 + 2 = 2 * (k + 2) by omega,
      sternFusc_two_mul_add_one, sternFusc_two_mul, ih.1, ih.2]
    omega
termination_by a + b
decreasing_by all_goals omega

/-- **N. Calkin & H. S. Wilf's (2000) Computable Bijection `ℕ ≃ PosRat`** sending `n` to the
reduced fraction `sternFusc (n + 1) / sternFusc (n + 2)`. -/
def calkinWilfEquiv : ℕ ≃ PosRat where
  toFun := cwEncode
  invFun q :=
    cwDecode q.val.num.natAbs q.val.den
      (by
        have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
        omega)
      q.val.den_pos
  left_inv n := by
    have hnum : (cwEncode n).val.num.natAbs = sternFusc (n + 1) := by
      simp only [cwEncode, Int.natAbs_natCast]
    have hden : (cwEncode n).val.den = sternFusc (n + 2) := rfl
    simp only [hnum, hden]
    exact cwDecode_left_inv n
  right_inv q := by
    apply Subtype.ext
    have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
    have hinv := cwDecode_right_inv q.val.num.natAbs q.val.den (by omega) q.val.den_pos
      q.val.reduced
    dsimp only at hinv
    apply Rat.ext
    · change (sternFusc (cwDecode q.val.num.natAbs q.val.den _ q.val.den_pos + 1) : ℤ) = q.val.num
      rw [hinv.1, Int.natAbs_of_nonneg (le_of_lt hpos)]
    · exact hinv.2

/-- M. Newman's (2003) closed one-step rational map `q ↦ (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹`. -/
@[expose] def calkinWilfStep (q : ℚ) : ℚ :=
  (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹

/-- Computable restriction of M. Newman's (2003) one-step map to `PosRat → PosRat`. -/
@[expose] def calkinWilfNext (q : PosRat) : PosRat :=
  ⟨calkinWilfStep q.val, by
    rw [calkinWilfStep, inv_pos]
    have h0q : (0 : ℚ) ≤ (⌊q.val⌋ : ℚ) := by
      exact_mod_cast Int.floor_nonneg.mpr (le_of_lt q.property)
    linarith [Int.lt_floor_add_one q.val]⟩

private lemma calkinWilfEquiv_val_eq_div (n : ℕ) :
    (calkinWilfEquiv n).val = (sternFusc (n + 1) : ℚ) / (sternFusc (n + 2) : ℚ) := by
  rw [← Rat.num_div_den (calkinWilfEquiv n).val]
  change ((sternFusc (n + 1) : ℤ) : ℚ) / (sternFusc (n + 2) : ℚ) = _
  rw [Int.cast_natCast]

private lemma calkinWilf_newman_step (n : ℕ) :
    (calkinWilfEquiv (n + 1)).val = calkinWilfStep (calkinWilfEquiv n).val := by
  refine Nat.strongRecOn n fun m ih => ?_
  cases m with
  | zero =>
    rw [calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div, calkinWilfStep]
    have hf3 : sternFusc 3 = 2 := by
      change sternFusc (2 * 1 + 1) = 2
      rw [sternFusc_two_mul_add_one, sternFusc_one, show (1 + 1 : ℕ) = 2 from rfl, sternFusc_two]
    simp only [Nat.zero_add, Nat.reduceAdd, sternFusc_one, sternFusc_two, hf3]
    norm_num
  | succ r =>
    rcases Nat.even_or_odd' (r + 1) with ⟨k, hk | hk⟩
    · cases k with
      | zero => omega
      | succ j =>
        have hcw_eq : (calkinWilfEquiv (r + 1)).val = (calkinWilfEquiv j).val + 1 := by
          rw [calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div,
            show r + 1 + 1 = 2 * (j + 1) + 1 by omega, show r + 1 + 2 = 2 * (j + 2) by omega,
            sternFusc_two_mul_add_one, sternFusc_two_mul]
          have hb := sternFusc_succ_cast_ne_zero (j + 1)
          push_cast
          field_simp
        have hih := ih j (by omega)
        rw [calkinWilfStep] at hih ⊢
        rw [show 2 * (⌊(calkinWilfEquiv (r + 1)).val⌋ : ℚ) + 1 - (calkinWilfEquiv (r + 1)).val =
            1 + (calkinWilfEquiv (j + 1)).val⁻¹ by
          rw [hcw_eq, Int.floor_add_one, hih, inv_inv]
          push_cast
          ring]
        rw [calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div,
          show r + 1 + 1 + 1 = 2 * (j + 2) by omega, show r + 1 + 1 + 2 = 2 * (j + 2) + 1 by omega,
          sternFusc_two_mul, sternFusc_two_mul_add_one]
        have ha := sternFusc_succ_cast_ne_zero (j + 1)
        have hb := sternFusc_succ_cast_ne_zero (j + 2)
        have hab : (sternFusc (j + 2) : ℚ) + (sternFusc (j + 3) : ℚ) ≠ 0 := by
          have := sternFusc_succ_pos (j + 1)
          positivity
        push_cast
        field_simp
    · have hfl0 : ⌊(calkinWilfEquiv (r + 1)).val⌋ = 0 := by
        refine Int.floor_eq_zero_iff.mpr ⟨le_of_lt (calkinWilfEquiv (r + 1)).property, ?_⟩
        rw [calkinWilfEquiv_val_eq_div, show r + 1 + 1 = 2 * (k + 1) by omega,
          show r + 1 + 2 = 2 * (k + 1) + 1 by omega, sternFusc_two_mul, sternFusc_two_mul_add_one]
        have ha : 1 ≤ sternFusc (k + 1) := sternFusc_succ_pos k
        have hb : 1 ≤ sternFusc (k + 2) := sternFusc_succ_pos (k + 1)
        exact (div_lt_one (by positivity : (0 : ℚ) < _)).mpr (by exact_mod_cast (by omega :
          sternFusc (k + 1) < sternFusc (k + 1) + sternFusc (k + 2)))
      rw [calkinWilfStep, hfl0, Int.cast_zero, mul_zero, zero_add,
        calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div,
        show r + 1 + 1 + 2 = 2 * (k + 2) by omega, show r + 1 + 1 = 2 * (k + 1) by omega,
        show r + 1 + 2 = 2 * (k + 1) + 1 by omega,
        sternFusc_two_mul, sternFusc_two_mul_add_one, sternFusc_two_mul]
      have hab : (sternFusc (k + 1) : ℚ) + (sternFusc (k + 2) : ℚ) ≠ 0 := by
        have := sternFusc_succ_pos k
        positivity
      push_cast
      rw [one_sub_div hab, add_sub_cancel_left, inv_div]

/-- **Calkin–Wilf Reduced-Fraction Law (2000) & M. Newman's Closed One-Step Enumeration (2003):**
`(calkinWilfEquiv n).val = sternFusc (n + 1) / sternFusc (n + 2)` in lowest terms,
`calkinWilfEquiv (n + 1) = calkinWilfNext (calkinWilfEquiv n)`, and iterating `calkinWilfNext`
(or `calkinWilfStep`) from `1` enumerates EVERY positive rational `q > 0` WITHOUT repetition. -/
theorem calkinWilf_and_newman_next_spec :
    (∀ n : ℕ,
      (calkinWilfEquiv n).val = (sternFusc (n + 1) : ℚ) / (sternFusc (n + 2) : ℚ) ∧
        (calkinWilfEquiv n).val.num = (sternFusc (n + 1) : ℤ) ∧
        (calkinWilfEquiv n).val.den = sternFusc (n + 2) ∧
        calkinWilfEquiv (n + 1) = calkinWilfNext (calkinWilfEquiv n) ∧
        calkinWilfEquiv n = calkinWilfNext^[n] ⟨1, zero_lt_one⟩ ∧
        (calkinWilfEquiv n).val = calkinWilfStep^[n] 1) ∧
      Function.Bijective (fun k : ℕ => calkinWilfNext^[k] ⟨1, zero_lt_one⟩) ∧
      ∀ q : PosRat, ∃! k : ℕ, calkinWilfStep^[k] 1 = q.val := by
  have hstep : ∀ k : ℕ, calkinWilfEquiv (k + 1) = calkinWilfNext (calkinWilfEquiv k) := fun k =>
    Subtype.ext (calkinWilf_newman_step k)
  let onePos : PosRat := ⟨1, zero_lt_one⟩
  have h0 : calkinWilfEquiv 0 = onePos := Subtype.ext <| by
    rw [calkinWilfEquiv_val_eq_div, sternFusc_one, sternFusc_two]
    norm_num
  have hiter : ∀ k : ℕ, calkinWilfEquiv k = calkinWilfNext^[k] onePos := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => rw [hstep k, ih, Function.iterate_succ_apply']
  have hiter_val : ∀ k : ℕ, (calkinWilfEquiv k).val = calkinWilfStep^[k] 1 := fun k => by
    induction k with
    | zero => rw [h0]; rfl
    | succ k ih => rw [calkinWilf_newman_step k, ih, Function.iterate_succ_apply']
  have hbij : Function.Bijective (fun k : ℕ => calkinWilfNext^[k] onePos) := by
    have hfun : (fun k : ℕ => calkinWilfNext^[k] onePos) = calkinWilfEquiv :=
      funext fun k => (hiter k).symm
    rw [hfun]
    exact calkinWilfEquiv.bijective
  refine ⟨fun n => ⟨calkinWilfEquiv_val_eq_div n, rfl, rfl, hstep n, hiter n, hiter_val n⟩,
    hbij, fun q => ⟨calkinWilfEquiv.symm q,
      by dsimp only; rw [← hiter_val, calkinWilfEquiv.apply_symm_apply],
      fun k hk => calkinWilfEquiv.injective <|
        (Subtype.ext (by rw [hiter_val, hk])).trans (calkinWilfEquiv.apply_symm_apply q).symm⟩⟩

end Cslib.NumberTheory.FareySternBrocotAndCalkinWilf
