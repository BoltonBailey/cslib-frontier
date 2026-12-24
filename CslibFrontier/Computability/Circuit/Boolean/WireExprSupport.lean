/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExpr

/-!
# Conservative intervals for wire preimages and substitution constants

The interval computations use the syntax of the wire expression. They may return a larger
interval than the actual support, which is sufficient for pruning a search for a wire.
An interval with upper endpoint at most its lower endpoint is empty. In particular, the
lower endpoint of an empty interval can exceed the input length.

## Main results

* `WireExpr.inputImage_spec` bounds the preimage of an interval under a wire expression.
* `SubstExpr.constSupport_spec` covers the positions where a substitution supplies a constant.
* `SubstExpr.constSupport_le` bounds both endpoints of that interval by the number of outputs.
* `SubstExpr.inputImage_spec` transports an interval through a substitution.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-! ### Conservative support intervals for substitution expressions -/

/-- Conservative union of two half-open intervals `[a.1, a.2)` and `[b.1, b.2)`. -/
def intervalUnion (a b : ℕ × ℕ) : ℕ × ℕ :=
  if a.2 ≤ a.1 then b
  else if b.2 ≤ b.1 then a
  else (min a.1 b.1, max a.2 b.2)

/-- Shift a half-open interval right by `c`, keeping empty intervals empty. -/
def shiftInterval (c : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
  if r.2 ≤ r.1 then (0, 0) else (c + r.1, c + r.2)

private theorem mem_intervalUnion_left {a b : ℕ × ℕ} {x : ℕ} (h1 : a.1 ≤ x) (h2 : x < a.2) :
    (intervalUnion a b).1 ≤ x ∧ x < (intervalUnion a b).2 := by
  unfold intervalUnion
  split_ifs <;> omega

private theorem mem_intervalUnion_right {a b : ℕ × ℕ} {x : ℕ} (h1 : b.1 ≤ x) (h2 : x < b.2) :
    (intervalUnion a b).1 ≤ x ∧ x < (intervalUnion a b).2 := by
  unfold intervalUnion
  split_ifs <;> omega

private theorem mem_shifted_right {a b : ℕ × ℕ} {c j : ℕ} (hc : c ≤ j)
    (h : b.1 ≤ j - c ∧ j - c < b.2) :
    (intervalUnion a (shiftInterval c b)).1 ≤ j ∧ j < (intervalUnion a (shiftInterval c b)).2 := by
  apply mem_intervalUnion_right
  · unfold shiftInterval
    split <;> omega
  · unfold shiftInterval
    split <;> omega

namespace WireExpr

/-- The interval `inputImage` gives for `digits R (affine a b) loE`, where `rb` stands for
`loE.rangeBound R`: it inverts `affine a b` on the quotient by `R`, allowing the low digit any
value below `rb`. -/
def digitsAffineImage (R a b rb m lo hi : ℕ) : ℕ × ℕ :=
  if hi ≤ lo then (0, 0)
  else if R = 0 ∨ a = 0 then (0, m)
  else if hi ≤ b then (0, 0)
  else ((lo - (b + rb)) / a * R, min m ((hi - b + a - 1) / a * R))

/-- Conservative interval `[lo', hi')` containing every `j < m` with `f.eval j ∈ [lo, hi)`. -/
def inputImage : WireExpr → ℕ → ℕ → ℕ → ℕ × ℕ
  | affine a b, m, lo, hi =>
    if hi ≤ lo then (0, 0)
    else if a = 0 then (if lo ≤ b ∧ b < hi then (0, m) else (0, 0))
    else if hi ≤ b then (0, 0)
    else ((lo - b) / a, min m ((hi - b + a - 1) / a))
  | digits R (affine a b) loE, m, lo, hi => digitsAffineImage R a b (loE.rangeBound R) m lo hi
  | cond 0 c loE hiE, m, lo, hi =>
    intervalUnion (loE.inputImage (min c m) lo hi) (shiftInterval c (hiE.inputImage (m - c) lo hi))
  | _, m, lo, hi => if hi ≤ lo then (0, 0) else (0, m)

/-- Every index mapped into the requested interval lies in the computed preimage bound. -/
theorem inputImage_spec : ∀ (f : WireExpr) {m lo hi j : ℕ},
    j < m → lo ≤ f.eval j → f.eval j < hi →
    (f.inputImage m lo hi).1 ≤ j ∧ j < (f.inputImage m lo hi).2
  | affine a b, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [eval_affine] at hlo hhi
    simp only [inputImage]
    have hne : ¬ hi ≤ lo := by omega
    rw [ite_eq_right hne]
    split_ifs with ha hba hhb
    · exact ⟨Nat.zero_le _, hjm⟩
    · subst ha; simp at hlo hhi; omega
    · omega
    · have ha' : 0 < a := Nat.pos_of_ne_zero ha
      refine ⟨(Nat.div_le_iff_le_mul_add_pred ha').2 (by omega), lt_min hjm ?_⟩
      have hle : j + 1 ≤ (hi - b + a - 1) / a :=
        (Nat.le_div_iff_mul_le ha').2 (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
      omega
  | digits R (affine a b) loE, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [eval_digits, eval_affine] at hlo hhi
    simp only [inputImage, digitsAffineImage]
    have hne : ¬ hi ≤ lo := by omega
    rw [ite_eq_right hne]
    split_ifs with hRa hhb
    · exact ⟨Nat.zero_le _, hjm⟩
    · omega
    · have hR : 0 < R := by omega
      have ha : 0 < a := by omega
      have hlow : loE.eval (j % R) < loE.rangeBound R := loE.eval_lt_rangeBound (Nat.mod_lt j hR)
      have hqLo : (lo - (b + loE.rangeBound R)) / a ≤ j / R := by
        apply (Nat.div_le_iff_le_mul_add_pred ha).2
        have : lo - (b + loE.rangeBound R) ≤ a * (j / R) := by omega
        omega
      have hqHi : j / R < (hi - b + a - 1) / a :=
        (Nat.le_div_iff_mul_le ha).2 (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
      refine ⟨(Nat.mul_le_mul_right R hqLo).trans (Nat.div_mul_le_self j R), lt_min hjm ?_⟩
      exact (Nat.div_lt_iff_lt_mul hR).mp hqHi
  | cond 0 c loE hiE, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [inputImage]
    by_cases hc : j < c
    · rw [eval_cond_zero_of_lt hc] at hlo hhi
      have h := inputImage_spec loE (lt_min hc hjm) hlo hhi
      exact mem_intervalUnion_left h.1 h.2
    · rw [eval_cond, Nat.mod_zero, ite_eq_right hc] at hlo hhi
      apply mem_shifted_right (by omega)
      exact inputImage_spec hiE (show j - c < m - c by omega) hlo hhi
  | digits R (digits ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | digits R (cond ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | digits R (comp ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | digits R (table ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | cond (_ + 1) c loE hiE, m, lo, hi, j, hjm, hlo, hhi
  | comp _ _, m, lo, hi, j, hjm, hlo, hhi
  | table _, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [inputImage, ite_eq_right (show ¬ hi ≤ lo by omega)]
    exact ⟨Nat.zero_le _, hjm⟩

-- A constant map hits the lower endpoint and misses the exclusive upper endpoint.
private example :
    (affine 0 2).inputImage 3 2 3 = (0, 3) ∧
    (affine 0 2).inputImage 3 1 2 = (0, 0) := by
  decide

-- At a positive radix the upper endpoint remains exclusive after scaling by the radix.
private example :
    (affine 2 0).inputImage 10 3 7 = (1, 4) ∧
    (digits 2 (affine 2 0) (affine 1 0)).inputImage 10 0 4 = (0, 4) := by
  decide

end WireExpr

namespace SubstExpr

/-- Conservative interval `[lo, hi)` containing every `j < m` with `s.eval j = .inr b`. -/
def constSupport : SubstExpr → ℕ → Bool → ℕ × ℕ
  | inp _, _, _ => (0, 0)
  | const b', m, b => if b' = b then (0, m) else (0, 0)
  | bit .., m, _ | adv .., m, _ | bitLsb .., m, _ | advLsb .., m, _ => (0, m)
  | cond 0 c lo hi, m, b =>
    intervalUnion (lo.constSupport (min c m) b) (shiftInterval c (hi.constSupport (m - c) b))
  | cond (_ + 1) _ _ _, m, _ => (0, m)
  | bind _ _, m, _ => (0, m)

/-- Every occurrence of the specified constant lies in the computed support interval. -/
theorem constSupport_spec : ∀ (s : SubstExpr) {m j : ℕ} {b : Bool},
    j < m → s.eval j = .inr b →
    (s.constSupport m b).1 ≤ j ∧ j < (s.constSupport m b).2
  | inp _, _, _, _, _, h => by cases h
  | const b', m, j, b, hjm, h => by
    simp only [eval_const, Sum.inr.injEq] at h
    subst h
    simp [constSupport, hjm]
  | bit .., _, _, _, hjm, _ | adv .., _, _, _, hjm, _
  | bitLsb .., _, _, _, hjm, _ | advLsb .., _, _, _, hjm, _ => ⟨Nat.zero_le _, hjm⟩
  | cond 0 c lo hi, m, j, b, hjm, h => by
    simp only [constSupport]
    by_cases hc : j < c
    · rw [eval_cond_zero_of_lt hc] at h
      have h1 := constSupport_spec lo (lt_min hc hjm) h
      exact mem_intervalUnion_left h1.1 h1.2
    · rw [eval_cond, Nat.mod_zero, ite_eq_right hc] at h
      apply mem_shifted_right (by omega)
      exact constSupport_spec hi (show j - c < m - c by omega) h
  | cond (_ + 1) _ _ _, _, _, _, hjm, _ => ⟨Nat.zero_le _, hjm⟩
  | bind _ _, _, _, _, hjm, _ => ⟨Nat.zero_le _, hjm⟩

/-- Both endpoints of the constant support are at most the number of outputs. -/
theorem constSupport_le (s : SubstExpr) (m : ℕ) (b : Bool) :
    (s.constSupport m b).1 ≤ m ∧ (s.constSupport m b).2 ≤ m := by
  induction s generalizing m with
  | inp _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ | bind _ _ =>
    simp [constSupport]
  | const c => by_cases h : c = b <;> simp [constSupport, h]
  | cond R c loE hiE ih1 ih2 =>
    cases R with
    | succ R' => simp [constSupport]
    | zero =>
      have ha := ih1 (min c m)
      have hb := ih2 (m - c)
      simp only [constSupport, intervalUnion, shiftInterval]
      split_ifs <;> omega

/-- Conservative interval `[lo', hi')` containing every `j < m` with `s.eval j = .inl p`
for some `p ∈ [lo, hi)`. -/
def inputImage : SubstExpr → ℕ → ℕ → ℕ → ℕ × ℕ
  | inp f, m, lo, hi => f.inputImage m lo hi
  | const _, _, _, _ | bit .., _, _, _ | adv .., _, _, _
  | bitLsb .., _, _, _ | advLsb .., _, _, _ => (0, 0)
  | cond 0 c loE hiE, m, lo, hi =>
    intervalUnion (loE.inputImage (min c m) lo hi) (shiftInterval c (hiE.inputImage (m - c) lo hi))
  | cond (_ + 1) c loE hiE, m, lo, hi =>
    intervalUnion (loE.inputImage m lo hi) (shiftInterval c (hiE.inputImage (m - c) lo hi))
  | bind s t, m, lo, hi =>
    let r := t.inputImage (s.rangeBound m) lo hi
    s.inputImage m r.1 r.2

/-- Every input-valued substitution hit lies in the computed preimage bound. -/
theorem inputImage_spec : ∀ (s : SubstExpr) {m lo hi j p : ℕ},
    j < m → s.eval j = .inl p → lo ≤ p → p < hi →
    (s.inputImage m lo hi).1 ≤ j ∧ j < (s.inputImage m lo hi).2
  | inp f, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [eval_inp, Sum.inl.injEq] at h
    subst h
    exact f.inputImage_spec hjm hlo hhi
  | const _, _, _, _, _, _, _, h, _, _ | bit .., _, _, _, _, _, _, h, _, _
  | adv .., _, _, _, _, _, _, h, _, _ | bitLsb .., _, _, _, _, _, _, h, _, _
  | advLsb .., _, _, _, _, _, _, h, _, _ => by cases h
  | cond 0 c loE hiE, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [inputImage]
    by_cases hc : j < c
    · rw [eval_cond_zero_of_lt hc] at h
      have h1 := inputImage_spec loE (lt_min hc hjm) h hlo hhi
      exact mem_intervalUnion_left h1.1 h1.2
    · rw [eval_cond, Nat.mod_zero, ite_eq_right hc] at h
      apply mem_shifted_right (by omega)
      exact inputImage_spec hiE (show j - c < m - c by omega) h hlo hhi
  | cond (R + 1) c loE hiE, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [inputImage]
    rw [eval_cond] at h
    split_ifs at h with hc
    · have h1 := inputImage_spec loE hjm h hlo hhi
      exact mem_intervalUnion_left h1.1 h1.2
    · have hj : c ≤ j := le_trans (by omega) (Nat.mod_le j (R + 1))
      exact mem_shifted_right hj (inputImage_spec hiE (by omega) h hlo hhi)
  | bind s t, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [inputImage]
    rw [eval_bind] at h
    rcases hs : s.eval j with q | b <;> rw [hs] at h
    · have hq := s.lt_rangeBound hjm hs
      have h2 := inputImage_spec t hq h hlo hhi
      exact inputImage_spec s hjm hs h2.1 h2.2
    · cases h

-- The high branch starts at three and can use only the remaining input positions.
private example :
    let s := cond 4 3 (const false) (inp (.affine 0 5))
    s.inputImage 10 5 6 = (3, 10) ∧ s.inputImage 2 5 6 = (0, 0) ∧
      (cond 0 3 (const false) (const true)).constSupport 5 true = (3, 5) := by
  decide

end SubstExpr

end Cslib.Circuits.Boolean
