/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.LawCert
public import CslibFrontier.Probability.CountDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The distance between the laws of a polynomial view, by exact counts

A view is a list of polynomials over `GF(2)` (`Cslib.Digital.MPoly`) in uniform random bits, the
variables below `n`, and in other bits. For two assignments `t`, `t'` of the other bits, the laws of
the view are compared by counting, for every value `a` of the view, the random bits that give it.
`Cslib.Digital.MPoly.distCheck` checks in the kernel that

`∑ a, |count under t - count under t'| ≤ 2 · 2 ^ n · ε`

for all `t`, `t'` that agree on the public variables, which are the next `m`
(`Cslib.Digital.MPoly.distCheck_sound`).

**What is enumerated.** Only the variables that occur in the view matter. A random variable that
does not occur doubles every count. Of the other variables, the assignments of those that occur are
enumerated as bit masks (`Cslib.Digital.MPoly.masks`); that this covers every assignment
`ℕ → Bool` is part of the proof.

**Cost.** For a view of `k` polynomials with `ρ` random, `p` public and `σ` secret variables
occurring, there are `2 ^ (k + ρ + p + σ)` evaluations of the view and `2 ^ (p + 2 σ)` comparisons
of lists of `2 ^ k` counts. For one polynomial with a dozen monomials the kernel took about 3, 15
and 67 seconds for `2 ^ 13`, `2 ^ 15` and `2 ^ 17` evaluations. So this is meant for views of few
variables.

* `Cslib.Digital.MPoly.countMask`, `Cslib.Digital.MPoly.countMask_eq`: the count of one value.
* `Cslib.Digital.MPoly.distCheck`, `Cslib.Digital.MPoly.distCheck_sound`: the check.
-/

@[expose] public section

namespace Cslib.Digital.MPoly

open Cslib.Probability

/-- The value of a polynomial at the assignment given by the bits of `x`. -/
def evalMask (x : ℕ) (p : MPoly) : Bool := p.foldr (fun m b => Nat.beq (m &&& x) m ^^ b) false

/-- **The number of values of the variables below `n`** for which the view `C` has the value `a`,
the other variables being the bits of `x`. A variable that is not in the mask `U` of the variables
of `C` doubles the count. -/
def countMask (U : ℕ) (C : List MPoly) (a : List Bool) : ℕ → ℕ → ℕ
  | 0, x => cond (C.map (evalMask x) == a) 1 0
  | n + 1, x => cond (U.testBit n) (countMask U C a n x + countMask U C a n (x ||| 2 ^ n))
      (2 * countMask U C a n x)

/-- The variables of a view, as a bit mask. -/
def varMask (C : List MPoly) : ℕ := C.flatten.foldr (· ||| ·) 0

/-- The variables `v ≥ n` of a view with `q v`. -/
def varsFrom (n : ℕ) (C : List MPoly) (q : ℕ → Bool) : List ℕ :=
  (List.range ((varMask C).log2 + 1)).filter fun v => (varMask C).testBit v && Nat.ble n v && q v

/-- The bit masks of the subsets of a list of variables. -/
def masks : List ℕ → List ℕ
  | [] => [0]
  | v :: vs => masks vs ++ (masks vs).map (· ||| 2 ^ v)

/-- The lists of `k` Boolean values. -/
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolLists k).map (false :: ·) ++ (boolLists k).map (true :: ·)

/-- The sum of the distances of the entries of two lists of counts. -/
def listDist (c c' : List ℕ) : ℕ := (List.zipWith (fun a b => (a - b) + (b - a)) c c').sum

/-- **The check**: for every assignment of the public variables of `C` and every two assignments of
its secret variables, the counts of the view differ by at most `2 · 2 ^ n · ε` in total. The
variables below `n` are random, the next `m` public and the others secret. -/
def distCheck (n m : ℕ) (C : List MPoly) (ε : ℚ) : Bool :=
  (masks (varsFrom n C (Nat.blt · (n + m)))).all fun xp =>
    let tab := (masks (varsFrom n C (Nat.ble (n + m)))).map fun xs =>
      (boolLists C.length).map fun a => countMask (varMask C) C a n (xp ||| xs)
    tab.all fun c => tab.all fun c' => decide ((listDist c c' : ℚ) ≤ 2 * 2 ^ n * ε)

/-! ### Soundness -/

private theorem evalMask_eq (x : ℕ) (p : MPoly) : evalMask x p = eval x.testBit p := by
  have hm : ∀ m : ℕ, Nat.beq (m &&& x) m = mEval x.testBit m := fun m => by
    rw [Bool.eq_iff_iff, Nat.beq_eq, mEval_eq_true]
    constructor
    · intro h v hv
      have := congrArg (Nat.testBit · v) h
      simpa [Nat.testBit_and, hv] using this
    · intro h
      refine Nat.eq_of_testBit_eq fun v => ?_
      rw [Nat.testBit_and]
      cases hv : m.testBit v
      · rfl
      · rw [h v hv, Bool.true_and]
  simp only [evalMask, hm]
  rfl

private theorem testBit_varMask {C : List MPoly} {p : MPoly} (hp : p ∈ C) {m : ℕ} (hm : m ∈ p)
    {v : ℕ} (hv : m.testBit v = true) : (varMask C).testBit v = true := by
  have key : ∀ l : List ℕ, m ∈ l → (l.foldr (· ||| ·) 0).testBit v = true := fun l h => by
    induction l with
    | nil => cases h
    | cons a l ih =>
      rw [List.foldr_cons, Nat.testBit_or]
      rcases List.mem_cons.1 h with rfl | h
      · rw [hv, Bool.true_or]
      · rw [ih h, Bool.or_true]
  exact key _ (List.mem_flatten.2 ⟨p, hp, hm⟩)

/-- Views agree at assignments that agree on the variables of the view. -/
private theorem map_eval_congr {C : List MPoly} {ρ ρ' : ℕ → Bool}
    (h : ∀ v, (varMask C).testBit v = true → ρ v = ρ' v) : C.map (eval ρ) = C.map (eval ρ') :=
  List.map_congr_left fun _ hp => eval_congr fun _ hm _ hv => h _ (testBit_varMask hp hm hv)

/-- **The recursion counts**: `countMask` is the number of values of the random bits for which the
view has the value `a`, the other variables being the bits of `x`. -/
theorem countMask_eq (C : List MPoly) (a : List Bool) : ∀ (n x : ℕ),
    (∀ v < n, x.testBit v = false) →
      countMask (varMask C) C a n x = lawCount (pview (asg (n := n) Nat.testBit) C x) a
  | 0, x, _ => by
    have e : pview (asg (n := 0) Nat.testBit) C x = fun _ => C.map (evalMask x) := by
      funext r
      exact List.map_congr_left fun p _ => (evalMask_eq x p).symm
    rw [e, countMask, lawCount_eq_sum]
    by_cases h : C.map (evalMask x) = a <;> simp [h]
  | n + 1, x, hx => by
    let ρ : Bool → (Fin n → Bool) → ℕ → Bool := fun b r v =>
      if h : v < n then r ⟨v, h⟩ else if v = n then b else x.testBit v
    have hsplit : lawCount (pview (asg (n := n + 1) Nat.testBit) C x) a =
        lawCount (fun r => C.map (eval (ρ true r))) a +
          lawCount (fun r => C.map (eval (ρ false r))) a := by
      rw [← lawCount_comp_equiv (Fin.snocEquiv fun _ : Fin (n + 1) => Bool), lawCount_eq_sum,
        Fintype.sum_prod_type, Fintype.sum_bool, ← lawCount_eq_sum, ← lawCount_eq_sum]
      congr 1 <;>
      · congr 1
        funext r
        refine map_eval_congr fun v _ => ?_
        rcases lt_trichotomy v n with h | rfl | h
        · simp [asg, ρ, Fin.snoc, h, Nat.lt_succ_of_lt h]
        · simp [asg, ρ, Fin.snoc]
        · simp [asg, ρ, h.ne', h.not_gt, Nat.not_lt.2 (Nat.succ_le_of_lt h)]
    have hlow : ∀ v < n, x.testBit v = false := fun v hv => hx v (Nat.lt_succ_of_lt hv)
    have hF : lawCount (fun r => C.map (eval (ρ false r))) a = countMask (varMask C) C a n x := by
      rw [countMask_eq C a n x hlow]
      congr 1
      funext r
      refine map_eval_congr fun v _ => ?_
      by_cases h : v = n <;> simp [asg, ρ, h, hx n (Nat.lt_succ_self n)]
    rw [hsplit, hF, countMask]
    cases hU : (varMask C).testBit n
    · have hT : (fun r => C.map (eval (ρ true r))) = fun r => C.map (eval (ρ false r)) := by
        funext r
        refine map_eval_congr fun v hv => ?_
        have h : v ≠ n := by
          rintro rfl
          simp [hU] at hv
        simp [ρ, h]
      rw [hT, hF, Bool.cond_false, Nat.two_mul]
    · have hT : lawCount (fun r => C.map (eval (ρ true r))) a =
          countMask (varMask C) C a n (x ||| 2 ^ n) := by
        rw [countMask_eq C a n _ fun v hv => by simp [hlow v hv, hv.ne']]
        congr 1
        funext r
        refine map_eval_congr fun v _ => ?_
        by_cases h : v = n <;> simp [asg, ρ, h, eq_comm (a := n)]
      rw [hT, Bool.cond_true, Nat.add_comm]

private theorem exists_mem_masks (t : ℕ → Bool) : ∀ vs : List ℕ,
    ∃ x ∈ masks vs, ∀ v, x.testBit v = (decide (v ∈ vs) && t v)
  | [] => ⟨0, by simp [masks], by simp⟩
  | w :: vs => by
    obtain ⟨x, hx, hv⟩ := exists_mem_masks t vs
    cases hw : t w
    · refine ⟨x, List.mem_append_left _ hx, fun v => ?_⟩
      by_cases h : v = w <;> simp [hv, h, hw]
    · refine ⟨x ||| 2 ^ w, List.mem_append_right _ (List.mem_map_of_mem hx), fun v => ?_⟩
      by_cases h : v = w <;> simp [hv, h, hw, eq_comm (a := w)]

private theorem sum_boolLists (F : List Bool → ℕ) : ∀ k : ℕ,
    ((boolLists k).map F).sum = ∑ a : Fin k → Bool, F (List.ofFn a)
  | 0 => by simp [boolLists]
  | k + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm (∑ _, _)]
    simp only [boolLists, List.map_append, List.sum_append, List.map_map, Fin.consEquiv_apply,
      List.ofFn_cons]
    rw [← sum_boolLists (fun l => F (false :: l)) k, ← sum_boolLists (fun l => F (true :: l)) k]
    rfl

private theorem cast_listDist_map (f g : List Bool → ℕ) (k : ℕ) :
    (listDist ((boolLists k).map f) ((boolLists k).map g) : ℚ) =
      ∑ a : Fin k → Bool, |(f (List.ofFn a) : ℚ) - g (List.ofFn a)| := by
  have e : ∀ a b : ℕ, ((a - b + (b - a) : ℕ) : ℚ) = |(a : ℚ) - b| := fun a b => by
    rcases le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.2 (Nat.cast_le.2 h)
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg]
      exact sub_nonneg.2 (Nat.cast_le.2 h)
  rw [listDist, List.zipWith_map, List.zipWith_self, sum_boolLists fun l => f l - g l + (g l - f l)]
  push_cast [e]
  rfl

/-- **The assignments are covered**: every assignment `t` of the other variables gives the view the
law of some enumerated mask, and the public part of the mask depends on the public variables
only. -/
private theorem exists_masks (n m : ℕ) (C : List MPoly) (t : ℕ → Bool) {xp : ℕ}
    (hxp : ∀ v, xp.testBit v = (decide (v ∈ varsFrom n C (Nat.blt · (n + m))) && t v)) :
    ∃ xs ∈ masks (varsFrom n C (Nat.ble (n + m))),
      ∀ a, countMask (varMask C) C a n (xp ||| xs) =
        lawCount (pview (asg (n := n) fun t : ℕ → Bool => t) C t) a := by
  obtain ⟨xs, hxs, hv⟩ := exists_mem_masks t _
  refine ⟨xs, hxs, fun a => ?_⟩
  rw [countMask_eq C a n _ fun v hv' => by simp [varsFrom, hxp, hv, Nat.not_le.2 hv']]
  congr 1
  funext r
  refine map_eval_congr fun v hU => ?_
  have hlt : v < (varMask C).log2 + 1 :=
    (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.ge_two_pow_of_testBit hU).trans_lt
      Nat.lt_log2_self)
  by_cases h : v < n
  · simp [asg, h]
  · by_cases hm : v < n + m <;>
      simp [varsFrom, asg, h, hxp, hv, hU, hlt, Nat.not_lt.1 h, hm, Nat.not_le.2, Nat.not_lt.1]

/-- **Soundness of the check.** If it accepts, then for two assignments `t`, `t'` of the variables
from `n` on that agree on the public ones, the laws of the view under uniform random bits are at
total variation distance at most `ε`. -/
theorem distCheck_sound {n m : ℕ} {C : List MPoly} {ε : ℚ} (h : distCheck n m C ε = true)
    {t t' : ℕ → Bool} (ht : ∀ v, n ≤ v → v < n + m → t v = t' v) :
    FinDist.tvDist
      ((FinDist.uniform ℚ (Fin n → Bool)).map fun r (i : Fin C.length) =>
        eval (asg (fun t : ℕ → Bool => t) t r) C[i])
      ((FinDist.uniform ℚ (Fin n → Bool)).map fun r (i : Fin C.length) =>
        eval (asg (fun t : ℕ → Bool => t) t' r) C[i]) ≤ ε := by
  obtain ⟨xp, hxp, hv⟩ := exists_mem_masks t _
  obtain ⟨xs, hxs, e⟩ := exists_masks n m C t hv
  obtain ⟨xs', hxs', e'⟩ := exists_masks n m C t' (xp := xp) fun v => by
    rw [hv]
    by_cases h : v ∈ varsFrom n C (Nat.blt · (n + m))
    · have h' := h
      simp only [varsFrom, List.mem_filter, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
      rw [ht v h'.2.1.2 h'.2.2]
    · simp [h]
  simp only [distCheck, List.all_eq_true, List.forall_mem_map, decide_eq_true_eq] at h
  have key := h xp hxp xs hxs xs' hxs'
  rw [cast_listDist_map] at key
  have hW : ∀ (t : ℕ → Bool) (a : Fin C.length → Bool),
      lawCount (fun r (i : Fin C.length) =>
        eval (asg (n := n) (fun t : ℕ → Bool => t) t r) C[i]) a =
        lawCount (pview (asg (n := n) fun t : ℕ → Bool => t) C t) (List.ofFn a) := fun t a => by
    simp only [lawCount, pview_eq_ofFn, List.ofFn_injective.eq_iff]
  simp only [e, e', ← hW] at key
  rw [tvDist_map_uniform, div_le_iff₀ (by positivity)]
  refine key.trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

end Cslib.Digital.MPoly
