/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Punctured Wozencraft ensembles

Write the extension field `K` in coordinates over the base field `F` via `e`. At each multiplier
`a : K`, including zero, the inner encoder keeps the `k` coordinates of `x` and the first `l ≤ k`
coordinates of `a * x`. Thus the block length is `n = k + l` and the number of omitted coordinates
is `2k - n = k - l`. Roth takes `0 < l`. The bounds also hold for `l = 0`, counting
with multiplicity. The binary encoder `Cslib.Code.wozencraft` in the Justesen construction
uses two full bit blocks and an additive equivalence. Here both blocks have coordinates
over the base field and the second block may be shorter.

## Main definitions

* `Cslib.Code.Wozencraft.encode` is the systematic linear encoder with truncated parity block.

## Main results

* `Cslib.Code.Wozencraft.range_encode_injective` shows distinctness for positive parity length.
* `Cslib.Code.Wozencraft.card_mem_range_le` bounds the number of codes containing a nonzero word.
* `Cslib.Code.Wozencraft.card_minDist_lt` bounds the number with minimum distance below a threshold.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §12.4, pp. 375–376, Problem 12.9, p. 388]
  [Roth2006]
-/

public section

namespace Cslib.Code.Wozencraft

open Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {k l : ℕ}
  (e : K ≃ₗ[F] (Fin k → F)) (hl : l ≤ k)

/-- The encoder for multiplier `a` in [Roth2006], (12.8), p. 375, with the last `k - l`
coordinates punctured. The linear equivalence `e` gives coordinates in the chosen basis. -/
@[expose] def encode (a : K) : K →ₗ[F] (Fin k ⊕ Fin l → F) where
  toFun x := Sum.elim (e x) (fun i => e (a * x) (i.castLE hl))
  map_add' x y := by
    ext i
    cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    cases i <;> simp

private theorem message_eq {a b x y : K} (h : encode e hl a x = encode e hl b y) : x = y :=
  e.injective (funext fun i => congrFun h (.inl i))

/-- The systematic block recovers the message for every multiplier. -/
theorem encode_injective (a : K) : Function.Injective (encode e hl a) :=
  fun _ _ h => message_eq e hl h

/-- [Roth2006], Problem 12.9, p. 388. If at least one parity coordinate survives, distinct
multipliers give distinct codes, even if one of the multipliers is zero. -/
theorem range_encode_injective (hpos : 0 < l) :
    Function.Injective (fun a => LinearMap.range (encode e hl a)) := by
  intro a b hab
  by_contra hne
  -- Choose the message so that the unpunctured parity blocks differ in every coordinate.
  let x := e.symm 1 / (a - b)
  have hx : encode e hl a x ∈ LinearMap.range (encode e hl b) :=
    hab.le (LinearMap.mem_range_self _ _)
  obtain ⟨y, hy⟩ := hx
  obtain rfl := message_eq e hl hy
  let i : Fin l := ⟨0, hpos⟩
  have heq : e (b * x) (i.castLE hl) = e (a * x) (i.castLE hl) := congrFun hy (.inr i)
  have h : e ((a - b) * x) (i.castLE hl) = 0 := by
    rw [sub_mul, map_sub, Pi.sub_apply, heq, sub_self]
  simp [x, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)] at h

-- At length two the zero multiplier keeps only the original symbol, while one repeats it.
private example [DecidableEq F] :
    let e := (LinearEquiv.funUnique (Fin 1) F F).symm
    hammingNorm (encode e (le_refl 1) 0 1) = 1 ∧ hammingNorm (encode e (le_refl 1) 1 1) = 2 := by
  simp [encode, hammingNorm, card_filter, Fintype.sum_sum_type]

-- Without a parity coordinate even the multipliers zero and one give the same code.
private example :
    LinearMap.range (encode e (Nat.zero_le k) 0) =
      LinearMap.range (encode e (Nat.zero_le k) 1) := by
  congr 1
  ext x (i | i)
  · rfl
  · exact Fin.elim0 i

variable [Fintype F] [Fintype K]

open Classical in
/-- [Roth2006], Lemma 12.5, p. 376. A nonzero word belongs to at most `q ^ (2k - n)` codes
of the ensemble, where `q = Fintype.card F` and `n = k + l`. -/
theorem card_mem_range_le {w : Fin k ⊕ Fin l → F} (hw : w ≠ 0) :
    #{a : K | w ∈ LinearMap.range (encode e hl a)} ≤ Fintype.card F ^ (k - l) := by
  let x := e.symm (w ∘ Sum.inl)
  have recover (a : K) (ha : w ∈ LinearMap.range (encode e hl a)) :
      encode e hl a x = w := by
    obtain ⟨y, rfl⟩ := ha
    change encode e hl a (e.symm (e y)) = _
    rw [e.symm_apply_apply]
  let tail (a : K) (j : Fin (k - l)) := e (a * x) ⟨l + j.val, by omega⟩
  rw [← Fintype.card_fin (k - l), ← Fintype.card_fun, ← card_univ]
  refine card_le_card_of_injOn tail (fun _ _ => mem_univ _) ?_
  intro a ha b hb hab
  have ha' := recover a (mem_filter.mp ha).2
  have hb' := recover b (mem_filter.mp hb).2
  have hx : x ≠ 0 := fun h => hw (ha'.symm.trans (h ▸ map_zero _))
  apply mul_right_cancel₀ hx
  apply e.injective
  funext i
  by_cases hi : i.val < l
  · exact congrFun (ha'.trans hb'.symm) (.inr ⟨i.val, hi⟩)
  · have h := congrFun hab ⟨i.val - l, by omega⟩
    simpa [tail, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using h

variable [DecidableEq F]

open Classical in
/-- [Roth2006], Proposition 12.6, p. 376. The number of multipliers giving minimum distance
less than `d` is at most `q ^ (2k - n) * (V_q(n, d - 1) - 1)`. The filtered cardinality
counts the Hamming ball about zero, with the zero word then subtracted.
For `d = 0` the radius truncates to zero and both sides vanish. -/
theorem card_minDist_lt (d : ℕ) :
    #{a : K | minDist (LinearMap.range (encode e hl a) : Set (Fin k ⊕ Fin l → F)) < (d : ℕ∞)} ≤
      Fintype.card F ^ (k - l) * (#{w : Fin k ⊕ Fin l → F | hammingNorm w ≤ d - 1} - 1) := by
  let ball : Finset _ := {w : Fin k ⊕ Fin l → F | hammingNorm w ≤ d - 1}
  let codes (w : Fin k ⊕ Fin l → F) : Finset _ := {a : K | w ∈ LinearMap.range (encode e hl a)}
  have hz : 0 ∈ ball := by simp [ball]
  rw [mul_comm, ← card_erase_of_mem hz]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (ball.erase 0) codes _
    fun w hw => card_mem_range_le e hl (mem_erase.mp hw).1)
  intro a ha
  have h := not_le.mpr (mem_filter.mp ha).2
  rw [le_minDist_iff_hammingNorm] at h
  push Not at h
  obtain ⟨w, hw, hw0, hwd⟩ := h
  exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hw0, mem_filter.mpr
    ⟨mem_univ _, Nat.le_sub_one_of_lt (Nat.cast_lt.mp hwd)⟩⟩, mem_filter.mpr ⟨mem_univ _, hw⟩⟩

end Cslib.Code.Wozencraft
