/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.ErrorsAndErasures
public import CslibFrontier.Foundations.Data.Code.NearestDecoding
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Generalized minimum distance decoding of concatenated codes

A nearest decoder returns one symbol per block. Erasing blocks whose measured distance
is at least the threshold gives the outer decoder a mix of errors and erasures.
We charge two for an incorrect decision and one for an erasure. To average this
integer cost, draw an index `k` uniformly from `0, …, d-1` and use threshold
`k / 2 + 1`. Each threshold occurs twice, except the last one for odd `d`.

The decoder tries each distinct threshold once. It verifies code membership and
distance before accepting, so the outer decoder may return any word outside its
guaranteed radius. Ties in the inner decoder can be resolved arbitrarily.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §12.2, pp. 367–371][Roth2006]
-/

public section

namespace Cslib.Code

open Finset BitString

variable {ι κ A B : Type*} [Fintype κ] [DecidableEq B]
  {inner : A → κ → B} {dec : (κ → B) → A} {d D : ℕ}

variable [DecidableEq A]

/-- Twice the local penalty χ of [Roth2006], p. 368. The inputs are the transmitted
symbol, the inner decision and the observed distance to that decision. -/
@[expose] def gmdPenalty (a b : A) (w θ : ℕ) : ℕ :=
  if w < θ then if b = a then 0 else 2 else 1

/-- [Roth2006], Lemma 12.2. The sum of doubled penalties over `d` equiprobable
indices is bounded by twice the true block error count. This is the expectation
inequality with both denominators cleared, including a possible final half-weight. -/
theorem sum_gmdPenalty_le (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : IsNearestDecoder inner dec) (a : A) (y : κ → B) :
    ∑ k ∈ range d, gmdPenalty a (dec y) (hammingDist (inner (dec y)) y) (k / 2 + 1) ≤
      2 * hammingDist (inner a) y := by
  let w := hammingDist (inner (dec y)) y
  have hw : w ≤ hammingDist (inner a) y := hd y a
  by_cases h : d ≤ 2 * w
  · have hf (k : ℕ) (hk : k ∈ range d) : ¬ w < k / 2 + 1 := by
      rw [mem_range] at hk
      omega
    change ∑ k ∈ range d, gmdPenalty a (dec y) w _ ≤ _
    rw [sum_congr rfl (g := fun _ => 1) fun k hk => by rw [gmdPenalty, ite_eq_right (hf k hk)]]
    simpa using h.trans (Nat.mul_le_mul_left 2 hw)
  change ∑ k ∈ range d, gmdPenalty a (dec y) w _ ≤ _
  rw [← sum_range_add_sum_Ico _ (lt_of_not_ge h).le]
  have hlo (k : ℕ) (hk : k ∈ range (2 * w)) : ¬ w < k / 2 + 1 := by
    rw [mem_range] at hk
    omega
  have hhi (k : ℕ) (hk : k ∈ Ico (2 * w) d) : w < k / 2 + 1 := by
    rw [mem_Ico] at hk
    omega
  rw [sum_congr rfl (g := fun _ => 1) fun k hk => by rw [gmdPenalty, ite_eq_right (hlo k hk)],
    sum_congr (s₁ := Ico (2 * w) d) rfl (g := fun _ => if dec y = a then 0 else 2)
      fun k hk => by rw [gmdPenalty, ite_eq_left (hhi k hk)]]
  simp only [sum_const, card_range, Nat.card_Ico, smul_eq_mul, mul_one]
  split
  · omega
  next hne =>
    have hm := (hinner _ _ hne).trans (hammingDist_triangle_right _ _ y)
    change d ≤ w + hammingDist (inner a) y at hm
    omega

variable [Fintype ι] [DecidableEq ι]

/-- Erase a coordinate when the inner encoding of its tentative decision in `z` is at
distance at least `θ` from the corresponding received block in `y`. -/
@[expose] def gmdErasures (inner : A → κ → B) (y : ι × κ → B) (z : ι → A) (θ : ℕ) :
    Finset ι :=
  univ.filter fun i => θ ≤ hammingDist (inner (z i)) (fun j => y (i, j))

/-- [Roth2006], Lemma 12.1. The sum of the doubled local penalties equals the
outer mixed error count. This identity holds for arbitrary tentative decisions. -/
theorem sum_gmdPenalty_eq (inner : A → κ → B) (y : ι × κ → B) (c z : ι → A) (θ : ℕ) :
    let E := gmdErasures inner y z θ
    ∑ i, gmdPenalty (c i) (z i) (hammingDist (inner (z i)) (fun j => y (i, j))) θ =
      2 * (disagreementsOutside E z c).card + E.card := by
  simp only [disagreementsOutside, gmdErasures, card_filter, mul_sum, ← sum_add_distrib,
    mem_filter, mem_univ, true_and, not_le]
  apply sum_congr rfl
  intro i _
  unfold gmdPenalty
  split_ifs <;> simp_all <;> omega

/-- [Roth2006], Proposition 12.3. Below half the product distance, some threshold
puts the outer word strictly within the errors-and-erasures bound. -/
theorem exists_gmd_threshold (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : IsNearestDecoder inner dec) {c : ι → A} {y : ι × κ → B}
    (hy : 2 * hammingDist (concat inner c) y < d * D) :
    let z := fun i => dec fun j => y (i, j)
    ∃ θ, 1 ≤ θ ∧ θ ≤ (d + 1) / 2 ∧
      let E := gmdErasures inner y z θ
      2 * (disagreementsOutside E z c).card + E.card < D := by
  intro z
  by_contra! h
  have rows : hammingDist (concat inner c) y =
      ∑ i, hammingDist (inner (c i)) (fun j => y (i, j)) :=
    hammingDist_concat id (fun i => inner (c i)) (Function.curry y)
  rw [rows, mul_sum] at hy
  refine hy.not_ge ?_
  let cost := fun k i => gmdPenalty (c i) (z i) (hammingDist (inner (z i))
    (fun j => y (i, j))) (k / 2 + 1)
  calc d * D
      = ∑ _ ∈ range d, D := by simp
    _ ≤ ∑ k ∈ range d, ∑ i, cost k i := by
      refine sum_le_sum fun k hk => ?_
      rw [mem_range] at hk
      exact (le_of_not_gt (h (k / 2 + 1) (by omega) (by omega))).trans_eq
        (sum_gmdPenalty_eq inner y c z _).symm
    _ = ∑ i, ∑ k ∈ range d, cost k i := sum_comm
    _ ≤ _ := sum_le_sum fun i _ => sum_gmdPenalty_le hinner hd (c i) (fun j => y (i, j))

variable {C : Set (ι → A)} [DecidablePred (· ∈ C)]
  {outer : Finset ι → (ι → A) → ι → A}

/-- Adaptation of Figure 12.1 of [Roth2006], returning the outer symbols for
re-encoding. Instead of a separate failure flag, the outer decoder may return any
candidate outside its correction radius. The search checks every candidate for
membership and strict distance. -/
@[expose] def gmdDecode (inner : A → κ → B) (dec : (κ → B) → A)
    (C : Set (ι → A)) [DecidablePred (· ∈ C)] (outer : Finset ι → (ι → A) → ι → A)
    (d D : ℕ) (y : ι × κ → B) : Option (ι → A) :=
  let z := fun i => dec fun j => y (i, j)
  (List.range ((d + 1) / 2)).findSome? fun k =>
    let x := outer (gmdErasures inner y z (k + 1)) z
    if x ∈ C ∧ 2 * hammingDist (concat inner x) y < d * D then some x else none

omit [DecidableEq ι] [DecidableEq A] in
/-- Every returned word passes both tests even when the channel exceeds the radius. -/
theorem gmdDecode_sound {y : ι × κ → B} {c : ι → A}
    (h : gmdDecode inner dec C outer d D y = some c) :
    c ∈ C ∧ 2 * hammingDist (concat inner c) y < d * D := by
  obtain ⟨_, _, _, _, hx, _⟩ := List.findSome?_eq_some_iff.mp h
  dsimp only at hx
  split at hx
  · next h => exact Option.some.inj hx ▸ h
  · contradiction

/-- [Roth2006], Figure 12.1, pp. 370–371. For any nearest inner decoder and
any outer decoder correcting the mixed radius, threshold search with a final
distance check recovers the transmitted outer word. Re-encoding it gives the
concatenated word in Step 2(c). The outer correction property implies the required
separation by erasing exactly the positions where two codewords differ. -/
theorem gmdDecode_eq (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : IsNearestDecoder inner dec)
    (hout : ∀ E w z, z ∈ C → 2 * (disagreementsOutside E w z).card + E.card < D →
      outer E w = z) {c : ι → A} {y : ι × κ → B} (hc : c ∈ C)
    (hy : 2 * hammingDist (concat inner c) y < d * D) :
    gmdDecode inner dec C outer d D y = some c := by
  cases h : gmdDecode inner dec C outer d D y with
  | none =>
    obtain ⟨θ, hlo, hhi, hb⟩ := exists_gmd_threshold hinner hd hy
    have hf := List.findSome?_eq_none_iff.mp h (θ - 1) (List.mem_range.mpr (by omega))
    dsimp only at hf
    rw [Nat.sub_add_cancel hlo, hout _ _ _ hc hb, ite_eq_left ⟨hc, hy⟩] at hf
    contradiction
  | some x =>
    obtain ⟨hx, hxy⟩ := gmdDecode_sound h
    congr 1
    have close : hammingDist x c < D := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
      refine (mul_hammingDist_le_hammingDist_concat hinner x c).trans_lt ?_
      refine (hammingDist_triangle_right _ _ y).trans_lt ?_
      omega
    -- Erase exactly the disagreements. The same outer input must recover both words.
    let E := univ.filter fun i => x i ≠ c i
    have he : #E < D := close
    have hz : disagreementsOutside E x c = ∅ := by
      ext i
      simp [disagreementsOutside, E]
    exact (hout E x x hx (by simpa [disagreementsOutside] using he)).symm.trans
      (hout E x c hc (by simpa [hz] using he))

/-- With a systematic outer code, membership can be checked by extracting the
message and re-encoding. Threshold decoding followed by extraction accepts precisely
the messages inside the strict product bound. -/
theorem gmdDecode_map_eq_some_iff {M : Type*} {enc : M → ι → A} {read : (ι → A) → M}
    (hs : Function.LeftInverse read enc)
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : IsNearestDecoder inner dec)
    (hout : ∀ E w m, 2 * (disagreementsOutside E w (enc m)).card + E.card < D →
      outer E w = enc m) (m : M) (y : ι × κ → B) :
    (gmdDecode inner dec {c | enc (read c) = c} outer d D y).map read = some m ↔
      2 * hammingDist (concat inner (enc m)) y < d * D := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hm, hy⟩ := gmdDecode_sound hc
    change enc (read c) = c at hm
    rwa [hm]
  · intro h
    have mem : enc m ∈ {c | enc (read c) = c} := congrArg enc (hs m)
    have correct : ∀ E w c, c ∈ {c | enc (read c) = c} →
        2 * (disagreementsOutside E w c).card + E.card < D → outer E w = c := by
      intro E w c hc hb
      change enc (read c) = c at hc
      exact (hout E w (read c) (by rwa [hc])).trans hc
    rw [gmdDecode_eq hinner hd correct mem h, Option.map_some, hs m]

end Cslib.Code
