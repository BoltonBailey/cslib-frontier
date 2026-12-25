/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BallVolume
public import Mathlib.Data.Matrix.Mul
public import CslibFrontier.Foundations.Data.Code.LinearCodeEnsemble
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The distance of random linear codes

A `k`-by-`n` generating matrix `G` over a finite division ring (in particular, any finite field) `F`
encodes `x ∈ Fᵏ` as the combination `x ᵥ* G` of its rows. For a fixed nonzero `x`, this combination
is uniformly distributed when `G` is uniform: every word `y ∈ Fⁿ` is hit by a `|F|⁻ⁿ` fraction of
the matrices (`Cslib.Code.card_filter_vecMul_eq_mul_card_pow`). The map `G ↦ x ᵥ* G` is additive
and onto. Choose `i` with `x i ≠ 0` and take `G` with row `i` equal to `(x i)⁻¹ • y` and
all other rows zero. Its image is `y`. The fibers have equal size by
`AddMonoidHom.card_filter_eq_mul_card_of_surjective`. Over `𝔽₂`, a union bound
over the `2ᵏ - 1` nonzero messages and the entropy bound on the volume of a Hamming ball then
give Goldreich's Proposition E.1 (`Cslib.Code.one_sub_inv_two_pow_lt_card_filter_le_hammingDist`):
if `2 d ≤ n` and `k + t ≤ n (1 - H₂(d / n))`, a uniformly random generating matrix yields a code
of distance at least `d` with probability greater than `1 - 2⁻ᵗ`.

## Main results

* `Cslib.Code.card_filter_vecMul_eq_mul_card_pow`: over any finite division ring (in particular,
  any finite field), a fixed nonzero combination of the rows of a uniform matrix is uniform.
* `Cslib.Code.card_biUnion_vecMul_le`: an original generalization of the union bound to arbitrary
  sets of nonzero messages and target words.
* `Cslib.Code.one_sub_inv_two_pow_lt_card_filter_le_hammingDist`: Goldreich, Proposition E.1.
* `Cslib.Code.card_filter_linearCodes_minDist_lt_le`: most linear `[n, k]` codes over a finite
  field have minimum distance at least `d` [Roth2006], Theorem 4.5. The count of bad generator
  matrices (by double counting with the `q - 1` nonzero multiples of a bad message) transfers to
  codes because every code has equally many generator matrices.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2008],
  Appendix E, Proposition E.1 and equation (E.1).
* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Lemma 3.1.14 on uniform images of nonzero messages.
* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §4.3, Theorem 4.5.
-/

public section

namespace Cslib.Code

open Finset Matrix Real

/-- **A nonzero combination of the rows of a uniform matrix is uniform**: over any finite division
ring (in particular, any finite field) `F`, for a nonzero `x ∈ Fᵏ` and any `y ∈ Fⁿ`, exactly a
`|F|⁻ⁿ` fraction of the `k`-by-`n` matrices `G` satisfy `x ᵥ* G = y`. -/
theorem card_filter_vecMul_eq_mul_card_pow {F : Type*} [DivisionRing F] [Fintype F]
    [DecidableEq F] {k n : ℕ} {x : Fin k → F} (hx : x ≠ 0) (y : Fin n → F) :
    #{G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y} * Fintype.card F ^ n =
      Fintype.card F ^ (k * n) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let f : Matrix (Fin k) (Fin n) F →+ (Fin n → F) :=
    { toFun := fun G => x ᵥ* G
      map_zero' := vecMul_zero x
      map_add' := fun G H => vecMul_add G H x }
  -- The matrix whose row `i` is `(x i)⁻¹ • z` contributes `z` to the combination.
  have hrow (z : Fin n → F) :
      x ᵥ* (of fun r j => if r = i then (x i)⁻¹ * z j else 0) = z := by
    funext j
    simp [vecMul, dotProduct, mul_inv_cancel_left₀ hi]
  have hmul := AddMonoidHom.card_filter_eq_mul_card_of_surjective f (fun z => ⟨_, hrow z⟩) y
  change #{G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y} *
      Fintype.card (Fin n → F) = Fintype.card (Fin k → Fin n → F) at hmul
  simpa [Fintype.card_fun, ← pow_mul, mul_comm] using hmul

/-- Non-binary witness over `𝔽₃`: for `x = ![1, 2]` and `y = ![2, 0]`, exactly `9` of the `81`
`2`-by-`2` matrices over `𝔽₃` satisfy `x ᵥ* G = y`. -/
private example :
    #{G : Matrix (Fin 2) (Fin 2) (ZMod 3) | ![1, 2] ᵥ* G = ![2, 0]} = 9 := by
  have hx : (![1, 2] : Fin 2 → ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := card_filter_vecMul_eq_mul_card_pow hx ![2, 0]
  simp only [ZMod.card] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3 ^ 2) h

/-- Count matrices that send some message in `X` into `B`. Each pair of a nonzero
message and a target word accounts for the same number of matrices. The bound
allows different pairs to account for the same matrix. -/
theorem card_biUnion_vecMul_le {F : Type*} [DivisionRing F] [Fintype F] [DecidableEq F]
    {k n : ℕ} {X : Finset (Fin k → F)} (hx : ∀ x ∈ X, x ≠ 0) (B : Finset (Fin n → F)) :
    (X.biUnion fun x => B.biUnion fun y =>
      {G : Matrix (Fin k) (Fin n) F | x ᵥ* G = y}).card * Fintype.card F ^ n ≤
      #X * #B * Fintype.card F ^ (k * n) := by
  rw [← product_biUnion X B (fun p =>
    {G : Matrix (Fin k) (Fin n) F | p.1 ᵥ* G = p.2})]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul, sum_congr rfl fun p hp =>
    card_filter_vecMul_eq_mul_card_pow (hx p.1 (mem_product.mp hp).1) p.2]
  rw [sum_const, smul_eq_mul, card_product]

-- Including the zero message would count both binary matrices for the single target zero.
private example :
    ¬ (#{G : Matrix (Fin 1) (Fin 1) (ZMod 2) | (0 : Fin 1 → ZMod 2) ᵥ* G = 0} * 2 ≤ 2) := by
  simpa using (Fintype.one_lt_card (α := Matrix (Fin 1) (Fin 1) (ZMod 2)))

/-- **The distance of random linear codes** [Goldreich, Proposition E.1][Goldreich2008]. If
`2 d ≤ n` and `k + t ≤ n (1 - H₂(d / n))`, where `H₂(δ) = Real.binEntropy δ / Real.log 2` is the
binary entropy in bits, then a uniformly random `k`-by-`n` generating matrix `G` over `𝔽₂`
yields a code of distance at least `d` (every two messages are encoded `d` positions apart)
with probability greater than `1 - 2⁻ᵗ`.

The source states the hypothesis for large `k` as `n ≥ max(2d, (k + t) / (1 - H₂(d / n)))`;
this theorem holds at every `k` where the hypothesis does, so it implies the eventual statement.
The quotient is multiplied out because `1 - H₂(1 / 2) = 0`, where the source's bound is infinite
(and Lean's quotient would be `0`). -/
theorem one_sub_inv_two_pow_lt_card_filter_le_hammingDist {k n d t : ℕ} (hd : 2 * d ≤ n)
    (h : (k + t : ℝ) ≤ n * (1 - binEntropy (d / n) / log 2)) :
    1 - (1 / 2 : ℝ) ^ t <
      #{G : Matrix (Fin k) (Fin n) (ZMod 2) | ∀ x y, x ≠ y → d ≤ hammingDist (x ᵥ* G) (y ᵥ* G)} /
        Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) := by
  classical
  set good : Finset (Matrix (Fin k) (Fin n) (ZMod 2)) :=
    {G | ∀ x y, x ≠ y → d ≤ hammingDist (x ᵥ* G) (y ᵥ* G)}
  set B : Finset (Fin n → ZMod 2) := {y | hammingNorm y < d}
  set X : Finset (Fin k → ZMod 2) := univ.erase 0
  have hcard : Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) = 2 ^ (k * n) := by
    change Fintype.card (Fin k → Fin n → ZMod 2) = _
    simp [ZMod.card, ← pow_mul, mul_comm]
  -- A bad matrix sends some nonzero message to a light word.
  have hbad : goodᶜ ⊆ X.biUnion fun x => B.biUnion fun y =>
      {G : Matrix (Fin k) (Fin n) (ZMod 2) | x ᵥ* G = y} := by
    intro G hG
    simp only [good, compl_filter, mem_filter, mem_univ, true_and, not_forall, not_le] at hG
    obtain ⟨x, y, hxy, hlt⟩ := hG
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← sub_vecMul] at hlt
    simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, true_and, and_true, X, B]
    exact ⟨y - x, sub_ne_zero.2 hxy.symm, _, hlt, rfl⟩
  have hbadcard : #goodᶜ * 2 ^ n ≤ #X * #B * 2 ^ (k * n) := by
    apply (Nat.mul_le_mul_right _ (card_le_card hbad)).trans
    simpa only [ZMod.card] using card_biUnion_vecMul_le (X := X) (fun _ h => (mem_erase.mp h).1) B
  have hX : (#X : ℝ) + 1 = 2 ^ k := by
    have h := card_erase_add_one (mem_univ (0 : Fin k → ZMod 2))
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    exact_mod_cast h
  -- The ratio of bad matrices, as a real number.
  have hsplit : (#good : ℝ) = 2 ^ (k * n) - #goodᶜ := by
    have := card_compl_add_card good
    rw [hcard] at this
    cast_linarith [this]
  have hpos : (0 : ℝ) < 2 ^ (k * n) := by positivity
  -- The light words: none if `d = 0`, and at most `2 ^ (n H₂(d / n))` otherwise.
  have hlight : (#X : ℝ) * #B < 2 ^ n * (1 / 2) ^ t := by
    rcases Nat.eq_zero_or_pos d with rfl | hd₀
    · simp [show B = ∅ by simp [B]]
    have hn : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hα₀ : (0 : ℝ) ≤ d / n := by positivity
    have hα : (d / n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hnR]
      cast_linarith [hd]
    have hsub : B ⊆ ({y | hammingDist 0 y ≤ d - 1} : Finset (Fin n → ZMod 2)) := fun y hy => by
      simp only [B, mem_filter, mem_univ, true_and, hammingDist_zero_left] at hy ⊢
      omega
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hvol := card_filter_hammingDist_le_le_exp_mul_qaryEntropy (β := fun _ : Fin n => ZMod 2)
      (q := 2) (fun _ => ZMod.card 2) 0 (r := d - 1) (α := d / n) (by norm_num; linarith)
      (by
        rw [Fintype.card_fin, div_mul_cancel₀ _ hnR.ne']
        exact_mod_cast Nat.sub_le d 1)
    rw [Fintype.card_fin, qaryEntropy_two] at hvol
    have hB : (#B : ℝ) ≤ exp (n * binEntropy (d / n)) :=
      (by exact_mod_cast card_le_card hsub : (#B : ℝ) ≤ _).trans hvol
    have hB₁ : (1 : ℝ) ≤ #B := by exact_mod_cast card_pos.2 ⟨0, by simp [B, hd₀]⟩
    have hexp : (2 : ℝ) ^ k * exp (n * binEntropy (d / n)) ≤ 2 ^ n * (1 / 2) ^ t := by
      real_log [h]
    calc (#X : ℝ) * #B < (#X + 1) * #B := by nlinarith
      _ = 2 ^ k * #B := by rw [hX]
      _ ≤ 2 ^ k * exp (n * binEntropy (d / n)) := by gcongr
      _ ≤ 2 ^ n * (1 / 2) ^ t := hexp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, lt_div_iff₀ hpos, hsplit]
  have : (#goodᶜ : ℝ) < 2 ^ (k * n) * (1 / 2) ^ t := by
    refine lt_of_mul_lt_mul_right (a := 2 ^ n) ?_ (by positivity)
    calc (#goodᶜ : ℝ) * 2 ^ n ≤ #X * #B * 2 ^ (k * n) := by exact_mod_cast hbadcard
      _ < 2 ^ n * (1 / 2) ^ t * 2 ^ (k * n) := by gcongr
      _ = 2 ^ (k * n) * (1 / 2) ^ t * 2 ^ n := by ring
  nlinarith

/-- The generator-matrix count behind [Roth2006], Theorem 4.5: the `k`-by-`n` matrices `G` for
which some nonzero message has image of weight below `d` number at most
`(q ^ k - 1) / (q - 1) · V_q(n, d - 1) / q ^ n` times all matrices. Each bad matrix is counted
by the `q - 1` nonzero multiples of one bad message, where Roth sums over the messages whose
leading nonzero entry is one. -/
private theorem card_filter_exists_hammingNorm_vecMul_lt_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k n d : ℕ} :
    #{G : Matrix (Fin k) (Fin n) F | ∃ u ≠ 0, hammingNorm (u ᵥ* G) < d} *
        (Fintype.card F - 1) * Fintype.card F ^ n ≤
      (Fintype.card F ^ k - 1) * (∑ i ∈ range d, n.choose i * (Fintype.card F - 1) ^ i) *
        Fintype.card F ^ (k * n) := by
  classical
  set q := Fintype.card F
  set B : Finset (Fin n → F) := {y | hammingNorm y < d}
  set X : Finset (Fin k → F) := univ.erase 0
  set bad : Finset (Matrix (Fin k) (Fin n) F) := {G | ∃ u ≠ 0, hammingNorm (u ᵥ* G) < d}
  -- The light words form the ball of radius `d - 1` about zero.
  have hB : #B = ∑ i ∈ range d, n.choose i * (q - 1) ^ i := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [B]
    have h := card_filter_hammingDist_le_eq_sum (β := fun _ : Fin n => F) 0 (d - 1)
    rw [Nat.sub_add_cancel hd, sum_congr rfl fun j _ =>
      card_filter_hammingDist_eq_choose_mul_pow (β := fun _ : Fin n => F) (fun _ => rfl) 0 j,
      Fintype.card_fin] at h
    simpa [B, Nat.le_sub_one_iff_lt hd] using h
  have hX : #X = q ^ k - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin]
  -- A fixed nonzero message is sent into `B` by a `#B / q ^ n` fraction of the matrices.
  have hone (u : Fin k → F) (hu : u ≠ 0) :
      #{G : Matrix (Fin k) (Fin n) F | u ᵥ* G ∈ B} * q ^ n = #B * q ^ (k * n) := by
    have hsplit : ({G : Matrix (Fin k) (Fin n) F | u ᵥ* G ∈ B} : Finset _) =
        B.biUnion fun y => {G | u ᵥ* G = y} := by
      ext G
      simp
    rw [hsplit, card_biUnion fun y _ z _ hyz => disjoint_left.2 fun G hy hz =>
      hyz ((mem_filter.1 hy).2.symm.trans (mem_filter.1 hz).2), sum_mul,
      sum_congr rfl fun y _ => card_filter_vecMul_eq_mul_card_pow hu y, sum_const, smul_eq_mul]
  -- Each bad matrix sends all `q - 1` nonzero multiples of a bad message into `B`.
  have hbad (G) (hG : G ∈ bad) : q - 1 ≤ #(X.bipartiteBelow (fun u G => u ᵥ* G ∈ B) G) := by
    obtain ⟨u, hu, hlt⟩ := (mem_filter.1 hG).2
    have hsub : (univ.erase (0 : F)).image (· • u) ⊆
        X.bipartiteBelow (fun u G => u ᵥ* G ∈ B) G := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      have ha0 := ne_of_mem_erase ha
      simp only [bipartiteBelow, mem_filter, mem_erase, mem_univ, and_true, true_and, X, B,
        smul_vecMul, hammingNorm_smul fun _ => (Ne.isUnit ha0).isSMulRegular F]
      exact ⟨smul_ne_zero ha0 hu, hlt⟩
    refine le_of_eq_of_le ?_ (card_le_card hsub)
    rw [card_image_of_injective _ (smul_left_injective F hu), card_erase_of_mem (mem_univ _),
      card_univ]
  have hcount : #bad * (q - 1) ≤ ∑ u ∈ X, #(univ.bipartiteAbove (fun u G => u ᵥ* G ∈ B) u) := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum hbad).trans (sum_le_sum_of_subset (subset_univ _))
  calc #bad * (q - 1) * q ^ n
      ≤ (∑ u ∈ X, #(univ.bipartiteAbove (fun u G => u ᵥ* G ∈ B) u)) * q ^ n :=
        Nat.mul_le_mul_right _ hcount
    _ = ∑ u ∈ X, #B * q ^ (k * n) := by
        rw [sum_mul]
        exact sum_congr rfl fun u hu => hone u (ne_of_mem_erase hu)
    _ = _ := by rw [sum_const, smul_eq_mul, hX, hB, mul_assoc]

open Classical in
/-- **Most linear codes are near the Gilbert–Varshamov bound** [Roth2006], Theorem 4.5 (p. 98).
Over a field of `q` elements, all but a fraction at most
`ρ = (q ^ k - 1) / (q - 1) · V_q(n, d - 1) / q ^ n` of the linear `[n, k]` codes have minimum
distance at least `d`, where `V_q(n, d - 1) = ∑_{i < d} C(n, i) (q - 1) ^ i`. The bound is stated
with the denominators cleared.

All codes have equally many generator matrices, and matrices of rank below `k` are bad for
every `d ≥ 1`, so the fraction of bad codes is at most the fraction of bad matrices
(`Cslib.Code.sum_linearCodes_mul_le_sum_mul`). -/
theorem card_filter_linearCodes_minDist_lt_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n d : ℕ} :
    (#((linearCodes F n k).filter fun C : Submodule F (Fin n → F) =>
        minDist (C : Set (Fin n → F)) < d) : ℝ) *
        (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ n) ≤
      ((Fintype.card F : ℝ) ^ k - 1) *
        (∑ i ∈ range d, (n.choose i : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i) *
        #(linearCodes F n k) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  set q := Fintype.card F
  set bad : Finset (Matrix (Fin k) (Fin n) F) := {G | ∃ u ≠ 0, hammingNorm (u ᵥ* G) < d}
  set N := #(linearCodes F n k)
  set nbad := #((linearCodes F n k).filter fun C : Submodule F (Fin n → F) =>
    minDist (C : Set (Fin n → F)) < d)
  -- Bad codes are spanned only by bad matrices, and rank-deficient matrices are bad.
  have havg := sum_linearCodes_mul_le_sum_mul (F := F) (n := n) (k := k) (s := 1)
    (g := fun C => if minDist (C : Set (Fin n → F)) < d then 1 else 0)
    (f := fun G => if G ∈ bad then 1 else 0)
    (fun G _ => by
      split_ifs with h hG hG
      · exact le_rfl
      · rw [← not_le, le_minDist_iff_hammingNorm] at h
        push Not at h
        obtain ⟨x, hx, hx0, hlt⟩ := h
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hx
        exact absurd (mem_filter.2 ⟨mem_univ _, u, fun h => hx0 (by simp [h]),
          by exact_mod_cast hlt⟩) hG
      · exact zero_le_one
      · exact le_rfl)
    (fun G _ => by split_ifs <;> norm_num)
    (fun G hG => by
      obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hG
      refine le_of_eq (Eq.symm ?_)
      simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
      have h0 : u ᵥ* G = 0 := by rw [vecMul_eq_sum]; exact hu
      exact mem_filter.2 ⟨mem_univ _, u, fun h => hi (congrFun h i), by
        rw [h0, hammingNorm_zero]; exact_mod_cast hd⟩)
  simp only [sum_boole, filter_mem_eq_inter, univ_inter] at havg
  have hcount := card_filter_exists_hammingNorm_vecMul_lt_le (F := F) (k := k) (n := n) (d := d)
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow _ _ Fintype.card_pos
  have hcount' : (#bad : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ n) ≤ ((q : ℝ) ^ k - 1) *
      (∑ i ∈ range d, (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i) * (q : ℝ) ^ (k * n) := by
    have := (Nat.cast_le (α := ℝ)).2 hcount
    push_cast [Nat.cast_sub (show 1 ≤ Fintype.card F from hq1),
      Nat.cast_sub (show 1 ≤ Fintype.card F ^ k from hqk)] at this
    linarith
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hqkn : (0 : ℝ) < (q : ℝ) ^ (k * n) := pow_pos (by exact_mod_cast hq1) _
  have hK' : (0 : ℝ) ≤ ((q : ℝ) - 1) * (q : ℝ) ^ n :=
    mul_nonneg (sub_nonneg.2 (by exact_mod_cast hq1)) (by positivity)
  refine le_of_mul_le_mul_right ?_ hqkn
  calc (nbad : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ n) * (q : ℝ) ^ (k * n)
      = (nbad * (q : ℝ) ^ (k * n)) * (((q : ℝ) - 1) * (q : ℝ) ^ n) := by ring
    _ ≤ (#bad * N) * (((q : ℝ) - 1) * (q : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (by convert havg using 3) hK'
    _ = (#bad * (((q : ℝ) - 1) * (q : ℝ) ^ n)) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount' hNR
    _ = _ := by ring

end Cslib.Code
