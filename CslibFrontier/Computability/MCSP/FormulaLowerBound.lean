/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.MCSP.PolynomialRestriction
public import CslibFrontier.Computability.MCSP.Restrictions
import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage.Averaging
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Superlinear De Morgan formula lower bounds for exact MCSP

The number of true entries in an exact MCSP slice is bounded by the circuit description
count. Thus a restriction with an accepting completion must keep its formula dependent on
all but at most the description bit bound of its free inputs. This is the finite counting
argument underlying [HiraharaSanthanam2017, Section 4.2, Lemma 29, p. 7:13]. The Lean statement
assumes an accepted completion directly and uses the exact threshold slice and De Morgan
gate-count convention. The asymptotic bounds below use the `3/2` Subbotovskaya shrinkage estimate
with polynomial restriction rounds.

For truth tables of length `N = 2^m`, this gives an unconditional `Ω(N^(4/3))` leaf-size
lower bound at an explicit cubic circuit cutoff. Varying the cutoff coefficient gives
exponents approaching `3/2` for all sufficiently large arities.

## Main definitions

* `Cslib.MCSP.polynomialRestrictionCutoff` is the cubic circuit cutoff that admits the
  completions used by the asymptotic bounds.

## Main results

* `Cslib.MCSP.card_free_le_formulaSize_add_description`: a leaf-size lower bound after a
  partial assignment with an accepted completion, for an arbitrary circuit cutoff.
* `Cslib.MCSP.expect_card_free_le_formulaSize_add_description` averages the counting
  lower bound over independent polynomial restriction rounds.
* `Cslib.MCSP.formulaSize_slice_lower_bound` gives the finite bound at any threshold
  covering the explicit completion cost.
* `Cslib.MCSP.eventually_formulaSize_slice_ge_exponential` gives the parameterized
  lower bound for sufficiently large arities.
* `Cslib.MCSP.eventually_truthTableLength_pow_four_le_formulaSize_cube` gives
  the concrete exponent `4/3`.
-/

public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean BitString Filter
open scoped BigOperators Finset

private theorem card_essentialPositions_le_formulaSize {n : ℕ} (f : BooleanFunction n)
    (free : Finset (Fin n)) :
    #(Restrictions.essentialPositions f free) ≤ formulaSize f := by
  classical
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  rw [← hsize]
  have hpos i (hi : i ∈ Restrictions.essentialPositions f free) : 1 ≤ F.leafSizeIn {i} :=
    Nat.one_le_iff_ne_zero.mpr fun hzero => by
      obtain ⟨x, y, hxy, hne⟩ := (Restrictions.mem_essentialPositions.mp hi).2
      exact hne <| (hF x).symm.trans <|
        (F.dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation
          fun j hj => hxy j (by simpa using hj)).trans (hF y)
  exact ((Finset.card_eq_sum_ones _).trans_le (Finset.sum_le_sum hpos)).trans
    ((Formula.sum_leafSizeIn_singleton _ F).trans_le (Formula.leafSizeIn_le_leafSize _ _))

/-- If an exact MCSP slice accepts a completion of a partial assignment, its restricted
De Morgan formula needs at least the number of free coordinates minus the circuit description
bit bound for the cutoff. The size measure is the number of input leaves. -/
theorem card_free_le_formulaSize_add_description (s : ℕ → ℕ) (m : ℕ)
    (ρ : BitString.PartialAssignment (Fin (2 ^ m))) {center : BitString (2 ^ m)}
    (hcenter : ρ.Agrees center) (haccept : (GapMCSP.yesSet s).slice (2 ^ m) center = true) :
    #ρ.free ≤ formulaSize ((GapMCSP.yesSet s).slice (2 ^ m) ∘ ρ.fill) +
      computableFunctionsLogBound m (s m) := by
  classical
  have heq : (fun x => (GapMCSP.yesSet s).slice (2 ^ m) (ρ.free.piecewise x center)) =
      (GapMCSP.yesSet s).slice (2 ^ m) ∘ ρ.fill := funext fun x => congrArg _ <| funext fun i => by
    cases hi : ρ i with
    | none => simp [hi]
    | some b => simp [hi, hcenter i b hi]
  have h := Restrictions.mcsp_slice_restriction_loss s m center ρ.free haccept
  rw [heq] at h
  exact h.trans (Nat.add_le_add_right (card_essentialPositions_le_formulaSize _ ρ.free) _)

/-- For independent seed vectors, the expected formula size after restriction, plus the
description bound, is at least the expected number of surviving coordinates. -/
theorem expect_card_free_le_formulaSize_add_description
    (s : ℕ → ℕ) {m d : ℕ} (hd : 1 ≤ d) (b : Fin m) (r : ℕ)
    (hcutoff : 1 + r * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r ≤
      (𝔼 cs : Fin r → Fin d → BinaryField m,
        (formulaSize ((GapMCSP.yesSet s).slice (2 ^ m) ∘
          (polynomialRestrictions b (List.ofFn cs)).fill) : ℚ≥0)) +
      computableFunctionsLogBound m (s m) := by
  classical
  rw [← expect_card_free_polynomialRestrictions_eq hd b r,
    ← Fintype.expect_const (ι := Fin r → Fin d → BinaryField m)
      (computableFunctionsLogBound m (s m) : ℚ≥0),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun cs _ => ?_
  exact_mod_cast card_free_le_formulaSize_add_description s m _ (PartialAssignment.agrees_fill _ _)
    (GapMCSP.slice_yesSet_eq_true_iff.mpr
      ((complexity_polynomialRestrictions_fill_false_le b (List.ofFn cs)).trans
        (by simpa using hcutoff)))

/-- Shrinkage-agnostic round-iteration lower bound for exact MCSP. -/
theorem formulaSize_slice_lower_bound_of_round
    (s : ℕ → ℕ) {m d : ℕ} (hd : 1 ≤ d) (b : Fin m)
    (a c : ℚ≥0) (ha : a ≤ 1 / 2)
    (hround : ∀ g : BooleanFunction (2 ^ m),
      (𝔼 k : Fin d → BinaryField m,
        (formulaSize (g ∘ (polynomialRestriction k b).fill) : ℚ≥0)) ≤
        a * formulaSize g + c)
    (r : ℕ)
    (hcutoff : 1 + r * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r ≤
      a ^ r * formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
        (computableFunctionsLogBound m (s m) : ℚ≥0) + 2 * c := by
  set g := (GapMCSP.yesSet s).slice (2 ^ m)
  refine (expect_card_free_le_formulaSize_add_description s hd b r hcutoff).trans ?_
  have hup : (𝔼 ks : Fin r → Fin d → BinaryField m,
      (formulaSize (g ∘ (polynomialRestrictions b (List.ofFn ks)).fill) : ℚ≥0)) ≤
      a ^ r * formulaSize g + 2 * c := by
    clear hcutoff
    induction r with
    | zero => simp [Function.comp_def]
    | succ t ih =>
      rw [← Fintype.expect_fin_snoc]
      have h1 : (𝔼 ks : Fin t → Fin d → BinaryField m, 𝔼 k : Fin d → BinaryField m,
          (formulaSize (g ∘ (polynomialRestrictions b
            (List.ofFn (Fin.snoc ks k))).fill) : ℚ≥0)) ≤
          a * (𝔼 ks : Fin t → Fin d → BinaryField m,
            (formulaSize (g ∘ (polynomialRestrictions b (List.ofFn ks)).fill) : ℚ≥0)) + c := by
        rw [← Fintype.expect_const (ι := Fin t → Fin d → BinaryField m) c,
          Finset.mul_expect, ← Finset.expect_add_distrib]
        refine Finset.expect_le_expect fun ks _ => ?_
        convert hround (g ∘ (polynomialRestrictions b (List.ofFn ks)).fill) using 4 with k
        funext x
        simp only [Function.comp_apply, List.ofFn_succ', List.concat_eq_append, Fin.snoc_castSucc,
          Fin.snoc_last, fill_polynomialRestrictions_append, polynomialRestrictions_singleton]
      calc _ ≤ a * (a ^ t * formulaSize g + 2 * c) + c := h1.trans (by gcongr)
        _ = a ^ (t + 1) * formulaSize g + a * (2 * c) + c := by
            rw [pow_succ']
            ring
        _ ≤ a ^ (t + 1) * formulaSize g + (1 / 2) * (2 * c) + c := by gcongr
        _ = a ^ (t + 1) * formulaSize g + 2 * c := by ring
  exact (add_le_add hup le_rfl).trans_eq (by ring)

/-- Convenience wrapper around `formulaSize_slice_lower_bound_of_round` supplying the common
`decodeRestrictionWord` marginal probabilities, `d`-wise independence of polynomial restriction
words, and `num / den ≤ 1 / 2` from `2 * num ≤ den`. -/
theorem formulaSize_slice_lower_bound_of_hash_round
    (s : ℕ → ℕ) {m d : ℕ} (hd1 : 1 ≤ d) (b : Fin m)
    {num den : ℚ≥0} (hshrink : 2 * num ≤ den) (c : ℚ≥0)
    (hround : ∀ (q : ℚ≥0),
      (𝔼 w : Cslib.BitString m,
        if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0) = ((2 : ℚ≥0) ^ (b : ℕ))⁻¹ →
      (∀ v, (𝔼 w : Cslib.BitString m,
        if decodeRestrictionWord b w = some v then (1 : ℚ≥0) else 0) = q) →
      Probability.IsKWiseIndependentHash d
        (fun j : Fin d → BinaryField m => fun i : Fin (2 ^ m) =>
          polynomialHashWord b.pos.ne' j ((Cslib.BitString.equivFin m).symm i)) →
      ∀ f : BooleanFunction (2 ^ m),
        (𝔼 j : Fin d → BinaryField m,
          (formulaSize (f ∘ Cslib.BitString.PartialAssignment.fill
            (fun i => decodeRestrictionWord b
              (polynomialHashWord b.pos.ne' j ((Cslib.BitString.equivFin m).symm i)))) : ℚ≥0)) ≤
          (num / den) * formulaSize f + c)
    (r : ℕ) (hcutoff : 1 + r * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * (b : ℕ) + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ (b : ℕ))⁻¹) ^ r ≤
      (num / den) ^ r * formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
        (computableFunctionsLogBound m (s m) : ℚ≥0) + 2 * c := by
  have ha : num / den ≤ 1 / 2 := by
    rcases eq_or_ne den 0 with rfl | hden
    · simp
    · rw [div_le_div_iff₀ (pos_iff_ne_zero.mpr hden) two_pos]
      simpa only [mul_comm, mul_one] using hshrink
  exact formulaSize_slice_lower_bound_of_round s hd1 b (num / den) c ha
    (fun f => hround _ (expect_decodeRestrictionWord_none b)
      (expect_decodeRestrictionWord_some_eq b)
      (isKWiseIndependentHash_polynomialRestriction_words (d := d) b.pos.ne') f)
    r hcutoff

/-- Finite formula lower bound for the exact threshold slice. The budget permits each
polynomial restriction to have an accepted completion, and the factor multiplying the formula
size is the bound obtained by iterating the checked one-round shrinkage inequality. -/
theorem formulaSize_slice_lower_bound
    (s : ℕ → ℕ) {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k < m) (r : ℕ)
    (hcutoff :
      1 + r * (2 * (m + 2 ^ (3 * k) * (13 * m ^ 2 + 8 * m)) + 4 * (2 * k) + 6) ≤ s m) :
    (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ (2 * k))⁻¹) ^ r ≤
      (19 / (2 : ℚ≥0) ^ (3 * k)) ^ r *
        formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
      (computableFunctionsLogBound m (s m) : ℚ≥0) + 8 := by
  have hPow (j : ℕ) : ((2 : ℚ≥0) ^ k) ^ j = (2 : ℚ≥0) ^ (j * k) := by
    rw [← pow_mul, mul_comm]
  have hn : ((2 : ℚ≥0) ^ k) ^ 2 ≤ ((2 ^ m : ℕ) : ℚ≥0) := by
    rw [hPow 2, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two hm.le
  have hshrink : (2 : ℚ≥0) * 19 ≤ (2 : ℚ≥0) ^ (3 * k) :=
    (by norm_num : (2 : ℚ≥0) * 19 ≤ 2 ^ 6).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  simpa only [show (2 : ℚ≥0) * 4 = 8 by norm_num] using
    formulaSize_slice_lower_bound_of_hash_round s (d := 2 ^ (3 * k))
      (Nat.one_le_pow _ 2 two_pos) ⟨2 * k, hm⟩ hshrink 4
      (fun _ hfree hfixed hhash f => by
        simpa only [hPow 3] using expect_formulaSize_comp_hashFill_le hhash
          (decodeRestrictionWord ⟨2 * k, hm⟩) (pow_pos two_pos k) hn
          (by rw [hPow 3, Nat.cast_pow, Nat.cast_ofNat])
          (by simpa only [hPow 2] using hfree) hfixed f)
      r hcutoff

/-- A cubic cutoff that admits zero completions of up to `m` polynomial restriction rounds
with `2^(3*k)` coefficients and a `2*k`-bit prefix. -/
@[expose] def polynomialRestrictionCutoff (k m : ℕ) : ℕ :=
  1 + m * (2 * (m + 2 ^ (3 * k) * (13 * m ^ 2 + 8 * m)) + 8 * k + 6)

private theorem description_with_slack_eventually (k : ℕ) :
    ∀ᶠ m in atTop, 2 * (computableFunctionsLogBound m (polynomialRestrictionCutoff k m) + 8) ≤
      2 ^ (m / (2 * k + 1)) := by
  let M (r : ℕ) : ℕ := (2 * k + 1) * (r + 1)
  have hp : PolynomiallyBounded (fun r => 2 * ((polynomialRestrictionCutoff k (M r) + 1) *
      (2 * (M r + polynomialRestrictionCutoff k (M r) + 1) + 3) + 8)) := by
    dsimp [M, polynomialRestrictionCutoff]
    fun_prop
  filter_upwards [(Nat.tendsto_div_const_atTop (Nat.succ_ne_zero (2 * k))).eventually
      hp.eventually_lt_two_pow] with m hm
  have hM : m ≤ M (m / (2 * k + 1)) := (Nat.lt_mul_div_succ m (Nat.succ_pos (2 * k))).le
  have hs : polynomialRestrictionCutoff k m ≤
      polynomialRestrictionCutoff k (M (m / (2 * k + 1))) := by
    dsimp only [polynomialRestrictionCutoff]
    gcongr
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (computableFunctionsLogBound_le_poly _ _) 8)).trans ((by gcongr : _ ≤ _).trans hm.le)

/-- Exponential formula-size lower bound from a round-shrinkage inequality once description
complexity is at most `(2 : ℚ≥0) ^ r / 2` and `a ≤ ((2 : ℚ≥0) ^ u)⁻¹`. -/
theorem formulaSize_ge_pow_of_round_bound {m b r u c : ℕ} {a : ℚ≥0} {s : ℕ → ℕ}
    (hr : 1 ≤ r) (hm' : (b + 1) * r ≤ m) (ha : a ≤ ((2 : ℚ≥0) ^ u)⁻¹)
    (hdesc : 2 * (computableFunctionsLogBound m (s m) + c) ≤ 2 ^ r)
    (hlo : (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b)⁻¹) ^ r ≤
      a ^ r * formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) +
        (computableFunctionsLogBound m (s m) : ℚ≥0) + c) :
    2 ^ ((u + 1) * r - 1) ≤ formulaSize ((GapMCSP.yesSet s).slice (2 ^ m)) := by
  set L := formulaSize ((GapMCSP.yesSet s).slice (2 ^ m))
  have hpow : (2 : ℚ) ^ r ≤ (2 : ℚ) ^ m * (((2 : ℚ) ^ b)⁻¹) ^ r := by
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by nlinarith)
  have ha' : (a : ℚ) ^ r * L ≤ (((2 : ℚ) ^ u)⁻¹) ^ r * L := by
    gcongr
    exact_mod_cast ha
  have hhalf : (2 : ℚ) ^ r ≤ 2 * ((((2 : ℚ) ^ u)⁻¹) ^ r * L) := by
    linarith [show (2 : ℚ) ^ m * (((2 : ℚ) ^ b)⁻¹) ^ r ≤
        (a : ℚ) ^ r * L + (computableFunctionsLogBound m (s m) : ℚ) + c by exact_mod_cast hlo,
      show 2 * ((computableFunctionsLogBound m (s m) : ℚ) + c) ≤ 2 ^ r by exact_mod_cast hdesc]
  rw [inv_pow, ← pow_mul, inv_mul_eq_div, mul_div_assoc', le_div_iff₀ (by positivity),
    ← pow_add] at hhalf
  have h4 : 2 ^ ((u + 1) * r) ≤ 2 * L := by
    rw [Nat.add_mul, one_mul, add_comm]
    exact_mod_cast hhalf
  have h5 : 2 * 2 ^ ((u + 1) * r - 1) = 2 ^ ((u + 1) * r) := by
    rw [← pow_succ', Nat.sub_add_cancel (hr.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos u)))]
  omega

/-- Write `r = m / (2*k+1)` for the number of rounds at arity `m`. Exact MCSP at the
stated cubic cutoff needs at least `2^((3*k-4)*r-1)` De Morgan formula leaves for all
sufficiently large `m`. For fixed `k ≥ 6` the exponent in the truth-table length is
superlinear and tends to `3/2` as `k` increases. -/
theorem eventually_formulaSize_slice_ge_exponential (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ m in atTop, 2 ^ ((3 * k - 4) * (m / (2 * k + 1)) - 1) ≤
      formulaSize ((GapMCSP.yesSet (polynomialRestrictionCutoff k)).slice (2 ^ m)) := by
  filter_upwards [description_with_slack_eventually k,
    (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero (2 * k))).eventually
      (eventually_ge_atTop (1 : ℕ))] with m hdesc hr
  set r := m / (2 * k + 1)
  have hm' : (2 * k + 1) * r ≤ m := Nat.mul_div_le _ _
  have hm : 2 * k < m := by nlinarith
  have ha : (19 : ℚ≥0) / (2 : ℚ≥0) ^ (3 * k) ≤ ((2 : ℚ≥0) ^ (3 * k - 5))⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
      show (2 : ℚ≥0) ^ (3 * k) = 2 ^ (3 * k - 5) * 2 ^ 5 by
        rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_comm]
    gcongr
    norm_num
  simpa only [show 3 * k - 5 + 1 = 3 * k - 4 by omega] using
    formulaSize_ge_pow_of_round_bound hr hm' ha hdesc
      (formulaSize_slice_lower_bound _ hk hm r <| by
        have := Nat.div_le_self m (2 * k + 1)
        simp only [polynomialRestrictionCutoff, show 4 * (2 * k) = 8 * k by omega]
        gcongr)

/-- For truth-table length `N = 2^m` and the explicit cubic cutoff at `k = 16`, the De Morgan
leaf size `L` satisfies `N^4 ≤ 2^131 * L^3` for all sufficiently large `m`.
In particular this is an unconditional `Ω(N^(4/3))` formula lower bound. -/
theorem eventually_truthTableLength_pow_four_le_formulaSize_cube :
    ∀ᶠ m in atTop, (2 ^ m : ℕ) ^ 4 ≤
      2 ^ 131 * formulaSize
        ((GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m)) ^ 3 := by
  filter_upwards [eventually_formulaSize_slice_ge_exponential 16 (by decide),
    eventually_ge_atTop (33 : ℕ)] with m h hm
  calc (2 ^ m : ℕ) ^ 4 = 2 ^ (m * 4) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (131 + (44 * (m / 33) - 1) * 3) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ 131 * (2 ^ (44 * (m / 33) - 1)) ^ 3 := by rw [pow_add, pow_mul]
    _ ≤ _ := by gcongr

end Cslib.MCSP
