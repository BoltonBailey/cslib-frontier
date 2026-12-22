/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Subrank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.WState
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.AsymptoticRank
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization
import CslibFrontier.Tactic.LinarithCast

/-!
# The rate of conversion of a tensor into matrix multiplication

The *matrix multiplication rate* of a tensor `T` over a field (`mmRate T`) is the supremum of
`log₂ N / n` over all `n, N ≥ 1` such that the square matrix multiplication tensor `mm N N N` is a
degeneration (`Cslib.Tensor.IsDegen`) of the tensor power `tpow n T`: the number of bits of matrix
size obtained per copy of `T`. It is [Singh][Singh2026WRate], Definition 2.1, which takes the
supremum over asymptotic degenerations `⟨N, N, N⟩ ≲ T^{⊗ n}` instead. The two suprema agree: a
degeneration is an asymptotic degeneration, and conversely `⟨N, N, N⟩ ≲ T^{⊗ n}` means that
`⟨N ^ k, N ^ k, N ^ k⟩` is a degeneration of `T^{⊗ (n k + o(k))}`, which witnesses rates
converging to `log₂ N / n`. Single degenerations are used here because the library has no
asymptotic preorder. Restrictions in place of degenerations would give a quantity that is at most
this one, equal to it by Strassen's theorem that degenerations of tensor powers become
restrictions with polynomial overhead ([Strassen][Strassen1988]); that theorem is not formalized,
and the lower bounds below are in fact witnessed by restrictions.

Source-to-Lean mapping of the bounds: [Singh][Singh2026WRate], Proposition 3.1, assumes
`Q̃(T) > 1` for both inequalities; Lean proves both for every tensor. The source does not specify
the boundary cases, which Lean settles by its conventions `sSup ∅ = 0` and `Real.logb 2 0 = 0`.
For the zero tensor the witness set is empty, so `mmRate 0 = 0`, and `R̃(0) = Q̃(0) = 0`, so both
bounds read `0 ≤ 0`. When `Q̃(T) ≤ 1` the lower bound is at most `0`, so it holds by
`mmRate_nonneg`.

Write `ω` for `omega K`, the matrix multiplication exponent defined by circuits; `n ^ ω` is the
asymptotic rank of `mm n n n`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.asymptoticRank_mm`). The rate lies between
`log₂ Q̃(T) / ω` and `log₂ R̃(T) / ω`, for the asymptotic subrank `Q̃` and asymptotic rank `R̃`
([Singh][Singh2026WRate], Proposition 3.1).

* **Upper bound** (`mmRate_le`). If `mm N N N` is a degeneration of `tpow n T`, then
  `N ^ ω ≤ R̃(tpow n T) = R̃(T) ^ n`. Monotonicity of `R̃` under degeneration comes from Bini's
  conversion and needs an infinite field (`Cslib.Tensor.asymptoticRank_le_of_isDegen`), so the
  degeneration is first mapped to the algebraic closure, where the exponent is the same
  (`omega_eq_of_algebra`) and the asymptotic rank is at most that over the base field. The bound
  holds over every field. In the border-rank form `mmRate_le_logb_of_isDegen_unit`, if `T` is a
  degeneration of `unit r`, the rate is at most `log₂ r / ω`.
* **Lower bound** (`logb_asymptoticSubrank_div_le_mmRate`). For `s > ω`, rank decompositions of
  `mm M M M` with `c M ^ s` terms exist (`exists_rank_mm_le_rpow`), so `mm M M M` is a restriction
  of `unit (Q(T^{⊗ n}) ^ k)` for `M ≈ (Q(T^{⊗ n}) ^ k / c) ^ (1 / s)`, which is a restriction of
  `T^{⊗ n k}` by supermultiplicativity of the subrank. Letting `k → ∞` and `s → ω` gives
  `log₂ Q(T^{⊗ n}) / (n ω) ≤ mmRate T` for every `n`. With `omega_le_nine_quarters` it gives
  `4 / 9 * log₂ Q̃(T) ≤ mmRate T` unconditionally.

For matrix multiplication itself the upper bound is attained: `mmRate (mm M M M) = log₂ M`
(`mmRate_mm`; [Singh][Singh2026WRate], Remark 3.2). For the `W`-tensor `Cslib.Tensor.wState`,
which is a degeneration of `unit 2`, the border-rank form gives `mmRate (wState K) ≤ 1 / ω`, so
`mmRate (wState K) ≤ 4 / 9` under the hypothesis `9 / 4 ≤ ω`. This is the upper half of
[Singh][Singh2026WRate], Corollary 4.1, which assumes `ω = 9 / 4`; here only `9 / 4 ≤ ω` is
assumed, which the library proves only conditionally. The lower half, `4 / 9 · h(1 / 3) ≤
mmRate (wState K)`, needs Strassen's value `Q̃(W) = 2 ^ h(1 / 3)` for tight tensors, which is not
formalized.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate`: the matrix multiplication rate.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.rpow_omega_le_asymptoticRank_of_isDegen`: if
  `mm N N N` is a degeneration of `S`, then `N ^ omega K ≤ asymptoticRank S`, over every field.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.logb_div_le_mmRate`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_nonneg`: witnessed rates.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_le`: `r(T) ≤ log₂ R̃(T) / ω`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_le_logb_of_isDegen_unit`: the
  border-rank form of the upper bound.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.logb_asymptoticSubrank_div_le_mmRate`:
  `log₂ Q̃(T) / ω ≤ r(T)`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.four_ninths_mul_logb_asymptoticSubrank_le_mmRate`:
  `4 / 9 · log₂ Q̃(T) ≤ r(T)`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_mm`: `r(⟨M, M, M⟩) = log₂ M`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le_four_ninths`:
  `r(W) ≤ 1 / ω`, and `r(W) ≤ 4 / 9` when `9 / 4 ≤ ω`.

## References

* [D. P. Singh, *The rate of conversion of W-tensors into matrix multiplication*]
  [Singh2026WRate], Definition 2.1, Proposition 3.1, Remark 3.2 and Corollary 4.1
* [V. Strassen, *The asymptotic spectrum of tensors*][Strassen1988]
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor Filter Topology

variable {K : Type*} [Field K] {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The **matrix multiplication rate** `r(T)` ([Singh][Singh2026WRate], Definition 2.1, with
degenerations in place of asymptotic degenerations, which gives the same supremum): the supremum
of `log₂ N / n` over all `n, N ≥ 1` such that `mm N N N` is a degeneration of `tpow n T`. The set
of witnessed rates is bounded (`mmRate_le`) and is empty only for the zero tensor, whose rate is
then `sSup ∅ = 0`; nonzero tensors can also have rate `0`, such as `mm 1 1 1` (`mmRate_mm`). -/
noncomputable def mmRate (T : Tensor K X Y Z) : ℝ :=
  sSup {x : ℝ | ∃ n N h : ℕ, 0 < n ∧ 0 < N ∧
    IsDegen h (mm N N N : Tensor K _ _ _) (tpow n T) ∧ x = Real.logb 2 N / n}

private theorem omega_pos : 0 < omega K :=
  two_pos.trans_le (two_le_omega K)

/-- If `mm N N N` is a degeneration of `S`, then `N ^ omega K ≤ asymptoticRank S`, over every
field: over the algebraic closure, asymptotic rank is monotone under degeneration, the exponent is
the same, and the asymptotic rank of `S` is at most that over `K`. -/
theorem rpow_omega_le_asymptoticRank_of_isDegen {X' Y' Z' : Type*} [Fintype X'] [Fintype Y']
    [Fintype Z'] {N h : ℕ} {S : Tensor K X' Y' Z'} (hS : IsDegen h (mm N N N : Tensor K _ _ _) S) :
    (N : ℝ) ^ omega K ≤ asymptoticRank S := by
  have hL := hS.map (algebraMap K (AlgebraicClosure K))
  rw [map_mm] at hL
  calc (N : ℝ) ^ omega K = (N : ℝ) ^ omega (AlgebraicClosure K) := by
        rw [omega_eq_of_algebra K (AlgebraicClosure K)]
    _ ≤ asymptoticRank (mm N N N : Tensor (AlgebraicClosure K) _ _ _) :=
        rpow_omega_le_asymptoticRank_mm _ N
    _ ≤ asymptoticRank (S.map (algebraMap K (AlgebraicClosure K))) :=
        asymptoticRank_le_of_isDegen hL
    _ ≤ asymptoticRank S := asymptoticRank_map_le _ S

/-- `N ^ ω ≤ a ^ n` gives `log₂ N / n ≤ log₂ a / ω`. -/
private theorem logb_div_le_of_rpow_omega_le {N n : ℕ} {a : ℝ} (hN : 0 < N) (hn : 0 < n)
    (h : (N : ℝ) ^ omega K ≤ a ^ n) :
    Real.logb 2 N / n ≤ Real.logb 2 a / omega K := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hNpos _) h
  rw [Real.logb_rpow_eq_mul_logb_of_pos hNpos, Real.logb_pow] at hlog
  rw [div_le_div_iff₀ hnpos omega_pos]
  linarith

/-- Every witnessed rate is at most `log₂ R̃(T) / ω`. -/
private theorem logb_div_le_logb_asymptoticRank {T : Tensor K X Y Z} {n N h : ℕ} (hn : 0 < n)
    (hN : 0 < N) (hT : IsDegen h (mm N N N : Tensor K _ _ _) (tpow n T)) :
    Real.logb 2 N / n ≤ Real.logb 2 (asymptoticRank T) / omega K :=
  logb_div_le_of_rpow_omega_le hN hn
    (asymptoticRank_tpow T hn.ne' ▸ rpow_omega_le_asymptoticRank_of_isDegen hT)

private theorem bddAbove_rates (T : Tensor K X Y Z) :
    BddAbove {x : ℝ | ∃ n N h : ℕ, 0 < n ∧ 0 < N ∧
      IsDegen h (mm N N N : Tensor K _ _ _) (tpow n T) ∧ x = Real.logb 2 N / n} :=
  ⟨_, fun _ ⟨_, _, _, hn, hN, hT, hx⟩ => hx ▸ logb_div_le_logb_asymptoticRank hn hN hT⟩

/-- If `mm N N N` is a degeneration of `tpow n T`, the rate is at least `log₂ N / n`. -/
theorem logb_div_le_mmRate {T : Tensor K X Y Z} {n N h : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hT : IsDegen h (mm N N N : Tensor K _ _ _) (tpow n T)) :
    Real.logb 2 N / n ≤ mmRate T :=
  le_csSup (bddAbove_rates T) ⟨n, N, h, hn, hN, hT, rfl⟩

theorem mmRate_nonneg (T : Tensor K X Y Z) : 0 ≤ mmRate T :=
  Real.sSup_nonneg fun _ ⟨n, N, _, _, hN, _, hx⟩ => hx ▸
    div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hN)) (Nat.cast_nonneg n)

/-- **Upper bound** ([Singh][Singh2026WRate], Proposition 3.1, without its hypothesis
`Q̃(T) > 1`): the rate is at most `log₂ R̃(T) / ω`, over every field. For the zero tensor both
sides are `0`, by `sSup ∅ = 0` and `Real.logb 2 0 = 0`. -/
theorem mmRate_le (T : Tensor K X Y Z) :
    mmRate T ≤ Real.logb 2 (asymptoticRank T) / omega K := by
  refine Real.sSup_le (fun _ ⟨_, _, _, hn, hN, hT, hx⟩ => hx ▸
    logb_div_le_logb_asymptoticRank hn hN hT) (div_nonneg ?_ omega_pos.le)
  rcases asymptoticRank_eq_zero_or_one_le T with h | h
  · rw [h, Real.logb_zero]
  · exact Real.logb_nonneg one_lt_two h

/-- **Upper bound, border-rank form**: if `T` is a degeneration of `unit r`, the rate is at most
`log₂ r / ω`, over every field, since every `tpow n T` is a degeneration of `unit (r ^ n)`. -/
theorem mmRate_le_logb_of_isDegen_unit {T : Tensor K X Y Z} {h r : ℕ}
    (hT : IsDegen h T (unit r)) : mmRate T ≤ Real.logb 2 r / omega K := by
  have hr : 0 ≤ Real.logb 2 r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hr)
  refine Real.sSup_le (fun _ ⟨n, N, e, hn, hN, hdeg, hx⟩ => hx ▸ ?_) (div_nonneg hr omega_pos.le)
  have hU := (hdeg.trans (hT.tpow n)).trans_isRestriction
    (Rank.tpow (IsRestriction.refl (unit r : Tensor K _ _ _)) n)
  refine logb_div_le_of_rpow_omega_le hN hn ?_
  calc (N : ℝ) ^ omega K ≤ asymptoticRank (unit (r ^ n) : Tensor K _ _ _) :=
        rpow_omega_le_asymptoticRank_of_isDegen hU
    _ ≤ rank (unit (r ^ n) : Tensor K _ _ _) := asymptoticRank_le_rank _
    _ ≤ (r : ℝ) ^ n := by exact_mod_cast rank_le_iff.mpr (IsRestriction.refl _)

/-- `x / 2 ≤ ⌊x⌋₊` for `x ≥ 1`. -/
private theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  rcases lt_or_ge x 2 with h | h
  · cast_linarith [(Nat.one_le_floor_iff x).mpr hx]
  · have := Nat.lt_floor_add_one x
    linarith

/-- For `s > ω` and every `n ≥ 1`, `log₂ Q(T^{⊗ n}) / (n s) ≤ r(T)`: matrix products of side
about `(Q(T^{⊗ n}) ^ k / c) ^ (1 / s)` are restrictions of `T^{⊗ n k}`. -/
private theorem logb_subrank_div_mul_le_mmRate (T : Tensor K X Y Z) {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : omega K < s) :
    Real.logb 2 (subrank (tpow n T)) / (n * s) ≤ mmRate T := by
  have hs0 : 0 < s := omega_pos.trans hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge (subrank (tpow n T)) 2 with hq | hq
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) (mmRate_nonneg T)
    exact Real.logb_nonpos one_lt_two (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.lt_succ_iff.1 hq)
  set q := subrank (tpow n T)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨c, hc, hcost⟩ := exists_rank_mm_le_rpow K hs
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt c one_lt_two
  have hrate : ∀ᶠ k : ℕ in atTop,
      Real.logb 2 q / (n * s) - (Real.logb 2 c / s + 1) / n / k ≤ mmRate T := by
    filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    have hqk : c ≤ (q : ℝ) ^ k := hk₀.le.trans ((pow_le_pow_right₀ one_le_two
      (le_of_max_le_left hk)).trans (pow_le_pow_left₀ zero_le_two hq' k))
    have hqc : 0 < (q : ℝ) ^ k / c := div_pos (pow_pos (by linarith) k) hc
    set y := ((q : ℝ) ^ k / c) ^ s⁻¹ with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow ((one_le_div hc).2 hqk) (inv_nonneg.2 hs0.le)
    have hypos : 0 < y := zero_lt_one.trans_le hy1
    set M := ⌊y⌋₊
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_floor_iff y |>.mpr hy1
    have hM : 0 < M := by exact_mod_cast zero_lt_one.trans_le hM1
    -- `mm M M M` is a restriction of `unit (q ^ k)`, hence of `tpow (n * k) T`
    obtain ⟨r, hr, hrank⟩ := hcost M hM
    have hrq : r ≤ q ^ k := by
      have hle : (r : ℝ) ≤ (q : ℝ) ^ k := hr.trans <| calc
        c * (M : ℝ) ^ s ≤ c * y ^ s := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hypos.le) hs0.le) hc.le
        _ = (q : ℝ) ^ k := by
            rw [hy, ← Real.rpow_mul hqc.le, inv_mul_cancel₀ hs0.ne', Real.rpow_one,
              mul_div_cancel₀ _ hc.ne']
      exact_mod_cast hle
    have hres : IsRestriction (mm M M M : Tensor K _ _ _) (tpow (n * k) T) :=
      (hrank.mono hrq).trans (isRestriction_unit_iff_le_subrank.2 (subrank_tpow_pow_le T n k))
    refine le_trans ?_ (logb_div_le_mmRate (Nat.mul_pos hn hk1) hM (IsDegen.of_isRestriction hres))
    -- `log₂ M ≥ log₂ (y / 2) = (k log₂ q - log₂ c) / s - 1`
    have e1 : Real.logb 2 (y / 2) ≤ Real.logb 2 M :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (half_le_floor hy1)
    have e2 : Real.logb 2 (y / 2) = s⁻¹ * (k * Real.logb 2 q - Real.logb 2 c) - 1 := by
      rw [Real.logb_div hypos.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two, hy,
        Real.logb_rpow_eq_mul_logb_of_pos hqc, Real.logb_div (pow_pos (by linarith) k).ne' hc.ne',
        Real.logb_pow]
    have e3 : (Real.logb 2 q / (n * s) - (Real.logb 2 c / s + 1) / n / k) * (n * k) =
        s⁻¹ * (k * Real.logb 2 q - Real.logb 2 c) - 1 := by
      field_simp
      ring
    rw [Nat.cast_mul, le_div_iff₀ (by positivity)]
    linarith
  refine le_of_tendsto ?_ hrate
  simpa only [sub_zero] using (tendsto_const_nhds (x := Real.logb 2 q / (n * s))).sub
    (tendsto_const_div_atTop_nhds_zero_nat ((Real.logb 2 c / s + 1) / n))

/-- `log₂ Q(T^{⊗ n}) / (n ω) ≤ r(T)` for every `n ≥ 1`, the limit `s → ω` of the bound above. -/
private theorem logb_subrank_div_mul_omega_le_mmRate (T : Tensor K X Y Z) {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (subrank (tpow n T)) / (n * omega K) ≤ mmRate T := by
  have hcont : Tendsto (fun s : ℝ => Real.logb 2 (subrank (tpow n T)) / (n * s))
      (𝓝[>] omega K) (𝓝 (Real.logb 2 (subrank (tpow n T)) / (n * omega K))) :=
    (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') omega_pos.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto hcont
    (eventually_nhdsWithin_of_forall fun _ hs => logb_subrank_div_mul_le_mmRate T hn hs)

/-- **Lower bound** ([Singh][Singh2026WRate], Proposition 3.1, without its hypothesis
`Q̃(T) > 1`): the rate is at least `log₂ Q̃(T) / ω`, over every field. -/
theorem logb_asymptoticSubrank_div_le_mmRate (T : Tensor K X Y Z) :
    Real.logb 2 (asymptoticSubrank T) / omega K ≤ mmRate T := by
  have hω := omega_pos (K := K)
  have hr := mmRate_nonneg T
  -- every root `Q(T^{⊗ n}) ^ (1 / n)` is at most `2 ^ (ω r(T))`
  have hQ : asymptoticSubrank T ≤ 2 ^ (omega K * mmRate T) := by
    refine asymptoticSubrank_le fun n hn => ?_
    have h := logb_subrank_div_mul_omega_le_mmRate T hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases (Nat.cast_nonneg (α := ℝ) (subrank (tpow n T))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (inv_ne_zero hn'.ne')]
      positivity
    · refine (Real.logb_le_iff_le_rpow one_lt_two (Real.rpow_pos_of_pos hpos _)).1 ?_
      rw [Real.logb_rpow_eq_mul_logb_of_pos hpos, inv_mul_le_iff₀ hn']
      rw [div_le_iff₀ (by positivity)] at h
      linarith
  rw [div_le_iff₀ hω]
  rcases (asymptoticSubrank_nonneg T).eq_or_lt with h0 | hpos
  · rw [← h0, Real.logb_zero]
    exact mul_nonneg hr hω.le
  · calc Real.logb 2 (asymptoticSubrank T) ≤ Real.logb 2 (2 ^ (omega K * mmRate T)) :=
          Real.logb_le_logb_of_le one_lt_two hpos hQ
      _ = mmRate T * omega K := by rw [Real.logb_rpow two_pos (by norm_num), mul_comm]

/-- **Unconditional lower bound**: with `omega K ≤ 9 / 4` (`omega_le_nine_quarters`), the rate is
at least `4 / 9 · log₂ Q̃(T)`. -/
theorem four_ninths_mul_logb_asymptoticSubrank_le_mmRate (T : Tensor K X Y Z) :
    4 / 9 * Real.logb 2 (asymptoticSubrank T) ≤ mmRate T := by
  rcases le_or_gt (Real.logb 2 (asymptoticSubrank T)) 0 with h | h
  · nlinarith [mmRate_nonneg T]
  · refine le_trans ?_ (logb_asymptoticSubrank_div_le_mmRate T)
    rw [le_div_iff₀ omega_pos]
    nlinarith [omega_le_nine_quarters K]

/-- The upper bound is attained by matrix multiplication ([Singh][Singh2026WRate], Remark 3.2):
`r(⟨M, M, M⟩) = log₂ M`. -/
theorem mmRate_mm (M : ℕ) : mmRate (mm M M M : Tensor K _ _ _) = Real.logb 2 M := by
  have hω := omega_pos (K := K)
  have hR : asymptoticRank (mm M M M : Tensor K _ _ _) = (M : ℝ) ^ omega K := by
    rcases lt_or_ge M 2 with hM | hM
    · refine le_antisymm ((asymptoticRank_le_rank _).trans ?_)
        (rpow_omega_le_asymptoticRank_mm K M)
      have h := rank_le_iff.mpr (rank_mm (R := K) M M M)
      interval_cases M
      · simpa [Real.zero_rpow hω.ne'] using h
      · simpa using h
    · exact asymptoticRank_mm K M hM
  refine le_antisymm ((mmRate_le _).trans_eq ?_) ?_
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [hR, Nat.cast_zero, Real.zero_rpow hω.ne', Real.logb_zero, zero_div]
    · rw [hR, Real.logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast hM), mul_div_cancel_left₀ _
        hω.ne']
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simpa using mmRate_nonneg (mm 0 0 0 : Tensor K _ _ _)
    · let e : (Fin 1 → Fin M × Fin M) ≃ Fin M × Fin M := Equiv.funUnique (Fin 1) _
      have h1 : reindex e e e (tpow 1 (mm M M M : Tensor K _ _ _)) = mm M M M := by
        funext x y z
        simp [e, tpow_apply]
      have h := isRestriction_reindex e e e (tpow 1 (mm M M M : Tensor K _ _ _))
      rw [h1] at h
      simpa using logb_div_le_mmRate one_pos hM (IsDegen.of_isRestriction h)

/-- **The `W`-tensor converts at rate at most `1 / ω`**: `wState K` is a degeneration of `unit 2`
(`isDegen_wState_unit_two`). With `two_le_omega` this gives `r(W) ≤ 1 / 2` unconditionally. -/
theorem mmRate_wState_le : mmRate (wState K) ≤ 1 / omega K := by
  simpa [Real.logb_self_eq_one one_lt_two] using
    mmRate_le_logb_of_isDegen_unit (isDegen_wState_unit_two K)

/-- **The upper half of [Singh][Singh2026WRate], Corollary 4.1**: if `9 / 4 ≤ omega K`, then
`r(W) ≤ 4 / 9`. The library proves `9 / 4 ≤ omega K` only under further hypotheses. -/
theorem mmRate_wState_le_four_ninths (hω : 9 / 4 ≤ omega K) : mmRate (wState K) ≤ 4 / 9 :=
  mmRate_wState_le.trans <| by
    rw [div_le_iff₀ omega_pos]
    linarith

end Cslib.Circuits.Arithmetic.MatrixMultiplication
