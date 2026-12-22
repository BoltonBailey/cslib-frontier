/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Subrank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Value
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.WState
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.AsymptoticRank
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization
import Mathlib.Algebra.Order.Floor.Semifield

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
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.logb_div_add_logb_div_le_mmRate`:
  if `⟨e⟩ ⊗ ⟨m, m, m⟩` is a degeneration of `T^{⊗ n}`, then `(log₂ e / ω + log₂ m) / n ≤ r(T)`,
  over every field.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.three_mul_div_le_mmRate_cycSym_of_leLogValue`:
  a lower bound `v` on `log₂ V_ρ(T)` in the sense of `Cslib.Tensor.LeLogValue` gives
  `3 v / ρ ≤ r(T ⊗ T^C ⊗ T^{C²})` for `ρ ≥ ω`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_le_mul_of_isRestriction_tpow`:
  `r(S) ≤ k r(T)` when `S` is a restriction of `T^{⊗ k}`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_mm`: `r(⟨M, M, M⟩) = log₂ M`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le_four_ninths`:
  `r(W) ≤ 1 / ω`, and `r(W) ≤ 4 / 9` when `9 / 4 ≤ ω`.

## References

* [D. P. Singh, *The rate of conversion of W-tensors into matrix multiplication*]
  [Singh2026WRate], Definition 2.1, Proposition 3.1, Remark 3.2 and Corollary 4.1
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], Definition 2.1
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

/-- If `⟨M, M, M⟩` has rank at most `e ^ k`, then `⟨M m^k, M m^k, M m^k⟩` is a restriction of
`(⟨e⟩ ⊗ ⟨m, m, m⟩)^{⊗ k}`, which is `⟨e ^ k⟩ ⊗ ⟨m ^ k, m ^ k, m ^ k⟩` up to reindexing. -/
private theorem isRestriction_mm_mul_pow_tpow {e m k M : ℕ}
    (hM : Rank (e ^ k) (mm M M M : Tensor K _ _ _)) :
    IsRestriction (mm (M * m ^ k) (M * m ^ k) (M * m ^ k) : Tensor K _ _ _)
      (tpow k (tprod (unit e) (mm m m m))) := by
  have h1 : IsRestriction (mm (M * m ^ k) (M * m ^ k) (M * m ^ k) : Tensor K _ _ _)
      (tprod (mm M M M) (mm (m ^ k) (m ^ k) (m ^ k))) :=
    (tprod_mm_mm (R := K) M M M (m ^ k) (m ^ k) (m ^ k)).symm ▸ isRestriction_of_reindex _ _ _ _
  refine h1.trans ((IsRestriction.tprod hM (IsRestriction.refl _)).trans ?_)
  rw [tpow_tprod]
  refine IsRestriction.reindex_source _ _ _ (IsRestriction.tprod ?_ (isRestriction_mm_pow_tpow m k))
  rw [unit_pow]
  exact isRestriction_reindex _ _ _ _

/-- For `s > 0` and rank bounds `c D ^ s` on `⟨D, D, D⟩` (as `exists_rank_mm_le_rpow` gives for
`s > ω`), every `E ≥ c` gives a side `M = ⌊(E / c) ^ {1 / s}⌋ ≥ 1` with `⟨M, M, M⟩` of rank at most
`E` and `log₂ M ≥ (log₂ E - log₂ c) / s - 1`. -/
private theorem exists_rank_mm_le_of_le {s c : ℝ} (hs0 : 0 < s) (hc : 0 < c)
    (hcost : ∀ D : ℕ, 1 ≤ D →
      ∃ r : ℕ, (r : ℝ) ≤ c * (D : ℝ) ^ s ∧ Rank r (mm D D D : Tensor K _ _ _))
    {E : ℕ} (hE : c ≤ E) :
    ∃ M : ℕ, 0 < M ∧ Rank E (mm M M M : Tensor K _ _ _) ∧
      s⁻¹ * (Real.logb 2 E - Real.logb 2 c) - 1 ≤ Real.logb 2 M := by
  have hE0 : (0 : ℝ) < E := hc.trans_le hE
  have hEc : 0 < (E : ℝ) / c := div_pos hE0 hc
  set y := ((E : ℝ) / c) ^ s⁻¹ with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow ((one_le_div hc).2 hE) (inv_nonneg.2 hs0.le)
  have hypos : 0 < y := zero_lt_one.trans_le hy1
  have hM : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr hy1
  obtain ⟨r, hr, hrank⟩ := hcost _ hM
  refine ⟨⌊y⌋₊, hM, hrank.mono ?_, ?_⟩
  · have hle : (r : ℝ) ≤ E := hr.trans <| calc
        c * (⌊y⌋₊ : ℝ) ^ s ≤ c * y ^ s := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hypos.le) hs0.le) hc.le
        _ = E := by
            rw [hy, ← Real.rpow_mul hEc.le, inv_mul_cancel₀ hs0.ne', Real.rpow_one,
              mul_div_cancel₀ _ hc.ne']
    exact_mod_cast hle
  · have e1 : Real.logb 2 (y / 2) ≤ Real.logb 2 ⌊y⌋₊ :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (Nat.div_two_lt_floor hy1).le
    have e2 : Real.logb 2 (y / 2) = s⁻¹ * (Real.logb 2 E - Real.logb 2 c) - 1 := by
      rw [Real.logb_div hypos.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two, hy,
        Real.logb_rpow_eq_mul_logb_of_pos hEc, Real.logb_div hE0.ne' hc.ne']
    linarith

/-- For `s > ω`, if `e ≥ 2` copies of `⟨m, m, m⟩` are a degeneration of `T^{⊗ n}`, then
`(log₂ e / s + log₂ m) / n ≤ r(T)`: matrix products of side about
`(e ^ k / c) ^ (1 / s) · m ^ k` are degenerations of `T^{⊗ n k}`. -/
private theorem logb_div_add_logb_div_le_mmRate_of_lt {T : Tensor K X Y Z} {n e m h : ℕ}
    (hn : 0 < n) (he : 2 ≤ e) (hm : 0 < m)
    (hT : IsDegen h (tprod (unit e) (mm m m m)) (tpow n T)) {s : ℝ} (hs : omega K < s) :
    (Real.logb 2 e / s + Real.logb 2 m) / n ≤ mmRate T := by
  obtain ⟨c, hc, hcost⟩ := exists_rank_mm_le_rpow K hs
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt c one_lt_two
  have hrate : ∀ᶠ k : ℕ in atTop,
      (Real.logb 2 e / s + Real.logb 2 m) / n - (Real.logb 2 c / s + 1) / n / k ≤ mmRate T := by
    filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hek : c ≤ ((e ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact hk₀.le.trans ((pow_le_pow_right₀ one_le_two (le_of_max_le_left hk)).trans
        (pow_le_pow_left₀ zero_le_two (by exact_mod_cast he) k))
    obtain ⟨M, hM, hrank, hlog⟩ := exists_rank_mm_le_of_le (omega_pos.trans hs) hc hcost hek
    obtain ⟨e₁, e₂, e₃, hpow⟩ := exists_reindex_tpow_mul k n T
    refine le_trans ?_ (logb_div_le_mmRate (Nat.mul_pos hk1 hn) (Nat.mul_pos hM (pow_pos hm k))
      (((isRestriction_mm_mul_pow_tpow hrank).trans_isDegen (hT.tpow k)).trans_isRestriction
        (hpow ▸ isRestriction_reindex _ _ _ _)))
    -- `log₂ (M m ^ k) ≥ (k log₂ e - log₂ c) / s - 1 + k log₂ m`
    rw [Nat.cast_pow, Real.logb_pow] at hlog
    have e3 : Real.logb 2 ((M * m ^ k : ℕ) : ℝ) = Real.logb 2 M + k * Real.logb 2 m := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow]
    have e4 : ((Real.logb 2 e / s + Real.logb 2 m) / n - (Real.logb 2 c / s + 1) / n / k) *
        (k * n) = s⁻¹ * (k * Real.logb 2 e - Real.logb 2 c) - 1 + k * Real.logb 2 m := by
      field_simp
      ring
    rw [e3, Nat.cast_mul, le_div_iff₀ (by positivity)]
    linarith
  refine le_of_tendsto ?_ hrate
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (Real.logb 2 e / s + Real.logb 2 m) / n)).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((Real.logb 2 c / s + 1) / n))

/-- **Rate from copies of a matrix product**: if `e ≥ 1` copies of `⟨m, m, m⟩` are a
degeneration of `T^{⊗ n}`, then `(log₂ e / ω + log₂ m) / n ≤ r(T)`, over every field. Since
`⟨e⟩ ⊗ ⟨m, m, m⟩` asymptotically degenerates to `⟨e ^ {1 / ω} m⟩` (the limit `s → ω` of rank
decompositions of `⟨M, M, M⟩` with `c M ^ s` terms), `T^{⊗ n}` converts at the rate of a matrix
product of side `e ^ {1 / ω} m`. -/
theorem logb_div_add_logb_div_le_mmRate {T : Tensor K X Y Z} {n e m h : ℕ} (hn : 0 < n)
    (he : 0 < e) (hm : 0 < m) (hT : IsDegen h (tprod (unit e) (mm m m m)) (tpow n T)) :
    (Real.logb 2 e / omega K + Real.logb 2 m) / n ≤ mmRate T := by
  rcases Nat.lt_or_ge e 2 with he1 | he2
  · obtain rfl : e = 1 := by omega
    simpa using logb_div_le_mmRate hn hm
      ((isRestriction_tprod_unit_one _).trans_isDegen hT)
  have hcont : Tendsto (fun s : ℝ => (Real.logb 2 e / s + Real.logb 2 m) / n)
      (𝓝[>] omega K) (𝓝 ((Real.logb 2 e / omega K + Real.logb 2 m) / n)) :=
    (((continuousAt_const.div continuousAt_id omega_pos.ne').add continuousAt_const).div_const
      _).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun _ hs =>
    logb_div_add_logb_div_le_mmRate_of_lt hn he2 hm hT hs)

/-- The rate from copies of a matrix product with any `ρ ≥ ω` in place of `ω`:
`(log₂ e / ρ + log₂ m) / n ≤ r(T)`. -/
private theorem logb_div_add_logb_div_le_mmRate_of_omega_le {T : Tensor K X Y Z} {n e m h : ℕ}
    (hn : 0 < n) (he : 0 < e) (hm : 0 < m)
    (hT : IsDegen h (tprod (unit e) (mm m m m)) (tpow n T)) {ρ : ℝ} (hρ : omega K ≤ ρ) :
    (Real.logb 2 e / ρ + Real.logb 2 m) / n ≤ mmRate T := by
  refine le_trans ?_ (logb_div_add_logb_div_le_mmRate hn he hm hT)
  have hle : 0 ≤ Real.logb 2 e := Real.logb_nonneg one_lt_two (by exact_mod_cast he)
  exact div_le_div_of_nonneg_right (add_le_add_left
    (div_le_div_of_nonneg_left hle omega_pos hρ) _) (Nat.cast_nonneg _)

/-- **Rate from the value**: if `v ≤ log₂ V_ρ(T)` (`Cslib.Tensor.LeLogValue`) and `ω ≤ ρ`, then
the cyclic symmetrization `T ⊗ T^C ⊗ T^{C²}` converts at rate at least `3 v / ρ`. This is the
conversion in [Singh][Singh2026WRate], proof of Theorem 5.2 (`main.tex`, lines 347–353): `E`
copies of `⟨M, M, M⟩` that are a degeneration of a power of the symmetrization, with
`log₂ E + ρ log₂ M ≥ 3 N v`, give `⟨E⟩ ⊗ ⟨M, M, M⟩ ≳ ⟨L, L, L⟩` with `log₂ L ≥ 3 N v / ρ`, for
`L = ⌊E^{1/ρ}⌋ M` (the paper writes `K` for this number of copies). Here the witnesses
`e · ⟨m, m, m⟩` of the value are converted by `logb_div_add_logb_div_le_mmRate` (with `ρ ≥ ω` in
place of `ω`) instead of the rounding `⌊E^{1/ρ}⌋`. -/
theorem three_mul_div_le_mmRate_cycSym_of_leLogValue {T : Tensor K X Y Z} {ρ v : ℝ}
    (hv : LeLogValue ρ T v) (hρ : omega K ≤ ρ) : 3 * v / ρ ≤ mmRate (cycSym T) := by
  have hρ0 : 0 < ρ := omega_pos.trans_le hρ
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨N, e, m, h, hN, he, hm, hdeg, hval⟩ := hv (δ * ρ / 3) (by positivity)
  have hrate := logb_div_add_logb_div_le_mmRate_of_omega_le hN he hm hdeg hρ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : 3 * v / ρ - δ = 3 * N * (v - δ * ρ / 3) / ρ / N := by
    field_simp
  have hle : 3 * N * (v - δ * ρ / 3) / ρ / N ≤ (Real.logb 2 e / ρ + Real.logb 2 m) / N := by
    refine div_le_div_of_nonneg_right ?_ hN'.le
    rw [div_add' _ _ _ hρ0.ne', div_le_div_iff_of_pos_right hρ0]
    linarith
  linarith

/-- The rate of a restriction of `T^{⊗ k}` is at most `k` times the rate of `T`. -/
theorem mmRate_le_mul_of_isRestriction_tpow {X' Y' Z' : Type*} [Fintype X'] [Fintype Y']
    [Fintype Z'] {S : Tensor K X' Y' Z'} {T : Tensor K X Y Z} {k : ℕ} (hk : 0 < k)
    (hS : IsRestriction S (tpow k T)) : mmRate S ≤ k * mmRate T := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine Real.sSup_le (fun _ ⟨n, N, h, hn, hN, hdeg, hx⟩ => hx ▸ ?_)
    (mul_nonneg hk'.le (mmRate_nonneg T))
  obtain ⟨e₁, e₂, e₃, hpow⟩ := exists_reindex_tpow_mul n k T
  have hres : IsRestriction (tpow n S) (tpow (n * k) T) :=
    (hS.tpow n).trans (hpow ▸ isRestriction_reindex _ _ _ _)
  have h := logb_div_le_mmRate (Nat.mul_pos hn hk) hN (hdeg.trans_isRestriction hres)
  rw [Nat.cast_mul, ← div_div, div_le_iff₀ hk'] at h
  linarith

/-- `log₂ Q(T^{⊗ n}) / (n ω) ≤ r(T)` for every `n ≥ 1`: `unit Q(T^{⊗ n})` is a restriction of
`T^{⊗ n}`. -/
private theorem logb_subrank_div_mul_omega_le_mmRate (T : Tensor K X Y Z) {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (subrank (tpow n T)) / (n * omega K) ≤ mmRate T := by
  rcases Nat.eq_zero_or_pos (subrank (tpow n T)) with h0 | hq
  · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]
    exact mmRate_nonneg T
  have hmm : IsRestriction (tprod (unit (subrank (tpow n T))) (mm 1 1 1) : Tensor K _ _ _)
      (tpow n T) := by
    rw [mm_one_one_one]
    refine ((IsRestriction.refl _).tprod (isRestriction_reindex _ _ _ _)).trans ?_
    rw [tprod_unit_unit]
    exact (isRestriction_reindex _ _ _ _).trans ((isRestriction_unit_of_le (by rw [mul_one])).trans
      (isRestriction_unit_subrank _))
  have h := logb_div_add_logb_div_le_mmRate hn hq one_pos (IsDegen.of_isRestriction hmm)
  rw [Nat.cast_one, Real.logb_one, add_zero, div_div, mul_comm (omega K)] at h
  exact h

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
