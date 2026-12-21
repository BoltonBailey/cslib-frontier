/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.ComplexDiscrepancy
public import CslibFrontier.Computability.Communication.ViewProtocol.WeaklyUnbounded
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact weakly unbounded-error NOF complexity of the generalized inner product

For a `k`-party Boolean function `f : (∀ i, X i) → Bool`, `NOF.PublicCoin.ppComplexityFun f : ℝ≥0∞`
specializes `ViewProtocol.PublicCoin.ppComplexityFun` to `NOF.view`: it is
`⨅ { c + log₂ (1 / (2 γ)) }` over public-coin NOF protocols of depth at most `c` computing `f`
with worst-case error at most `1 / 2 - γ` (`0 < γ ≤ 1 / 2`), taking value `⊤` when no such protocol
exists. Pairing `NOF.discrepancy_gip_le_cos_pow` with
`NOF.PublicCoin.Solves.two_mul_le_two_pow_mul_discrepancy` [BabaiNisanSzegedy1992; Jukna2012] gives
`m * log₂ (1 / cos (π / 2 ^ k)) ≤ PP_k^{NOF}(GIP_{k,m})` for all `k ≥ 2` and `m : ℕ`. Conversely,
expanding `Re (∏ i, exp (i * Φ_i))` over even-sized subsets yields an explicit depth-`k`
simultaneous public-coin protocol `NOF.PublicCoin.simultaneousGipProtocol` with error at most
`1 / 2 - γ` where `γ = 2 ^ (-k) * cos (π / 2 ^ k) ^ m` (correlation
`2 * γ = 2 ^ (-(k - 1)) * cos (π / 2 ^ k) ^ m`), pinning `PP_k^{NOF}(GIP_{k,m})` within `2 k - 1`
bits of `m * log₂ (1 / cos (π / 2 ^ k))`.

## Main definitions

* `Cslib.Communication.NOF.PublicCoin.ppComplexityFun`: weakly unbounded-error NOF complexity.
* `Cslib.Communication.NOF.PublicCoin.simultaneousGipProtocol`: explicit simultaneous
  public-coin NOF protocol for `NOF.gip`.

## Main results

* `Cslib.Communication.NOF.PublicCoin.Solves.two_mul_le_two_pow_mul_cos_pow_gip`,
  `Cslib.Communication.NOF.PublicCoin.two_mul_le_two_pow_mul_cos_pow_of_ecomplexityFun_gip_le`,
  `Cslib.Communication.NOF.Protocol.mul_logb_sec_le_of_ecomplexityFun_gip_le`: sharp
  `cos (π / 2 ^ k) ^ m` public-coin and deterministic lower bounds for `NOF.gip`.
* `Cslib.Communication.NOF.PublicCoin.simultaneousGipProtocol_support_sendEach`,
  `Cslib.Communication.NOF.PublicCoin.simultaneousGipProtocol_isSimultaneous`,
  `Cslib.Communication.NOF.PublicCoin.simultaneousGipProtocol_depth_le`,
  `Cslib.Communication.NOF.PublicCoin.simultaneousGipProtocol_solves`,
  `Cslib.Communication.NOF.PublicCoin.exists_simultaneous_gip_protocol`,
  `Cslib.Communication.NOF.PublicCoin.mul_logb_sec_le_ppComplexityFun_gip`,
  `Cslib.Communication.NOF.PublicCoin.ppComplexityFun_gip_le`,
  `Cslib.Communication.NOF.PublicCoin.ppComplexityFun_gip_sandwich`: constructive simultaneous
  protocol and two-sided `PP_k^{NOF}(GIP_{k,m})` sandwich.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability Complex
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators ENNReal

/-! ### Weakly unbounded-error public-coin NOF complexity -/

/-- Weakly unbounded-error `k`-party public-coin NOF complexity of a Boolean function `f` in
`ℝ≥0∞`: specialization of `ViewProtocol.PublicCoin.ppComplexityFun` to `NOF.view`, giving
`PP_k^{NOF}(f) = ⨅ { c + log₂ (1 / (2 γ)) }` over public-coin NOF protocols of depth at most `c`
solving `f` on all inputs with error at most `1 / 2 - γ` (`0 < γ ≤ 1 / 2`), returning `⊤` when
no such protocol exists (e.g. non-constant `1`-party functions). -/
noncomputable abbrev PublicCoin.ppComplexityFun
    {ι : Type*} {X : ι → Type*} (f : (∀ i, X i) → Bool) : ℝ≥0∞ :=
  ViewProtocol.PublicCoin.ppComplexityFun view f

/-! ### Sharp `cos (π / 2 ^ k) ^ m` lower bounds for `NOF.gip` -/

/-- **Sharp complex-discrepancy advantage bound for `NOF.gip`**: any public-coin NOF protocol of
depth at most `c` solving `gip` on `k ≥ 2` players with error at most `1 / 2 - γ` satisfies
`2 * γ ≤ 2 ^ c * cos (π / 2 ^ k) ^ m`. -/
theorem PublicCoin.Solves.two_mul_le_two_pow_mul_cos_pow_gip {k m c : ℕ} (hk : 2 ≤ k)
    {μ : PublicCoin (fun _ : Fin k => BitString m) Bool} {γ : ℝ}
    (hμ : μ.Solves (1 / 2 - γ) (fun x b => gip x = b) Set.univ) (hc : μ.depth ≤ c) :
    2 * γ ≤ 2 ^ c * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m :=
  (hμ.two_mul_le_two_pow_mul_discrepancy hc (PMF.uniformOfFintype _)).trans
    (mul_le_mul_of_nonneg_left (discrepancy_gip_le_cos_pow hk m) (by positivity))

/-- Same sharp bound stated in terms of `PublicCoin.ecomplexityFun`. -/
theorem PublicCoin.two_mul_le_two_pow_mul_cos_pow_of_ecomplexityFun_gip_le {k m c : ℕ}
    (hk : 2 ≤ k) {γ : ℝ}
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) (gip : (Fin k → BitString m) → Bool) ≤ c) :
    2 * γ ≤ 2 ^ c * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m := by
  obtain ⟨μ, hμ, hc⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp h
  exact PublicCoin.Solves.two_mul_le_two_pow_mul_cos_pow_gip hk hμ hc

/-- Logarithmic `PP_k^{NOF}` lower bound for any individual public-coin protocol solving `NOF.gip`:
`m * log₂ (1 / cos (π / 2 ^ k)) ≤ c + log₂ (1 / (2 γ))`. -/
theorem PublicCoin.mul_logb_sec_le_add_of_solves_gip {k m c : ℕ} (hk : 2 ≤ k)
    {μ : PublicCoin (fun _ : Fin k => BitString m) Bool} {γ : ℝ} (hγ : 0 < γ)
    (hμ : μ.Solves (1 / 2 - γ) (fun x b => gip x = b) Set.univ) (hc : μ.depth ≤ c) :
    (m : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / (2 : ℝ) ^ k)) ≤
      (c : ℝ) + Real.logb 2 (1 / (2 * γ)) := by
  have hcos : 0 < Real.cos (Real.pi / (2 : ℝ) ^ k) := cos_pi_div_two_pow_pos hk
  have hratio : (1 / Real.cos (Real.pi / (2 : ℝ) ^ k)) ^ m ≤ (2 : ℝ) ^ c * (1 / (2 * γ)) := by
    rw [one_div_pow, div_le_iff₀ (pow_pos hcos m)]
    have h1 := mul_le_mul_of_nonneg_right (hμ.two_mul_le_two_pow_mul_cos_pow_gip hk hc)
      (by positivity : (0 : ℝ) ≤ 1 / (2 * γ))
    calc (1 : ℝ) = (2 * γ) * (1 / (2 * γ)) := (mul_one_div_cancel (by positivity)).symm
      _ ≤ (2 ^ c * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m) * (1 / (2 * γ)) := h1
      _ = 2 ^ c * (1 / (2 * γ)) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m := by ring
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hratio
  rwa [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog

/-- Deterministic communication lower bound for `NOF.gip` from complex discrepancy:
`m * log₂ (1 / cos (π / 2 ^ k)) ≤ c`. -/
theorem Protocol.mul_logb_sec_le_of_ecomplexityFun_gip_le {k m c : ℕ} (hk : 2 ≤ k)
    (h : Protocol.ecomplexityFun (gip : (Fin k → BitString m) → Bool) ≤ c) :
    (m : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / (2 : ℝ) ^ k)) ≤ c := by
  have hpub : PublicCoin.ecomplexityFun (1 / 2 - 1 / 2)
      (gip : (Fin k → BitString m) → Bool) ≤ c := by
    rw [sub_self]
    exact (ViewProtocol.PublicCoin.ecomplexity_le_protocol le_rfl).trans h
  obtain ⟨μ, hμ, hc⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp hpub
  have hle := PublicCoin.mul_logb_sec_le_add_of_solves_gip hk (by norm_num : (0 : ℝ) < 1 / 2) hμ hc
  have hlog1 : Real.logb 2 (1 / (2 * (1 / 2 : ℝ))) = 0 := by norm_num
  linarith

/-! ### Constructive simultaneous public-coin protocol achieving the matching upper bound -/

section SimultaneousUpperBound

private noncomputable def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (ENNReal.ofReal p) (ENNReal.ofReal (1 - p))) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      ← ENNReal.ofReal_add hp0 (by linarith)]
    simp)

private theorem sum_boolPMF_signVal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, (boolPMF p hp0 hp1 b).toReal * signVal b = 1 - 2 * p := by
  rw [Fintype.sum_bool]
  simp only [boolPMF, PMF.ofFintype_apply, Bool.cond_true, Bool.cond_false,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
    signVal_true, signVal_false]
  ring

private abbrev EvenSubset (k : ℕ) : Type := {S : Finset (Fin k) // Even S.card}

private instance (k : ℕ) : Nonempty (EvenSubset k) := ⟨⟨∅, by simp⟩⟩

private theorem card_evenSubset {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (EvenSubset k) = 2 ^ (k - 1) := by
  let e : EvenSubset k ≃ {x : BitString k // parity k x = false} :=
    { toFun := fun S => ⟨fun i => decide (i ∈ S.val), by
        have h := S.prop
        rw [Nat.even_iff] at h
        simp [parity, parityOn, h]⟩
      invFun := fun x => ⟨Finset.univ.filter fun i : Fin k => x.val i = true, by
        have h := x.prop
        rw [Nat.even_iff]
        simpa [parity, parityOn] using h⟩
      left_inv := fun ⟨S, _⟩ => Subtype.ext (Finset.ext fun i => by simp)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (funext fun i => by simp) }
  rw [Fintype.card_congr e, Fintype.card_subtype, card_filter_parity_eq_false hk]

private theorem re_exp_sum_eq_sum_evenSubset (k : ℕ) (Φ : Fin k → ℝ) :
    (Complex.exp (Complex.I * ∑ i : Fin k, (Φ i : ℂ))).re =
      ∑ S : EvenSubset k, (-1 : ℝ) ^ (S.val.card / 2) *
        ∏ i : Fin k, if i ∈ S.val then Real.sin (Φ i) else Real.cos (Φ i) := by
  have hprod : Complex.exp (Complex.I * ∑ i : Fin k, (Φ i : ℂ)) =
      ∏ i : Fin k, (Complex.I * (Real.sin (Φ i) : ℂ) + (Real.cos (Φ i) : ℂ)) := by
    rw [Finset.mul_sum, Complex.exp_sum]
    exact prod_congr rfl fun i _ => by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
  rw [hprod, Fintype.prod_add, Complex.re_sum]
  have hterm : ∀ S : Finset (Fin k),
      ((∏ i ∈ S, (Complex.I * (Real.sin (Φ i) : ℂ))) * ∏ i ∈ Sᶜ, (Real.cos (Φ i) : ℂ)).re =
        if Even S.card then
          (-1 : ℝ) ^ (S.card / 2) *
            ∏ i : Fin k, if i ∈ S then Real.sin (Φ i) else Real.cos (Φ i)
        else 0 := fun S => by
    have hsplit : (∏ i ∈ S, (Complex.I * (Real.sin (Φ i) : ℂ))) *
        ∏ i ∈ Sᶜ, (Real.cos (Φ i) : ℂ) = Complex.I ^ S.card *
          ((∏ i : Fin k, if i ∈ S then Real.sin (Φ i) else Real.cos (Φ i) : ℝ) : ℂ) := by
      rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← Complex.ofReal_prod,
        ← Complex.ofReal_prod, ← Complex.ofReal_mul]
      congr 2
      rw [← Finset.prod_mul_prod_compl S
        (fun i => if i ∈ S then Real.sin (Φ i) else Real.cos (Φ i))]
      exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by rw [ite_eq_left hi])
        (prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_compl.mp hi)])
    rw [hsplit, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases he : Even S.card
    · rw [ite_eq_left he]
      rcases he with ⟨r, hr⟩
      rw [show S.card / 2 = r by omega,
        show Complex.I ^ S.card = (((-1 : ℝ) ^ r : ℝ) : ℂ) by
          rw [hr, ← two_mul, pow_mul, Complex.I_sq]
          simp, Complex.ofReal_re]
    · rw [ite_eq_right he]
      rcases Nat.not_even_iff_odd.mp he with ⟨r, hr⟩
      rw [show (Complex.I ^ S.card).re = 0 by
        rw [show Complex.I ^ S.card = (((-1 : ℝ) ^ r : ℝ) : ℂ) * Complex.I by
          rw [hr, pow_succ, pow_mul, Complex.I_sq]
          simp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_nbij (fun S : EvenSubset k => S.val)
    (fun S _ => mem_filter.mpr ⟨mem_univ _, S.property⟩) (fun _ _ _ _ h => Subtype.ext h)
    (fun S hS => ⟨⟨S, (mem_filter.mp hS).2⟩, mem_univ _, rfl⟩) fun _ _ => rfl

private noncomputable def gipPhase (k m : ℕ) (r : BitString m) (i : Fin k)
    (v : View (fun _ : Fin k => BitString m) i) : ℝ :=
  Real.pi * ∑ t : Fin m, signVal (r t) * telescopingShare k i (fun j => v j t)

private noncomputable def gipBias (k m : ℕ) (r : BitString m) (S : EvenSubset k) (i : Fin k)
    (v : View (fun _ : Fin k => BitString m) i) : ℝ :=
  if i ∈ S.val then Real.sin (gipPhase k m r i v) else Real.cos (gipPhase k m r i v)

private theorem abs_gipBias_le_one (k m : ℕ) (r : BitString m) (S : EvenSubset k) (i : Fin k)
    (v : View (fun _ : Fin k => BitString m) i) :
    |gipBias k m r S i v| ≤ 1 := by
  dsimp only [gipBias]
  split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

private noncomputable def gipPlayerPMF (k m : ℕ) (r : BitString m) (S : EvenSubset k)
    (i : Fin k) : PMF (View (fun _ : Fin k => BitString m) i → Bool) :=
  PMF.pi fun v => boolPMF ((1 - gipBias k m r S i v) / 2)
    (by linarith [(abs_le.mp (abs_gipBias_le_one k m r S i v)).2])
    (by linarith [(abs_le.mp (abs_gipBias_le_one k m r S i v)).1])

private noncomputable def gipBitsPMF (k m : ℕ) (r : BitString m) (S : EvenSubset k) :
    PMF (∀ i : Fin k, View (fun _ : Fin k => BitString m) i → Bool) :=
  PMF.pi fun i => gipPlayerPMF k m r S i

private def gipSimProto (k m : ℕ) (S : EvenSubset k)
    (b : ∀ i : Fin k, View (fun _ : Fin k => BitString m) i → Bool) :
    Protocol (fun _ : Fin k => BitString m) Bool :=
  ViewProtocol.sendEach k id b fun bits =>
    ViewProtocol.output (decide (Odd (S.val.card / 2)) ^^ ∑ i : Fin k, bits i)

private theorem signVal_gipSimProto_run (k m : ℕ) (S : EvenSubset k)
    (b : ∀ i : Fin k, View (fun _ : Fin k => BitString m) i → Bool)
    (x : Fin k → BitString m) :
    signVal ((gipSimProto k m S b).run x) =
      (-1 : ℝ) ^ (S.val.card / 2) * ∏ i : Fin k, signVal (b i (view i x)) := by
  simp only [gipSimProto, ViewProtocol.run_sendEach, id_eq, ViewProtocol.run_output, signVal_xor,
    signVal_sum]
  congr 1
  by_cases ho : Odd (S.val.card / 2)
  · rw [decide_eq_true ho, signVal_true, ho.neg_one_pow]
  · rw [decide_eq_false ho, signVal_false, (Nat.not_odd_iff_even.mp ho).neg_one_pow]

/-- Conditional bias of the simultaneous protocol for a fixed shared random string `r` and subset
`S : EvenSubset k`. -/
private theorem gipSimProto_step_bias (k m : ℕ) (r : BitString m) (S : EvenSubset k)
    (x : Fin k → BitString m) :
    1 - 2 * (((gipBitsPMF k m r S).map (gipSimProto k m S)).toOuterMeasure
        {q : Protocol (fun _ : Fin k => BitString m) Bool | ¬ gip x = q.run x}).toReal =
      signVal (gip x) * (-1 : ℝ) ^ (S.val.card / 2) *
        ∏ i : Fin k, gipBias k m r S i (view i x) := by
  classical
  rw [show (((gipBitsPMF k m r S).map (gipSimProto k m S)).toOuterMeasure
        {q : Protocol (fun _ : Fin k => BitString m) Bool | ¬ gip x = q.run x}).toReal =
      ∑ b, (gipBitsPMF k m r S b).toReal *
        if gip x = (gipSimProto k m S b).run x then (0 : ℝ) else 1 by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum fun b _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ b)
        (Set.indicator_le_self' (fun _ _ => zero_le) b)]
    exact sum_congr rfl fun b _ => by
      by_cases h : gip x = (gipSimProto k m S b).run x <;> simp [Set.indicator, h]]
  conv_lhs =>
    arg 1
    rw [← PMF.sum_toReal (gipBitsPMF k m r S)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
    sum_congr rfl fun b _ => (show (gipBitsPMF k m r S b).toReal -
        2 * ((gipBitsPMF k m r S b).toReal *
          (if gip x = (gipSimProto k m S b).run x then (0 : ℝ) else 1)) =
        (gipBitsPMF k m r S b).toReal *
          (signVal (gip x) * signVal ((gipSimProto k m S b).run x)) by
      cases gip x <;> cases (gipSimProto k m S b).run x <;> simp <;> ring).trans
        (by rw [signVal_gipSimProto_run]),
    show (∑ b, (gipBitsPMF k m r S b).toReal *
        (signVal (gip x) * ((-1 : ℝ) ^ (S.val.card / 2) * ∏ i, signVal (b i (view i x))))) =
      signVal (gip x) * (-1 : ℝ) ^ (S.val.card / 2) *
        ∑ b, (gipBitsPMF k m r S b).toReal * ∏ i, signVal (b i (view i x)) by
      sum_ring]
  congr 1
  rw [show ∑ b, (gipBitsPMF k m r S b).toReal * ∏ i : Fin k, signVal (b i (view i x)) =
      ∏ i : Fin k, ∑ f : View (fun _ : Fin k => BitString m) i → Bool,
        (gipPlayerPMF k m r S i f).toReal * signVal (f (view i x)) by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [gipBitsPMF, PMF.pi_apply, ENNReal.toReal_prod]]
  refine prod_congr rfl fun i _ => ?_
  dsimp only [gipPlayerPMF]
  rw [PMF.sum_pi_mul_eval (fun v => boolPMF ((1 - gipBias k m r S i v) / 2) _ _) (view i x) signVal,
    sum_boolPMF_signVal]
  ring

/-- Telescoping exponential identity summing `gipPhase` across all `k` players. -/
private theorem exp_I_sum_gipPhase (k m : ℕ) (r : BitString m) (x : Fin k → BitString m) :
    Complex.exp (Complex.I * ∑ i : Fin k, (gipPhase k m r i (view i x) : ℂ)) =
      (signVal (gip x) : ℂ) * ∏ t : Fin m, Complex.exp (Complex.I *
        ((-(Real.pi / (2 : ℝ) ^ k) * signVal (r t) *
          paritySign k (fun j => x j t) : ℝ) : ℂ)) := by
  rw [show Complex.exp (Complex.I * ∑ i : Fin k, (gipPhase k m r i (view i x) : ℂ)) =
      ∏ t : Fin m, ∏ i : Fin k, Complex.exp (Complex.I *
        (((Real.pi * signVal (r t)) *
          telescopingShare k i (view i fun j => x j t) : ℝ) : ℂ)) by
    dsimp only [gipPhase]
    rw [Finset.mul_sum, Complex.exp_sum, Finset.prod_comm]
    refine prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_sum]
    congr 1
    simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    exact sum_congr rfl fun t _ => by
      have harg : (fun j : {j : Fin k // j ≠ i} => view i x j t) =
          view i (fun j => x j t) := rfl
      rw [harg]
      push_cast
      ring]
  simp_rw [prod_exp_I_telescopingShare, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun t _ => by
    congr 1
    push_cast
    ring)
  rw [← phaseProductTensor_pi_eq_signVal_gip]
  unfold phaseProductTensor
  refine prod_congr rfl fun t _ => ?_
  cases r t
  · simp [signVal_false]
  · rw [← bitVal_prod]
    cases (∏ j : Fin k, x j t)
    · simp [bitVal_false]
    · simp only [signVal_true, mul_neg, mul_one, bitVal_true, Complex.ofReal_neg, mul_neg,
        Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Averaging `Re (exp (i * ∑ i, gipPhase ...))` over `r : BitString m` yields
`signVal (gip x) * cos (π / 2 ^ k) ^ m`. -/
private theorem expect_re_exp_I_sum_gipPhase (k m : ℕ) (x : Fin k → BitString m) :
    𝔼 r : BitString m,
        (Complex.exp (Complex.I * ∑ i : Fin k, (gipPhase k m r i (view i x) : ℂ))).re =
      signVal (gip x) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m := by
  have havg_c :
      𝔼 r : BitString m,
          Complex.exp (Complex.I * ∑ i : Fin k, (gipPhase k m r i (view i x) : ℂ)) =
        ((signVal (gip x) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m : ℝ) : ℂ) := by
    simp_rw [exp_I_sum_gipPhase]
    rw [← Finset.mul_expect,
      ← prod_expect (fun (t : Fin m) (b : Bool) =>
        Complex.exp (Complex.I * ((-(Real.pi / (2 : ℝ) ^ k) * signVal b *
          paritySign k (fun j => x j t) : ℝ) : ℂ))),
      Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
    have hcoord : ∀ t : Fin m,
        𝔼 b : Bool, Complex.exp (Complex.I * ((-(Real.pi / (2 : ℝ) ^ k) * signVal b *
            paritySign k (fun j => x j t) : ℝ) : ℂ)) =
          (Real.cos (Real.pi / (2 : ℝ) ^ k) : ℂ) := fun t => by
      rw [Fintype.expect_bool, Complex.ofReal_cos, Complex.cos]
      rcases paritySign_mem k (fun j => x j t) with h | h <;> rw [h] <;>
        simp only [signVal_false, signVal_true, mul_one, mul_neg, neg_neg] <;>
        push_cast <;> congr 1
      · rw [add_comm]
        congr 1 <;> congr 1 <;> ring
      · congr 1 <;> congr 1 <;> ring
    simp_rw [hcoord, prod_const, card_univ, Fintype.card_fin]
  rw [← Complex.re_expect, havg_c, Complex.ofReal_re]

/-- **Constructive simultaneous public-coin NOF protocol for `NOF.gip`**: for every `k, m : ℕ`,
conditioned on a uniformly random shared seed `(r, S)`, each of the `k` parties draws one
broadcast bit independently from its biased Bernoulli distribution (`gipBitsPMF`) and sends it
simultaneously (`ViewProtocol.sendEach k id`), after which the referee outputs a parity-adjusted XOR
of those `k` bits. -/
noncomputable def PublicCoin.simultaneousGipProtocol (k m : ℕ) :
    PublicCoin (fun _ : Fin k => BitString m) Bool :=
  (PMF.uniformOfFintype (BitString m × EvenSubset k)).bind fun p =>
    (gipBitsPMF k m p.1 p.2).map (gipSimProto k m p.2)

/-- Every deterministic protocol in the support of `PublicCoin.simultaneousGipProtocol k m`
executes the non-adaptive `ViewProtocol.sendEach k id` schedule, broadcasting `1` bit per player
in parallel. -/
theorem PublicCoin.simultaneousGipProtocol_support_sendEach (k m : ℕ)
    {q : Protocol (fun _ : Fin k => BitString m) Bool}
    (hq : q ∈ (PublicCoin.simultaneousGipProtocol k m).support) :
    ∃ (b : ∀ i : Fin k, View (fun _ : Fin k => BitString m) i → Bool) (c : Bool),
      q = ViewProtocol.sendEach k id b
        fun bits => ViewProtocol.output (c ^^ ∑ i : Fin k, bits i) := by
  obtain ⟨p, _, hqp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hqp
  exact ⟨b, decide (Odd (p.2.val.card / 2)), rfl⟩

/-- `PublicCoin.simultaneousGipProtocol k m` is a simultaneous public-coin protocol. -/
theorem PublicCoin.simultaneousGipProtocol_isSimultaneous (k m : ℕ) :
    (PublicCoin.simultaneousGipProtocol k m).IsSimultaneous := fun _ hq => by
  obtain ⟨b, c, rfl⟩ := PublicCoin.simultaneousGipProtocol_support_sendEach k m hq
  exact ViewProtocol.isSimultaneous_sendEach_output k id b fun bits => c ^^ ∑ i : Fin k, bits i

/-- `PublicCoin.simultaneousGipProtocol k m` has communication depth at most `k`. -/
theorem PublicCoin.simultaneousGipProtocol_depth_le (k m : ℕ) :
    (PublicCoin.simultaneousGipProtocol k m).depth ≤ k := by
  refine ViewProtocol.PublicCoin.depth_le_iff.mpr fun q hq => ?_
  obtain ⟨b, c, rfl⟩ := PublicCoin.simultaneousGipProtocol_support_sendEach k m hq
  exact_mod_cast (ViewProtocol.depth_sendEach_le (d := 0) fun _ => by simp).trans (by omega)

/-- For every `k ≥ 2` and `m : ℕ`, `PublicCoin.simultaneousGipProtocol k m` solves `NOF.gip` on all
inputs with error at most `1 / 2 - (1 / 2 ^ k) * cos (π / 2 ^ k) ^ m`. -/
theorem PublicCoin.simultaneousGipProtocol_solves {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (PublicCoin.simultaneousGipProtocol k m).Solves
      (1 / 2 - (1 / (2 : ℝ) ^ k) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m)
      (fun x b => gip x = b) Set.univ := by
  let X := fun _ : Fin k => BitString m
  refine ViewProtocol.PublicCoin.solves_iff.mpr fun x _ => ?_
  let μ := PublicCoin.simultaneousGipProtocol k m
  have htotal : 1 - 2 * μ.errorProb view (fun x b => gip x = b) x =
      (1 / (2 : ℝ) ^ (k - 1)) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m := by
    rw [ViewProtocol.PublicCoin.errorProb_eq]
    change 1 - 2 * (μ.toOuterMeasure {q : Protocol X Bool | ¬ gip x = q.run x}).toReal = _
    dsimp only [μ, PublicCoin.simultaneousGipProtocol]
    rw [PMF.toOuterMeasure_bind_toReal]
    conv_lhs => rw [← PMF.sum_toReal (PMF.uniformOfFintype (BitString m × EvenSubset k))]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
      sum_congr rfl fun p _ => show _ =
          (PMF.uniformOfFintype (BitString m × EvenSubset k) p).toReal *
            (signVal (gip x) * (-1 : ℝ) ^ (p.2.val.card / 2) *
              ∏ i : Fin k, gipBias k m p.1 p.2 i (view i x)) by
        rw [← gipSimProto_step_bias]
        ring,
      Probability.PMF.sum_uniformOfFintype_toReal_mul, Fintype.expect_prod_type]
    have hinner_S : ∀ r : BitString m,
        𝔼 S : EvenSubset k, signVal (gip x) * (-1 : ℝ) ^ (S.val.card / 2) *
            ∏ i : Fin k, gipBias k m r S i (view i x) =
          (1 / (2 : ℝ) ^ (k - 1)) * signVal (gip x) *
            (Complex.exp (Complex.I * ∑ i : Fin k, (gipPhase k m r i (view i x) : ℂ))).re :=
      fun r => by
        sum_ring [Fintype.expect_eq_sum_div_card, card_evenSubset (by omega : 1 ≤ k),
          re_exp_sum_eq_sum_evenSubset, Nat.cast_pow, Nat.cast_ofNat, gipBias]
    simp_rw [hinner_S]
    rw [← Finset.mul_expect, mul_assoc, expect_re_exp_I_sum_gipPhase, ← mul_assoc, ← mul_assoc,
      mul_assoc (1 / (2 : ℝ) ^ (k - 1)), signVal_mul_self, mul_one]
  have hpow_half : (1 / (2 : ℝ) ^ (k - 1)) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m =
      2 * ((1 / (2 : ℝ) ^ k) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m) := by
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [h2k]
    field_simp
  linarith [htotal, hpow_half]

/-- **Existence of simultaneous public-coin NOF protocol for `NOF.gip`**: for every `k ≥ 2` and
`m : ℕ`, `PublicCoin.simultaneousGipProtocol k m` witnesses a simultaneous public-coin protocol of
depth at most `k` solving `gip` on all inputs with error at most
`1 / 2 - (1 / 2 ^ k) * cos (π / 2 ^ k) ^ m`. -/
theorem PublicCoin.exists_simultaneous_gip_protocol {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ∃ μ : PublicCoin (fun _ : Fin k => BitString m) Bool,
      μ.IsSimultaneous ∧
      μ.depth ≤ k ∧
      μ.Solves (1 / 2 - (1 / (2 : ℝ) ^ k) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m)
        (fun x b => gip x = b) Set.univ :=
  ⟨PublicCoin.simultaneousGipProtocol k m,
    PublicCoin.simultaneousGipProtocol_isSimultaneous k m,
    PublicCoin.simultaneousGipProtocol_depth_le k m,
    PublicCoin.simultaneousGipProtocol_solves hk m⟩

end SimultaneousUpperBound

/-! ### Exact two-sided `PP_k^{NOF}(GIP_{k,m})` theorem -/

/-- **Exact lower bound on `PP_k^{NOF}(GIP_{k,m})`**: for all `k ≥ 2` and `m : ℕ`,
`m * log₂ (1 / cos (π / 2 ^ k)) ≤ PP_k^{NOF}(GIP_{k,m})`. -/
theorem PublicCoin.mul_logb_sec_le_ppComplexityFun_gip {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ENNReal.ofReal ((m : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / (2 : ℝ) ^ k))) ≤
      PublicCoin.ppComplexityFun (gip : (Fin k → BitString m) → Bool) :=
  ViewProtocol.PublicCoin.le_ppComplexity_iff.mpr fun _ _ _ hγ _ hc hμ =>
    ENNReal.ofReal_le_ofReal (PublicCoin.mul_logb_sec_le_add_of_solves_gip hk hγ hμ hc)

/-- **Matching constructive upper bound on `PP_k^{NOF}(GIP_{k,m})`**: for all `k ≥ 2` and `m : ℕ`,
`PP_k^{NOF}(GIP_{k,m}) ≤ (2 * k - 1) + m * log₂ (1 / cos (π / 2 ^ k))`. -/
theorem PublicCoin.ppComplexityFun_gip_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    PublicCoin.ppComplexityFun (gip : (Fin k → BitString m) → Bool) ≤
      ENNReal.ofReal ((2 * (k : ℝ) - 1) +
        (m : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / (2 : ℝ) ^ k))) := by
  have hdepth₀ := PublicCoin.simultaneousGipProtocol_depth_le k m
  have hsolves₀ := PublicCoin.simultaneousGipProtocol_solves hk m
  have hcos : 0 < Real.cos (Real.pi / (2 : ℝ) ^ k) := cos_pi_div_two_pow_pos hk
  set γ₀ : ℝ := (1 / (2 : ℝ) ^ k) * Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m
  have hγ₀_pos : 0 < γ₀ := by positivity
  have hγ₀_le : γ₀ ≤ 1 / 2 := by
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 1 / (2 : ℝ) ^ k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2k
    have h2 : Real.cos (Real.pi / (2 : ℝ) ^ k) ^ m ≤ 1 := pow_le_one₀ hcos.le (Real.cos_le_one _)
    calc γ₀ ≤ (1 / 2) * 1 := mul_le_mul h1 h2 (pow_nonneg hcos.le m) (by norm_num)
      _ = 1 / 2 := mul_one _
  refine (ViewProtocol.PublicCoin.ppComplexity_le hγ₀_pos hγ₀_le hdepth₀ hsolves₀).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hinv : 1 / (2 * γ₀) = (2 : ℝ) ^ (k - 1) * (1 / Real.cos (Real.pi / (2 : ℝ) ^ k)) ^ m := by
    dsimp only [γ₀]
    rw [show (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)], one_div_pow]
    field_simp
  rw [hinv, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linarith

/-- **Additive-`(2k - 1)` characterization of `PP_k^{NOF}(GIP_{k,m})`**:
for every `k ≥ 2` and `m : ℕ`,
`m * log₂ (1 / cos (π / 2 ^ k)) ≤ PP_k^{NOF}(GIP_{k,m})` and
`PP_k^{NOF}(GIP_{k,m}) ≤ (2k - 1) + m * log₂ (1 / cos (π / 2 ^ k))`. -/
theorem PublicCoin.ppComplexityFun_gip_sandwich {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ENNReal.ofReal ((m : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / (2 : ℝ) ^ k))) ≤
        PublicCoin.ppComplexityFun (gip : (Fin k → BitString m) → Bool) ∧
      PublicCoin.ppComplexityFun (gip : (Fin k → BitString m) → Bool) ≤
        ENNReal.ofReal ((2 * (k : ℝ) - 1) +
          (m : ℝ) * Real.logb 2 (1 / Real.cos (Real.pi / (2 : ℝ) ^ k))) :=
  ⟨PublicCoin.mul_logb_sec_le_ppComplexityFun_gip hk m, PublicCoin.ppComplexityFun_gip_le hk m⟩

end Cslib.Communication.NOF
