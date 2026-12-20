/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
import CslibFrontier.Foundations.Analysis.ODE.PositiveReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Kernel-checked `L¹` bounds on an impulse response

For a rational model `G` (`Cslib.LinearAlgebra.RatLTI`, no direct feedthrough), an output `o` and
an input `j`, `Cslib.LinearAlgebra.L1Cert.check` checks rational bounds
`lo ≤ ∫₀^∞ |h t| dt ≤ hi` on the entry `h t = (C exp (t A) B) o j` of the response kernel. The
certified `hi` supplies an upper estimate of the kernel integral in the pointwise output
bound `Cslib.ForMathlib.LTISystem.abs_zeroStateOutput_apply_le`. In the scalar case it gives
`|y t| ≤ (|D| + hi) U` for continuous inputs bounded by `U` on `[0, t]`.

## The certificate

The impulse response is the output of the free response `z t = exp (t A) b` from `b = B eⱼ`. An
untrusted tool supplies a decay certificate (`Cslib.LinearAlgebra.DecayCert`: `P`, `α`, `γ` with
`Cᵀ C ⪯ γ P`), a gain `g ≥ 0` with `γ ≤ g²`, and grid points `tₖ` (`t₀ = 0`) with centers `cₖ`
and radii `rₖ`. As in the step-band checker (`Cslib.LinearAlgebra.StepBandCert`), the checker
proves by induction that `‖z tₖ - cₖ‖_P ≤ rₖ`, where `‖w‖_P = √(wᵀ P w)`: it starts from
`c₀ = b` and, for the step `H = tₖ₊₁ - tₖ > 0`, checks `2 (dᵀ P d + qᵀ P q) ≤ (rₖ₊₁ - rₖ)²` for
the exact Taylor sum `T`, its first omitted term `q = (H ^ K / K!) A ^ K cₖ` and `d = T - cₖ₊₁`.

On `[tₖ, tₖ₊₁]` the response is then within `g rₖ₊₁` of the Taylor polynomial
`p s = ∑_{i < K} (s / H) ^ i yᵢ`, `yᵢ = (C (H ^ i / i!) A ^ i cₖ)_o`, for `s = t - tₖ`: the
flow does not increase `‖·‖_P`, and the Taylor remainder at `s ≤ H` is at most `‖q‖_P`
(`Cslib.ForMathlib.Matrix.dotProduct_mulVec_exp_smul_sub_sum_le`). Integrating,

* `∫_{tₖ}^{tₖ₊₁} |h| ≤ ∑ᵢ |yᵢ| H / (i + 1) + H g rₖ₊₁`;
* `∫_{tₖ}^{tₖ₊₁} |h| ≤ |∑ᵢ yᵢ H / (i + 1)| + H g rₖ₊₁` when `∑ᵢ |yᵢ| ≤ 2 |y₀|`, since `p` then
  keeps one sign on the step;
* `∫_{tₖ}^{tₖ₊₁} |h| ≥ |∑ᵢ yᵢ H / (i + 1)| - H g rₖ₊₁`.

When the sign check succeeds, the upper and lower bounds differ by at most `2 H g rₖ₊₁`
after clamping the lower bound to zero. Short steps near the zeros of `h` can reduce the gap
when `p` may change sign.

After the last grid time `t_N`, `|h (t_N + s)| ≤ g e^{-α s} ‖z t_N‖_P`, so the tail is at most
`g (‖c_N‖_P + r_N) / α`, which the checker compares with a rational `τ` through squares. The
upper bound sums the applicable per-step upper bounds and `τ`. The lower bound sums the
positive parts of the per-step lower bounds.

**Integer steps.** The Taylor recurrence runs on integer vectors over the shared denominator
`K! eᴷ D` (`Cslib.LinearAlgebra.taylorZ` of the step-band checker) for `A = Â / a`, `P = P̂ / p`
and centers `ĉ / D`. The same traversal records the integer outputs `⟨ĉₒ, uᵢ⟩` of the terms
for the integer output row `C_o = ĉₒ / c_d`. The polynomial bounds
are integer weighted sums of these outputs (`Cslib.LinearAlgebra.polyMid`,
`Cslib.LinearAlgebra.polyAbs`, `Cslib.LinearAlgebra.polySignOk`), with one rational division
per step.

Every check is exact arithmetic that the kernel evaluates (`decide +kernel`). A rejected
certificate proves nothing.

## Main definitions

* `Cslib.LinearAlgebra.polyMid`, `Cslib.LinearAlgebra.polyAbs`, `Cslib.LinearAlgebra.polySignOk`.
* `Cslib.LinearAlgebra.L1Point`, `Cslib.LinearAlgebra.L1Cert`, `Cslib.LinearAlgebra.L1Cert.check`.

## Main results

* `Cslib.LinearAlgebra.L1Cert.sound`: an accepted certificate proves that the kernel entry is
  integrable on `(0, ∞)` and `lo ≤ ∫₀^∞ |h t| dt ≤ hi`.
-/

public section

open Set Matrix NormedSpace Filter Topology MeasureTheory Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix (dotProduct_mulVec_exp_smul_sub_sum_le)
open Cslib.ForMathlib.Matrix.PosSemidef (exists_dotProduct_mulVec_eq_norm_sq)

namespace Cslib.LinearAlgebra

/-! ### Taylor terms with their outputs -/

section TaylorOut

variable {n : ℕ} {A : List (List ℤ)} {e hn : ℤ} {output : List ℤ → ℤ}

/-- The traversal records one output per included term. -/
private theorem length_outs_taylorZAux : ∀ (K j : ℕ) (u σ : List ℤ),
    (taylorZAux n A e hn (some output) j K u σ).outs.length = K
  | 0, _, _, _ => rfl
  | K + 1, j, u, σ => by
    simp only [taylorZAux, List.length_cons, length_outs_taylorZAux K (j + 1)]

/-- The `i`-th recorded output is the output of the term after `i` steps. -/
private theorem getD_outs_taylorZAux : ∀ (K j : ℕ) (u σ : List ℤ) (i : ℕ), i < K →
    (taylorZAux n A e hn (some output) j K u σ).outs.getD i 0 =
      output (taylorZAux n A e hn none j i u σ).term
  | K + 1, j, u, σ, 0, _ => rfl
  | K + 1, j, u, σ, i + 1, hi => by
    simp only [taylorZAux, List.getD_cons_succ]
    exact getD_outs_taylorZAux K (j + 1) _ _ i (by omega)

end TaylorOut

/-- A sum over the entries of a list with their indices is a finite sum. -/
private theorem sum_zipWith_range {β : Type*} [AddCommMonoid β] (f : ℕ → ℤ → β) (l : List ℤ) :
    (List.zipWith f (List.range l.length) l).sum =
      ∑ k ∈ Finset.range l.length, f k (l.getD k 0) := by
  induction l generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.zipWith_cons_cons, List.zipWith_map_left,
      List.sum_cons, ih, Finset.sum_range_succ', add_comm]
    simp

/-- The integer weighted sum `∑ᵢ oᵢ (K! / (i + 1)!) e^{K - 1 - i}` of the outputs `oᵢ` of the
Taylor terms: `∑ᵢ yᵢ H / (i + 1)` over the denominator `c_d D K! e^{K - 1}` and times `H`. -/
@[expose] def polyMid (K : ℕ) (e : ℤ) (outs : List ℤ) : ℤ :=
  (List.zipWith (fun i o => o * (((K.factorial / (i + 1).factorial : ℕ) : ℤ) * e ^ (K - 1 - i)))
    (List.range outs.length) outs).sum

/-- `polyMid` with `|oᵢ|` in place of `oᵢ`. -/
@[expose] def polyAbs (K : ℕ) (e : ℤ) (outs : List ℤ) : ℤ :=
  (List.zipWith (fun i o => |o| * (((K.factorial / (i + 1).factorial : ℕ) : ℤ) * e ^ (K - 1 - i)))
    (List.range outs.length) outs).sum

/-- Whether `∑ᵢ |yᵢ| ≤ 2 |y₀|`, so that the Taylor polynomial keeps one sign on the step:
`∑ᵢ |oᵢ| (K! / i!) e^{K - i} ≤ 2 |o₀| K! e^K`. -/
@[expose] def polySignOk (K : ℕ) (e : ℤ) (outs : List ℤ) : Bool :=
  decide ((List.zipWith (fun i o => |o| * (((K.factorial / i.factorial : ℕ) : ℤ) * e ^ (K - i)))
      (List.range outs.length) outs).sum ≤ 2 * |outs.getD 0 0| * (K.factorial * e ^ K))

/-! ### Certificates -/

/-- A grid point of an `L¹` certificate: its time `t`, the center `ĉ / D` of the state of the
free response at `t`, and a radius `r` with `‖z t - ĉ / D‖_P ≤ r`. -/
structure L1Point where
  /-- The grid time. -/
  t : ℚ
  /-- The integer center `ĉ`. -/
  c : List ℤ
  /-- The denominator `D` of the center. -/
  D : ℕ
  /-- The radius. -/
  r : ℚ

/-- An untrusted certificate for `L¹` bounds on one entry of the response kernel. -/
structure L1Cert where
  /-- The decay certificate: `P`, `α`, `γ` and their witnesses. -/
  decay : DecayCert
  /-- A gain `g ≥ 0` with `γ ≤ g²`. -/
  g : ℚ
  /-- The integer forms `A = Â / a` and `P = P̂ / p`. -/
  z : StepBandCert.IntData
  /-- The integer output row `ĉₒ` with `C_o = ĉₒ / c_d`. -/
  co : List ℤ
  /-- The denominator `c_d` of the output row. -/
  cd : ℕ
  /-- The Taylor order `K`. -/
  order : ℕ
  /-- The claimed bound `τ` on the tail after the last grid time. -/
  tail : ℚ
  /-- The grid points, the first at time `0`. -/
  points : List L1Point

/-- The partial result of the `L¹` checker over a run of grid points: whether the steps are
accepted, and the upper and lower bounds on the integral that they give. -/
structure L1Sums where
  /-- Whether the steps are accepted. -/
  ok : Bool
  /-- The upper bound. -/
  up : ℚ
  /-- The lower bound. -/
  low : ℚ

namespace L1Cert

variable {n m p : ℕ} (c : L1Cert)

/-- The check of one step from `q` to `q'` (the integer Taylor check of `tayOkZ`) and its
contributions to the bounds: the upper bound `|∑ᵢ yᵢ H / (i + 1)| + H g r'` when `polySignOk`
holds and `∑ᵢ |yᵢ| H / (i + 1) + H g r'` otherwise, and the lower bound
`max 0 (|∑ᵢ yᵢ H / (i + 1)| - H g r')`. -/
@[expose] def stepZ (n : ℕ) (q q' : L1Point) : L1Sums :=
  let H := q'.t - q.t
  let e : ℤ := c.z.a * H.den
  let tz := taylorZAux n c.z.A e H.num (some (rowDot (c.co.take n))) 0 c.order q.c []
  let M : ℤ := c.order.factorial * e ^ c.order * q.D
  let δ := q'.r - q.r
  let err := H * c.g * q'.r
  let den : ℚ := c.cd * q.D * c.order.factorial * e ^ (c.order - 1)
  let mid : ℚ := polyMid c.order e tz.outs * H / den
  let up := if polySignOk c.order e tz.outs then |mid| else polyAbs c.order e tz.outs * H / den
  ⟨decide (0 < H) && decide (0 ≤ δ) && decide (0 < q.D) && decide (0 < q'.D) &&
      tayResidualOkZ n c.z.P c.z.p M tz.sum tz.term q'.c q'.D δ,
    up + err, max 0 (|mid| - err)⟩

/-- The check of the tail after the last grid point `q`: `g (‖c‖_P + r) ≤ α τ`, through
squares. -/
@[expose] def tailOk (n : ℕ) (q : L1Point) : Bool :=
  let e := c.decay.α * c.tail - c.g * q.r
  decide (0 ≤ e) && decide (c.g ^ 2 * quadForm n c.decay.P (ratOfZ q.D q.c) ≤ e ^ 2)

/-- The checks of consecutive grid points and of the tail, with the bounds they give. -/
@[expose] def rows (n : ℕ) : List L1Point → L1Sums
  | [] => ⟨false, 0, 0⟩
  | [q] => ⟨c.tailOk n q, c.tail, 0⟩
  | q :: q' :: qs =>
    match c.stepZ n q q', rows n (q' :: qs) with
    | ⟨a, u, l⟩, ⟨a', u', l'⟩ => ⟨a && a', u + u', l + l'⟩

/-- Checks that the first grid point has time `0`, a positive center denominator,
center `B eⱼ` exactly, and radius `r₀ ≥ 0`. -/
@[expose] def headOk (G : RatLTI n m p) (j : Fin m) : List L1Point → Bool
  | [] => false
  | q :: _ => q.t == 0 && decide (0 < q.D) && decide (0 ≤ q.r) &&
      decide (ratOfZ q.D q.c = List.ofFn fun i : Fin n => (G.B.getD i []).getD j 0)

/-- Whether the integer data scale the model and the certificate: `A = Â / a` and `P = P̂ / p`
with `a, p > 0` (`StepBandCert.IntData.scales`, shared with the step-band checker), and row `o`
of `C` is `ĉₒ / c_d` with `c_d > 0`. -/
@[expose] def intOk (G : RatLTI n m p) (o : Fin p) : Bool :=
  c.z.scales G c.decay.P && decide (0 < c.cd) && decide (G.C.getD o [] = ratOfZ c.cd c.co)

/-- Whether the summed result is accepted and within the claimed bounds. -/
@[expose] def sumsOk (s : L1Sums) (lo hi : ℚ) : Bool :=
  match s with
  | ⟨a, u, l⟩ => a && decide (u ≤ hi) && decide (lo ≤ l)

/-- Whether `c` certifies `lo ≤ ∫₀^∞ |h t| dt ≤ hi` for the entry `h t = (C exp (t A) B) o j` of
the response kernel of `G`: the decay certificate is accepted (so `G` has no direct
feedthrough), `g ≥ 0` with `γ ≤ g²`, the integer data scale the model, and the first point, the
steps, the tail and the sums are accepted. -/
@[expose] def check (G : RatLTI n m p) (o : Fin p) (j : Fin m) (lo hi : ℚ) : Bool :=
  c.decay.check G && decide (0 ≤ c.g) && decide (c.decay.γ ≤ c.g ^ 2) && c.intOk G o &&
    headOk G j c.points && sumsOk (c.rows n c.points) lo hi

/-! ### Real analysis of one step -/

/-- **A polynomial with a dominant constant term keeps one sign** on `[0, H]`: if
`∑ᵢ |Y i| ≤ 2 |Y 0|`, then `∑ᵢ (s / H) ^ i Y i` has the sign of `Y 0` there, so the integral of
its absolute value is the absolute value of its integral. -/
private theorem integral_abs_poly_le {H : ℝ} (hH : 0 < H) {K : ℕ} (Y : ℕ → ℝ)
    (hY : ∑ i ∈ Finset.range K, |Y i| ≤ 2 * |Y 0|) :
    ∫ s in 0..H, |∑ i ∈ Finset.range K, (s / H) ^ i * Y i| ≤
      |∫ s in 0..H, ∑ i ∈ Finset.range K, (s / H) ^ i * Y i| := by
  have hsign : (∀ s ∈ Icc 0 H, 0 ≤ ∑ i ∈ Finset.range K, (s / H) ^ i * Y i) ∨
      (∀ s ∈ Icc 0 H, ∑ i ∈ Finset.range K, (s / H) ^ i * Y i ≤ 0) := by
    cases K with
    | zero => simp
    | succ K =>
      have hrest : ∀ s ∈ Icc 0 H,
          |∑ i ∈ Finset.range K, (s / H) ^ (i + 1) * Y (i + 1)| ≤ |Y 0| := fun s hs => by
        have hY' := hY
        rw [Finset.sum_range_succ'] at hY'
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
          (by linarith))
        rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hs.1 hH.le) _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ (div_nonneg hs.1 hH.le) ((div_le_one hH).2 hs.2))
      simp_rw [Finset.sum_range_succ' _ K, pow_zero, one_mul]
      rcases le_total 0 (Y 0) with h0 | h0
      · left
        intro s hs
        have := hrest s hs
        rw [abs_of_nonneg h0] at this
        linarith [neg_abs_le (∑ i ∈ Finset.range K, (s / H) ^ (i + 1) * Y (i + 1))]
      · right
        intro s hs
        have := hrest s hs
        rw [abs_of_nonpos h0] at this
        linarith [le_abs_self (∑ i ∈ Finset.range K, (s / H) ^ (i + 1) * Y (i + 1))]
  rcases hsign with h | h
  · rw [intervalIntegral.integral_congr fun s hs => abs_of_nonneg (h s (by
      rwa [uIcc_of_le hH.le] at hs))]
    exact le_abs_self _
  · rw [intervalIntegral.integral_congr fun s hs => abs_of_nonpos (h s (by
      rwa [uIcc_of_le hH.le] at hs)), intervalIntegral.integral_neg]
    exact neg_le_abs _

/-- The polynomial bounds on one step: if `|f s - ∑_{i < K} (s / H) ^ i Y i| ≤ E` on `[0, H]`,
then `∫₀ᴴ |f|` lies between `|∑ᵢ Y i H / (i + 1)| - H E` and `∑ᵢ |Y i| H / (i + 1) + H E`. -/
private theorem integral_abs_bounds {f : ℝ → ℝ} (hf : Continuous f) {H E : ℝ} (hH : 0 < H)
    {K : ℕ} (Y : ℕ → ℝ)
    (hfp : ∀ s ∈ Icc 0 H, |f s - ∑ i ∈ Finset.range K, (s / H) ^ i * Y i| ≤ E) :
    ∫ s in 0..H, |f s| ≤ ∑ i ∈ Finset.range K, |Y i| * (H / (i + 1)) + H * E ∧
      |∑ i ∈ Finset.range K, Y i * (H / (i + 1))| - H * E ≤ ∫ s in 0..H, |f s| ∧
      (∑ i ∈ Finset.range K, |Y i| ≤ 2 * |Y 0| →
        ∫ s in 0..H, |f s| ≤ |∑ i ∈ Finset.range K, Y i * (H / (i + 1))| + H * E) := by
  have hcp : ∀ Z : ℕ → ℝ, Continuous fun s : ℝ => ∑ i ∈ Finset.range K, (s / H) ^ i * Z i :=
    fun Z => continuous_finsetSum _ fun i _ =>
      ((continuous_id.div_const H).pow i).mul continuous_const
  -- the integral of the polynomial, used for `Y` and for `|Y|`
  have hpoly : ∀ Z : ℕ → ℝ, ∫ s in 0..H, ∑ i ∈ Finset.range K, (s / H) ^ i * Z i =
      ∑ i ∈ Finset.range K, Z i * (H / (i + 1)) := fun Z => by
    rw [intervalIntegral.integral_finsetSum (f := fun i s => (s / H) ^ i * Z i) fun i _ =>
      (((continuous_id.div_const H).pow i).mul continuous_const).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [div_pow]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero i), sub_zero]
    have : H ^ i ≠ 0 := pow_ne_zero _ hH.ne'
    field_simp
    ring
  -- `∫ |f|` and `∫ |p|` differ by at most `H E`
  have hd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := H)
    (f := fun s => |f s| - |∑ i ∈ Finset.range K, (s / H) ^ i * Y i|) (C := E) fun s hs => by
      rw [uIoc_of_le hH.le] at hs
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hfp s (Ioc_subset_Icc_self hs))
  rw [intervalIntegral.integral_sub (hf.abs.intervalIntegrable _ _)
    ((hcp Y).abs.intervalIntegrable _ _), Real.norm_eq_abs, sub_zero, abs_of_pos hH,
    abs_le] at hd
  have hlow := intervalIntegral.abs_integral_le_integral_abs
    (f := fun s => ∑ i ∈ Finset.range K, (s / H) ^ i * Y i) (μ := volume) hH.le
  rw [hpoly] at hlow
  refine ⟨?_, by linarith [hd.1], fun hY => ?_⟩
  · have hle : ∫ s in 0..H, |∑ i ∈ Finset.range K, (s / H) ^ i * Y i| ≤
        ∫ s in 0..H, ∑ i ∈ Finset.range K, (s / H) ^ i * |Y i| :=
      intervalIntegral.integral_mono_on hH.le ((hcp Y).abs.intervalIntegrable _ _)
        ((hcp fun i => |Y i|).intervalIntegrable _ _) fun s hs =>
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hs.1 hH.le) _)])
    rw [hpoly fun i => |Y i|] at hle
    linarith [hd.2]
  -- the polynomial keeps one sign on `[0, H]`
  have key := integral_abs_poly_le hH Y hY
  rw [hpoly] at key
  linarith [hd.2]

/-! ### Soundness -/

variable {c} {G : RatLTI n m p} {o : Fin p} {j : Fin m}

/-- The free response `z t = exp (t A) (B eⱼ)` whose output is the kernel entry. -/
private noncomputable abbrev zf (G : RatLTI n m p) (j : Fin m) (t : ℝ) : Fin n → ℝ :=
  exp (t • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ Pi.single j 1)

/-- The kernel entry, as the output of the free response. -/
private noncomputable abbrev hk (G : RatLTI n m p) (o : Fin p) (j : Fin m) (t : ℝ) : ℝ :=
  (G.toSystem.C *ᵥ zf G j t) o

private theorem responseKernel_apply (t : ℝ) : G.toSystem.responseKernel t o j = hk G o j t := by
  rw [LTISystem.responseKernel_eq, hk, zf, mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
  rfl

private theorem continuous_hk : Continuous (hk G o j) := by
  have h := G.toSystem.continuous_responseKernel_apply o j
  simp only [responseKernel_apply] at h
  exact h

private theorem zf_add (t s : ℝ) : zf G j (t + s) = exp (s • G.toSystem.A) *ᵥ zf G j t := by
  rw [zf, zf, mulVec_mulVec (M := exp (s • G.toSystem.A)), ← Matrix.exp_add_of_commute _ _
    (((Commute.refl G.toSystem.A).smul_left s).smul_right t), ← add_smul, add_comm s t]

private theorem nrm_smul (F : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (w : Fin n → ℝ) :
    energyNorm F (a • w) = |a| * energyNorm F w := by
  simp only [energyNorm, mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- The output `yᵢ = (C (H ^ i / i!) A ^ i c)_o` of the Taylor term of index `i` at the center
`c`. -/
private noncomputable abbrev yt (G : RatLTI n m p) (o : Fin p) (H : ℝ) (cq : Fin n → ℝ) (i : ℕ) :
    ℝ :=
  (G.toSystem.C *ᵥ ((H ^ i / i.factorial) • (G.toSystem.A ^ i *ᵥ cq))) o

section Sound

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g)
include hF hI

/-- The decay of the seminorm at rate `α`. -/
private theorem nrm_exp_le_exp (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    energyNorm F (exp (t • G.toSystem.A) *ᵥ w) ≤
      Real.exp (-(c.decay.α : ℝ) * t) * energyNorm F w := by
  have h := dotProduct_mulVec_le_exp_neg_mul (hasDerivWithinAt_exp_smul_mulVec G.toSystem.A w)
    hI.decay ht
  simp only [zero_smul, NormedSpace.exp_zero, one_mulVec] at h
  rw [hF, hF, show Real.exp (-(2 * (c.decay.α : ℝ)) * t) =
    Real.exp (-(c.decay.α : ℝ) * t) ^ 2 by rw [← Real.exp_natCast_mul]; ring_nf, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

include hγ hg

/-- **The pointwise enclosure on one step.** -/
private theorem abs_sub_poly_le {t₀ H : ℝ} (hH : 0 < H) (K : ℕ) {cq : Fin n → ℝ} {r δ : ℝ}
    (hz : energyNorm F (zf G j t₀ - cq) ≤ r)
    (hq : energyNorm F ((H ^ K / K.factorial) • (G.toSystem.A ^ K *ᵥ cq)) ≤ δ) {s : ℝ}
    (hs : s ∈ Icc 0 H) :
    |hk G o j (t₀ + s) - ∑ i ∈ Finset.range K, (s / H) ^ i *
        (G.toSystem.C *ᵥ ((H ^ i / i.factorial) • (G.toSystem.A ^ i *ᵥ cq))) o| ≤
      c.g * (r + δ) := by
  set Am := G.toSystem.A
  set T := ∑ i ∈ Finset.range K, (s ^ i / i.factorial) • (Am ^ i *ᵥ cq)
  have hT : ∑ i ∈ Finset.range K, (s / H) ^ i *
      (G.toSystem.C *ᵥ ((H ^ i / i.factorial) • (Am ^ i *ᵥ cq))) o = (G.toSystem.C *ᵥ T) o := by
    rw [mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [div_pow]
    field_simp
  have hrem : energyNorm F (exp (s • Am) *ᵥ cq - T) ≤ δ := by
    refine (energyNorm_le_of_dotProduct_le hF (dotProduct_mulVec_exp_smul_sub_sum_le
      hI.posSemidef hI.posSemidef_lyap cq K hs.1)).trans (le_trans ?_ hq)
    rw [show (s ^ K / K.factorial) • (Am ^ K *ᵥ cq) =
        (s / H) ^ K • ((H ^ K / K.factorial) • (Am ^ K *ᵥ cq)) by
      rw [smul_smul, div_pow]; congr 1; field_simp, nrm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [abs_of_nonneg (pow_nonneg (div_nonneg hs.1 hH.le) _)]
    exact pow_le_one₀ (div_nonneg hs.1 hH.le) ((div_le_one hH).2 hs.2)
  have hw : energyNorm F (zf G j (t₀ + s) - T) ≤ r + δ := by
    rw [zf_add, show exp (s • Am) *ᵥ zf G j t₀ - T =
      exp (s • Am) *ᵥ (zf G j t₀ - cq) + (exp (s • Am) *ᵥ cq - T) by rw [mulVec_sub]; abel]
    exact (energyNorm_add_le F _ _).trans
      (add_le_add ((energyNorm_exp_le hF hI _ hs.1).trans hz) hrem)
  rw [hT]
  have h := abs_output_le_nrm hF hI (o := o) hγ hg (zf G j (t₀ + s) - T)
  rw [mulVec_sub, Pi.sub_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left hw (by exact_mod_cast hg))

/-- **The bounds on one step.** -/
private theorem step_bounds {t₀ H : ℝ} (hH : 0 < H) (K : ℕ) {cq : Fin n → ℝ} {r δ : ℝ}
    (hz : energyNorm F (zf G j t₀ - cq) ≤ r)
    (hq : energyNorm F ((H ^ K / K.factorial) • (G.toSystem.A ^ K *ᵥ cq)) ≤ δ) :
    ∫ t in t₀..t₀ + H, |hk G o j t| ≤ ∑ i ∈ Finset.range K, |yt G o H cq i| * (H / (i + 1)) +
        H * (c.g * (r + δ)) ∧
      |∑ i ∈ Finset.range K, yt G o H cq i * (H / (i + 1))| - H * (c.g * (r + δ)) ≤
        ∫ t in t₀..t₀ + H, |hk G o j t| ∧
      (∑ i ∈ Finset.range K, |yt G o H cq i| ≤ 2 * |yt G o H cq 0| →
        ∫ t in t₀..t₀ + H, |hk G o j t| ≤
          |∑ i ∈ Finset.range K, yt G o H cq i * (H / (i + 1))| + H * (c.g * (r + δ))) := by
  have hshift : ∫ t in t₀..t₀ + H, |hk G o j t| = ∫ s in 0..H, |hk G o j (t₀ + s)| := by
    rw [intervalIntegral.integral_comp_add_left (fun t => |hk G o j t|) t₀, add_zero]
  rw [hshift]
  exact integral_abs_bounds (continuous_hk.comp (continuous_const.add continuous_id)) hH _
    fun s hs => abs_sub_poly_le hF hI hγ hg hH K hz hq hs

/-- **The tail bound.** -/
private theorem tail_bound {tN R : ℝ} (hR : energyNorm F (zf G j tN) ≤ R) {T : ℝ} (hT : tN ≤ T) :
    ∫ t in tN..T, |hk G o j t| ≤ c.g * R / c.decay.α := by
  have hα : (0 : ℝ) < c.decay.α := by exact_mod_cast hI.α_pos
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hpt : ∀ s ∈ Icc 0 (T - tN), |hk G o j (tN + s)| ≤
      c.g * R * Real.exp (-(c.decay.α : ℝ) * s) := fun s hs => by
    rw [hk, zf_add]
    refine (abs_output_le_nrm hF hI hγ hg _).trans ?_
    have := (nrm_exp_le_exp hF hI (zf G j tN) hs.1).trans
      (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le)
    cast_nlinarith only [hg, this]
  have hshift : ∫ t in tN..T, |hk G o j t| = ∫ s in 0..T - tN, |hk G o j (tN + s)| := by
    rw [intervalIntegral.integral_comp_add_left (fun t => |hk G o j t|) tN, add_zero,
      add_sub_cancel]
  rw [hshift]
  calc ∫ s in 0..T - tN, |hk G o j (tN + s)|
      ≤ ∫ s in 0..T - tN, c.g * R * Real.exp (-(c.decay.α : ℝ) * s) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((continuous_hk.comp (continuous_const.add continuous_id)).abs.intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _) hpt
    _ = c.g * R * ∫ s in 0..T - tN, Real.exp (-(c.decay.α : ℝ) * s) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ c.g * R * (1 / c.decay.α) :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using
          Cslib.ForMathlib.LTISystem.integral_exp_neg_mul_le hα (T - tN)) (by positivity)
    _ = c.g * R / c.decay.α := by ring

end Sound

/-- The output `yᵢ = o / (c_d i! eⁱ D)` of the term of index `i` from its integer output `o`. -/
private def outVal (e : ℤ) (D : ℕ) (i : ℕ) (o : ℤ) : ℚ :=
  (o : ℚ) / (c.cd * i.factorial * e ^ i * D)

private theorem factorial_div_mul {K i : ℕ} (h : i ≤ K) :
    ((K.factorial / i.factorial : ℕ) : ℚ) * i.factorial = K.factorial := by
  rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)]

/-- The integer sums of a step in terms of the outputs `yᵢ`. -/
private theorem polySums_eq {K : ℕ} {e : ℤ} (he : 0 < e) {D : ℕ} (hD : 0 < D) (hcd : 0 < c.cd)
    {outs : List ℤ} (hlen : outs.length = K) (H : ℚ) :
    (polyMid K e outs : ℚ) * H / (c.cd * D * K.factorial * e ^ (K - 1)) =
        (List.zipWith (fun i o => c.outVal e D i o * (H / (i + 1)))
          (List.range outs.length) outs).sum ∧
      (polyAbs K e outs : ℚ) * H / (c.cd * D * K.factorial * e ^ (K - 1)) =
        (List.zipWith (fun i o => |c.outVal e D i o| * (H / (i + 1)))
          (List.range outs.length) outs).sum ∧
      (polySignOk K e outs = true ↔
        (List.zipWith (fun i o => |c.outVal e D i o|) (List.range outs.length) outs).sum ≤
          2 * |c.outVal e D 0 (outs.getD 0 0)|) := by
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hcd' : (0 : ℚ) < c.cd := by exact_mod_cast hcd
  have hf : ∀ {a b : ℕ}, b ≤ a → ((a.factorial / b.factorial : ℕ) : ℚ) ≠ 0 := fun h =>
    Nat.cast_ne_zero.2 (Nat.div_pos (Nat.factorial_le h) (Nat.factorial_pos _)).ne'
  have hK : ∀ k ∈ Finset.range K, ((K.factorial / (k + 1).factorial : ℕ) : ℚ) * (k + 1) *
      k.factorial = K.factorial ∧ (e : ℚ) ^ (K - 1 - k) * e ^ k = e ^ (K - 1) ∧
      ((K.factorial / k.factorial : ℕ) : ℚ) * k.factorial = K.factorial ∧
      (e : ℚ) ^ (K - k) * e ^ k = e ^ K := fun k hk => by
    have hk := Finset.mem_range.1 hk
    refine ⟨?_, by rw [← pow_add]; congr 1; omega, factorial_div_mul hk.le,
      by rw [← pow_add]; congr 1; omega⟩
    rw [mul_assoc, ← factorial_div_mul (K := K) (i := k + 1) hk]
    push_cast [Nat.factorial_succ]
    ring
  have hk0 : (k : ℕ) → (k.factorial : ℚ) ≠ 0 := fun k => by positivity
  simp only [polyMid, polyAbs, polySignOk, sum_zipWith_range]
  simp only [hlen, decide_eq_true_eq, outVal,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2, -, -⟩ := hK k hk
    have := hf (a := K) (b := k + 1) (Finset.mem_range.1 hk)
    rw [← h1, ← h2]
    field_simp
  · rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2, -, -⟩ := hK k hk
    have := hf (a := K) (b := k + 1) (Finset.mem_range.1 hk)
    rw [← h1, ← h2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < c.cd * k.factorial * e ^ k * D)]
    field_simp
  · have hpos : (0 : ℚ) < c.cd * D * K.factorial * (e : ℚ) ^ K := by positivity
    rw [← Int.cast_le (R := ℚ)]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_abs,
      Int.cast_ofNat]
    rw [← mul_le_mul_iff_of_pos_right (inv_pos.2 hpos), Finset.sum_mul]
    have hl : ∀ k ∈ Finset.range K, |((outs.getD k 0 : ℤ) : ℚ)| *
        (((K.factorial / k.factorial : ℕ) : ℚ) * (e : ℚ) ^ (K - k)) *
          ((c.cd : ℚ) * D * K.factorial * (e : ℚ) ^ K)⁻¹ =
        |((outs.getD k 0 : ℤ) : ℚ) / (c.cd * (k.factorial : ℚ) * (e : ℚ) ^ k * D)| := by
      intro k hk
      obtain ⟨-, -, h3, h4⟩ := hK k hk
      have := hf (a := K) (b := k) (Finset.mem_range.1 hk).le
      rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < c.cd * k.factorial * e ^ k * D), ← h3,
        ← h4]
      field_simp
    rw [Finset.sum_congr rfl hl, abs_div,
      abs_of_pos (by positivity : (0 : ℚ) < c.cd * ((0 : ℕ).factorial : ℚ) * e ^ 0 * D)]
    have : (K.factorial : ℚ) ≠ 0 := hk0 K
    rw [show 2 * |((outs.getD 0 0 : ℤ) : ℚ)| * (K.factorial * (e : ℚ) ^ K) *
        ((c.cd : ℚ) * D * K.factorial * (e : ℚ) ^ K)⁻¹ =
        2 * (|((outs.getD 0 0 : ℤ) : ℚ)| / (c.cd * ((0 : ℕ).factorial : ℚ) * e ^ 0 * D)) by
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
      field_simp]

/-- The real center of a grid point. -/
private noncomputable abbrev cen (q : L1Point) : Fin n → ℝ := realOfList n (ratOfZ q.D q.c)

/-- The real output of the term of index `i` of the step from `q`, from the recorded integer
output. -/
private theorem outVal_eq (hc : c.intOk G o = true) {q : L1Point} (hD : 0 < q.D) {H : ℚ}
    {i : ℕ} (hi : i < c.order) :
    ((c.outVal (c.z.a * H.den) q.D i
      ((taylorZAux n c.z.A (c.z.a * H.den) H.num (some (rowDot (c.co.take n)))
        0 c.order q.c []).outs.getD i 0) : ℚ)
        : ℝ) = yt G o H (cen q) i := by
  simp only [intOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hz, hcd⟩, hC⟩ := hc
  obtain ⟨ha, -, hA, -⟩ := StepBandCert.IntData.scales_spec hz
  set e : ℤ := c.z.a * H.den
  have he : (0 : ℝ) < e := by simp only [e]; push_cast; positivity
  have hAq : G.toSystem.A = realOfRows n n (ratRowsOfZ c.z.a c.z.A) := by
    rw [← hA]; rfl
  have hcq : realOfZ n q.c = (q.D : ℝ) • cen q := by
    rw [cen, realOfList_ratOfZ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  obtain ⟨-, hU⟩ := taylorZ_spec n G.toSystem.A c.z.A e H.num H q.D (cen q) q.c i
    (fun w => by rw [hAq]; exact num_smul_realOfZRows_mulVec ha H w) hcq
  rw [getD_outs_taylorZAux _ _ _ _ _ hi]
  set U := (taylorZAux n c.z.A e H.num none 0 i q.c []).term
  change realOfZ n (taylorZ n c.z.A e H.num i q.c).2 = _ at hU
  have hU' : realOfZ n U = _ := hU
  set yv := ((H : ℝ) ^ i / i.factorial) • (G.toSystem.A ^ i *ᵥ cen q)
  -- the output row
  have hrow : ∀ w : Fin n → ℝ, (G.toSystem.C *ᵥ w) o =
      (c.cd : ℝ)⁻¹ * ∑ k : Fin n, (c.co.getD k 0 : ℝ) * w k := by
    intro w
    simp only [RatLTI.toSystem, mulVec, dotProduct, Matrix.map_apply, ofLists_apply, hC,
      ratOfZ, Finset.mul_sum, ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases c.co[(k : ℕ)]? <;> simp
    ring
  have hdot : ((rowDot (c.co.take n) U : ℤ) : ℝ) =
      ∑ k : Fin n, (c.co.getD k 0 : ℝ) * realOfZ n U k := by
    rw [rowDot_eq_sum _ (List.length_take_le _ _), Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [realOfZ, ofList_apply, List.getD_eq_getElem?_getD, k.is_lt]
  have hdot' : ((rowDot (c.co.take n) U : ℤ) : ℝ) = ((i.factorial : ℝ) * (e : ℝ) ^ i * q.D) *
      ∑ k : Fin n, (c.co.getD k 0 : ℝ) * yv k := by
    rw [hdot, hU', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul, yv]; ring
  rw [yt, hrow, outVal]
  push_cast
  rw [hdot']
  have : (q.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have : (c.cd : ℝ) ≠ 0 := by exact_mod_cast hcd.ne'
  have : (e : ℝ) ≠ 0 := he.ne'
  field_simp
  rfl

private theorem rows_cons (q q' : L1Point) (qs : List L1Point) :
    c.rows n (q :: q' :: qs) = ⟨(c.stepZ n q q').ok && (c.rows n (q' :: qs)).ok,
      (c.stepZ n q q').up + (c.rows n (q' :: qs)).up,
      (c.stepZ n q q').low + (c.rows n (q' :: qs)).low⟩ := rfl

/-- What an accepted step gives: the step is positive, the denominators are positive, the radius
does not decrease, and the rational Taylor check of the step-band checker holds. -/
private theorem stepZ_spec (hc : c.intOk G o = true) {q q' : L1Point}
    (hok : (c.stepZ n q q').ok = true) :
    0 < q'.t - q.t ∧ 0 < q.D ∧ 0 ≤ q'.r - q.r ∧
      2 * (quadForm n c.decay.P (vecLin n 1 (-1)
          (taylor n G.A (q'.t - q.t) c.order (ratOfZ q.D q.c)).1 (ratOfZ q'.D q'.c)) +
        quadForm n c.decay.P (taylor n G.A (q'.t - q.t) c.order (ratOfZ q.D q.c)).2) ≤
        (q'.r - q.r) ^ 2 := by
  simp only [intOk, Bool.and_eq_true] at hc
  obtain ⟨ha, hp, hA, hP⟩ := StepBandCert.IntData.scales_spec hc.1.1
  simp only [stepZ, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hH, hδ⟩, hD⟩, hD'⟩, hchk⟩ := hok
  have ht : tayOkZ n c.z.A c.z.a c.z.P c.z.p c.order (q'.t - q.t) q.c q.D q'.c q'.D
      (q'.r - q.r) = true := by
    have hparts := taylorZAux_sum_term n c.z.A (c.z.a * (q'.t - q.t).den)
      (q'.t - q.t).num (rowDot (c.co.take n)) c.order 0 q.c []
    simpa only [tayOkZ, taylorZ, hparts.1, hparts.2] using hchk
  refine ⟨hH, hD, hδ, ?_⟩
  rw [hA, hP]
  exact tayOkZ_sound ha hp hD hD' ht

/-- **The sums of an accepted step.** If `0 ≤ X` and `X` satisfies the three inequalities of
`step_bounds` for the step from `q` to `q'` (with the radius `q'.r`), then the rational `up` and
`low` of `stepZ` bound `X`: the integer sums are the real sums of the Taylor outputs. -/
private theorem stepZ_sums (hc : c.intOk G o = true) {q q' : L1Point} {H : ℚ}
    (hHdef : H = q'.t - q.t) (hD : 0 < q.D) {X : ℝ} (hX : 0 ≤ X)
    (hup : X ≤ ∑ i ∈ Finset.range c.order, |yt G o H (cen q) i| * ((H : ℝ) / (i + 1)) +
      H * (c.g * q'.r))
    (hlow : |∑ i ∈ Finset.range c.order, yt G o H (cen q) i * ((H : ℝ) / (i + 1))| -
      H * (c.g * q'.r) ≤ X)
    (hup' : ∑ i ∈ Finset.range c.order, |yt G o H (cen q) i| ≤ 2 * |yt G o H (cen q) 0| →
      X ≤ |∑ i ∈ Finset.range c.order, yt G o H (cen q) i * ((H : ℝ) / (i + 1))| +
        H * (c.g * q'.r)) :
    X ≤ (c.stepZ n q q').up ∧ ((c.stepZ n q q').low : ℝ) ≤ X := by
  set outs := (taylorZAux n c.z.A (c.z.a * H.den) H.num (some (rowDot (c.co.take n)))
    0 c.order q.c []).outs
  set y := c.outVal (c.z.a * H.den) q.D
  have hlen : outs.length = c.order := length_outs_taylorZAux c.order 0 q.c []
  have hpos : 0 < c.z.a ∧ 0 < c.cd := by
    simp only [intOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨(StepBandCert.IntData.scales_spec hc.1.1).1, hc.1.2⟩
  have hepos : (0 : ℤ) < c.z.a * H.den := by
    have := hpos.1
    have := H.den_pos
    positivity
  obtain ⟨b1, b2, b3⟩ := c.polySums_eq hepos hD hpos.2 hlen H
  have hy : ∀ i ∈ Finset.range c.order, (y i (outs.getD i 0) : ℝ) = yt G o H (cen q) i :=
    fun i hi => outVal_eq hc hD (Finset.mem_range.1 hi)
  have hsum (f : ℕ → ℚ → ℚ) (g : ℕ → ℝ → ℝ) (hfg : ∀ i x, (f i x : ℝ) = g i x) :
      (((List.zipWith (fun i o => f i (y i o)) (List.range outs.length) outs).sum : ℚ) : ℝ) =
        ∑ i ∈ Finset.range c.order, g i (yt G o H (cen q) i) := by
    rw [sum_zipWith_range, hlen, Rat.cast_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hfg, hy i hi]
  have hmid := hsum (fun i x => x * (H / (i + 1))) (fun i x => x * ((H : ℝ) / (i + 1)))
    (by intros; push_cast; rfl)
  have habs := hsum (fun i x => |x| * (H / (i + 1))) (fun i x => |x| * ((H : ℝ) / (i + 1)))
    (by intros; push_cast; rfl)
  have hs1 := hsum (fun _ x => |x|) (fun _ x => |x|) (by intros; push_cast; rfl)
  simp only [stepZ]
  rw [← hHdef]
  refine ⟨?_, ?_⟩
  · split_ifs with hcond
    · rw [b3] at hcond
      rw [b1]
      have hcond' : ∑ i ∈ Finset.range c.order, |yt G o H (cen q) i| ≤
          2 * |yt G o H (cen q) 0| := by
        rcases Nat.eq_zero_or_pos c.order with h0 | h0
        · simp only [h0, Finset.range_zero, Finset.sum_empty]
          positivity
        · rw [← hs1, ← hy 0 (Finset.mem_range.2 h0)]
          exact_mod_cast hcond
      push_cast [-Rat.cast_list_sum]
      rw [hmid]
      linarith [hup' hcond']
    · rw [b2]
      push_cast [-Rat.cast_list_sum]
      rw [habs]
      linarith [hup]
  · rw [b1]
    push_cast [-Rat.cast_list_sum]
    rw [hmid]
    exact max_le hX (by linarith [hlow])

section Rows

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g)
include hF hI hγ hg

/-- **An accepted tail check** bounds the integral of `|h|` from the last grid point on by the
tail `τ` of the certificate. -/
private theorem tailOk_sound {q : L1Point} (hok : c.tailOk n q = true)
    (hz : energyNorm F (zf G j q.t - cen q) ≤ q.r) {T : ℝ} (hT : (q.t : ℝ) ≤ T) :
    ∫ t in (q.t : ℝ)..T, |hk G o j t| ≤ c.tail := by
  simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨he, hsq⟩ := hok
  have hR : energyNorm F (zf G j q.t) ≤ energyNorm F (cen q) + q.r := by
    calc energyNorm F (zf G j q.t) = energyNorm F ((zf G j q.t - cen q) + cen q) := by
          rw [sub_add_cancel]
      _ ≤ _ := (energyNorm_add_le F _ _).trans (by linarith)
  refine (tail_bound hF hI hγ hg hR hT).trans ?_
  rw [div_le_iff₀ (by cast_linarith only [hI.α_pos])]
  cast_nlinarith only [hg, hR, mul_energyNorm_le_of_quadForm hF hg he hsq]

/-- **An accepted step**: the next time is later, the enclosure carries over to the next grid
point, and the step's `up` and `low` bound the integral of `|h|` over the step. -/
private theorem stepZ_sound (hc : c.intOk G o = true) {q q' : L1Point}
    (hs : (c.stepZ n q q').ok = true) (hz : energyNorm F (zf G j q.t - cen q) ≤ q.r) :
    (q.t : ℝ) < q'.t ∧ energyNorm F (zf G j q'.t - cen q') ≤ q'.r ∧
      ∫ t in (q.t : ℝ)..q'.t, |hk G o j t| ≤ (c.stepZ n q q').up ∧
      ((c.stepZ n q q').low : ℝ) ≤ ∫ t in (q.t : ℝ)..q'.t, |hk G o j t| := by
  obtain ⟨hH, hD, hδ, hchk⟩ := stepZ_spec hc hs
  set H := q'.t - q.t with hHdef
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have htt : (q.t : ℝ) + H = q'.t := by
    rw [hHdef]
    push_cast
    ring
  have hr' : (q.r : ℝ) + ((q'.r - q.r : ℚ) : ℝ) = q'.r := by
    push_cast
    ring
  have hz' : energyNorm F (zf G j q'.t - cen q') ≤ q'.r := by
    have := taylorStep_nrm_le hF hI c.order hH.le hz hδ hchk
    rw [← zf_add, htt] at this
    exact this.trans hr'.le
  have hq : energyNorm F (((H : ℝ) ^ c.order / c.order.factorial) •
      (G.toSystem.A ^ c.order *ᵥ cen q)) ≤ ((q'.r - q.r : ℚ) : ℝ) := by
    have hsum := add_energyNorm_le_of_quadForm hF hδ hchk
    rw [(realOfList_taylor n G.A H c.order (ratOfZ q.D q.c)).2] at hsum
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hsum
  obtain ⟨hup, hlow, hup'⟩ := step_bounds (o := o) hF hI hγ hg hH' c.order hz hq
  rw [htt, hr'] at hup hlow hup'
  have hnn : 0 ≤ ∫ t in (q.t : ℝ)..q'.t, |hk G o j t| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
  obtain ⟨hupS, hlowS⟩ := stepZ_sums hc hHdef hD hnn hup hlow hup'
  exact ⟨by linarith, hz', hupS, hlowS⟩

/-- **The induction along the grid.** -/
private theorem rows_sound (hc : c.intOk G o = true) : ∀ (qs : List L1Point) (q : L1Point),
    (c.rows n (q :: qs)).ok = true → energyNorm F (zf G j q.t - cen q) ≤ q.r →
    ∃ tN : ℝ, (q.t : ℝ) ≤ tN ∧
      (∀ T, tN ≤ T → ∫ t in (q.t : ℝ)..T, |hk G o j t| ≤ (c.rows n (q :: qs)).up) ∧
      ((c.rows n (q :: qs)).low : ℝ) ≤ ∫ t in (q.t : ℝ)..tN, |hk G o j t|
  | [], q, hok, hz =>
    ⟨q.t, le_rfl, fun _ hT => tailOk_sound hF hI hγ hg hok hz hT, by simp [rows]⟩
  | q' :: qs, q, hok, hz => by
    rw [rows_cons, Bool.and_eq_true] at hok
    obtain ⟨hlt, hz', hupS, hlowS⟩ := stepZ_sound hF hI hγ hg hc hok.1 hz
    obtain ⟨tN, htN, hT, hL⟩ := rows_sound hc qs q' hok.2 hz'
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => |hk G o j t|) volume a b :=
      fun a b => continuous_hk.abs.intervalIntegrable a b
    refine ⟨tN, by linarith, fun T hTN => ?_, ?_⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ q'.t) (hint _ T), rows_cons]
      cast_linarith only [hupS, hT T hTN]
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ q'.t) (hint _ tN), rows_cons]
      cast_linarith only [hlowS, hL]

end Rows

/-- The real center of an accepted first point is `B eⱼ`. -/
private theorem cen_head {q : L1Point}
    (h : ratOfZ q.D q.c = List.ofFn fun i : Fin n => (G.B.getD i []).getD j 0) :
    cen q = G.toSystem.B *ᵥ Pi.single j 1 := by
  funext i
  rw [cen, h, mulVec_single_one]
  simp [realOfList, ofList_apply, RatLTI.toSystem, ofLists_apply, List.getD_eq_getElem?_getD]

/-- **Soundness of the `L¹` checker.** If the kernel accepts `c` for the model `G`, the output
`o`, the input `j` and the bounds `lo`, `hi`, then the entry `h t = (C exp (t A) B) o j` of the
response kernel of the real system of `G` is integrable on `(0, ∞)`, and
`lo ≤ ∫₀^∞ |h t| dt ≤ hi`. -/
theorem sound {lo hi : ℚ} (h : c.check G o j lo hi = true) :
    IntegrableOn (fun t => G.toSystem.responseKernel t o j) (Ioi 0) ∧
      (lo : ℝ) ≤ ∫ t in Ioi 0, |G.toSystem.responseKernel t o j| ∧
      ∫ t in Ioi 0, |G.toSystem.responseKernel t o j| ≤ hi := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hg⟩, hγ⟩, hc⟩, hhead⟩, hsums⟩ := h
  have hI := DecayCert.decayInequalities hd
  obtain ⟨F, hF⟩ := exists_dotProduct_mulVec_eq_norm_sq hI.posSemidef
  cases hp : c.points with
  | nil => rw [hp] at hhead; simp [headOk] at hhead
  | cons q qs =>
    rw [hp] at hhead hsums
    simp only [headOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhead
    obtain ⟨⟨⟨ht0, -⟩, hr0⟩, hcen⟩ := hhead
    obtain ⟨hok, hup, hlo⟩ : (c.rows n (q :: qs)).ok = true ∧ (c.rows n (q :: qs)).up ≤ hi ∧
        lo ≤ (c.rows n (q :: qs)).low := by
      revert hsums
      cases c.rows n (q :: qs)
      simp only [sumsOk, Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => ⟨h.1.1, h.1.2, h.2⟩
    have hz : energyNorm F (zf G j q.t - cen q) ≤ q.r := by
      rw [cen_head hcen, ht0]
      simp [zf, energyNorm, hr0]
    obtain ⟨tN, htN, hT, hL⟩ := rows_sound hF hI hγ hg hc qs q hok hz
    rw [ht0, Rat.cast_zero] at htN hT hL
    have hfun : (fun t => |G.toSystem.responseKernel t o j|) = fun t => |hk G o j t| := by
      funext t; rw [responseKernel_apply]
    obtain ⟨hint, hle⟩ := integrableOn_Ioi_and_integral_le_of_intervalIntegral_le
      (g := fun t => |hk G o j t|) (fun _ => abs_nonneg _)
      (fun T => continuous_hk.abs.integrableOn_Ioc) (I := (c.rows n (q :: qs)).up)
      (eventually_ge_atTop tN |>.mono hT)
    have hint' : IntegrableOn (fun t => G.toSystem.responseKernel t o j) (Ioi 0) := by
      refine hint.mono' (G.toSystem.continuous_responseKernel_apply o j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, responseKernel_apply]
    refine ⟨hint', ?_, ?_⟩
    · rw [hfun]
      refine le_trans (by exact_mod_cast hlo) (hL.trans ?_)
      rw [intervalIntegral.integral_of_le htN]
      exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        Ioc_subset_Ioi_self.eventuallySubset
    · rw [hfun]
      exact hle.trans (by exact_mod_cast hup)

end L1Cert

end Cslib.LinearAlgebra
