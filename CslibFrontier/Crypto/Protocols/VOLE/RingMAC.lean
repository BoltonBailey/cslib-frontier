/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.ZMod.PolynomialRoots
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod

/-!
# IT-MACs and masked multiplication checks over `ZMod n`

Over a field, a forged IT-MAC opening passes for at most one global key (`Basic.lean`). Hazay and
Yang [HazayYang2024] run IT-MACs over the ring `ZMod (N ^ ζ)` of Damgård–Jurik plaintexts, where
`N = p * q`. There a nonzero linear or quadratic polynomial can have many roots, and binding holds
only up to the smallest prime factor of the modulus.

This module covers three layers for ring VOLE IT-MACs:

1. **Root bounds and statistical binding** ([HazayYang2024], §5.1, Lemmas 3 and 4; locator not
   verified): for every modulus `n`, a forged opening `x' ≠ x` passes for at most `n / n.minFac`
   keys (probability `≤ 1 / n.minFac`) and a quadratic with nonzero leading coefficient has at most
   `2 * (n / n.minFac)` roots. Both bounds are attained by `ringMacGap n` for every `n > 1`, and
   specialize to `1 / p` and `2 * p ^ (ζ - 1) * q ^ ζ` for `n = (p * q) ^ ζ` with primes `p < q`.
2. **Masked multiplication check** ([HazayYang2024], §5.1, Equation (1); locator not verified):
   checking `z = x * y` with one extra authenticated random value `r` gives completeness over every
   commutative ring (`ringMulCheck_complete`), exact view simulation over every finite commutative
   ring
   (`ringMulCheckView_eq_simulate`), and `2 / n.minFac` soundness over `ZMod n`
   (`toOuterMeasure_ringMulCheck_le`, `toOuterMeasure_ringMulCheck_bind_le`).
3. **Concrete-security game lifting and tightness:** lifts the opening and masked-multiplication
   soundness and exact view simulation theorems into canonical `Game.SuccWithin` and
   `Game.IndistinguishableWithin` statements over arbitrary adversary classes and resource
   predicates `Within`, together with explicit `ringMacGap` adversaries attaining `1 / n.minFac`
   and `2 / n.minFac` exactly whenever `1 < n`.

These single-check ideal uniform-key statements do not formalize amortized batching across checks,
adaptive setup corruption, PPT simulator bounds, or full security of the protocols of
[HazayYang2024].

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.ringMacGap`: the residue `n / n.minFac` in `ZMod n`, attaining
  both root bounds.
* `Cslib.Crypto.Protocols.VOLE.ringMulCheckReply`,
  `Cslib.Crypto.Protocols.VOLE.RingMulCheckAccepts`: honest masked coefficients and verifier check.
* `Cslib.Crypto.Protocols.VOLE.ringMulCheckView`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheckSimulate`: honest view and simulator.
* `Cslib.Crypto.Protocols.VOLE.RingOpeningForger`,
  `Cslib.Crypto.Protocols.VOLE.ringVerifyOpeningGame`,
  `Cslib.Crypto.Protocols.VOLE.ringOpeningGapForger`: opening forgery game and tight adversary.
* `Cslib.Crypto.Protocols.VOLE.RingMulAdv`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheckGame`,
  `Cslib.Crypto.Protocols.VOLE.ringMulGapAdv`: multiplication soundness game and tight adversary.

## Main results

* `Cslib.Crypto.Protocols.VOLE.card_filter_mac_eq_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_voleVerifyOpening_le_minFac`,
  `Cslib.Crypto.Protocols.VOLE.card_filter_quadratic_eq_zero_le`,
  `Cslib.Crypto.Protocols.VOLE.card_filter_mac_ringMacGap`,
  `Cslib.Crypto.Protocols.VOLE.card_filter_quadratic_ringMacGap`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_voleVerifyOpening_le_inv_prime`,
  `Cslib.Crypto.Protocols.VOLE.card_filter_quadratic_eq_zero_le_mul_pow`: IT-MAC binding and
  quadratic root bounds, sharpness, and Damgård–Jurik specializations.
* `Cslib.Crypto.Protocols.VOLE.ringMulCheck_complete`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheckView_eq_simulate`,
  `Cslib.Crypto.Protocols.VOLE.card_filter_ringMulCheck_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_ringMulCheck_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_ringMulCheck_bind_le`: completeness, simulation, and
  soundness of the masked ring multiplication check.
* `Cslib.Crypto.Protocols.VOLE.succProbability_ringVerifyOpeningGame_le`,
  `Cslib.Crypto.Protocols.VOLE.ringVerifyOpening_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.ringVerifyOpening_inv_prime_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_ringMulCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheck_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheck_inv_prime_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.ringMulCheckView_indistinguishableWithin`: concrete `Game` bounds.
* `Cslib.Crypto.Protocols.VOLE.succProbability_ringVerifyOpeningGame_ringMacGap_eq`,
  `Cslib.Crypto.Protocols.VOLE.not_ringVerifyOpening_succWithin_lt`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_ringMulCheckGame_ringMacGap_eq`,
  `Cslib.Crypto.Protocols.VOLE.not_ringMulCheck_succWithin_lt`: tightness and non-vacuity
  refutations.

## References

* [C. Hazay, Y. Yang, *Toward Malicious Constant-Rate 2PC via Arithmetic
  Garbling*][HazayYang2024] (locator not verified)
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

section RingMAC

open Finset Polynomial Probability
open Cslib.ForMathlib.ZMod (card_filter_eval_eq_zero_le)
open scoped ENNReal

/-! ### IT-MAC binding over `ZMod n` -/

/-- **IT-MAC binding over `ZMod n`, counting form** ([HazayYang2024], §5.1, Lemma 3; locator not
verified). If the honest IT-MAC relation is `x * Δ + m` and a forger opens a different value
`x' ≠ x` with any tag `m'`, at most `n / n.minFac` global keys `Δ` accept the forgery. -/
theorem card_filter_mac_eq_le {n : ℕ} [NeZero n] {x x' : ZMod n} (m m' : ZMod n)
    (hne : x' ≠ x) :
    (Finset.univ.filter fun delta : ZMod n => x * delta + m = x' * delta + m').card ≤
      n / n.minFac := by
  classical
  let f : (ZMod n)[X] := C (x - x') * X + C (m - m')
  have hf : f ≠ 0 := fun h => sub_ne_zero.mpr hne.symm <| by
    simpa [f, coeff_C] using congrArg (fun p : (ZMod n)[X] => p.coeff 1) h
  have hsub : (Finset.univ.filter fun delta : ZMod n => x * delta + m = x' * delta + m') ⊆
      Finset.univ.filter fun delta : ZMod n => f.eval delta = 0 := fun delta hdelta => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, eval_add, eval_mul, eval_C,
      eval_X] at hdelta ⊢
    linear_combination hdelta
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ f.natDegree * (n / n.minFac) := card_filter_eval_eq_zero_le hf
    _ ≤ 1 * (n / n.minFac) := Nat.mul_le_mul_right _ natDegree_linear_le
    _ = n / n.minFac := one_mul _

/-- **IT-MAC binding over `ZMod n`** ([HazayYang2024], §5.1, Lemma 3; locator not verified). For
opened value vectors `x' ≠ x`, a forged opening passes verification under a uniform global key with
probability at most `1 / n.minFac`. For the Damgård–Jurik modulus `(p * q) ^ ζ` this is `1 / p`
(`toOuterMeasure_voleVerifyOpening_le_inv_prime`). This is the ring counterpart of
`toOuterMeasure_voleVerifyOpening_le`. -/
theorem toOuterMeasure_voleVerifyOpening_le_minFac {n k : ℕ} [NeZero n]
    {x v x' v' : Fin k → ZMod n} (hne : x' ≠ x) :
    (PMF.uniformOfFintype (ZMod n)).toOuterMeasure
      {delta : ZMod n | ∀ i, x i * delta + v i = x' i * delta + v' i} ≤
      1 / (n.minFac : ℝ≥0∞) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  calc _ ≤ (PMF.uniformOfFintype (ZMod n)).toOuterMeasure
        {delta : ZMod n | x i * delta + v i = x' i * delta + v' i} := by
        apply MeasureTheory.measure_mono
        exact fun _ h => h i
    _ ≤ ((1 : ℕ) : ℝ≥0∞) / (n.minFac : ℝ≥0∞) :=
        PMF.toOuterMeasure_uniformOfFintype_le_div (Nat.minFac_pos n) <| by
          rw [ZMod.card, one_mul]
          exact (Nat.mul_le_mul_left _ (card_filter_mac_eq_le (v i) (v' i) hi)).trans
            (Nat.mul_div_le n n.minFac)
    _ = 1 / (n.minFac : ℝ≥0∞) := by rw [Nat.cast_one]

/-! ### Quadratic root bound -/

/-- **Quadratic root bound over `ZMod n`** ([HazayYang2024], §5.1, Lemma 4; locator not
verified). A quadratic `a * χ ^ 2 + b * χ + c` with `a ≠ 0` has at most `2 * (n / n.minFac)` roots
in `ZMod n`. -/
theorem card_filter_quadratic_eq_zero_le {n : ℕ} [NeZero n] {a : ZMod n} (b c : ZMod n)
    (ha : a ≠ 0) :
    (Finset.univ.filter fun χ : ZMod n => a * χ ^ 2 + b * χ + c = 0).card ≤
      2 * (n / n.minFac) := by
  classical
  let f : (ZMod n)[X] := C a * X ^ 2 + C b * X + C c
  have hf : f ≠ 0 := fun h => ha <| by
    simpa [f] using congrArg (fun p : (ZMod n)[X] => p.coeff 2) h
  have hsub : (Finset.univ.filter fun χ : ZMod n => a * χ ^ 2 + b * χ + c = 0) ⊆
      Finset.univ.filter fun χ : ZMod n => f.eval χ = 0 := fun χ hχ => by simpa [f] using hχ
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ f.natDegree * (n / n.minFac) := card_filter_eval_eq_zero_le hf
    _ ≤ 2 * (n / n.minFac) := Nat.mul_le_mul_right _ natDegree_quadratic_le

/-! ### Sharpness -/

/-- The residue `n / n.minFac` in `ZMod n`. It is nonzero for `n > 1`
(`ringMacGap_ne_zero`), and a nonzero value gap of this size attains both bounds above. -/
@[expose] def ringMacGap (n : ℕ) : ZMod n :=
  ((n / n.minFac : ℕ) : ZMod n)

/-- `ringMacGap n * y = 0` exactly when `y` vanishes modulo the smallest prime factor of `n`. -/
theorem ringMacGap_mul_eq_zero_iff {n : ℕ} [NeZero n] (y : ZMod n) :
    ringMacGap n * y = 0 ↔ ZMod.castHom (Nat.minFac_dvd n) (ZMod n.minFac) y = 0 := by
  have hd : 0 < n / n.minFac :=
    Nat.div_pos (Nat.minFac_le (Nat.pos_of_ne_zero (NeZero.ne n))) (Nat.minFac_pos n)
  have hy : ringMacGap n * y = ((n / n.minFac * y.val : ℕ) : ZMod n) := by
    rw [ringMacGap, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hy, ZMod.natCast_eq_zero_iff, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.natCast_eq_zero_iff, ← Nat.mul_dvd_mul_iff_left hd (b := n.minFac) (c := y.val),
    Nat.div_mul_cancel (Nat.minFac_dvd n)]

/-- For `n > 1`, `ringMacGap n` is nonzero. -/
theorem ringMacGap_ne_zero {n : ℕ} (hn : 1 < n) : ringMacGap n ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n.minFac) := ⟨(Nat.minFac_prime (by omega)).one_lt⟩
  exact fun h => one_ne_zero <| by
    simpa only [map_one] using (ringMacGap_mul_eq_zero_iff (1 : ZMod n)).1 (by simp [h])

/-- **Lemma 3 is sharp.** Shifting the value by `ringMacGap n` leaves exactly `n / n.minFac`
accepting keys. -/
theorem card_filter_mac_ringMacGap {n : ℕ} [NeZero n] (x m : ZMod n) :
    (Finset.univ.filter fun delta : ZMod n =>
      x * delta + m = (x + ringMacGap n) * delta + m).card = n / n.minFac := by
  classical
  rw [← Cslib.ForMathlib.ZMod.card_filter_castHom_eq (Nat.minFac_dvd n) 0]
  congr 1
  ext delta
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← ringMacGap_mul_eq_zero_iff]
  constructor <;> intro h <;> linear_combination -h

/-- **Lemma 4 is sharp.** For `n > 1`, the quadratic `g * χ ^ 2 - g * χ` with
`g = ringMacGap n ≠ 0` has exactly `2 * (n / n.minFac)` roots: the residues that are `0` or `1`
modulo `n.minFac`. -/
theorem card_filter_quadratic_ringMacGap {n : ℕ} [NeZero n] (hn : 1 < n) :
    (Finset.univ.filter fun χ : ZMod n =>
      ringMacGap n * χ ^ 2 + -ringMacGap n * χ + 0 = 0).card = 2 * (n / n.minFac) := by
  classical
  have : Fact n.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  set g := ZMod.castHom (Nat.minFac_dvd n) (ZMod n.minFac)
  rw [Finset.card_filter_eq_add Finset.univ (p := fun χ : ZMod n => g χ = 0)
      (q := fun χ : ZMod n => g χ = 1) (fun χ _ => by
        rw [show ringMacGap n * χ ^ 2 + -ringMacGap n * χ + 0 = ringMacGap n * (χ * (χ - 1)) by
          ring, ringMacGap_mul_eq_zero_iff, map_mul, map_sub, map_one, mul_eq_zero, sub_eq_zero])
      (fun _ _ h0 h1 => zero_ne_one (h0.symm.trans h1)),
    Cslib.ForMathlib.ZMod.card_filter_castHom_eq (Nat.minFac_dvd n),
    Cslib.ForMathlib.ZMod.card_filter_castHom_eq (Nat.minFac_dvd n), two_mul]

/-! ### Damgård–Jurik moduli -/

/-- For primes `p < q` and `ζ ≠ 0`, the bound `n / n.minFac` at `n = (p * q) ^ ζ` is
`p ^ (ζ - 1) * q ^ ζ`. -/
theorem mul_pow_div_minFac {p q ζ : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hζ : ζ ≠ 0) :
    (p * q) ^ ζ / ((p * q) ^ ζ).minFac = p ^ (ζ - 1) * q ^ ζ := by
  rw [Cslib.ForMathlib.Nat.minFac_mul_pow hp hq hpq hζ, mul_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hζ
  rw [pow_succ' p k, Nat.succ_sub_one, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]

/-- **IT-MAC binding for Damgård–Jurik moduli** ([HazayYang2024], §5.1, Lemma 3, in the paper's
form; locator not verified). Over `ZMod ((p * q) ^ ζ)` with primes `p < q`, a forged opening
`x' ≠ x` passes under a uniform key with probability at most `1 / p`. -/
theorem toOuterMeasure_voleVerifyOpening_le_inv_prime {p q ζ k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hζ : ζ ≠ 0) [NeZero ((p * q) ^ ζ)] {x v x' v' : Fin k → ZMod ((p * q) ^ ζ)}
    (hne : x' ≠ x) :
    (PMF.uniformOfFintype (ZMod ((p * q) ^ ζ))).toOuterMeasure
      {delta | ∀ i, x i * delta + v i = x' i * delta + v' i} ≤ 1 / (p : ℝ≥0∞) := by
  have h := toOuterMeasure_voleVerifyOpening_le_minFac (v := v) (v' := v') hne
  rwa [Cslib.ForMathlib.Nat.minFac_mul_pow hp hq hpq hζ] at h

/-- **Quadratic root bound for Damgård–Jurik moduli** ([HazayYang2024], §5.1, Lemma 4, in the
paper's form; locator not verified). Over `ZMod ((p * q) ^ ζ)` with primes `p < q`, a quadratic
with nonzero leading coefficient has at most `2 * p ^ (ζ - 1) * q ^ ζ` roots. -/
theorem card_filter_quadratic_eq_zero_le_mul_pow {p q ζ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hζ : ζ ≠ 0) [NeZero ((p * q) ^ ζ)] {a : ZMod ((p * q) ^ ζ)}
    (b c : ZMod ((p * q) ^ ζ)) (ha : a ≠ 0) :
    #{χ : ZMod ((p * q) ^ ζ) | a * χ ^ 2 + b * χ + c = 0} ≤ 2 * p ^ (ζ - 1) * q ^ ζ := by
  have h := card_filter_quadratic_eq_zero_le b c ha
  rwa [mul_pow_div_minFac hp hq hpq hζ, ← mul_assoc] at h

end RingMAC

section RingMulCheck

open Probability
open scoped ENNReal

section CommRing

variable {R : Type*} [CommRing R]

/-- The honest masked coefficients `(c₁, c₀)` of [HazayYang2024], §5.1, Equation (1) (locator not
verified), for authenticated values `x`, `y`, `z` with MAC masks `m_x`, `m_y`, `m_z` and an extra
authenticated random value `r` with mask `m_r`. -/
@[expose] def ringMulCheckReply (x m_x y m_y m_z r m_r : R) : R × R :=
  (voleMulCrossTerm x m_x y m_y m_z + r, voleMulConstTerm m_x m_y + m_r)

/-- The verifier's equation `k_r + k_x * k_y - k_z * Δ = c₁ * Δ + c₀` on keys
`k_x`, `k_y`, `k_z`, `k_r`, global key `Δ` and received coefficients `reply = (c₁, c₀)`. -/
@[expose] def RingMulCheckAccepts (k_x k_y k_z k_r delta : R) (reply : R × R) : Prop :=
  k_r + k_x * k_y - k_z * delta = reply.1 * delta + reply.2

instance [DecidableEq R] (k_x k_y k_z k_r delta : R) (reply : R × R) :
    Decidable (RingMulCheckAccepts k_x k_y k_z k_r delta reply) :=
  inferInstanceAs (Decidable (_ = _))

/-- **Completeness.** If `x * y = z`, the honest coefficients pass the check under every key. -/
theorem ringMulCheck_complete {x y z : R} (m_x m_y m_z r m_r delta : R) (hxyz : x * y = z) :
    RingMulCheckAccepts (x * delta + m_x) (y * delta + m_y) (z * delta + m_z) (r * delta + m_r)
      delta (ringMulCheckReply x m_x y m_y m_z r m_r) := by
  unfold RingMulCheckAccepts ringMulCheckReply
  have h := voleMulCheck (v_x := m_x) (v_y := m_y) (v_z := m_z) (delta := delta) rfl rfl rfl hxyz
  dsimp only
  linear_combination h

/-- The verifier's view `(k_r, c₁, c₀)` of an honest run, as a function of the mask
`rm = (r, m_r)`. The keys `k_x`, `k_y`, `k_z` and `Δ` are fixed by the setup. -/
@[expose] def ringMulCheckView (x m_x y m_y m_z delta : R) (rm : R × R) : R × R × R :=
  (rm.1 * delta + rm.2, ringMulCheckReply x m_x y m_y m_z rm.1 rm.2)

/-- The simulator's view: `(k_r, c₁)` is the given pair and `c₀` is the unique value that
satisfies the verifier's equation for the keys `k_x`, `k_y`, `k_z` and `Δ`. -/
@[expose] def ringMulCheckSimulate (k_x k_y k_z delta : R) (kc : R × R) : R × R × R :=
  (kc.1, kc.2, kc.1 + k_x * k_y - k_z * delta - kc.2 * delta)

/-- The simulated view always satisfies the verifier's equation. -/
theorem ringMulCheckSimulate_accepts (k_x k_y k_z delta : R) (kc : R × R) :
    RingMulCheckAccepts k_x k_y k_z (ringMulCheckSimulate k_x k_y k_z delta kc).1 delta
      (ringMulCheckSimulate k_x k_y k_z delta kc).2 := by
  unfold RingMulCheckAccepts ringMulCheckSimulate
  ring

/-- **Exact simulation of the verifier's view.** If `x * y = z`, then under a uniform mask
`(r, m_r)` the honest view `(k_r, c₁, c₀)` has the simulator's distribution, which uses only the
keys and `Δ`. This holds for every key `Δ` and every finite commutative ring. -/
theorem ringMulCheckView_eq_simulate [Fintype R] [Nonempty R] {x y z : R}
    (m_x m_y m_z delta : R) (hxyz : x * y = z) :
    (PMF.uniformOfFintype (R × R)).map (ringMulCheckView x m_x y m_y m_z delta) =
      (PMF.uniformOfFintype (R × R)).map
        (ringMulCheckSimulate (x * delta + m_x) (y * delta + m_y) (z * delta + m_z) delta) := by
  relabel_uniform (fun rm => (rm.1 * delta + rm.2, voleMulCrossTerm x m_x y m_y m_z + rm.1)) with rm
  have h := ringMulCheck_complete m_x m_y m_z rm.1 rm.2 delta hxyz
  unfold RingMulCheckAccepts at h
  simp only [ringMulCheckView, ringMulCheckSimulate, ringMulCheckReply,
    Prod.mk.injEq, true_and] at h ⊢
  linear_combination -h

end CommRing

section ZMod

variable {n : ℕ} [NeZero n]

/-- **Soundness, counting form.** If `x * y ≠ z`, then for any fixed masks and any fixed
coefficients `reply`, at most `2 * (n / n.minFac)` keys `Δ ∈ ZMod n` accept. -/
theorem card_filter_ringMulCheck_le {x y z : ZMod n} (m_x m_y m_z r m_r : ZMod n)
    (reply : ZMod n × ZMod n) (hfalse : x * y ≠ z) :
    (Finset.univ.filter fun delta : ZMod n =>
      RingMulCheckAccepts (x * delta + m_x) (y * delta + m_y) (z * delta + m_z)
        (r * delta + m_r) delta reply).card ≤ 2 * (n / n.minFac) := by
  classical
  refine le_trans (Finset.card_le_card fun delta hdelta => ?_)
    (card_filter_quadratic_eq_zero_le (voleMulCrossTerm x m_x y m_y m_z + r - reply.1)
      (voleMulConstTerm m_x m_y + m_r - reply.2) (sub_ne_zero.mpr hfalse))
  rw [Finset.mem_filter, RingMulCheckAccepts] at hdelta
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  linear_combination hdelta.2 - voleMulCheck_sub_eq (x := x) (y := y) (z := z)
    (v_x := m_x) (v_y := m_y) (v_z := m_z) (delta := delta) rfl rfl rfl

/-- **Soundness.** If `x * y ≠ z`, then for any fixed masks and coefficients the check accepts
under a uniform key with probability at most `2 / n.minFac`. -/
theorem toOuterMeasure_ringMulCheck_le {x y z : ZMod n} (m_x m_y m_z r m_r : ZMod n)
    (reply : ZMod n × ZMod n) (hfalse : x * y ≠ z) :
    (PMF.uniformOfFintype (ZMod n)).toOuterMeasure
      {delta | RingMulCheckAccepts (x * delta + m_x) (y * delta + m_y) (z * delta + m_z)
        (r * delta + m_r) delta reply} ≤ 2 / (n.minFac : ℝ≥0∞) := by
  classical
  have h := PMF.toOuterMeasure_uniformOfFintype_le_div (α := ZMod n) (A := 2)
    (B := n.minFac) (P := fun delta => RingMulCheckAccepts (x * delta + m_x) (y * delta + m_y)
      (z * delta + m_z) (r * delta + m_r) delta reply) (Nat.minFac_pos n) (by
    rw [ZMod.card]
    calc n.minFac * _ ≤ n.minFac * (2 * (n / n.minFac)) :=
          Nat.mul_le_mul_left _ (card_filter_ringMulCheck_le m_x m_y m_z r m_r reply hfalse)
      _ = 2 * (n.minFac * (n / n.minFac)) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left _ (Nat.mul_div_le n n.minFac))
  exact_mod_cast h

/-- **Soundness against a randomized prover.** The prover's state `s`, drawn before the
independent uniform key, determines the values, masks and coefficients. The bad event includes
the false multiplication, so no assumption on the prover's distribution is needed. The prover
sees neither the key nor the verifier's keys before committing to its coefficients. -/
theorem toOuterMeasure_ringMulCheck_bind_le {S : Type} (prover : PMF S)
    (x y z m_x m_y m_z r m_r : S → ZMod n) (reply : S → ZMod n × ZMod n) :
    (do
      let s ← prover
      let delta ← PMF.uniformOfFintype (ZMod n)
      return (s, delta)).toOuterMeasure
      {sd : S × ZMod n | x sd.1 * y sd.1 ≠ z sd.1 ∧
        RingMulCheckAccepts (x sd.1 * sd.2 + m_x sd.1) (y sd.1 * sd.2 + m_y sd.1)
          (z sd.1 * sd.2 + m_z sd.1) (r sd.1 * sd.2 + m_r sd.1) sd.2 (reply sd.1)} ≤
        2 / (n.minFac : ℝ≥0∞) := by
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.toOuterMeasure_bind_apply]
  refine PMF.tsum_mul_le_of_forall_le prover fun s => ?_
  change ((PMF.uniformOfFintype (ZMod n)).map fun delta => (s, delta)).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hfalse : x s * y s ≠ z s
  · exact (MeasureTheory.measure_mono fun _ h => And.right h).trans
      (toOuterMeasure_ringMulCheck_le (m_x s) (m_y s) (m_z s) (r s) (m_r s) (reply s) hfalse)
  · simp [hfalse]

end ZMod

end RingMulCheck

section RingConcrete

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

private theorem succProbability_eq_div_minFac {n A : ℕ} [NeZero n] {P : ZMod n → Prop}
    [DecidablePred P] (hcard : (Finset.univ.filter P).card = A * (n / n.minFac)) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod n)).map fun delta => decide (P delta)) =
      (A : ℝ≥0) / (n.minFac : ℝ≥0) := by
  classical
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmin0 : (n.minFac : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.minFac_pos n).ne'
  rw [Game.succProbability_map_eq_toOuterMeasure,
    show {delta : ZMod n | decide (P delta) = true} = {delta | P delta} from
      Set.ext fun _ => decide_eq_true_iff,
    PMF.toOuterMeasure_uniformOfFintype, ZMod.card,
    show Finset.univ.filter (· ∈ {delta : ZMod n | P delta}) = Finset.univ.filter P from rfl,
    hcard, Nat.cast_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul, ← ENNReal.coe_inv hn0, ← ENNReal.coe_mul, ENNReal.toNNReal_coe,
    ← div_eq_mul_inv, div_eq_div_iff hn0 hmin0]
  have hdiv : ((n / n.minFac : ℕ) : ℝ≥0) * (n.minFac : ℝ≥0) = (n : ℝ≥0) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.minFac_dvd n)
  calc (A : ℝ≥0) * ((n / n.minFac : ℕ) : ℝ≥0) * (n.minFac : ℝ≥0)
      = (A : ℝ≥0) * (((n / n.minFac : ℕ) : ℝ≥0) * (n.minFac : ℝ≥0)) := by ring
    _ = (A : ℝ≥0) * (n : ℝ≥0) := by rw [hdiv]

/-! ### IT-MAC opening soundness over `ZMod n` (`1 / n.minFac` & `1 / p`) -/

/-- Bundled honest and forged IT-MAC openings over `ZMod n`. -/
structure RingOpeningForger (n k : ℕ) where
  /-- Honest opened witness vector. -/
  x : Fin k → ZMod n
  /-- Honest MAC tag mask vector. -/
  v : Fin k → ZMod n
  /-- Forged witness vector. -/
  x' : Fin k → ZMod n
  /-- Forged MAC tag mask vector. -/
  v' : Fin k → ZMod n

/-- Soundness experiment for an IT-MAC opening forgery (`f.x' ≠ f.x`) over `ZMod n` under a
uniform key `Δ`. -/
@[expose] noncomputable def ringVerifyOpeningGame (n k : ℕ) [NeZero n]
    (f : RingOpeningForger n k) : Game :=
  (PMF.uniformOfFintype (ZMod n)).map fun delta =>
    decide (f.x' ≠ f.x ∧ ∀ i, f.x i * delta + f.v i = f.x' i * delta + f.v' i)

/-- Concrete `1 / n.minFac` opening soundness bound for `ringVerifyOpeningGame`. -/
theorem succProbability_ringVerifyOpeningGame_le {n k : ℕ} [NeZero n]
    (f : RingOpeningForger n k) :
    Game.succProbability (ringVerifyOpeningGame n k f) ≤ 1 / (n.minFac : ℝ≥0) := by
  by_cases hne : f.x' ≠ f.x
  · rw [ringVerifyOpeningGame, Game.succProbability_map_le_iff_toOuterMeasure_le,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.minFac_pos n).ne'), ENNReal.coe_one,
      ENNReal.coe_natCast]
    exact le_trans (MeasureTheory.measure_mono fun _ hd => (decide_eq_true_eq.mp hd).2)
      (toOuterMeasure_voleVerifyOpening_le_minFac (v := f.v) (v' := f.v') hne)
  · rw [Game.succProbability_eq_zero_iff.mpr (by
      simp only [ringVerifyOpeningGame, hne, false_and, decide_false]
      exact PMF.map_const _ _)]
    exact zero_le

/-- **Concrete `1 / (n κ).minFac` `Game.SuccWithin` bound for IT-MAC opening over `ZMod (n κ)`**
(`[HazayYang2024]`, §5.1, Lemma 3; locator not verified). -/
theorem ringVerifyOpening_succWithin {Adversary Resource : Type*}
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)]
    (forger : Adversary → ∀ κ, RingOpeningForger (n κ) (k κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringVerifyOpeningGame (n κ) (k κ) (forger A κ))
      Within (fun κ _ => 1 / ((n κ).minFac : ℝ≥0)) :=
  fun κ _ A _ => succProbability_ringVerifyOpeningGame_le (forger A κ)

/-- **Damgård–Jurik `1 / p κ` `Game.SuccWithin` specialization** (`[HazayYang2024]`, §5.1,
Lemma 3; locator not verified) for modulus family `(p κ * q κ) ^ ζ κ` with primes `p κ < q κ` and
`ζ κ ≠ 0`. -/
theorem ringVerifyOpening_inv_prime_succWithin {Adversary Resource : Type*}
    {p q ζ k : ℕ → ℕ} (hp : ∀ κ, (p κ).Prime) (hq : ∀ κ, (q κ).Prime)
    (hpq : ∀ κ, p κ < q κ) (hζ : ∀ κ, ζ κ ≠ 0)
    [∀ κ, NeZero ((p κ * q κ) ^ ζ κ)]
    (forger : Adversary → ∀ κ, RingOpeningForger ((p κ * q κ) ^ ζ κ) (k κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringVerifyOpeningGame ((p κ * q κ) ^ ζ κ) (k κ) (forger A κ))
      Within (fun κ _ => 1 / (p κ : ℝ≥0)) := by
  intro κ r A hw
  have h := ringVerifyOpening_succWithin forger Within κ r A hw
  dsimp only at h ⊢
  rwa [Cslib.ForMathlib.Nat.minFac_mul_pow (hp κ) (hq κ) (hpq κ) (hζ κ)] at h

/-! ### Masked ring multiplication check (`2 / n.minFac`, `2 / p`, & `0`-error simulation) -/

/-- Randomized prover state and affine coefficients for `RingMulCheckAccepts` over `ZMod n`. -/
structure RingMulAdv (n : ℕ) (S : Type) where
  /-- Prover internal state distribution. -/
  prover : PMF S
  /-- Left multiplicand chosen by state `s`. -/
  x : S → ZMod n
  /-- Right multiplicand chosen by state `s`. -/
  y : S → ZMod n
  /-- Claimed product chosen by state `s`. -/
  z : S → ZMod n
  /-- Mask on `x` chosen by state `s`. -/
  mX : S → ZMod n
  /-- Mask on `y` chosen by state `s`. -/
  mY : S → ZMod n
  /-- Mask on `z` chosen by state `s`. -/
  mZ : S → ZMod n
  /-- Fresh auxiliary random value `r` chosen by state `s`. -/
  r : S → ZMod n
  /-- Mask on `r` chosen by state `s`. -/
  mR : S → ZMod n
  /-- Prover's affine reply `(c₁, c₀)` chosen by state `s`. -/
  reply : S → ZMod n × ZMod n

/-- Soundness experiment for `RingMulCheckAccepts` over `ZMod n` under a uniform key `Δ`. -/
@[expose] noncomputable def ringMulCheckGame {n : ℕ} [NeZero n] {S : Type}
    (c : RingMulAdv n S) : Game := do
  let s ← c.prover
  let delta ← PMF.uniformOfFintype (ZMod n)
  return decide (c.x s * c.y s ≠ c.z s ∧
    RingMulCheckAccepts (c.x s * delta + c.mX s) (c.y s * delta + c.mY s)
      (c.z s * delta + c.mZ s) (c.r s * delta + c.mR s) delta (c.reply s))

/-- Concrete `2 / n.minFac` soundness bound for `ringMulCheckGame`. -/
theorem succProbability_ringMulCheckGame_le {n : ℕ} [NeZero n] {S : Type}
    (c : RingMulAdv n S) :
    Game.succProbability (ringMulCheckGame c) ≤ 2 / (n.minFac : ℝ≥0) := by
  have hmap : ringMulCheckGame c =
      (do let s ← c.prover; let delta ← PMF.uniformOfFintype (ZMod n); return (s, delta)).map
        fun sd : S × ZMod n => decide (c.x sd.1 * c.y sd.1 ≠ c.z sd.1 ∧
          RingMulCheckAccepts (c.x sd.1 * sd.2 + c.mX sd.1) (c.y sd.1 * sd.2 + c.mY sd.1)
            (c.z sd.1 * sd.2 + c.mZ sd.1) (c.r sd.1 * sd.2 + c.mR sd.1) sd.2
            (c.reply sd.1)) := by
    simp only [ringMulCheckGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hmap, Game.succProbability_map_le_iff_toOuterMeasure_le]
  simpa only [decide_eq_true_eq, ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.minFac_pos n).ne'),
    ENNReal.coe_ofNat, ENNReal.coe_natCast] using
    toOuterMeasure_ringMulCheck_bind_le c.prover c.x c.y c.z c.mX c.mY c.mZ c.r c.mR c.reply

/-- **Concrete `2 / (n κ).minFac` `Game.SuccWithin` bound for `ringMulCheckGame`**
(`[HazayYang2024]`, §5.1, Lemma 4; locator not verified). -/
theorem ringMulCheck_succWithin {Adversary Resource : Type*}
    {n : ℕ → ℕ} [∀ κ, NeZero (n κ)] {S : ℕ → Type}
    (strategy : Adversary → ∀ κ, RingMulAdv (n κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringMulCheckGame (strategy A κ))
      Within (fun κ _ => 2 / ((n κ).minFac : ℝ≥0)) :=
  fun κ _ A _ => succProbability_ringMulCheckGame_le (strategy A κ)

/-- **Damgård–Jurik `2 / p κ` `Game.SuccWithin` specialization** (`[HazayYang2024]`, §5.1,
Lemma 4; locator not verified) for `ringMulCheckGame` over `ZMod ((p κ * q κ) ^ ζ κ)`. -/
theorem ringMulCheck_inv_prime_succWithin {Adversary Resource : Type*}
    {p q ζ : ℕ → ℕ} (hp : ∀ κ, (p κ).Prime) (hq : ∀ κ, (q κ).Prime)
    (hpq : ∀ κ, p κ < q κ) (hζ : ∀ κ, ζ κ ≠ 0)
    [∀ κ, NeZero ((p κ * q κ) ^ ζ κ)] {S : ℕ → Type}
    (strategy : Adversary → ∀ κ, RingMulAdv ((p κ * q κ) ^ ζ κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ringMulCheckGame (strategy A κ))
      Within (fun κ _ => 2 / (p κ : ℝ≥0)) := by
  intro κ r A hw
  have h := ringMulCheck_succWithin strategy Within κ r A hw
  dsimp only at h ⊢
  rwa [Cslib.ForMathlib.Nat.minFac_mul_pow (hp κ) (hq κ) (hpq κ) (hζ κ)] at h

/-- **Concrete `0`-error `Game.IndistinguishableWithin` simulation** of `ringMulCheckView`
against `ringMulCheckSimulate` over arbitrary finite commutative ring families `R`. -/
theorem ringMulCheckView_indistinguishableWithin {Resource : Type*}
    {R : ℕ → Type*} [∀ κ, CommRing (R κ)] [∀ κ, Fintype (R κ)] [∀ κ, Nonempty (R κ)]
    (x y z m_x m_y m_z delta : ∀ κ, R κ) (hxyz : ∀ κ, x κ * y κ = z κ)
    (Within : ℕ → Resource → (∀ κ, R κ × R κ × R κ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ((PMF.uniformOfFintype (R κ × R κ)).map
        (ringMulCheckView (x κ) (m_x κ) (y κ) (m_y κ) (m_z κ) (delta κ))).bind
          fun v => ProbComp.eval (D κ v))
      (fun D κ => ((PMF.uniformOfFintype (R κ × R κ)).map
        (ringMulCheckSimulate (x κ * delta κ + m_x κ) (y κ * delta κ + m_y κ)
          (z κ * delta κ + m_z κ) (delta κ))).bind fun v => ProbComp.eval (D κ v))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ringMulCheckView_eq_simulate (m_x κ) (m_y κ) (m_z κ) (delta κ) (hxyz κ)]
    exact (Game.advantage_self _).le

/-! ### Sharpness and non-vacuity via `ringMacGap` -/

/-- Explicit IT-MAC opening forgery shifting `x` by `ringMacGap n` with matching mask `m`. -/
@[expose] def ringOpeningGapForger (n k : ℕ) [NeZero k] (x m : Fin k → ZMod n) :
    RingOpeningForger n k where
  x := x
  v := m
  x' := fun i => if i = 0 then x 0 + ringMacGap n else x i
  v' := m

/-- Exact `1 / n.minFac` opening probability attained by `ringOpeningGapForger` whenever
`1 < n`. -/
theorem succProbability_ringVerifyOpeningGame_ringMacGap_eq {n k : ℕ} [NeZero n] [NeZero k]
    (hn : 1 < n) (x m : Fin k → ZMod n) :
    Game.succProbability (ringVerifyOpeningGame n k (ringOpeningGapForger n k x m)) =
      1 / (n.minFac : ℝ≥0) := by
  have hne : (ringOpeningGapForger n k x m).x' ≠ (ringOpeningGapForger n k x m).x := by
    intro heq
    have h0 := congrFun heq 0
    simp only [ringOpeningGapForger, ↓reduceIte] at h0
    exact ringMacGap_ne_zero hn (add_eq_left.mp h0)
  have hev : ringVerifyOpeningGame n k (ringOpeningGapForger n k x m) =
      (PMF.uniformOfFintype (ZMod n)).map
        fun delta => decide (x 0 * delta + m 0 = (x 0 + ringMacGap n) * delta + m 0) := by
    unfold ringVerifyOpeningGame ringOpeningGapForger
    congr 1 with delta
    congr 2
    apply propext
    constructor
    · rintro ⟨_, h⟩
      simpa using h 0
    · intro h
      refine ⟨hne, fun i => ?_⟩
      by_cases hi : i = 0
      · subst hi; exact h
      · simp [hi]
  rw [hev]
  have hcard := card_filter_mac_ringMacGap (x 0) (m 0)
  rw [← one_mul (n / n.minFac)] at hcard
  simpa using succProbability_eq_div_minFac hcard

/-- **Non-vacuity refutation for composite-ring opening soundness:** over any modulus/dimension
families `n, k`, arbitrary `{Adversary Resource}`, and any predicate `Within` admitting `A₀` at
`(κ₀, r₀)` with `forger A₀ κ₀ = ringOpeningGapForger (n κ₀) (k κ₀) x₀ m₀` and `1 < n κ₀`, no
`Game.SuccWithin` bound strictly below `1 / (n κ₀).minFac` at `(κ₀, r₀)` can hold. -/
theorem not_ringVerifyOpening_succWithin_lt {Adversary Resource : Type*}
    {n k : ℕ → ℕ} [∀ κ, NeZero (n κ)] [∀ κ, NeZero (k κ)]
    (forger : Adversary → ∀ κ, RingOpeningForger (n κ) (k κ))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {κ₀ : ℕ} {r₀ : Resource} (x₀ m₀ : Fin (k κ₀) → ZMod (n κ₀))
    (hn : 1 < n κ₀) (A₀ : Adversary) (hA : Within κ₀ r₀ A₀)
    (hforger : forger A₀ κ₀ = ringOpeningGapForger (n κ₀) (k κ₀) x₀ m₀)
    (hε : ε κ₀ r₀ < 1 / ((n κ₀).minFac : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun A κ => ringVerifyOpeningGame (n κ) (k κ) (forger A κ)) Within ε := by
  intro h
  have hle := h κ₀ r₀ A₀ hA
  dsimp only at hle
  rw [hforger, succProbability_ringVerifyOpeningGame_ringMacGap_eq hn] at hle
  exact not_lt_of_ge hle hε

/-- Explicit ring multiplication prover claiming `(ringMacGap n) * 1 = 0` with zero masks and
reply `(ringMacGap n, 0)`: accepts iff `ringMacGap n * Δ ^ 2 - ringMacGap n * Δ = 0`. -/
@[expose] noncomputable def ringMulGapAdv (n : ℕ) : RingMulAdv n Unit where
  prover := PMF.pure ()
  x _ := ringMacGap n
  y _ := 1
  z _ := 0
  mX _ := 0
  mY _ := 0
  mZ _ := 0
  r _ := 0
  mR _ := 0
  reply _ := (ringMacGap n, 0)

/-- Exact `2 / n.minFac` probability attained by `ringMulGapAdv n` whenever `1 < n`. -/
theorem succProbability_ringMulCheckGame_ringMacGap_eq {n : ℕ} [NeZero n] (hn : 1 < n) :
    Game.succProbability (ringMulCheckGame (ringMulGapAdv n)) = 2 / (n.minFac : ℝ≥0) := by
  have hgap : ringMacGap n * 1 ≠ (0 : ZMod n) := by
    simpa only [mul_one] using ringMacGap_ne_zero hn
  have hev : ringMulCheckGame (ringMulGapAdv n) =
      (PMF.uniformOfFintype (ZMod n)).map
        fun delta : ZMod n =>
          decide (ringMacGap n * delta ^ 2 + -ringMacGap n * delta + 0 = 0) := by
    simp only [ringMulCheckGame, ringMulGapAdv, RingMulCheckAccepts, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, hgap, ne_eq, not_false_eq_true, true_and]
    refine congrArg (fun f => (PMF.uniformOfFintype (ZMod n)).map f) (funext fun delta => ?_)
    rw [decide_eq_decide]
    constructor <;> intro h <;> linear_combination h
  rw [hev]
  simpa using succProbability_eq_div_minFac (card_filter_quadratic_ringMacGap hn)

/-- **Non-vacuity refutation for composite-ring multiplication soundness:** over any modulus
family `n`, arbitrary `{Adversary Resource}`, and any predicate `Within` admitting `A₀` at
`(κ₀, r₀)` with `strategy A₀ κ₀ = ringMulGapAdv (n κ₀)` and `1 < n κ₀`, no `Game.SuccWithin`
bound strictly below `2 / (n κ₀).minFac` at `(κ₀, r₀)` can hold. -/
theorem not_ringMulCheck_succWithin_lt {Adversary Resource : Type*}
    {n : ℕ → ℕ} [∀ κ, NeZero (n κ)]
    (strategy : Adversary → ∀ κ, RingMulAdv (n κ) Unit)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {κ₀ : ℕ} {r₀ : Resource} (hn : 1 < n κ₀) (A₀ : Adversary) (hA : Within κ₀ r₀ A₀)
    (hstrat : strategy A₀ κ₀ = ringMulGapAdv (n κ₀))
    (hε : ε κ₀ r₀ < 2 / ((n κ₀).minFac : ℝ≥0)) :
    ¬ Game.SuccWithin (fun A κ => ringMulCheckGame (strategy A κ)) Within ε := by
  intro h
  have hle := h κ₀ r₀ A₀ hA
  dsimp only at hle
  rw [hstrat, succProbability_ringMulCheckGame_ringMacGap_eq hn] at hle
  exact not_lt_of_ge hle hε

end RingConcrete

end Cslib.Crypto.Protocols.VOLE
