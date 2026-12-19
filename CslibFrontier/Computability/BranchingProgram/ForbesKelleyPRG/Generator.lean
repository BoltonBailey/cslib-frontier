/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.MultiRound
public import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.Internal.MatrixTruncation
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Forbes–Kelley generator, seed-length bound, and existential corollaries

Defines the concrete parameter schedule (`fkRounds`, `fkFieldDeg`, `fkHalfIndep`, `fkBiasDeg`,
`fkSeedLen`) and algebraic Forbes–Kelley generator `fkGen` (instantiating `fkGenOf` with
`polyKWiseGen` and `Powering.poweringBits`), and proves the polylogarithmic seed bound
`fkSeedLen_le`, the algebraic fooling theorem `fkGen_fools_evalPerm`, and the non-explicit
existential corollaries `exists_forbesKelleyPRG` and `exists_forbesKelleyPRG_logBound`.

## Main definitions

* `Cslib.BranchingPrograms.fkRounds`, `Cslib.BranchingPrograms.fkFieldDeg`,
  `Cslib.BranchingPrograms.fkHalfIndep`, `Cslib.BranchingPrograms.fkBiasDeg`,
  `Cslib.BranchingPrograms.fkSeedLen`: parameter schedule and seed length of `fkGen`.
* `Cslib.BranchingPrograms.fkGen`: concrete algebraic `polynomialHash` + `Powering.poweringBits`
  Forbes–Kelley generator.

## Main results

* `Cslib.BranchingPrograms.fkSeedLen_le`: `fkSeedLen L w invEps = O(log(L + w + 1/ε) · log² L)`.
* `Cslib.BranchingPrograms.fkFieldDeg_pos`: positivity of `fkFieldDeg L`.
* `Cslib.BranchingPrograms.fkGen_fools_evalPerm`: order-invariant fooling for `fkGen`.
* `Cslib.BranchingPrograms.exists_forbesKelleyPRG`,
  `Cslib.BranchingPrograms.exists_forbesKelleyPRG_logBound`: non-explicit existential corollaries.
-/

public section

namespace Cslib.BranchingPrograms

open Cslib.BitString Cslib.Probability ForbesKelleyPRG.Internal

/-! ### Parameter schedule and polylogarithmic seed-length bound -/

/-- Number of restriction rounds `t = ⌈log₂(2(L + 1))⌉` in the Forbes–Kelley construction. -/
@[expose] def fkRounds (L : ℕ) : ℕ :=
  Nat.clog 2 (2 * (L + 1))

/-- Binary field degree `b = max 1 ⌈log₂(max 2 L)⌉` used for `k`-wise independent coordinate
sampling in `fkGen`. -/
@[expose] def fkFieldDeg (L : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (max 2 L))

/-- Half-independence parameter `r` (`k = 2 * r`) for the Forbes–Kelley construction. -/
@[expose] def fkHalfIndep (L w invEps : ℕ) : ℕ :=
  Nat.clog 2 (4 * fkRounds L * (L + 1) * (w + 1) * max 1 invEps) + 1

/-- Binary field degree `m` used for the `Powering.powering` small-bias shift generator in
`fkGen`. -/
@[expose] def fkBiasDeg (L w invEps : ℕ) : ℕ :=
  (2 * (2 * fkHalfIndep L w invEps) + 3) * Nat.clog 2 (L + 1) +
    2 * Nat.clog 2 (4 * fkRounds L * (w + 1) * max 1 invEps) + 2

/-- Seed length parameter of the Forbes–Kelley generator `fkGen` for length `L`, width `w`, and
inverse-error parameter `invEps`. -/
@[expose] def fkSeedLen (L w invEps : ℕ) : ℕ :=
  2 * fkHalfIndep L w invEps * fkFieldDeg L +
    fkRounds L * (2 * fkHalfIndep L w invEps * fkFieldDeg L + 2 * fkBiasDeg L w invEps)

/-- Polylogarithmic upper bound `O(log(L + w + 1/ε) · log² L)` on `fkSeedLen`. -/
theorem fkSeedLen_le (L w invEps : ℕ) :
    fkSeedLen L w invEps ≤
      128 * Nat.clog 2 (L + w + invEps + 4) * (Nat.clog 2 (L + 2) + 1) ^ 2 := by
  dsimp only [fkSeedLen, fkRounds, fkFieldDeg, fkHalfIndep, fkBiasDeg]
  set E := max 1 invEps
  set t := Nat.clog 2 (2 * (L + 1))
  set b := max 1 (Nat.clog 2 (max 2 L))
  set r := Nat.clog 2 (4 * t * (L + 1) * (w + 1) * E) + 1
  set k := 2 * r
  set m := (2 * k + 3) * Nat.clog 2 (L + 1) + 2 * Nat.clog 2 (4 * t * (w + 1) * E) + 2
  set Λ := Nat.clog 2 (L + w + invEps + 4)
  set A := Nat.clog 2 (L + 2) + 1
  have hc2 : Nat.clog 2 2 = 1 := by decide
  have hc4 : Nat.clog 2 4 = 2 := by decide
  have hΛ2 : 2 ≤ Λ := (show 2 = Nat.clog 2 4 by decide).trans_le (Nat.clog_mono_right 2 (by omega))
  have hA1 : 1 ≤ A := by omega
  have htA : t ≤ A :=
    ((Nat.clog_mono_right 2 (by omega : 2 * (L + 1) ≤ 2 * (L + 2))).trans
      (Nat.clog_mul_le 2 2 (L + 2))).trans (by omega)
  have hbA : b ≤ A :=
    max_le hA1 ((Nat.clog_mono_right 2 (max_le (by omega) (by omega))).trans (Nat.le_succ _))
  have ht_le : t ≤ L + 2 :=
    ((Nat.clog_mul_le 2 2 (L + 1)).trans (Nat.add_le_add_left (Nat.clog_le_self 2 _) _)).trans
      (by omega)
  have hc_prod : Nat.clog 2 (4 * t * (L + 1) * (w + 1) * E) ≤ 5 * Λ := by
    have := Nat.clog_mul_le 2 (4 * t * (L + 1) * (w + 1)) E
    have := Nat.clog_mul_le 2 (4 * t * (L + 1)) (w + 1)
    have := Nat.clog_mul_le 2 (4 * t) (L + 1)
    have := Nat.clog_mul_le 2 4 t
    have := Nat.clog_mono_right 2 (by omega : t ≤ L + w + invEps + 4)
    have := Nat.clog_mono_right 2 (by omega : L + 1 ≤ L + w + invEps + 4)
    have := Nat.clog_mono_right 2 (by omega : w + 1 ≤ L + w + invEps + 4)
    have := Nat.clog_mono_right 2 (by omega : E ≤ L + w + invEps + 4)
    omega
  have hcLA : Nat.clog 2 (L + 1) ≤ A :=
    (Nat.clog_mono_right 2 (by omega : L + 1 ≤ L + 2)).trans (Nat.le_succ _)
  have hm_le : m ≤ 24 * Λ * A + 11 * Λ := by
    have := Nat.mul_le_mul (by omega : 2 * k + 3 ≤ 24 * Λ) hcLA
    have hm1 : 4 * t * (w + 1) * E ≤ 4 * t * (L + 1) * (w + 1) * E :=
      (by ring : 4 * t * (w + 1) * E = 4 * t * 1 * (w + 1) * E).trans_le <| by
        gcongr
        exact Nat.succ_pos L
    have := Nat.clog_mono_right 2 hm1
    omega
  have hkb : k * b ≤ 11 * Λ * A := Nat.mul_le_mul (by omega : k ≤ 11 * Λ) hbA
  have hprod : t * (k * b + 2 * m) ≤ A * (81 * Λ * A) := Nat.mul_le_mul htA (by nlinarith)
  nlinarith

/-! ### Error-schedule algebra and concrete algebraic generator `fkGen` -/

private theorem fk_error_alg {L w t E : ℝ} {k : ℕ} {δ : ℝ}
    (hL0 : 0 ≤ L) (hw0 : 0 ≤ w) (ht1 : 1 ≤ t) (hE1 : 1 ≤ E) (hδ0 : 0 ≤ δ)
    (h2k : (2 : ℝ)⁻¹ ^ k ≤ 1 / (4 * (4 * t * E * (L + 1) * (w + 1)) ^ 2))
    (hδ : δ ≤ 1 / (4 * (L + 1) ^ (2 * k + 2) * (4 * t * E * (w + 1)) ^ 2)) :
    t * (w * (L + 1) ^ k * δ + L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1) ^ (2 * k) * δ))) +
      (2 : ℝ)⁻¹ ^ k ≤ 1 / E := by
  set P : ℝ := L + 1
  set Q : ℝ := w + 1
  set D : ℝ := 4 * t * E with hD
  have hP1 : (1 : ℝ) ≤ P := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hD4 : (4 : ℝ) ≤ D := by nlinarith
  have hlow : w * P ^ k * δ ≤ 1 / D := by
    have hPpow : P ^ k ≤ P ^ (2 * k + 2) := pow_le_pow_right₀ hP1 (by omega)
    have hDQ : 1 ≤ 4 * D * Q := by nlinarith
    calc w * P ^ k * δ
        ≤ Q * P ^ (2 * k + 2) * (1 / (4 * P ^ (2 * k + 2) * (D * Q) ^ 2)) := by
          gcongr
          linarith
      _ = 1 / (4 * D * Q * D) := by field_simp
      _ ≤ 1 / D := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hsqrt : L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * P ^ (2 * k) * δ)) ≤ 1 / D := by
    have hwQ : w ≤ Q := by linarith
    have hwQ2 : w ≤ Q ^ 2 := by nlinarith
    have h1 : w * (2 : ℝ)⁻¹ ^ k ≤ 1 / (4 * (D * P) ^ 2) :=
      (mul_le_mul hwQ2 h2k (by positivity) (by positivity)).trans_eq (by field_simp)
    have h2 : w * (w * P ^ (2 * k) * δ) ≤ 1 / (4 * (D * P) ^ 2) :=
      (mul_le_mul hwQ (mul_le_mul (mul_le_mul_of_nonneg_right hwQ (by positivity)) hδ hδ0
        (by positivity)) (by positivity) (by positivity)).trans_eq <| by
        rw [pow_add]
        field_simp
    have hinside : w * ((2 : ℝ)⁻¹ ^ k + w * P ^ (2 * k) * δ) ≤ (1 / (D * P)) ^ 2 := by
      calc w * ((2 : ℝ)⁻¹ ^ k + w * P ^ (2 * k) * δ)
          = w * (2 : ℝ)⁻¹ ^ k + w * (w * P ^ (2 * k) * δ) := by ring
        _ ≤ 1 / (4 * (D * P) ^ 2) + 1 / (4 * (D * P) ^ 2) := add_le_add h1 h2
        _ ≤ (1 / (D * P)) ^ 2 := by
            rw [div_pow, one_pow]
            have : (0 : ℝ) < (D * P) ^ 2 := by positivity
            field_simp
            linarith
    exact (mul_le_mul (by linarith : L ≤ P) (Real.sqrt_le_iff.2 ⟨by positivity, hinside⟩)
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hround : t * (w * P ^ k * δ + L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * P ^ (2 * k) * δ))) ≤
      1 / (2 * E) :=
    (mul_le_mul_of_nonneg_left (add_le_add hlow hsqrt) (by positivity)).trans_eq <| by
      rw [hD]
      field_simp
      ring
  have htop : (2 : ℝ)⁻¹ ^ k ≤ 1 / (2 * E) :=
    h2k.trans (one_div_le_one_div_of_le (by positivity) <| by
      have hPQ : 1 ≤ P * Q := by nlinarith
      have hDE : 2 * E ≤ D := by nlinarith
      nlinarith [sq_nonneg (D * P * Q - 1)])
  exact (add_le_add hround htop).trans_eq (by ring)

private theorem fk_error_bound (L w t r m E : ℕ) (ht1 : 1 ≤ t) (hE1 : 1 ≤ E)
    (h2r_nat : 2 * (4 * t * (L + 1) * (w + 1) * E) ≤ 2 ^ r)
    (h2m_nat : 4 * (L + 1) ^ (2 * (2 * r) + 3) * (4 * t * (w + 1) * E) ^ 2 ≤ 2 ^ m) :
    let k := 2 * r
    let δ : ℝ := ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
    (t : ℝ) * ((w : ℝ) * ((L : ℝ) + 1) ^ k * δ +
        (L : ℝ) * Real.sqrt ((w : ℝ) *
          ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ))) +
      (2 : ℝ)⁻¹ ^ k ≤ 1 / (E : ℝ) := by
  intro k δ
  have h2r : 2 * (4 * (t : ℝ) * (E : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1)) ≤ (2 : ℝ) ^ r := by
    have h : 2 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ)) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast h2r_nat
    linarith
  have h2m : 4 * ((L : ℝ) + 1) ^ (2 * k + 3) * (4 * (t : ℝ) * (E : ℝ) * ((w : ℝ) + 1)) ^ 2 ≤
      (2 : ℝ) ^ m := by
    have h : 4 * ((L : ℝ) + 1) ^ (2 * k + 3) * (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2 ≤
        (2 : ℝ) ^ m := by exact_mod_cast h2m_nat
    rwa [show 4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ) =
      4 * (t : ℝ) * (E : ℝ) * ((w : ℝ) + 1) by ring] at h
  have h2k : (2 : ℝ)⁻¹ ^ k ≤
      1 / (4 * (4 * (t : ℝ) * (E : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1)) ^ 2) := by
    rw [show (2 : ℝ)⁻¹ ^ k = 1 / ((2 : ℝ) ^ r) ^ 2 by
      rw [inv_pow, one_div, show k = r * 2 by ring, pow_mul]]
    gcongr
    calc 4 * (4 * (t : ℝ) * (E : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1)) ^ 2
        = (2 * (4 * (t : ℝ) * (E : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1))) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ r) ^ 2 := by gcongr
  have hδ : δ ≤ 1 / (4 * ((L : ℝ) + 1) ^ (2 * k + 2) *
      (4 * (t : ℝ) * (E : ℝ) * ((w : ℝ) + 1)) ^ 2) := by
    have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (show L - 1 ≤ L + 1 by omega)
    calc δ ≤ ((L : ℝ) + 1) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hLm1 (by positivity)
      _ ≤ ((L : ℝ) + 1) / (4 * ((L : ℝ) + 1) ^ (2 * k + 3) *
            (4 * (t : ℝ) * (E : ℝ) * ((w : ℝ) + 1)) ^ 2) := by gcongr
      _ = 1 / (4 * ((L : ℝ) + 1) ^ (2 * k + 2) * (4 * (t : ℝ) * (E : ℝ) * ((w : ℝ) + 1)) ^ 2) := by
          rw [pow_succ]
          field_simp
  exact fk_error_alg (Nat.cast_nonneg L) (Nat.cast_nonneg w) (by exact_mod_cast ht1)
    (by exact_mod_cast hE1) (by positivity) h2k hδ

/-- `fkFieldDeg L` is strictly positive for all `L`. -/
theorem fkFieldDeg_pos (L : ℕ) : 0 < fkFieldDeg L :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- **Algebraic Forbes–Kelley generator**: instantiates `fkGenOf` with `polyKWiseGen` over a
finite field `FK` (`bitsK : FK ≃+ BitString (fkFieldDeg L)`) and `Powering.poweringBits` over a
finite field `FX` (`bitsX : FX ≃+ BitString (fkBiasDeg L w invEps)`), mapping
`fkSeedLen L w invEps` uniform seed bits to `BitString L`.

Matching `Powering.powering`, this is the concrete algebraic sample-space construction
parametrized by additive field encodings `bitsK` and `bitsX`; uniform machine-level
polynomial-time computability requires explicit finite-field arithmetic and is not certified
here. -/
@[expose] def fkGen {FK FX : Type*} [Field FK] [Field FX] (L w invEps : ℕ)
    (bitsK : FK ≃+ BitString (fkFieldDeg L))
    (bitsX : FX ≃+ BitString (fkBiasDeg L w invEps)) :
    BitString (fkSeedLen L w invEps) → BitString L :=
  fkGenOf (t := fkRounds L)
    (polyKWiseGen (fkFieldDeg_pos L) bitsK (2 * fkHalfIndep L w invEps) L)
    (poweringBits bitsX L)

private theorem pow_mul_clog_bound (a b n m cA cB : ℕ)
    (hcA : a ≤ 2 ^ cA) (hcB : b ≤ 2 ^ cB) (hm : m = n * cA + 2 * cB + 2) :
    4 * a ^ n * b ^ 2 ≤ 2 ^ m := by
  subst hm
  rw [pow_add, pow_add, mul_comm n cA, mul_comm 2 cB, pow_mul, pow_mul, show 2 ^ 2 = 4 by decide]
  calc 4 * a ^ n * b ^ 2 ≤ 4 * (2 ^ cA) ^ n * (2 ^ cB) ^ 2 := by gcongr
    _ = (2 ^ cA) ^ n * (2 ^ cB) ^ 2 * 4 := by ring

/-- **Forbes–Kelley algebraic order-invariant fooling theorem** (cf. [ForbesKelley2018]):
for any additive finite-field encodings `bitsK : FK ≃+ BitString (fkFieldDeg L)`
and `bitsX : FX ≃+ BitString (fkBiasDeg L w invEps)`, the concrete algebraic generator
`fkGen L w invEps bitsK bitsX` (seed length
`fkSeedLen L w invEps = O(log(L + w + invEps) · log² L)`) `(1 / max 1 invEps)`-fools every
width-`≤ w` read-once branching program under every coordinate permutation `π`.

**Scope note:** matching `Powering.powering`, `fkGen` is parametrized by the field encodings
`bitsK` and `bitsX`; uniform machine-level polynomial-time computability (explicit finite-field
arithmetic) is not certified here. -/
theorem fkGen_fools_evalPerm {FK FX : Type*} [Field FK] [Field FX] (L w invEps : ℕ)
    (bitsK : FK ≃+ BitString (fkFieldDeg L))
    (bitsX : FX ≃+ BitString (fkBiasDeg L w invEps))
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ w)
    (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)) :
    Fools ((PMF.uniformOfFintype _).map (fkGen L w invEps bitsK bitsX))
      (1 / (max 1 invEps : ℝ)) (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let E := max 1 invEps
  let t := fkRounds L
  let b := fkFieldDeg L
  let r := fkHalfIndep L w invEps
  let m := fkBiasDeg L w invEps
  have hLb : L ≤ 2 ^ b :=
    (le_max_right 2 L).trans ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  have h2r_nat : 2 * (4 * t * (L + 1) * (w + 1) * E) ≤ 2 ^ r := by
    dsimp only [r, fkHalfIndep]
    rw [pow_succ, mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
  have h2m_nat : 4 * (L + 1) ^ (2 * (2 * r) + 3) * (4 * t * (w + 1) * E) ^ 2 ≤ 2 ^ m :=
    pow_mul_clog_bound (L + 1) (4 * t * (w + 1) * E) (2 * (2 * r) + 3) m _ _
      (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _) rfl
  change Fools ((PMF.uniformOfFintype (BitString (2 * r * b + t * (2 * r * b + 2 * m)))).map
    (fkGenOf (t := t)
      (polyKWiseGen (fkFieldDeg_pos L) bitsK (2 * r) L)
      (poweringBits bitsX L)))
    (1 / (max 1 invEps : ℝ)) (fun x => bitVal ℝ (P.evalPerm π x))
  rw [map_fkGenOf_eq_fkDist]
  have hK := isKWiseIndependent_polyKWiseGen (fkFieldDeg_pos L) bitsK (2 * r) hLb
  have hk1 : 1 ≤ 2 * r := by
    dsimp only [r, fkHalfIndep]
    omega
  have hfools := fkDist_fools_evalPerm hk1
    (Nat.le_pow_clog (by decide) _) _ _ _ (by positivity)
    (fun _ => hK) (fun _ => isSmallBias_poweringBits bitsX L) hK hState P π
  have hE_cast : ((max 1 invEps : ℕ) : ℝ) = (max 1 invEps : ℝ) := by
    rcases le_total 1 invEps with h | h <;> simp [h]
  rw [← hE_cast]
  exact hfools.mono (fk_error_bound L w t r m E (Nat.clog_pos (by decide) (by omega))
    (le_max_left _ _) h2r_nat h2m_nat)

/-- **Existential Forbes–Kelley order-invariant generator**: for all `L, w` and `ε > 0`,
instantiating `fkGen` over binary fields of degrees `fkFieldDeg L` and
`fkBiasDeg L w (⌈1 / ε⌉ + 1)` yields a map
`g : BitString (fkSeedLen L w (⌈1 / ε⌉ + 1)) → BitString L` that `ε`-fools every width-`≤ w`
read-once branching program under every coordinate permutation `π`.

**Scope note:** this bare existential does not certify uniform machine-level polynomial-time
computability, and taken as a bare existential alone its seed length `O(log(L w / ε) · log² L)`
is larger than the folklore non-explicit counting bound `O(log(L w / ε))`. The substantive formal
statements are the distribution-level `fkDist_fools_evalPerm` and the concrete algebraic
generator `fkGen` (`fkGen_fools_evalPerm`). -/
theorem exists_forbesKelleyPRG (L w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BitString (fkSeedLen L w (Nat.ceil (1 / ε) + 1)) → BitString L,
      ∀ {State : Type*} [Fintype State], Fintype.card State ≤ w →
        ∀ (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)),
          Fools ((PMF.uniformOfFintype (BitString (fkSeedLen L w (Nat.ceil (1 / ε) + 1)))).map g)
            ε (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let invEps := Nat.ceil (1 / ε) + 1
  obtain ⟨FK, _, _, _, hFK⟩ := exists_field_card_eq_two_pow (fkFieldDeg_pos L).ne'
  have hm0 : fkBiasDeg L w invEps ≠ 0 := by
    dsimp only [fkBiasDeg]
    omega
  obtain ⟨FX, _, _, _, hFX⟩ := exists_field_card_eq_two_pow hm0
  classical
  obtain ⟨bitsK⟩ := nonempty_addEquiv_bitString hFK
  obtain ⟨bitsX⟩ := nonempty_addEquiv_bitString hFX
  have h1E : 1 / (max 1 invEps : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity) (le_max_right (1 : ℝ) invEps)).trans
      (inv_ceil_add_one_le hε)
  exact ⟨fkGen L w invEps bitsK bitsX, fun hState P π =>
    (fkGen_fools_evalPerm L w invEps bitsK bitsX hState P π).mono h1E⟩

/-- **Existential Forbes–Kelley order-invariant generator with polylogarithmic seed bound**:
combines `exists_forbesKelleyPRG` with `fkSeedLen_le`.

**Scope note:** this is a non-explicit existential corollary (uniform machine-level
polynomial-time computability is not certified here, and as a bare existential alone the seed
bound `O(log(L + w + 1 / ε) · log² L)` is weaker than the folklore counting bound
`O(log(L w / ε))`). See `fkDist_fools_evalPerm` and `fkGen_fools_evalPerm` for the substantive
distribution-level and algebraic theorems. -/
theorem exists_forbesKelleyPRG_logBound (L w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℕ) (g : BitString s → BitString L),
      s ≤ 128 * Nat.clog 2 (L + w + (Nat.ceil (1 / ε) + 1) + 4) * (Nat.clog 2 (L + 2) + 1) ^ 2 ∧
      ∀ {State : Type*} [Fintype State], Fintype.card State ≤ w →
        ∀ (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)),
          Fools ((PMF.uniformOfFintype (BitString s)).map g) ε
            (fun x => bitVal ℝ (P.evalPerm π x)) := by
  obtain ⟨g, hg⟩ := exists_forbesKelleyPRG L w hε
  exact ⟨fkSeedLen L w (Nat.ceil (1 / ε) + 1), g, fkSeedLen_le L w _, hg⟩

end Cslib.BranchingPrograms
