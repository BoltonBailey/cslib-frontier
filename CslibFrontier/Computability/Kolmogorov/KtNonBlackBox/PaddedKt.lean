/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.BoundedHalting
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Distributional
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Kolmogorov.MKtP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionSize
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Prefix-collapsed distributional `MINKT`/`MKtP` and uniform distinguisher extraction

This module defines the prefix-collapsed distributional problems `PaddedKt.paddedMINKTProblem` and
`PaddedKt.paddedMKtPProblem` over `BoundedHalting.uniformBH`, proves their complexity memberships
and slice errorless-heuristic bounds, and extracts uniform `universalTM` distinguisher programs
from any polynomial-time average-case heuristic.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.header`,
  `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.encode`: prefix-free threshold-and-string header and
  unary-padded encoding delegating to `BoundedHalting.encode`.
* `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.paddedMINKT`,
  `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.paddedMINKTProblem`: distributional `MINKT` problem.
* `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.paddedMKtP`,
  `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.paddedMKtPProblem`: distributional `MKtP` problem.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.paddedMINKT_mem_NP`,
  `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.paddedMINKTProblem_mem_DistNP`: `paddedMINKTProblem ∈
  DistNP`.
* `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.paddedMKtP_mem_E`: `paddedMKtP ∈ E encBits`.
* `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.dens_none_le_of_isErrorlessScheme`: slice `none`-density
  bound for any `IsErrorlessScheme` on `BoundedHalting.uniformBH`.
* `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.slice_isErrorless_minkt`,
  `Cslib.Kolmogorov.KtNonBlackBox.PaddedKt.slice_isErrorless_mktp`: slice soundness for errorless
  schemes on `paddedMINKTProblem` and `paddedMKtPProblem`.
* `Cslib.Kolmogorov.KtNonBlackBox.exists_padded_distinguisher_of_polyTime`: uniform `universalTM`
  program extraction of size `O((θ.size + padExp.size + 1) ^ 2)` for any polytime partial
  heuristic `H`.

## References

* [A. Bogdanov, L. Trevisan, *Average-Case Complexity*][BogdanovTrevisan2006]
* [S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*][Hirahara2018]
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open scoped ENNReal
open Cslib Cslib.BitString Cslib.Complexity Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime Universal Finset

/-! ### Prefix-collapsed distributional `MINKT` and `MKtP` (`PaddedKt`) -/

namespace PaddedKt

/-- Prefix-free header encoding a threshold `θ` via `BoundedHalting.lenWord θ` and payload `y`. -/
def header (θ : ℕ) (y : List Bool) : List Bool :=
  BoundedHalting.header (BoundedHalting.lenWord θ) y

/-- Defining equation of `header`. -/
theorem header_eq (θ : ℕ) (y : List Bool) :
    header θ y = BoundedHalting.header (BoundedHalting.lenWord θ) y := by
  rw [header]

/-- Length of `header θ y`. -/
@[simp]
theorem length_header (θ : ℕ) (y : List Bool) :
    (header θ y).length = 2 * θ.size + 1 + (2 * y.length.size + 1) + y.length := by
  rw [header, BoundedHalting.length_header, BoundedHalting.length_lenWord]

/-- Padded distributional instance `(θ, y, 1^t)` at `PaddedKt`, delegating to
`BoundedHalting.encode`. -/
def encode (θ : ℕ) (y : List Bool) (t : ℕ) : List Bool :=
  BoundedHalting.encode (BoundedHalting.lenWord θ) y t

/-- Defining equation of `encode`. -/
theorem encode_eq (θ : ℕ) (y : List Bool) (t : ℕ) :
    encode θ y t = BoundedHalting.encode (BoundedHalting.lenWord θ) y t := by
  rw [encode]

/-- Length of `encode θ y t`. -/
@[simp]
theorem length_encode (θ : ℕ) (y : List Bool) (t : ℕ) :
    (encode θ y t).length = (header θ y).length + t :=
  BoundedHalting.length_encode (BoundedHalting.lenWord θ) y t

private def sliceLen (θ m t : ℕ) : ℕ :=
  2 * θ.size + 1 + (2 * m.size + 1) + m + t

private theorem length_encode_ofFn (θ m t : ℕ) (y : Fin m → Bool) :
    (encode θ (List.ofFn y) t).length = sliceLen θ m t := by
  simp [sliceLen]

/-- Threshold decoded from the first frame, capped at `w.length + 1` so extraction is polytime
in unary. -/
private def declTheta (w : List Bool) : ℕ :=
  min (w.length + 1) (BitString.binaryValue (undelimit w))

private theorem declTheta_encode {θ : ℕ} {y : List Bool} {t : ℕ}
    (hθ : θ ≤ (encode θ y t).length) :
    declTheta (encode θ y t) = θ := by
  rw [declTheta, encode, BoundedHalting.undelimit_encode, BoundedHalting.binaryValue_lenWord]
  exact min_eq_right (hθ.trans (Nat.le_succ _))

theorem encode_injective {θ θ' : ℕ} {y y' : List Bool} {t t' : ℕ}
    (h : encode θ y t = encode θ' y' t') : θ = θ' ∧ y = y' ∧ t = t' := by
  obtain ⟨hc, hy, ht⟩ := BoundedHalting.encode_injective h
  have hθ : θ = θ' := by
    simpa only [BoundedHalting.binaryValue_lenWord] using congrArg BitString.binaryValue hc
  exact ⟨hθ, hy, ht⟩

private theorem encode_mem_support (θ : ℕ) (y : List Bool) (t : ℕ) :
    encode θ y t ∈ (BoundedHalting.uniformBH.dist (encode θ y t).length).support := by
  rw [PMF.mem_support_iff, encode, BoundedHalting.uniformBH_dist_encode]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- Distributional `paddedMINKT`: collapsed `(θ, y, 1^t)` instances with `θ ≤ |w|` and
`K^t(y) ≤ θ`. -/
def paddedMINKT : Set (List Bool) :=
  {w | ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ timeBoundedAt t y ≤ θ}

/-- Membership characterization for `paddedMINKT`. -/
theorem mem_paddedMINKT_iff {w : List Bool} :
    w ∈ paddedMINKT ↔
      ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ timeBoundedAt t y ≤ θ :=
  Iff.rfl

/-- The canonical `DistProblem` for padded `MINKT`. -/
@[expose] noncomputable def paddedMINKTProblem : DistProblem :=
  ⟨paddedMINKT, BoundedHalting.uniformBH⟩

private theorem declTheta_polyTime : ComputableInPolyTime declTheta encBits encUnary :=
  binary_min_unary' (by polytime) (bitsBinaryValue.comp undelimit)

private def isValidEncode (w : List Bool) : Bool :=
  let t := w.length - (BoundedHalting.parseHeader w).length
  decide (w = BoundedHalting.encode (BoundedHalting.lenWord (declTheta w))
      (BoundedHalting.input w) t) &&
    decide (declTheta w ≤ w.length)

private theorem isValidEncode_polyTime : ComputableInPolyTime isValidEncode encBits encBool := by
  have hθ := declTheta_polyTime
  have hph := BoundedHalting.parseHeader_polyTime
  have hin := BoundedHalting.input_polyTime
  have hlen := BoundedHalting.lenWord_polyTime
  have henc := BoundedHalting.encode_polyTime
    (c := fun w => BoundedHalting.lenWord (declTheta w))
    (z := BoundedHalting.input)
    (t := fun w => w.length - (BoundedHalting.parseHeader w).length)
    (by polytime) hin (by polytime)
  polytime [isValidEncode]

private theorem sub_length_parseHeader_encode (θ : ℕ) (y : List Bool) (t : ℕ) :
    (encode θ y t).length - (BoundedHalting.parseHeader (encode θ y t)).length = t := by
  rw [encode, BoundedHalting.parseHeader_encode, BoundedHalting.length_encode,
    Nat.add_sub_cancel_left]

private theorem input_encode (θ : ℕ) (y : List Bool) (t : ℕ) :
    BoundedHalting.input (encode θ y t) = y :=
  BoundedHalting.input_encode _ _ _

private theorem isValidEncode_encode {θ : ℕ} {y : List Bool} {t : ℕ}
    (hθ : θ ≤ (encode θ y t).length) :
    isValidEncode (encode θ y t) = true := by
  simp only [isValidEncode, Bool.and_eq_true, decide_eq_true_eq, sub_length_parseHeader_encode,
    input_encode, declTheta_encode hθ]
  exact ⟨encode_eq θ y t, hθ⟩

private def paddedMINKTVerifier (wp : List Bool × List Bool) : Bool :=
  let w := wp.fst
  let p := undelimit wp.snd
  let t := w.length - (BoundedHalting.parseHeader w).length
  isValidEncode w &&
    decide (p.length ≤ declTheta w) &&
    decide (universalTMRunFor p t = some (BoundedHalting.input w))

private theorem paddedMINKTVerifier_polyTime :
    ComputableInPolyTime paddedMINKTVerifier (encProd encBits encBits) encBool := by
  have hv := isValidEncode_polyTime
  have hθ := declTheta_polyTime
  have hph := BoundedHalting.parseHeader_polyTime
  have hin := BoundedHalting.input_polyTime
  polytime [paddedMINKTVerifier]

/-- **`paddedMINKT ∈ NP encBits`**: a binary `universalTM` witness `p` of length `≤ θ ≤ |w|`
is verified in polynomial time via its delimited certificate `delimit p` of length
`≤ 2|w| + 1`. -/
theorem paddedMINKT_mem_NP : paddedMINKT ∈ NP encBits := by
  refine mem_NP.mpr ⟨2 * Polynomial.X + 1, paddedMINKTVerifier, paddedMINKTVerifier_polyTime,
    mem_iff_exists_certificate_of_padding ?_ ?_⟩
  · intro w cert _ hV
    simp only [paddedMINKTVerifier, isValidEncode, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨hw, hθ⟩, hplen⟩, hrun⟩ := hV
    exact ⟨BoundedHalting.input w, declTheta w,
      w.length - (BoundedHalting.parseHeader w).length, hw, hθ,
      timeBoundedAt_le_natCast_iff.mpr ⟨undelimit cert, hplen,
        by simpa [universalTM_runFor] using hrun⟩⟩
  · rintro w ⟨y, θ, t, rfl, hθ, htb⟩
    obtain ⟨p, hplen, hp⟩ := timeBoundedAt_le_natCast_iff.mp htb
    refine ⟨delimit p, ?_, fun _ => ?_⟩
    · simp only [length_delimit, encBits_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega
    · simp only [paddedMINKTVerifier, isValidEncode_encode hθ, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq, undelimit_delimit_append, sub_length_parseHeader_encode,
        input_encode, declTheta_encode hθ]
      exact ⟨hplen, by simpa [universalTM_runFor] using hp⟩

/-- **`paddedMINKTProblem ∈ DistNP`**: the canonical distributional `MINKT` problem. -/
theorem paddedMINKTProblem_mem_DistNP : paddedMINKTProblem ∈ DistNP :=
  mem_DistNP.mpr ⟨paddedMINKT_mem_NP, BoundedHalting.uniformBH_pComp⟩

/-- Distributional `paddedMKtP`: collapsed `(θ, y, 1^t)` instances with `θ ≤ |w|` and
`levinKt y ≤ θ`. -/
def paddedMKtP : Set (List Bool) :=
  {w | ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ levinKt y ≤ θ}

/-- Membership characterization for `paddedMKtP`. -/
theorem mem_paddedMKtP_iff {w : List Bool} :
    w ∈ paddedMKtP ↔
      ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ levinKt y ≤ θ :=
  Iff.rfl

/-- The canonical `DistProblem` for padded `MKtP`. -/
@[expose] noncomputable def paddedMKtPProblem : DistProblem :=
  ⟨paddedMKtP, BoundedHalting.uniformBH⟩

private def paddedMKtPDecider (w : List Bool) (N : ℕ) : Bool :=
  isValidEncode w && MKtP.boundedSearch ⟨BoundedHalting.input w, declTheta w⟩ N

private theorem paddedMKtPDecider_polyTime :
    ComputableInPolyTime (fun wn : List Bool × ℕ => paddedMKtPDecider wn.fst wn.snd)
      (encProd encBits encUnary) encBool := by
  have hv := isValidEncode_polyTime
  have hθ := declTheta_polyTime
  have hin := BoundedHalting.input_polyTime
  have hinst : ComputableInPolyTime (fun wn : List Bool × ℕ =>
      (⟨BoundedHalting.input wn.fst, declTheta wn.fst⟩ : MKtPInstance))
      (encProd encBits encUnary) encMKtP :=
    (by polytime : ComputableInPolyTime (fun wn : List Bool × ℕ =>
        (BoundedHalting.input wn.fst, declTheta wn.fst))
      (encProd encBits encUnary) (encProd encBits encUnary)).of_enc_eq fun _ => rfl
  have hsrch := MKtP.computableInPolyTime_boundedSearch hinst (snd encBits encUnary)
  polytime [paddedMKtPDecider]

private theorem paddedMKtPDecider_eq_true_iff (w : List Bool) :
    paddedMKtPDecider w (2 ^ (declTheta w + 1)) = true ↔ w ∈ paddedMKtP := by
  simp only [paddedMKtPDecider, Bool.and_eq_true,
    MKtP.boundedSearch_eq_true_iff_of_two_pow_le le_rfl, MKtP.mk_mem_iff]
  constructor
  · simp only [isValidEncode, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨hw, hθ⟩, hkt⟩
    exact ⟨BoundedHalting.input w, declTheta w,
      w.length - (BoundedHalting.parseHeader w).length, hw, hθ, hkt⟩
  · rintro ⟨y, θ, t, rfl, hθ, hkt⟩
    rw [isValidEncode_encode hθ, input_encode, declTheta_encode hθ]
    exact ⟨rfl, hkt⟩

/-- **`paddedMKtP ∈ E encBits` (`⊆ EXP encBits`)** alongside `BoundedHalting.uniformBH_pComp`. -/
theorem paddedMKtP_mem_E : paddedMKtP ∈ E encBits := by
  have hθ := declTheta_polyTime
  obtain ⟨C, D, hO⟩ := exists_computableInO_pad
    (f := fun wn : List Bool × ℕ => paddedMKtPDecider wn.1 wn.2)
    (ν := fun w => declTheta w + 1) paddedMKtPDecider_polyTime (by polytime)
  have heq : paddedMKtP = {w | paddedMKtPDecider w (2 ^ (declTheta w + 1)) = true} :=
    Set.ext fun w => (paddedMKtPDecider_eq_true_iff w).symm
  rw [heq]
  refine mem_E_iff.mpr ⟨2 * D, DTIME_mono_of_le_mul_add (C := C * 4 ^ D) (fun _ => le_rfl)
    (setOf_mem_DTIME_of_computableInO
      (t := fun n => C * 4 ^ D * 2 ^ (2 * D * n) + C * 4 ^ D) hO fun w => ?_)⟩
  have hθle : declTheta w + 1 ≤ w.length + 2 := by
    have := min_le_left (w.length + 1) (BitString.binaryValue (undelimit w))
    change declTheta w ≤ w.length + 1 at this
    omega
  have hw2 : w.length + 1 ≤ 2 ^ w.length := Nat.lt_two_pow_self
  have hpow : 2 ^ (declTheta w + 1) ≤ 4 * 2 ^ w.length := by
    calc 2 ^ (declTheta w + 1) ≤ 2 ^ (w.length + 2) := Nat.pow_le_pow_right (by omega) hθle
      _ = 4 * 2 ^ w.length := by ring
  calc C * 2 ^ (D * (declTheta w + 1)) * (w.length + 1) ^ D
      = C * (2 ^ (declTheta w + 1)) ^ D * (w.length + 1) ^ D := by rw [Nat.mul_comm D, pow_mul]
    _ ≤ C * (4 * 2 ^ w.length) ^ D * (2 ^ w.length) ^ D := by gcongr
    _ = C * 4 ^ D * 2 ^ (2 * D * w.length) := by ring
    _ ≤ _ := Nat.le_add_right _ _

private theorem encode_ofFn_mem_padded_iff {P : List Bool → ℕ → ℕ → Prop} {θ m t : ℕ}
    (hθ : θ ≤ m) (y : Fin m → Bool) :
    encode θ (List.ofFn y) t ∈
        {w | ∃ (y' : List Bool) (θ' t' : ℕ), w = encode θ' y' t' ∧ θ' ≤ w.length ∧ P y' θ' t'} ↔
      P (List.ofFn y) θ t := by
  constructor
  · rintro ⟨y', θ', t', heq, _, hp⟩
    obtain ⟨rfl, hy, rfl⟩ := encode_injective heq
    rwa [← hy] at hp
  · intro hp
    have hθlen : θ ≤ (encode θ (List.ofFn y) t).length := by
      simp only [length_encode, length_header, List.length_ofFn]
      omega
    exact ⟨List.ofFn y, θ, t, rfl, hθlen, hp⟩

theorem encode_ofFn_mem_paddedMINKT_iff {θ m t : ℕ} (hθ : θ ≤ m) (y : Fin m → Bool) :
    encode θ (List.ofFn y) t ∈ paddedMINKT ↔ timeBoundedAt t (List.ofFn y) ≤ θ :=
  encode_ofFn_mem_padded_iff hθ y

theorem encode_ofFn_mem_paddedMKtP_iff {θ m t : ℕ} (hθ : θ ≤ m) (y : Fin m → Bool) :
    encode θ (List.ofFn y) t ∈ paddedMKtP ↔ levinKt (List.ofFn y) ≤ θ :=
  encode_ofFn_mem_padded_iff hθ y

/-- **Slice `none`-density bound** for any `IsErrorlessScheme` on `BoundedHalting.uniformBH`:
fixing `θ ≤ m` and `t`, if `c_inv * 64 * (m + 1) ^ 4 ≤ k_conf + 1`, then the uniform fraction
of `m`-bit strings `y` on which `H (encode θ (List.ofFn y) t, k_conf) = none` is at most
`c_inv⁻¹`. -/
theorem dens_none_le_of_isErrorlessScheme
    {L : DistProblem} (hens : L.ens = BoundedHalting.uniformBH)
    {H : List Bool × ℕ → Option Bool} (hH : L.IsErrorlessScheme H)
    {θ m t c_inv k_conf : ℕ} (hc : 1 ≤ c_inv) (hθ : θ ≤ m)
    (hk : c_inv * 64 * (m + 1) ^ 4 ≤ k_conf + 1) :
    (Finset.dens {y : Fin m → Bool | H (encode θ (List.ofFn y) t, k_conf) = none} : ℝ) ≤
      (c_inv : ℝ)⁻¹ := by
  let S : Finset (Fin m → Bool) :=
    Finset.univ.filter fun y => H (encode θ (List.ofFn y) t, k_conf) = none
  let f : (Fin m → Bool) → List Bool := fun y => encode θ (List.ofFn y) t
  let B : ℕ := 2 * θ.size + 1 + (2 * m.size + 1)
  have hf_inj : Function.Injective f := fun _ _ h => List.ofFn_injective (encode_injective h).2.1
  have hsub : (↑(S.image f) : Set (List Bool)) ⊆ {w | H (w, k_conf) = none} := by
    rintro w hw
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact hy
  have hcard_enn : (S.card : ℝ≥0∞) * (2 ^ (B + m) : ℝ≥0∞)⁻¹ ≤ ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hsum : (L.ens.dist (sliceLen θ m t)).toOuterMeasure (↑(S.image f) : Set (List Bool)) =
        (S.card : ℝ≥0∞) * (2 ^ (B + m) : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply_finset, Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
      have hterm : ∀ y ∈ S, L.ens.dist (sliceLen θ m t) (f y) = (2 ^ (B + m) : ℝ≥0∞)⁻¹ := by
        intro y _
        rw [hens, ← length_encode_ofFn θ m t y]
        dsimp only [f]
        rw [encode, BoundedHalting.uniformBH_dist_encode, BoundedHalting.length_header,
          BoundedHalting.length_lenWord, List.length_ofFn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [← hsum]
    exact ((L.ens.dist (sliceLen θ m t)).toOuterMeasure.mono hsub).trans
      (hH.failure_le (sliceLen θ m t) k_conf)
  ennreal_to_real at hcard_enn
  push_cast at hcard_enn
  have hB_le : 2 ^ B ≤ 64 * (m + 1) ^ 4 := by
    have hθ_pow : 2 ^ θ.size ≤ 2 * (m + 1) := (Nat.two_pow_size_le θ).trans (by omega)
    have hm_pow : 2 ^ m.size ≤ 2 * (m + 1) := (Nat.two_pow_size_le m).trans (by omega)
    calc 2 ^ B = 4 * (2 ^ θ.size) ^ 2 * (2 ^ m.size) ^ 2 := by
          dsimp only [B]
          ring
      _ ≤ 4 * (2 * (m + 1)) ^ 2 * (2 * (m + 1)) ^ 2 := by gcongr
      _ = 64 * (m + 1) ^ 4 := by ring
  have hprod : (c_inv : ℝ) * (2 : ℝ) ^ B ≤ (k_conf + 1 : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left c_inv hB_le).trans (by simpa only [mul_assoc] using hk)
  have hdens_eq : (Finset.dens S : ℝ) = (S.card : ℝ) / (2 : ℝ) ^ m := by
    rw [Finset.dens_eq_card_div_card]
    simp [NNRat.cast_div]
  have hcard_real : (S.card : ℝ) / (2 : ℝ) ^ m ≤ (c_inv : ℝ)⁻¹ := by
    have hc_pos : (0 : ℝ) < c_inv := by exact_mod_cast hc
    have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have hk_pos : (0 : ℝ) < (k_conf : ℝ) + 1 := by positivity
    calc (S.card : ℝ) / (2 : ℝ) ^ m
        = ((S.card : ℝ) * ((2 : ℝ) ^ (B + m))⁻¹) * (2 : ℝ) ^ B := by
          rw [pow_add]
          field_simp
      _ ≤ ((k_conf : ℝ) + 1)⁻¹ * (2 : ℝ) ^ B :=
          mul_le_mul_of_nonneg_right hcard_enn h2B_pos.le
      _ ≤ (c_inv : ℝ)⁻¹ := by
          rw [inv_mul_eq_div, div_le_iff₀ hk_pos, ← div_eq_inv_mul, le_div_iff₀ hc_pos]
          linarith
  simpa only [S, Finset.mem_univ, true_and, hdens_eq] using hcard_real

private theorem slice_isErrorless_of_iff {P : Set (List Bool)} {Q : List Bool → Prop}
    {H : List Bool × ℕ → Option Bool}
    (hH : (⟨P, BoundedHalting.uniformBH⟩ : DistProblem).IsErrorlessScheme H)
    {θ m t k_conf : ℕ}
    (hiff : ∀ y : Fin m → Bool, encode θ (List.ofFn y) t ∈ P ↔ Q (List.ofFn y)) :
    (∀ y : Fin m → Bool,
      H (encode θ (List.ofFn y) t, k_conf) = some true → Q (List.ofFn y)) ∧
    (∀ y : Fin m → Bool,
      Q (List.ofFn y) → H (encode θ (List.ofFn y) t, k_conf) ≠ some false) :=
  ⟨fun y hy => (hiff y).mp
      ((hH.correct _ _ k_conf true (encode_mem_support θ (List.ofFn y) t) hy).mp rfl),
    fun y hy hfalse => Bool.false_ne_true
      ((hH.correct _ _ k_conf false (encode_mem_support θ (List.ofFn y) t) hfalse).mpr
        ((hiff y).mpr hy))⟩

/-- Soundness of an errorless `paddedMINKTProblem` scheme on any `(θ, m, t)` slice (`θ ≤ m`). -/
theorem slice_isErrorless_minkt {H : List Bool × ℕ → Option Bool}
    (hH : paddedMINKTProblem.IsErrorlessScheme H) {θ m t k_conf : ℕ} (hθ : θ ≤ m) :
    (∀ y : Fin m → Bool,
      H (encode θ (List.ofFn y) t, k_conf) = some true → timeBoundedAt t (List.ofFn y) ≤ θ) ∧
    (∀ y : Fin m → Bool,
      timeBoundedAt t (List.ofFn y) ≤ θ → H (encode θ (List.ofFn y) t, k_conf) ≠ some false) :=
  slice_isErrorless_of_iff (Q := fun s => timeBoundedAt t s ≤ θ) hH
    (encode_ofFn_mem_paddedMINKT_iff (t := t) hθ)

/-- Soundness of an errorless `paddedMKtPProblem` scheme on any `(θ, m, t)` slice (`θ ≤ m`). -/
theorem slice_isErrorless_mktp {H : List Bool × ℕ → Option Bool}
    (hH : paddedMKtPProblem.IsErrorlessScheme H) {θ m t k_conf : ℕ} (hθ : θ ≤ m) :
    (∀ y : Fin m → Bool,
      H (encode θ (List.ofFn y) t, k_conf) = some true → levinKt (List.ofFn y) ≤ θ) ∧
    (∀ y : Fin m → Bool,
      levinKt (List.ofFn y) ≤ θ → H (encode θ (List.ofFn y) t, k_conf) ≠ some false) :=
  slice_isErrorless_of_iff (Q := fun s => levinKt s ≤ θ) hH
    (encode_ofFn_mem_paddedMKtP_iff (t := t) hθ)

end PaddedKt

/-! ### Uniform `universalTM` distinguisher extraction -/

/-- **Uniform `universalTM` distinguisher extraction from a polytime partial heuristic `H`:**
given any polynomial-time evaluator `H : List Bool × ℕ → Option Bool` and unary polynomial padding
bound `padBound : ℕ → ℕ`, there exist uniform constants `C_prog, C_time, D_time ≥ 1` such that
for any `(θ, padExp, m)` with `padExp ≤ padBound m`, hardcoding `(θ, padExp)` produces a
`universalTM` program `prog` of size `≤ C_prog * (θ.size + padExp.size + 1) ^ 2` and clock
`T ≤ C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time` deciding
`!decide (H (PaddedKt.encode θ y (2 ^ padExp), 256 * (m + 1) ^ 4) = some false)` on every
`m`-bit input `y`. -/
theorem exists_padded_distinguisher_of_polyTime
    {H : List Bool × ℕ → Option Bool}
    (hH : ComputableInPolyTime H (encProd encBits encUnary) (encSilentOption encBool))
    {padBound : ℕ → ℕ} (hpad : ComputableInPolyTime padBound encUnary encUnary) :
    ∃ (C_prog C_time D_time : ℕ), 1 ≤ C_prog ∧ 1 ≤ C_time ∧ 1 ≤ D_time ∧
      ∀ {θ padExp m : ℕ}, padExp ≤ padBound m →
        ∃ (prog : List Bool) (T : ℕ),
          prog.length ≤ C_prog * (θ.size + padExp.size + 1) ^ 2 ∧
          T ≤ C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time ∧
          ∀ y : Fin m → Bool,
            [!decide (H (PaddedKt.encode θ (List.ofFn y) (2 ^ padExp),
              256 * (m + 1) ^ 4) = some false)] ∈
              universalTMRunFor (delimit prog ++ List.ofFn y) T := by
  let encIn := encProd (encProd encBits encNat) encBits
  let evalSlice (q : (List Bool × ℕ) × List Bool) (N : ℕ) : Bool :=
    !decide (H (BoundedHalting.encode q.1.1 q.2 N, 256 * (q.2.length + 1) ^ 4) = some false)
  have hf : ComputableInPolyTime (fun qn : ((List Bool × ℕ) × List Bool) × ℕ =>
      evalSlice qn.1 qn.2) (encProd encIn encUnary) encBool := by
    have _ := BoundedHalting.encode_polyTime (enc := encProd encIn encUnary)
      (c := fun qn => qn.1.1.1) (z := fun qn => qn.1.2) (t := fun qn => qn.2)
      (by polytime) (by polytime) (by polytime)
    polytime [evalSlice]
  have hν : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => min (padBound q.2.length) q.1.2) encIn encUnary :=
    binary_min_unary' (by polytime) (by polytime)
  obtain ⟨C_H, D_H, hO⟩ := exists_computableInO_pad hf hν
  obtain ⟨c_nf, ⟨k₂, S₂, hfin₂, tm₂, htm₂⟩, _⟩ := Internal.NormalForm.inO hO
  have := Fintype.ofFinite S₂
  let Q₂ := Fintype.card S₂
  let D_time := max D_H 1
  let C_prog_raw := 2 * (k₂ + 2) + 2 * (Q₂ + 14) + 2 +
    (Q₂ + 14) * 3 * 3 ^ (k₂ + 2) * (10 * (Q₂ + 14) + 88 * (k₂ + 2) + 45)
  let C_raw := c_nf * C_H + c_nf + 30
  refine ⟨max (C_prog_raw * 64) 1, max (C_raw * 10 ^ D_time) 1, D_time,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, fun {θ padExp m} hpadExp => ?_⟩
  let param := delimit (encProd encBits encNat (BoundedHalting.lenWord θ, padExp))
  have hparam_len : param.length ≤ 4 * (θ.size + padExp.size + 1) := by enc_len [param,
    BoundedHalting.length_lenWord, encNat_apply, Nat.size_eq_bits_len]
  let prep := Internal.NativeCompiler.append (Internal.NativeCompiler.const encBits encBits param)
    (Internal.NativeCompiler.identity encBits)
  let tm_prog := tm₂.comp prep.table.toTM false
  let S_comp := ((prep.State ⊕ RewindWorkState) ⊕
    (MarkWorkState ⊕ S₂ ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState)
  have : Fintype prep.State := prep.stateFintype
  let eS_prog : S_comp ↪ ℕ := (Fintype.equivFin S_comp).toEmbedding.trans Fin.valEmbedding
  let prog := eDesc (desc eS_prog eBit tm_prog)
  have hcard : Fintype.card S_comp = param.length + (Q₂ + 13) := by
    have hprep_card : Fintype.card prep.State = param.length + 4 := by
      have heq : Fintype.card prep.State =
          Fintype.card (Fin ((encBits param).length + 1) ⊕ Unit ⊕ RewindState) :=
        Fintype.card_congr (Equiv.refl _)
      rw [heq, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
        show Fintype.card RewindState = 2 by decide, encBits_apply]
    simp only [S_comp, Fintype.card_sum, Fintype.card_unit, hprep_card, Q₂,
      show Fintype.card RewindWorkState = 2 by decide,
      show Fintype.card MarkWorkState = 2 by decide]
    omega
  have hprog_len : prog.length ≤ max (C_prog_raw * 64) 1 * (θ.size + padExp.size + 1) ^ 2 := by
    have h1 := (descLen_desc_le eS_prog (fun q => (Fintype.equivFin S_comp q).isLt.trans_eq hcard)
      tm_prog).trans (descSizeBound_quadratic (k₂ + 2) (Q₂ + 13) param.length)
    have h2 : (param.length + 1) ^ 2 ≤ 64 * (θ.size + padExp.size + 1) ^ 2 :=
      (Nat.pow_le_pow_left (by omega : param.length + 1 ≤ 8 * (θ.size + padExp.size + 1))
        2).trans_eq (by ring)
    exact ((h1.trans (Nat.mul_le_mul_left C_prog_raw h2)).trans_eq (Nat.mul_assoc _ _ _).symm).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  let L_in := 2 * (2 * θ.size + 1 + padExp.size) + 1 + m
  let T_body := c_nf * (C_H * 2 ^ (D_H * padExp) * (L_in + 1) ^ D_H + 1)
  let T_prog := ((param.length + 1) + (2 * m + 4)) + T_body + 4 * (param.length + m) + 9
  have hT_le : T_prog ≤ max (C_raw * 10 ^ D_time) 1 * (2 ^ padExp) ^ D_time *
      (m + θ.size + padExp.size + 1) ^ D_time := by
    set X := m + θ.size + padExp.size + 1
    set P := (2 ^ padExp) ^ D_time * (10 * X) ^ D_time
    have hX_le : 10 * X ≤ P := (Nat.le_self_pow (by omega) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.one_le_two_pow))
    have hprod : 2 ^ (D_H * padExp) * (L_in + 1) ^ D_H ≤ P := by
      rw [Nat.mul_comm D_H, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.one_le_two_pow (le_max_left _ _))
        ((Nat.pow_le_pow_left (by omega : L_in + 1 ≤ 10 * X) D_H).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hP : T_prog ≤ C_raw * P := by
      have := Nat.mul_le_mul_left C_H hprod
      dsimp only [T_prog, T_body, C_raw, X] at hX_le ⊢
      nlinarith
    exact (hP.trans_eq (by dsimp only [P]; rw [Nat.mul_pow]; ring)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))
  refine ⟨prog, T_prog, hprog_len, hT_le, fun y => ?_⟩
  let a : (List Bool × ℕ) × List Bool := ((BoundedHalting.lenWord θ, padExp), List.ofFn y)
  have hcomp := (((prep.computes (List.ofFn y)).comp (htm₂ a) false).mono (t' := T_prog) (by
    have hlen : (encIn a).length = L_in := by
      simp [encIn, a, L_in, BoundedHalting.length_lenWord, encNat_apply, Nat.size_eq_bits_len]
    have hlen' : (encIn a).length = param.length + m := by simp [encIn, a, param]
    have hcat : (param ++ List.ofFn y).length = param.length + m := by simp
    simp only [prep, Internal.NativeCompiler.append, Internal.NativeCompiler.const,
      Internal.NativeCompiler.identity, encBits_apply, Function.const_apply, id_eq, Nat.max_self,
      Nat.mul_zero, Nat.add_zero, List.length_ofFn, hlen, hcat, a, min_eq_right hpadExp,
      T_prog, T_body] at hlen' ⊢
    omega) le_rfl).computesInTimeAndSpace
  have hmem : [evalSlice a (2 ^ padExp)] ∈ tm_prog.runFor (List.ofFn y) T_prog :=
    mem_ofMultiTapeTM_runFor_iff.mpr (by
      simpa only [a, List.length_ofFn, min_eq_right hpadExp, encBool_apply, encBits_apply] using
        And.intro hcomp.2.1 hcomp.1)
  rw [universalTMRunFor_delimit_eDesc_append]
  simpa only [evalSlice, a, PaddedKt.encode_eq, List.length_ofFn] using hmem

end Cslib.Kolmogorov.KtNonBlackBox
