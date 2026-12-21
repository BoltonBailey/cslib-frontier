/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Protocols.VOLE.PCG.SubfieldVOLE
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control Subfield-VOLE PCG security and zero-column separations

Provides concrete finite-control (`Probability.ControlTime.ControlProfile`,
`Cslib.Crypto.WithinDistinguisherControl`) reductions for `subfieldVOLEPCG` against the underlying
PRG expanding `n ↦ 2 * n + 2` (`2 * dyadicSize (C.blocks n) * dyadicSize (C.blockDepth n)`
multiplicative loss) and regular `DualLPN`, asymptotic recovery of `subfieldVOLEPCG_secure`, and
exact `1 / 2`-advantage separations against zero-column codes (`#4088`, `#5285`).

## Scope

Original library finite-control refinements (`#4088`, `#5285`) of the `PCG.Secure` (Security) half
of [BoyleCouteauGilboaIshaiKohlScholl2019], §5.1, Theorem 24 only — not full Theorem 24. Consistent
with `CslibFrontier/Crypto/Protocols/VOLE/PCG/SubfieldVOLE.lean`, `PCG.Correct` / `PCG.IsSecure`
and silent random OT `G_OT` remain open under `#13167` and `#5293`, the code `C` is a fixed
public efficient family with polynomially bounded `2 ^ C.blockDepth n`, and the dual-LPN
assumption uses regular weight-`t` noise (Remark 9) rather than `HW_t`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.svoleFirstSyndromeBitDist`: deterministic polynomial-time
  distinguisher testing bit `0` of the sender correlation word `r₀` in `(k₁, r₀)`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.exists_svolePRGReduction_controlWithin`: adversary-independent
  `oneCallControlProfile` finite-control lift for `svolePRGReduction`.
* `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secureAt_false_controlWithin`,
  `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secureAt_true_controlWithin`: concrete
  finite-control `PCG.SecureAt` reductions for both corrupted parties (`PCG.Secure` half only).
* `Cslib.Crypto.Protocols.VOLE.subfieldVOLEPCG_secure_of_controlWithin`: asymptotic recovery of
  `(subfieldVOLEPCG hgen hC hblockLen).Secure` from `WithinDistinguisherControl` PRG and
  `DualLPN` assumptions.
* `Cslib.Crypto.Protocols.VOLE.isPPT_svoleFirstSyndromeBitDist`,
  `Cslib.Crypto.Protocols.VOLE.exists_withinDistinguisherControl_svoleFirstSyndromeBitDist`,
  `Cslib.Crypto.Protocols.VOLE.advantage_subfieldVOLEPCG_true_zeroCol_eq_half`,
  `Cslib.Crypto.Protocols.VOLE.not_indistinguishableWithin_subfieldVOLEPCG_true_zeroCol_of_lt_half`,
  `Cslib.Crypto.Protocols.VOLE.not_subfieldVOLEPCG_secureAt_true_of_zeroCol`: uniform PPT /
  finite-control certificates, exact `1 / 2` advantage, concrete `< 1 / 2` refutations over
  arbitrary resource predicates, and asymptotic failure of `subfieldVOLEPCG.SecureAt true` on any
  zero-column regular code (with `0 < C.length n`).

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §5.1 (Fig. 3, Theorem 24, pp. 24–25, full version HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Probability Probability.ControlTime
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control PRG and DualLPN reductions for `subfieldVOLEPCG` -/

/-- Adversary-independent finite-control lifting for `svolePRGReduction`: lifts
`WithinDistinguisherControl` across `svolePRGChallenge` using `oneCallControlProfile`. -/
theorem exists_svolePRGReduction_controlWithin
    {generator : List Bool → List Bool} (hgen : ComputableInPolyTime generator encBits encBits)
    {C : RegularCode} (hC : C.IsEfficient) (b : Bool)
    {process : ℕ → List Bool → List (List Bool) → ProbComp (List Bool)}
    (hproc : IsPPTOn encSVOLEProcInput encBits fun p => process p.1 p.2.1 p.2.2) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          (svolePRGReduction generator C b process D) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_oneCallWrapper_controlTime
    (prep := fun (_, (_, out)) => out) (post := fun ((_, (flag, _)), acc) => flag && acc)
    (isPPTOn_svolePRGChallenge hgen hC b hproc) (by realize_ppt) (by realize_ppt)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD => (hwrap n B D hD).congr fun ⟨m, prgOut⟩ => ?_⟩
  simp only [eval_svolePRGReduction_eq, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (flag, (n', out)) _ => ?_
  cases flag <;> simp [PMF.bind_pure, PMF.bind_const]

private theorem exists_svolePRGPair_controlWithin {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode} (hC : C.IsEfficient)
    (b : Bool) {procR procI : ℕ → List Bool → List (List Bool) → ProbComp (List Bool)}
    (hR : IsPPTOn encSVOLEProcInput encBits fun p => procR p.1 p.2.1 p.2.2)
    (hI : IsPPTOn encSVOLEProcInput encBits fun p => procI p.1 p.2.1 p.2.2) :
    ∃ kPRG sPRG cPRG dPRG : ℕ, 1 ≤ cPRG ∧ 1 ≤ dPRG ∧
      ∀ {εPRG : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
          (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
          WithinDistinguisherControl εPRG →
        ∀ n B D, WithinDistinguisherControl n B D →
          Game.advantage
              (distinguishingGame (generatorEnsemble generator n)
                (svolePRGReduction generator C b procR D n))
              (distinguishingGame (BitString.uniformList (2 * n + 2))
                (svolePRGReduction generator C b procR D n)) +
            Game.advantage
              (distinguishingGame (generatorEnsemble generator n)
                (svolePRGReduction generator C b procI D n))
              (distinguishingGame (BitString.uniformList (2 * n + 2))
                (svolePRGReduction generator C b procI D n)) ≤
            2 * εPRG n (oneCallControlProfile kPRG sPRG cPRG dPRG B) := by
  obtain ⟨kR, sR, cR, dR, hcR, hdR, hwrapR⟩ := exists_svolePRGReduction_controlWithin hgen hC b hR
  obtain ⟨kI, sI, cI, dI, hcI, hdI, hwrapI⟩ := exists_svolePRGReduction_controlWithin hgen hC b hI
  refine ⟨max kR kI, max sR sI, max cR cI, max dR dI, hcR.trans (le_max_left _ _),
    hdR.trans (le_max_left _ _), fun hPRG n B D hD => ?_⟩
  let B' := oneCallControlProfile (max kR kI) (max sR sI) (max cR cI) (max dR dI) B
  have h1 := hPRG n B' _ ((hwrapR n B D hD).mono (Nat.add_le_add_left (le_max_left _ _) _)
    (Nat.add_le_add_left (le_max_left _ _) _)
    fun _ => oneCallControlSteps_le (le_max_left _ _) (le_max_left _ _) (fun _ => le_rfl) _)
  have h2 := hPRG n B' _ ((hwrapI n B D hD).mono (Nat.add_le_add_left (le_max_right _ _) _)
    (Nat.add_le_add_left (le_max_right _ _) _)
    fun _ => oneCallControlSteps_le (le_max_right _ _) (le_max_right _ _) (fun _ => le_rfl) _)
  exact (add_le_add h1 h2).trans_eq (two_mul _).symm

/-- Concrete finite-control `PCG.SecureAt false` reduction for corrupted sender (`σ = false`) on
`subfieldVOLEPCG`: reduces `WithinDistinguisherControl` distinguishing between `realView false` and
`idealView false` to the underlying PRG expanding `n ↦ 2 * n + 2` with fixed, adversary- and
`εPRG`-independent `oneCallControlProfile` overheads and
`2 * dyadicSize (C.blocks n) * dyadicSize (C.blockDepth n)` multiplicative loss. Security half only
(`PCG.Correct` / `PCG.IsSecure` remain open under `#13167`, `#5293`). -/
theorem subfieldVOLEPCG_secureAt_false_controlWithin {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    ∃ kPRG sPRG cPRG dPRG : ℕ, 1 ≤ cPRG ∧ 1 ≤ dPRG ∧
      ∀ {εPRG : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
          (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
          WithinDistinguisherControl εPRG →
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView false n)
            (D n))
          (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView false n)
            (D n))
          WithinDistinguisherControl
          fun n B =>
            2 * (dyadicSize (C.blocks n) : ℝ≥0) * (dyadicSize (C.blockDepth n) : ℝ≥0) *
              εPRG n (oneCallControlProfile kPRG sPRG cPRG dPRG B) := by
  obtain ⟨kPRG, sPRG, cPRG, dPRG, hc, hd, hpair⟩ := exists_svolePRGPair_controlWithin hgen hC false
    (isPPTOn_svoleFalseRealProc hgen hC hblockLen) (isPPTOn_svoleFalseIdealProc hgen hC hblockLen)
  refine ⟨kPRG, sPRG, cPRG, dPRG, hc, hd, fun {εPRG} hPRG n B D hD => ?_⟩
  exact (subfieldVOLEPCG_realView_false_advantage_le hgen hlen hC hblockLen D n).trans
    ((mul_le_mul_of_nonneg_left (hpair hPRG n B D hD) (by positivity)).trans_eq (by ring))

/-- Concrete finite-control `PCG.SecureAt true` reduction for corrupted receiver (`σ = true`) on
`subfieldVOLEPCG`: reduces `WithinDistinguisherControl` distinguishing between `realView true` and
`idealView true` to the PRG expanding `n ↦ 2 * n + 2` (`oneCallControlProfile` overheads,
`2 * dyadicSize (C.blocks n) * dyadicSize (C.blockDepth n)` multiplicative loss) and regular
`DualLPN` (`samplePrepareControlProfile` postprocessing overhead), with overheads independent of the
adversary, `εPRG`, and `εLPN`. Security half only (`PCG.Correct` / `PCG.IsSecure` remain open
under `#13167`, `#5293`). -/
theorem subfieldVOLEPCG_secureAt_true_controlWithin {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n) :
    ∃ kPRG sPRG cPRG dPRG kLPN sLPN cLPN dLPN : ℕ,
      1 ≤ cPRG ∧ 1 ≤ dPRG ∧ 1 ≤ cLPN ∧ 1 ≤ dLPN ∧
        ∀ {εPRG εLPN : ℕ → ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin
            (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
            (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
            WithinDistinguisherControl εPRG →
          Game.IndistinguishableWithin
            (fun D n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (D n))
            (fun D n => distinguishingGame (BitString.uniformList (C.length n)) (D n))
            WithinDistinguisherControl εLPN →
          Game.IndistinguishableWithin
            (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n)
              (D n))
            (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n)
              (D n))
            WithinDistinguisherControl
            fun n B =>
              2 * (dyadicSize (C.blocks n) : ℝ≥0) * (dyadicSize (C.blockDepth n) : ℝ≥0) *
                εPRG n (oneCallControlProfile kPRG sPRG cPRG dPRG B) +
              εLPN n (samplePrepareControlProfile kLPN sLPN cLPN dLPN B) := by
  obtain ⟨kPRG, sPRG, cPRG, dPRG, hc, hd, hpair⟩ := exists_svolePRGPair_controlWithin hgen hC true
    (isPPTOn_svoleTrueRealProc hgen hC hblockLen) (isPPTOn_svoleTrueIdealProc hgen hC hblockLen)
  obtain ⟨kL, sL, cL, dL, hcL, hdL, hwrapL⟩ :=
    exists_withinControlProfile_samplePrepare (isPPTOn_svoleTrueLPNPost hgen hC hblockLen)
      (prep := fun ((m, _), out) => (m, out)) (by realize_ppt)
  refine ⟨kPRG, sPRG, cPRG, dPRG, kL, sL, cL, dL, hc, hd, hcL, hdL,
    fun {εPRG εLPN} hPRG hLPN n B D hD => ?_⟩
  have h3 := hLPN n (samplePrepareControlProfile kL sL cL dL B)
    (fun k w => svoleTrueLPNPost generator C k w >>= D k)
    ((hwrapL n B (fun p => D p.1 p.2) hD).congr fun _ => rfl)
  exact (subfieldVOLEPCG_realView_true_advantage_le hgen hlen hC hblockLen D n).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (hpair hPRG n B D hD) (by positivity)) h3).trans_eq
      (by ring))

/-- Recover asymptotic `(subfieldVOLEPCG hgen hC hblockLen).Secure` (Security half of Theorem 24
only; `PCG.Correct` / `PCG.IsSecure` remain open under `#13167`, `#5293`) from concrete
finite-control PRG and regular `DualLPN` bounds negligible along every polynomially bounded step
profile. -/
theorem subfieldVOLEPCG_secure_of_controlWithin {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {εPRG εLPN : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG)
    (hnegPRG : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εPRG n B)
    (hLPN : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (C.length n)) (D n))
      WithinDistinguisherControl εLPN)
    (hnegLPN : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εLPN n B) :
    (subfieldVOLEPCG hgen hC hblockLen).Secure := by
  have _ := dyadicSize_polynomiallyBounded.comp hC.blocks.polynomiallyBounded
  have _ := dyadicSize_polynomiallyBounded.comp hC.blockDepth.polynomiallyBounded
  rintro (_ | _)
  · obtain ⟨kPRG, sPRG, cPRG, dPRG, -, -, hsec⟩ :=
      subfieldVOLEPCG_secureAt_false_controlWithin hgen hlen hC hblockLen
    refine indistinguishable_of_controlWithin (hsec hPRG) fun B hB => ?_
    have _ := hnegPRG (oneCallControlProfile kPRG sPRG cPRG dPRG B)
      (polynomiallyBounded_oneCallControlProfile hB)
    negligible
  · obtain ⟨kPRG, sPRG, cPRG, dPRG, kL, sL, cL, dL, -, -, -, -, hsec⟩ :=
      subfieldVOLEPCG_secureAt_true_controlWithin hgen hlen hC hblockLen
    refine indistinguishable_of_controlWithin (hsec hPRG hLPN) fun B hB => ?_
    have _ := hnegPRG (oneCallControlProfile kPRG sPRG cPRG dPRG B)
      (polynomiallyBounded_oneCallControlProfile hB)
    have _ := hnegLPN (samplePrepareControlProfile kL sL cL dL B)
      (polynomiallyBounded_samplePrepareSteps hB)
    negligible

/-! ### 2. Exact `1 / 2` separations and concrete refutations on zero-column codes -/

/-- Deterministic polynomial-time distinguisher testing whether bit `0` of the sender correlation
word `r₀` in a framed `(k₁, r₀)` view is `false`. -/
noncomputable def svoleFirstSyndromeBitDist : Distinguisher :=
  let dec := Decoder.pair Decoder.bits Decoder.bits
  fun _ w => pure (!(dec.decode w).2.getD 0 false)

/-- Uniform strict-PPT certificate for `svoleFirstSyndromeBitDist`. -/
theorem isPPT_svoleFirstSyndromeBitDist : IsPPT encBool svoleFirstSyndromeBitDist := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  realize_ppt [svoleFirstSyndromeBitDist]

/-- Finite-control profile witness for `svoleFirstSyndromeBitDist`. -/
theorem exists_withinDistinguisherControl_svoleFirstSyndromeBitDist :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B svoleFirstSyndromeBitDist :=
  exists_withinControlProfile_of_isPPTOn isPPT_svoleFirstSyndromeBitDist.on

private theorem syndrome_getD_zero_false (C : RegularCode) (n : ℕ) (hlen : 0 < C.length n)
    {pts : List (List Bool)} (hpts_len : pts.length = C.blocks n)
    (hpts_w : ∀ x ∈ pts, x.length = C.blockDepth n)
    (hcol : ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
      (C.column n j x).getD 0 false = false) :
    (C.syndrome n pts).getD 0 false = false := by
  rw [← List.ofFn_getElem (xs := pts), RegularCode.syndrome_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp only [hlen, ↓reduceDIte, Option.getD_some]
  exact Finset.sum_eq_zero fun j _ =>
    hcol j.val (hpts_len ▸ j.isLt) pts[j] (hpts_w pts[j] (List.getElem_mem j.isLt))

/-- Whenever `0 < C.length n` and every in-domain column `j < C.blocks n` on point words of length
`C.blockDepth n` has bit `0` equal to `false`, `svoleFirstSyndromeBitDist` separates
`(subfieldVOLEPCG hgen hC hblockLen).realView true n` from `idealView true n` with exact advantage
`1 / 2`, independently of `generator`. -/
theorem advantage_subfieldVOLEPCG_true_zeroCol_eq_half {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {n : ℕ} (hlen : 0 < C.length n)
    (hcol : ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
      (C.column n j x).getD 0 false = false) :
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n)
          (svoleFirstSyndromeBitDist n))
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n)
          (svoleFirstSyndromeBitDist n)) = 1 / 2 := by
  refine (congrArg₂ Game.advantage ?_ ?_).trans
    (by rw [Game.advantage_pure_true_uniformBool, one_div])
  · simp only [distinguishingGame_eq_bind, PCG.realView, subfieldVOLEPCG, ↓reduceIte,
      pmf_norm, svoleFirstSyndromeBitDist, Decoder.decode_enc]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ks _ => ?_
    obtain ⟨pts, hpts_len, hpts_w, htake⟩ := svoleExpandWord_false_take_length generator C n ks.1
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_take_of_lt hlen, htake,
      ← List.getD_eq_getElem?_getD, syndrome_getD_zero_false C n hlen hpts_len hpts_w hcol]
    rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
    simp only [distinguishingGame_eq_bind, PCG.idealView, subfieldVOLEPCG,
      subfieldVOLECorrelation_rsample, ↓reduceIte, BitString.eval_sampleList, BitString.uniformList,
      pmf_norm, svoleFirstSyndromeBitDist, Decoder.decode_enc, hm,
      show ∀ (u : BitString (m + 1)) (r : List Bool), (List.ofFn u ++ r).getD 0 false = u 0 from
        fun _ _ => by simp [List.getD_eq_getElem?_getD], PMF.bind_const]
    rw [show ((PMF.uniformOfFintype (BitString (m + 1))).bind fun a => PMF.pure !a 0) =
        ((PMF.uniformOfFintype (BitString (m + 1))).map (· 0)).map Bool.not by
      simp only [PMF.map, pmf_norm],
      ← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    exact Probability.PMF.uniformOfFintype_map_equiv (Function.Involutive.toPerm _ Bool.not_not)

/-- Concrete refutation of `subfieldVOLEPCG.SecureAt true` at every error bound `ε n₀ r₀ < 1 / 2`
over arbitrary adversary classes and resource predicates whenever `0 < C.length n₀`, every in-domain
column `j < C.blocks n₀` on `C.blockDepth n₀`-bit point words has bit `0` equal to `false`, and
`Within n₀ r₀ svoleFirstSyndromeBitDist`. -/
theorem not_indistinguishableWithin_subfieldVOLEPCG_true_zeroCol_of_lt_half
    {Resource : Type*} {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hlen : 0 < C.length n₀)
    (hcol : ∀ j < C.blocks n₀, ∀ x : List Bool, x.length = C.blockDepth n₀ →
      (C.column n₀ j x).getD 0 false = false)
    (hWithin : Within n₀ r₀ svoleFirstSyndromeBitDist) (hlt : ε n₀ r₀ < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n) (D n))
        (fun D n => distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n) (D n))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n₀ r₀ svoleFirstSyndromeBitDist hWithin <| by
    simpa only [advantage_subfieldVOLEPCG_true_zeroCol_eq_half hgen hC hblockLen hlen hcol] using
      hlt

/-- Asymptotic non-vacuity refutation: `subfieldVOLEPCG` fails `PCG.SecureAt true` on any
efficient regular code whose in-domain columns frequently vanish at coordinate `0` (with
`0 < C.length n`). -/
theorem not_subfieldVOLEPCG_secureAt_true_of_zeroCol {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) {C : RegularCode}
    (hC : C.IsEfficient) (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    (hfreq : ∃ᶠ n in Filter.atTop, 0 < C.length n ∧
      ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
        (C.column n j x).getD 0 false = false) :
    ¬ (subfieldVOLEPCG hgen hC hblockLen).SecureAt true := fun hsec =>
  not_negligible_of_frequently_ge (by norm_num)
    (hfreq.mono fun _ hn =>
      (advantage_subfieldVOLEPCG_true_zeroCol_eq_half hgen hC hblockLen hn.1 hn.2).ge)
    (hsec svoleFirstSyndromeBitDist isPPT_svoleFirstSyndromeBitDist)

end Cslib.Crypto.Protocols.VOLE
