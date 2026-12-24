/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir
import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.GoodCache
import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.Soundness
import CslibFrontierTests.Crypto.KZG
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Witnesses for KZG-Compiled Plookup, `q`-SDH Binding, AGM, and Fiat–Shamir Soundness

External-module non-vacuity and soundness-experiment tests for
`CslibFrontier.Crypto.Protocols.Plookup.KZG`, `CslibFrontier.Crypto.Protocols.Plookup.AGM`,
`CslibFrontier.Crypto.Protocols.Plookup.FiatShamir`, and the word-level Fiat–Shamir compilation
(`Plookup.FiatShamir.{Completeness,PolyBounds,Reduction,BadCache,GoodCache,Soundness}`) using
`CslibFrontierTests.Crypto.KZG.testPairing`:

1. **Completeness at concrete challenges (`p = 7`)**: `plookupKZG_complete` at
   `(β, γ, v, ζ) = (0, γ, 1, 0)` for a `γ` with nonzero grand-product denominators, witnessing that
   the denominator guard is satisfiable.
2. **Nontrivial winning transcript-binding break (`p = 7`)**: two verifying ten-slot transcripts
   against zero commitments that disagree on slot `f(0)` (`0 ≠ 1`), on which
   `plookupTranscriptExtractQSDH_sound` yields a valid `q`-SDH witness.
3. **Forged verifying proof and explicit extraction (`p = 7`)**: a `plookupKZGVerify`-accepting
   proof against honest commitments to the all-zero tuple with forged claim `Z(0) = 1`, on which
   `plookupKZGExtract` returns the shifted trapdoor `(0, 3⁻¹ • g₀)`.
4. **Known-polynomial soundness experiment (`p = 37`)**: the honest-opening prover with `f = C 2`
   against table `(1, 1, 1)` satisfies `plookupKZGCheat` at `(τ = 3, 0, 0, 0, 0)`, never
   satisfies `plookupKZGExtractWin`, and cheats with probability at most `24 / 37 < 1`.
5. **Input-reading transcript adversary**: `genTranscriptAdv P` satisfies
   `PlookupKZGTranscriptBindAdversary.IsPPT`, and `isPPT_plookupTranscriptToQSDH` applies to it.
6. **Interactive AGM non-vacuity and boundary witnesses (`p = 37`, `tSrs = 4`)**: `cheatAGMProver P`
   is uniform strict PPT, has concrete `< 1` soundness slack `133 / 148 < 1` at `n = 4`, cheats on
   in-support `p37` whenever `γ = 0` (`IsPlookupAGMCheat`, `0 < succProbability`, and
   `¬ PlookupKZGAGMSound testPairing agmSpec37`), while MSM-mismatched and degree-overflow
   representations fail `IsValidKZGAlgebraicRep` and `IsPlookupAGMCheat`.
7. **Fiat-Shamir KZG-Plookup ROM and uncommitted-challenge attack (`Plookup.FiatShamir`,
   `p = 97`, `d = 2`, `tSrs = 6`)**: `τ`-independent cached (`= 0`) and empty-cache
   (`≤ 7 / 97 < 1`) completeness plus out-of-table negative check, instance-bound query separation
   for distinct `(d, ω)` sharing `commT = g₀` and `d + 1 > tSrs` verifier rejection, concrete
   colliding-cache extraction (`extractProofCommitCollision`, `extractProofTrapdoorAnnihilator`)
   and non-colliding `= none` witness, `Q = 1` escape soundness (`≤ 76 / 97 < 1`), and 3-query
   uncommitted-challenge forgery (`= 1`, `plookupKZGExtract = none`).
8. **Fiat–Shamir completeness (`Plookup.FiatShamir.Completeness`, `p = 7`, `d = 1`, `ω = 2`)**:
   `plookupFS_complete_of_nonPole` for both `plookupFSVerify` and `plookupFSVerifyWord`, and ROM
   completeness bound `≤ 5 / 7 < 1`.
9. **Concrete `diffBG`, tensor-slicing, and aggregation non-zeroness (`p = 7`, `p = 37`)**:
   non-vanishing `diffBG` and `aggModTensor` at the `2 * d + 2 < |F|` boundary (`p = 7, d = 1`) and
   at `p = 37, d = 1` with concrete `< 1` Schwartz–Zippel bounds.
10. **Word-level Fiat–Shamir AGM + ROM soundness (`Reduction`, `BadCache`, `GoodCache`,
    `Soundness`; `p = 7, 37, 271`)**: winning and failing instances of `IsPlookupFSCheat`, concrete
    `[3]` vs `[0, 1]` algebraic collision at `p = 37, τ = 3` triggering `conflictBreak_sound`,
    non-vacuous `< 1` concrete `plookupFS_soundGame_le` bounds on `p = 271` for both `Q = 0`
    (`799 / 1084 < 1`) and `Q = 1` (`4235 / 4336 < 1`), sharp `2 * d + 2 < q` application of
    `not_badCache_contradiction` at `p = 7, d = 1`, `isPPT_plookupFSToTranscriptBind`, and
    `plookupFSSound_of_qsdhHard`.
-/

set_option linter.privateModule false

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig
open Cslib.Crypto.Protocols.KZG Cslib.Crypto.Protocols.Plookup
open Cslib.Crypto.Protocols.PolynomialIOP (GrandProdChallenges)
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.KZG
open scoped ENNReal

private abbrev p7 : PrimeDesc := ⟨7, by decide⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev p37 : PrimeDesc := ⟨37, by decide⟩

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem kzgVerifySingle_zero_forge_p7 :
    kzgVerifySingle (KZGSRS.setup testPairing p7 4 (3 : ZMod 7))
      (0 : ZMod 7) (0 : ZMod 7) (1 : ZMod 7) (-(3 : ZMod 7)⁻¹) = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [KZGSRS.setup, zero_sub, zero_smul, sub_zero, one_smul]
  have h1 : testPairing.pair p7 (-(1 : ZMod 7)) (testPairing.G₁.generator p7) =
      (-1 : ZMod 7) • testPairing.GT.generator p7 := by
    simpa only [neg_one_smul, one_smul, mul_one] using
      testPairing.pair_smul_generator_smul_generator (d := p7) (-1 : ZMod 7) (1 : ZMod 7)
  have h2 : testPairing.pair p7 (-(3 : ZMod 7)⁻¹) ((3 : ZMod 7) • testPairing.G₁.generator p7) =
      (-(3 : ZMod 7)⁻¹ * 3) • testPairing.GT.generator p7 := by
    simpa only [smul_eq_mul, mul_one] using
      testPairing.pair_smul_generator_smul_generator (d := p7) (-(3 : ZMod 7)⁻¹) (3 : ZMod 7)
  have h3 : (-(3 : ZMod 7)⁻¹ * 3 : ZMod 7) = -1 := by
    rw [neg_mul, inv_mul_cancel₀ (by decide)]
  change testPairing.pair p7 (-(1 : ZMod 7)) (testPairing.G₁.generator p7) =
    testPairing.pair p7 (-(3 : ZMod 7)⁻¹) ((3 : ZMod 7) • testPairing.G₁.generator p7)
  rw [h1, h2, h3]

/-- Completeness witness over `testPairing` at `p = 7`, `τ = 3`: for `f = (3, 1)` and
`t = (1, 3, 5)`, `plookupKZG_complete` yields a merged vector `s` and a `γ` with nonzero
grand-product denominators at `β = 0`, and the honest KZG-compiled proof verifies at the concrete
challenges `(β, γ, v, ζ) = (0, γ, 1, 0)`. -/
example :
    let srs := KZGSRS.setup testPairing p7 4 (3 : ZMod 7)
    let t : Fin 3 → ZMod 7 := ![1, 3, 5]
    let f : Fin 2 → ZMod 7 := ![3, 1]
    ∃ (s : Fin 5 → ZMod 7) (γ : ZMod 7),
      (∀ k : Fin 2, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ k ≠ 0) ∧
        let fPoly := plookupInterp 1 (2 : ZMod 7) (Fin.snoc f 0)
        let tPoly := plookupInterp 1 (2 : ZMod 7) t
        let h₁Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₁ s)
        let h₂Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₂ s)
        let zPoly := plookupInterp 1 (2 : ZMod 7)
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ)
        let qPoly := plookupQuotPoly 1 (2 : ZMod 7) 0 γ 1 fPoly tPoly h₁Poly h₂Poly zPoly
        plookupKZGVerify srs 1 2 0 γ 1 0
          (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGEvals (2 : ZMod 7) 0 fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGOpen srs 2 0 fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  intro srs t f
  have hω : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨s, hs⟩ :=
    plookupKZG_complete (P := testPairing) (desc := p7) (tSrs := 4) (3 : ZMod 7) hω (by omega) hf
  let bad : Finset (ZMod 7) :=
    {-plookupSplitH₁ (d := 1) s 0, -plookupSplitH₁ (d := 1) s 1,
      -plookupSplitH₂ (d := 1) s 0, -plookupSplitH₂ (d := 1) s 1}
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod 7)).card := by
    calc bad.card ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          simp
      _ < 7 := by decide
      _ = (Finset.univ : Finset (ZMod 7)).card := by simp [ZMod.card]
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hden : ∀ k : Fin 2, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ k ≠ 0 := by
    intro k
    have hne : ∀ x : ZMod 7, -x ∈ bad → γ + x ≠ 0 := fun x hx h0 =>
      hγ (by rwa [eq_neg_of_add_eq_zero_left h0])
    fin_cases k <;> simp only [plookupDen, add_zero, mul_one, zero_mul] <;>
      exact mul_ne_zero (hne _ (by simp [bad])) (hne _ (by simp [bad]))
  exact ⟨s, γ, hden, hs 0 γ 1 0 hden⟩

/-- Nontrivial winning Plookup KZG transcript-binding witness over `testPairing` at `p = 7`,
`τ = 3`: two verifying ten-slot transcripts for zero commitments disagree on slot `f(0)` (`0 ≠ 1`),
and `plookupTranscriptExtractQSDH` extracts a valid `q`-SDH witness `(c, encode ((3 + c)⁻¹ • g₀))`
with `3 + c ≠ 0`. -/
example :
    ∃ out : PlookupTranscriptBreak,
      IsEncodedPlookupKZGTranscriptBreak testPairing p7 4 (3 : ZMod 7) out ∧
        let res := plookupTranscriptExtractQSDH testPairing p7 out
        (3 : ZMod 7) + (res.1 : ZMod 7) ≠ 0 ∧
          res.2 = testPairing.G₀.encode p7
            (((3 : ZMod 7) + (res.1 : ZMod 7))⁻¹ • testPairing.G₀.generator p7) := by
  let enc0 : List Bool := testPairing.G₀.encode p7 (0 : ZMod 7)
  let s0 : PlookupSlotWord := ⟨0, enc0⟩
  let s1 : PlookupSlotWord := ⟨1, testPairing.G₀.encode p7 (-(3 : ZMod 7)⁻¹)⟩
  let o1 : PlookupOpenWords := ⟨s0, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩
  let o2 : PlookupOpenWords := ⟨s1, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩
  let out : PlookupTranscriptBreak := ⟨⟨enc0, enc0, enc0, enc0, enc0, enc0⟩, 2, 0, o1, o2⟩
  have hslot0 : ∀ z : ZMod 7, IsValidEncodedKZGSlot testPairing p7 4 (3 : ZMod 7) enc0 z s0 :=
    fun z => ⟨0, 0, rfl, rfl, by simp [kzgVerifySingle, s0]⟩
  have hslot1 : IsValidEncodedKZGSlot testPairing p7 4 (3 : ZMod 7) enc0 (0 : ZMod 7) s1 :=
    ⟨0, -(3 : ZMod 7)⁻¹, rfl, rfl, by simpa [s1] using kzgVerifySingle_zero_forge_p7⟩
  have hbreak : IsEncodedPlookupKZGTranscriptBreak testPairing p7 4 (3 : ZMod 7) out :=
    ⟨⟨hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      ⟨hslot1, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      Or.inl (by decide)⟩
  exact ⟨out, hbreak, plookupTranscriptExtractQSDH_sound testPairing p7 4 (3 : ZMod 7) hbreak⟩

/-- Concrete forged verifying proof over `testPairing` at `p = 7`, `τ = 3`: against honest
commitments to the all-zero tuple at `β = γ = v = ζ = 0`, the claimed value `Z(0) = 1` is forged
with proof `-(3⁻¹) • g₀`, `plookupKZGVerify` accepts, and `plookupKZGExtract` returns the shifted
trapdoor `(0, 3⁻¹ • g₀)`. -/
example :
    let srs := KZGSRS.setup testPairing p7 4 (3 : ZMod 7)
    let z0 : Polynomial (ZMod 7) := 0
    let evals : PlookupEvaluations (ZMod 7) := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
    let opens : PlookupOpenings (ZMod 7) := ⟨0, 0, 0, 0, 0, 0, 0, -(3 : ZMod 7)⁻¹, 0, 0⟩
    plookupKZGVerify srs 1 2 0 0 0 0 (plookupKZGCommit srs z0 z0 z0 z0 z0 z0) evals opens = true ∧
      plookupKZGExtract srs 2 0 z0 z0 z0 z0 z0 z0 evals opens =
        some (0, (3 : ZMod 7)⁻¹ • testPairing.G₀.generator p7) := by
  intro srs z0 evals opens
  have h0 : ∀ z : ZMod 7, kzgVerifySingle srs (0 : ZMod 7) z 0 0 = true := fun z => by
    simp [kzgVerifySingle]
  constructor
  · simp only [plookupKZGVerify, plookupKZGCommit, z0, kzgCommit_zero, evals, opens, h0,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, and_true]
    refine ⟨kzgVerifySingle_zero_forge_p7, ?_⟩
    simp [plookupCheckEq, plookupCheckLHS]
  · simp [plookupKZGExtract, plookupForgedSlotExtract, z0, evals, opens, kzgOpenSingle,
      kzgQuotient, kzgCommit_zero, kzgExtractTrapdoor]

/-- Soundness-experiment witness over `testPairing` at `p = 37` (`d = 1`, `ω = 10`, `tSrs = 4`):
the honest-opening prover with `f = C 2` against the constant table `(1, 1, 1)`, `Z = 1` and
`Q = 0` cheats at trapdoor `3` and the all-zero challenges (the aggregation challenge `0` discards
the grand-product identity), never makes `plookupKZGExtract` succeed, and by
`plookupKZG_cheat_prob_le_add_extractWin_prob` cheats with probability at most `24 / 37 < 1`. -/
example :
    let t : Fin 3 → ZMod 37 := fun _ => 1
    let prover : PlookupKZGProver testPairing p37 4 :=
      { fPoly := fun _ => C 2, h₁Poly := fun _ => 0, h₂Poly := fun _ => 0
        zPoly := fun _ _ _ => 1, qPoly := fun _ _ _ _ => 0
        evals := fun _ ch => plookupKZGEvals 10 ch.ζ (C 2) (plookupInterp 1 10 t) 0 0 1 0
        opens := fun srs ch => plookupKZGOpen srs 10 ch.ζ (C 2) (plookupInterp 1 10 t) 0 0 1 0 }
    plookupKZGCheat prover 1 10 t 3 ⟨0, 0, 0, 0⟩ ∧
      (∀ τ ch, ¬ plookupKZGExtractWin prover 1 10 t τ ch) ∧
      (PMF.uniformOfFintype (ZMod 37 × GrandProdChallenges (ZMod 37))).toOuterMeasure
        {x | plookupKZGCheat prover 1 10 t x.1 x.2} < 1 := by
  intro t prover
  have hω : IsPrimitiveRoot (10 : ZMod 37) 3 :=
    IsPrimitiveRoot.mk_of_lt (10 : ZMod 37) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hdeg : prover.DegreeLE :=
    ⟨fun _ => by simp [prover], fun _ => by simp [prover], fun _ => by simp [prover],
      fun _ _ _ => by simp [prover], fun _ _ _ _ => by simp [prover]⟩
  have htd : (plookupInterp 1 (10 : ZMod 37) t).natDegree ≤ 4 :=
    (natDegree_plookupInterp_le t).trans (by decide)
  have hbad : ∃ i : Fin 2, (C 2 : (ZMod 37)[X]).eval ((10 : ZMod 37) ^ i.val) ∉ Set.range t := by
    refine ⟨0, ?_⟩
    rintro ⟨k, hk⟩
    simp only [t, eval_C] at hk
    exact absurd hk (by decide)
  have hver := (plookupKZGVerify_honest_iff (P := testPairing) (desc := p37) (tSrs := 4)
    (fPoly := C 2) (tPoly := plookupInterp 1 10 t) (h₁Poly := 0) (h₂Poly := 0) (zPoly := 1)
    (qPoly := 0) (3 : ZMod 37) 1 10 0 0 0 0 (by simp) htd (by simp) (by simp) (by simp)
    (by simp)).mpr (by
      rw [eval_plookupAggPoly]
      simp)
  have hcheat : plookupKZGCheat prover 1 10 t 3 ⟨0, 0, 0, 0⟩ := ⟨hver, hbad⟩
  have hwin : ∀ τ ch, ¬ plookupKZGExtractWin prover 1 10 t τ ch := fun τ ch => by
    simp [plookupKZGExtractWin, plookupKZGExtract, plookupForgedSlotExtract, plookupKZGEvals,
      prover]
  have hle := plookupKZG_cheat_prob_le_add_extractWin_prob hω (by decide) prover hdeg t
  rw [show {x : ZMod 37 × GrandProdChallenges (ZMod 37) |
      plookupKZGExtractWin prover 1 10 t x.1 x.2} = ∅ from
    Set.eq_empty_of_forall_notMem fun x => hwin x.1 x.2, MeasureTheory.measure_empty,
    add_zero] at hle
  have hlt : ((24 : ℕ) : ℝ≥0∞) / (37 : ℕ) < 1 :=
    (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 37))).mpr (by
      rw [one_mul]
      exact_mod_cast (by decide : 24 < 37))
  exact ⟨hcheat, hwin, lt_of_le_of_lt hle hlt⟩

/-- Input-reading Plookup transcript-binding adversary over any `P`: every commitment and opening
proof is the encoded generator of the received description `inp.desc`. -/
private def genTranscriptAdv (P : PairingGroupFamily) : PlookupKZGTranscriptBindAdversary P :=
  fun _ inp =>
    let g := P.G₀.encode inp.desc (P.G₀.generator inp.desc)
    let s : PlookupSlotWord := ⟨0, g⟩
    let o : PlookupOpenWords := ⟨s, s, s, s, s, s, s, s, s, s⟩
    pure ⟨⟨g, g, g, g, g, g⟩, 0, 0, o, o⟩

/-- `genTranscriptAdv P` is an input-reading uniform strict-PPT witness for
`PlookupKZGTranscriptBindAdversary.IsPPT` (#11067). -/
private theorem genTranscriptAdv_isPPT (P : PairingGroupFamily) : (genTranscriptAdv P).IsPPT := by
  have hd := encQSDHInput_desc_polyTime P (ComputableInPolyTime.snd encUnary (encQSDHInput P))
  have hg := P.G₀.computableInPolyTime_encode_generator hd
  unfold PlookupKZGTranscriptBindAdversary.IsPPT genTranscriptAdv
  refine ComputableInPolyTime.isPPTOn ?_
  realize_ppt

/-- `isPPT_plookupTranscriptToQSDH` applies to the input-reading adversary `genTranscriptAdv P`
over an arbitrary `P : PairingGroupFamily`. -/
example (P : PairingGroupFamily) : (plookupTranscriptToQSDH P (genTranscriptAdv P)).IsPPT :=
  isPPT_plookupTranscriptToQSDH P (genTranscriptAdv_isPPT P)

/-! ## Concrete Witnesses for KZG-Compiled Plookup Algebraic Soundness (`Plookup.AGM`) -/

/-- Input-reading uniform strict-PPT algebraic prover over any pairing family: outputs valid
algebraic representations for `(f, h₁, h₂, Z, Q) = (0, 0, 0, C 1, 0)` and zero KZG opening proofs
with evaluations `(0, 1, 1, 0, 0, 0, 0, 1, 1, 0)`. -/
private def cheatAGMProver (P : PairingGroupFamily) : PlookupKZGAlgebraicProver P where
  commit₁ _ pub :=
    let g := P.G₀.encode pub.desc (P.G₀.generator pub.desc)
    let z := P.G₀.smul (pub.desc, 0, g)
    pure ⟨z, [], z, [], z, [], z⟩
  commit₂ _ pub st _ _ :=
    let g := P.G₀.encode pub.desc (P.G₀.generator pub.desc)
    pure ⟨g, [1], st⟩
  commit₃ _ pub st _ _ _ :=
    let g := P.G₀.encode pub.desc (P.G₀.generator pub.desc)
    let z := P.G₀.smul (pub.desc, 0, g)
    pure ⟨z, [], st⟩
  openProof _ pub _ _ _ _ _ :=
    let g := P.G₀.encode pub.desc (P.G₀.generator pub.desc)
    let z := P.G₀.smul (pub.desc, 0, g)
    let s0 : PlookupSlotWord := ⟨0, z⟩
    let s1 : PlookupSlotWord := ⟨1, z⟩
    pure ⟨s0, s1, s1, s0, s0, s0, s0, s1, s1, s0⟩

private theorem cheatAGMProver_isPPT (P : PairingGroupFamily) : (cheatAGMProver P).IsPPT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P => x.2.desc)
        (encPlookupAGMIn₁ P) P.G₀.encDesc := by realize_ppt
    have hg := P.G₀.computableInPolyTime_encode_generator hdesc
    have hsmul := P.G₀.computableInPolyTime_smul
    realize_ppt
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ => x.2.1.desc)
        (encPlookupAGMIn₂ P) P.G₀.encDesc := by realize_ppt
    have hg := P.G₀.computableInPolyTime_encode_generator hdesc
    realize_ppt
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ => x.2.1.desc)
        (encPlookupAGMIn₃ P) P.G₀.encDesc := by realize_ppt
    have hg := P.G₀.computableInPolyTime_encode_generator hdesc
    have hsmul := P.G₀.computableInPolyTime_smul
    realize_ppt
  · refine ComputableInPolyTime.isPPTOn ?_
    have hdesc : ComputableInPolyTime
        (fun x : ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ × ℕ => x.2.1.desc)
        (encPlookupAGMIn₄ P) P.G₀.encDesc := by realize_ppt
    have hg := P.G₀.computableInPolyTime_encode_generator hdesc
    have hsmul := P.G₀.computableInPolyTime_smul
    realize_ppt

/-- Concrete `p = 37` Plookup spec (`d = 1`, `tSrs = 4`, primitive 3rd root `ω = 10 mod 37`,
constant table `[1, 1, 1]`). -/
private noncomputable def agmSpec37 : PlookupKZGSpec testPairing where
  tSrs := fun _ => 4
  setup := fun _ => PMF.pure p37
  d := fun _ => 1
  ω := fun _ _ => 10
  table := fun _ _ => [1, 1, 1]
  tSrs_poly := ⟨1, Filter.eventually_atTop.mpr ⟨4, fun _ hn => by simpa using hn⟩⟩
  d_ppt := by realize_ppt
  ω_ppt := by realize_ppt
  table_ppt := by realize_ppt
  d_le_tSrs := fun _ => by norm_num
  isPrimitiveRoot_ω := fun _ desc hdesc => by
    have hEq : desc = p37 := by
      simpa only [PMF.support_pure, Set.mem_singleton_iff] using hdesc
    subst hEq
    exact IsPrimitiveRoot.mk_of_lt (10 : ZMod p37.val) (by decide) (by decide)
      fun l hl1 hl2 => by
        interval_cases l <;> decide
  table_length := fun _ _ _ => rfl

private abbrev agmGen37 : List Bool :=
  testPairing.G₀.encode p37 (testPairing.G₀.generator p37)

private abbrev agmZero37 : List Bool :=
  testPairing.G₀.smul (p37, 0, agmGen37)

private abbrev agmCheatC₁ : PlookupAlgCommit₁ :=
  ⟨agmZero37, [], agmZero37, [], agmZero37, [], agmZero37⟩

private abbrev agmCheatC₂ : PlookupAlgCommit₂ :=
  ⟨agmGen37, [1], agmZero37⟩

private abbrev agmCheatC₃ : PlookupAlgCommit₃ :=
  ⟨agmZero37, [], agmZero37⟩

private abbrev agmCheatS0 : PlookupSlotWord := ⟨0, agmZero37⟩

private abbrev agmCheatS1 : PlookupSlotWord := ⟨1, agmZero37⟩

private abbrev agmCheatOp : PlookupOpenWords :=
  ⟨agmCheatS0, agmCheatS1, agmCheatS1, agmCheatS0, agmCheatS0,
    agmCheatS0, agmCheatS0, agmCheatS1, agmCheatS1, agmCheatS0⟩

private theorem powerTable37_eq_ofFn (τ : ZMod (testPairing.G₀.order p37)) :
    testPairing.G₀.powerTable p37 4 τ = List.ofFn fun i : Fin 5 =>
      testPairing.G₀.encode p37 ((τ ^ i.val) • testPairing.G₀.generator p37) := by
  refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  simp only [List.getElem_ofFn, testPairing.G₀.getElem_powerTable p37 4 τ hi1]

private theorem cheatAGMProver_cheat_at_gamma_zero (n : ℕ)
    (τ β v ζ : ZMod (testPairing.G₀.order p37)) :
    IsPlookupAGMCheat testPairing agmSpec37 n p37 τ
      agmCheatC₁ β 0 agmCheatC₂ v agmCheatC₃ ζ agmCheatOp := by
  have hzG : agmZero37 = testPairing.G₀.encode p37 (0 : testPairing.G₀.Carrier p37) := by
    change testPairing.G₀.smul
      (p37, 0, testPairing.G₀.encode p37 (testPairing.G₀.generator p37)) = _
    rw [testPairing.G₀.smul_encode]
    simp
  have hmsm0 : agmZero37 =
      testPairing.G₀.groupMsmWord p37 [] (testPairing.G₀.powerTable p37 4 τ) := by
    simp [hzG, PrimeOrderGroupFamily.groupMsmWord]
  have hmsm1 : agmGen37 =
      testPairing.G₀.groupMsmWord p37 [1] (testPairing.G₀.powerTable p37 4 τ) := by
    rw [powerTable37_eq_ofFn, PrimeOrderGroupFamily.groupMsmWord_ofFn_nat]
    simp [agmGen37, Fin.sum_univ_five]
  have hrep0 : IsValidKZGAlgebraicRep testPairing p37 4 (testPairing.G₀.powerTable p37 4 τ)
      agmZero37 [] := ⟨by simp, hmsm0⟩
  have hrep1 : IsValidKZGAlgebraicRep testPairing p37 4 (testPairing.G₀.powerTable p37 4 τ)
      agmGen37 [1] := ⟨by simp, hmsm1⟩
  have hω : IsPrimitiveRoot (10 : ZMod p37.val) 3 :=
    agmSpec37.isPrimitiveRoot_ω n p37 (by simp [agmSpec37])
  have htabVec : plookupTableVec agmSpec37 n p37 = fun _ => (1 : ZMod 37) := by
    ext k
    fin_cases k <;> rfl
  have htPoly : plookupInterp 1 (10 : ZMod 37) (plookupTableVec agmSpec37 n p37) = C 1 := by
    let vals : Fin 3 → ZMod 37 := plookupTableVec agmSpec37 n p37
    let v : Fin 3 → ZMod 37 := fun k => (10 : ZMod 37) ^ k.val
    have hvInj : Set.InjOn v (Finset.univ : Finset (Fin 3)) :=
      fun i _ j _ hij => Fin.ext (hω.pow_inj i.isLt j.isLt hij)
    have hdegT : (plookupInterp 1 (10 : ZMod 37) vals).degree <
        (Finset.univ : Finset (Fin 3)).card := by
      refine Polynomial.degree_le_natDegree.trans_lt ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (natDegree_plookupInterp_le vals).trans_lt (by decide)
    have hdeg1 : (C (1 : ZMod 37)).degree < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
    rw [_root_.Lagrange.eq_interpolate hvInj hdegT, _root_.Lagrange.eq_interpolate hvInj hdeg1]
    refine congrArg (_root_.Lagrange.interpolate Finset.univ v) (funext fun k => ?_)
    dsimp only [v]
    rw [eval_plookupInterp hω vals k]
    simp [vals, htabVec]
  have hcommT : testPairing.G₀.encode p37
      (kzgCommit (KZGSRS.setup testPairing p37 (agmSpec37.tSrs n) τ)
        (plookupInterp (agmSpec37.d n) (agmSpec37.ω n p37 : ZMod (testPairing.G₀.order p37))
          (plookupTableVec agmSpec37 n p37))) = agmGen37 := by
    change testPairing.G₀.encode p37
        (kzgCommit (KZGSRS.setup testPairing p37 (agmSpec37.tSrs n) τ)
          (plookupInterp 1 (10 : ZMod 37) (plookupTableVec agmSpec37 n p37))) = agmGen37
    rw [htPoly, kzgCommit_C]
    simp [agmGen37, KZGSRS.setup]
  have hslot0 (pt : ZMod (testPairing.G₀.order p37)) :
      IsValidEncodedKZGSlot testPairing p37 4 τ agmZero37 pt agmCheatS0 :=
    ⟨0, 0, hzG, hzG, by simp [kzgVerifySingle]⟩
  have hslot1 (pt : ZMod (testPairing.G₀.order p37)) :
      IsValidEncodedKZGSlot testPairing p37 4 τ agmGen37 pt agmCheatS1 :=
    ⟨testPairing.G₀.generator p37, 0, rfl, hzG, by simp [kzgVerifySingle, testPairing, primeFields]⟩
  refine ⟨⟨hrep0, hrep0, hrep0, hrep1, hrep0⟩,
    ⟨hslot0 _, hcommT.symm ▸ hslot1 _, hcommT.symm ▸ hslot1 _, hslot0 _, hslot0 _, hslot0 _,
      hslot0 _, hslot1 _, hslot1 _, hslot0 _⟩,
    ?_, ⟨0, ?_⟩⟩
  · simp [plookupCheckEq, plookupCheckLHS, plookupOpenWordsToEvals]
  · rw [htabVec]
    rintro ⟨k, hk⟩
    simp [Polynomial.ofNatCoeffList] at hk

/-- Concrete `< 1` slack bound at `n = 4, p = 37, d = 1, tSrs = 4`:
`24/37 + 4/16 = 133/148 < 1`. -/
example :
    (plookupKZGAGMSoundGame testPairing agmSpec37 (cheatAGMProver testPairing) 4).succProbability ≤
      (133 : NNReal) / 148 +
        (qsdhGame testPairing agmSpec37.tSrs agmSpec37.setup
          (plookupAGMToQSDH testPairing agmSpec37 (cheatAGMProver testPairing)) 4).succProbability ∧
      (133 : NNReal) / 148 < 1 := by
  have hle :=
    succProbability_plookupKZGAGMSoundGame_le testPairing agmSpec37 (cheatAGMProver testPairing) 4
  have htsum :
      (∑' desc : testPairing.G₀.Desc,
          (agmSpec37.setup 4) desc * (↑(testPairing.G₀.order desc))⁻¹) =
        ((37 : ℝ≥0∞)⁻¹) := by
    rw [tsum_eq_single p37]
    · simp [agmSpec37, testPairing, primeFields]
    · intro desc hne
      simp [agmSpec37, PMF.pure_apply, hne]
  have hslack :
      (4 * ↑(agmSpec37.d 4) + 3 * ↑(agmSpec37.tSrs 4) + 8) *
          (∑' desc : testPairing.G₀.Desc,
            (agmSpec37.setup 4) desc * (↑(testPairing.G₀.order desc))⁻¹).toNNReal +
          4 / 2 ^ 4 =
        (133 : NNReal) / 148 := by
    rw [htsum, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    simp [agmSpec37]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hslack] using hle
  · norm_num

/-- Positive non-vacuity and asymptotic failure witness: `cheatAGMProver` satisfies
`IsPlookupAGMCheat` on in-support `p37` at `(τ = 3, β = 0, γ = 0, v = 0, ζ = 1)`, achieves
strictly positive cheating probability at `n = 4`, and refutes `PlookupKZGAGMSound` on
constant-prime `agmSpec37`. -/
example :
    (p37 ∈ (agmSpec37.setup 4).support ∧
      IsPlookupAGMCheat testPairing agmSpec37 4 p37 3
        agmCheatC₁ 0 0 agmCheatC₂ 0 agmCheatC₃ 1 agmCheatOp) ∧
    0 < (plookupKZGAGMSoundGame testPairing agmSpec37
      (cheatAGMProver testPairing) 4).succProbability ∧
    ¬ PlookupKZGAGMSound testPairing agmSpec37 := by
  have hge (n : ℕ) : (1 : NNReal) / 37 ≤
      (plookupKZGAGMSoundGame testPairing agmSpec37
        (cheatAGMProver testPairing) n).succProbability := by
    let u := PMF.uniformOfFintype (ZMod (testPairing.G₀.order p37))
    have bind_const_le (f : ZMod (testPairing.G₀.order p37) → PMF Bool) (c : ℝ≥0∞)
        (h : ∀ a, c ≤ f a true) : c ≤ (u.bind f) true := by
      rw [PMF.bind_apply]
      calc c = ∑' a, u a * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ ∑' a, u a * f a true := tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    have hprobENN : (37 : ℝ≥0∞)⁻¹ ≤
        (plookupKZGAGMSoundGame testPairing agmSpec37 (cheatAGMProver testPairing) n) true := by
      simp only [plookupKZGAGMSoundGame, agmSpec37, cheatAGMProver, ProbComp.eval_pure,
        Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
        PMF.pure_bind]
      change (37 : ℝ≥0∞)⁻¹ ≤ (u.bind fun τ => u.bind fun β => u.bind fun γ =>
        u.bind fun v => u.bind fun ζ => PMF.pure (@decide
          (IsPlookupAGMCheat testPairing agmSpec37 n p37 τ
            agmCheatC₁ β γ agmCheatC₂ v agmCheatC₃ ζ agmCheatOp)
          (Classical.propDecidable _))) true
      refine bind_const_le _ (37 : ℝ≥0∞)⁻¹ fun τ => ?_
      refine bind_const_le _ (37 : ℝ≥0∞)⁻¹ fun β => ?_
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum _ (0 : ZMod (testPairing.G₀.order p37)))
      have h1 : 1 ≤ (u.bind fun v => u.bind fun ζ => PMF.pure (@decide
          (IsPlookupAGMCheat testPairing agmSpec37 n p37 τ
            agmCheatC₁ β 0 agmCheatC₂ v agmCheatC₃ ζ agmCheatOp)
          (Classical.propDecidable _))) true := by
        refine bind_const_le _ 1 fun v => ?_
        exact bind_const_le _ 1 fun ζ => by simp [cheatAGMProver_cheat_at_gamma_zero n τ β v ζ]
      have hcard : (Fintype.card (ZMod (testPairing.G₀.order p37)) : ℝ≥0∞) = 37 := by
        rw [ZMod.card]
        rfl
      simpa [u, PMF.uniformOfFintype_apply, hcard] using mul_le_mul' (le_refl (u 0)) h1
    have hnn := ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hprobENN
    simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] at hnn
    simpa [Game.succProbability, one_div] using hnn
  refine ⟨⟨by simp [agmSpec37], cheatAGMProver_cheat_at_gamma_zero 4 3 0 0 1⟩,
    lt_of_lt_of_le (by norm_num) (hge 4), fun hsound => ?_⟩
  have hneg := hsound (cheatAGMProver testPairing) (cheatAGMProver_isPPT testPairing)
  obtain ⟨m, hm⟩ := (negligible_iff _).mp hneg 0 ((1 : NNReal) / 37) (by norm_num)
  have hlt := hm m le_rfl
  simp only [pow_zero, one_mul] at hlt
  exact not_le_of_gt hlt (hge m)

/-- Boundary check 1: on in-support `p37` (`tSrs = 4`), an MSM-mismatched commitment word fails
`IsValidKZGAlgebraicRep` and therefore cannot satisfy `IsPlookupAGMCheat`. -/
example (β γ v ζ : ZMod (testPairing.G₀.order p37)) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) (op : PlookupOpenWords) :
    let powers := testPairing.G₀.powerTable p37 (agmSpec37.tSrs 0) 3
    let c₁ : PlookupAlgCommit₁ :=
      ⟨testPairing.G₀.encode p37 (0 : ZMod 37), [2, 1], [], [], [], [], []⟩
    ¬IsValidKZGAlgebraicRep testPairing p37 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF ∧
      ¬IsPlookupAGMCheat testPairing agmSpec37 0 p37 3 c₁ β γ c₂ v c₃ ζ op := by
  intro powers c₁
  have hbad :
      ¬IsValidKZGAlgebraicRep testPairing p37 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF := by
    rintro ⟨_, hmsm⟩
    have hmsmEq :
        testPairing.G₀.groupMsmWord p37 c₁.coeffsF powers =
          testPairing.G₀.encode p37 (5 : ZMod 37) := by
      simp only [powers, agmSpec37, powerTable37_eq_ofFn 3,
        PrimeOrderGroupFamily.groupMsmWord_ofFn_nat]
      congr 1
    have h05 : (0 : ZMod 37) = 5 := testPairing.G₀.encode_injective p37 (hmsm.trans hmsmEq)
    exact absurd h05 (by decide)
  exact ⟨hbad, fun h => hbad h.1.1⟩

/-- Boundary check 2: on in-support `p37` (`tSrs = 4`), an SRS-basis degree overflow
(`coeffsF.length > tSrs + 1`) fails `IsValidKZGAlgebraicRep` even when `commF` equals
`groupMsmWord`. -/
example (β γ v ζ : ZMod (testPairing.G₀.order p37)) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) (op : PlookupOpenWords) :
    let powers := testPairing.G₀.powerTable p37 (agmSpec37.tSrs 0) 3
    let c₁ : PlookupAlgCommit₁ :=
      ⟨testPairing.G₀.groupMsmWord p37 [1, 0, 0, 0, 0, 0] powers,
        [1, 0, 0, 0, 0, 0], [], [], [], [], []⟩
    ¬IsValidKZGAlgebraicRep testPairing p37 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF ∧
      ¬IsPlookupAGMCheat testPairing agmSpec37 0 p37 3 c₁ β γ c₂ v c₃ ζ op := by
  intro powers c₁
  have hbad :
      ¬IsValidKZGAlgebraicRep testPairing p37 (agmSpec37.tSrs 0) powers c₁.commF c₁.coeffsF := by
    rintro ⟨hlen, _⟩
    simp only [c₁, agmSpec37] at hlen
    norm_num at hlen
  exact ⟨hbad, fun h => hbad h.1.1⟩

/-! ## Concrete Witnesses for Fiat–Shamir KZG-Plookup ROM (`Plookup.FiatShamir`, `p = 97`) -/

section FiatShamirROM

open scoped NNReal

private abbrev p97 : PrimeDesc := ⟨97, by decide⟩

local instance : Fact (Nat.Prime 97) := ⟨by decide⟩

private theorem isPrimitiveRoot_22_zmod97 : IsPrimitiveRoot (22 : ZMod 97) 4 :=
  IsPrimitiveRoot.mk_of_lt (22 : ZMod 97) (by decide) (by decide) fun l hl1 hl2 => by
    interval_cases l <;> decide

private theorem isPrimitiveRoot_35_zmod97 : IsPrimitiveRoot (35 : ZMod 97) 3 :=
  IsPrimitiveRoot.mk_of_lt (35 : ZMod 97) (by decide) (by decide) fun l hl1 hl2 => by
    interval_cases l <;> decide

private theorem plookupInterp_const_one_zmod97 {d : ℕ} {ω : ZMod 97}
    (hω : IsPrimitiveRoot ω (d + 2)) :
    plookupInterp d ω (fun _ : Fin (d + 2) => (1 : ZMod 97)) = C 1 := by
  let v : Fin (d + 2) → ZMod 97 := fun k => ω ^ k.val
  have hvInj : Set.InjOn v (Finset.univ : Finset (Fin (d + 2))) :=
    fun i _ j _ hij => Fin.ext (hω.pow_inj i.isLt j.isLt hij)
  have hdegI : (plookupInterp d ω (fun _ => (1 : ZMod 97))).degree <
      (Finset.univ : Finset (Fin (d + 2))).card :=
    Polynomial.degree_le_natDegree.trans_lt (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (natDegree_plookupInterp_le _).trans_lt (Nat.lt_succ_self (d + 1)))
  have hdeg1 : (C (1 : ZMod 97)).degree < (Finset.univ : Finset (Fin (d + 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr (Nat.succ_pos _))
  rw [_root_.Lagrange.eq_interpolate hvInj hdegI, _root_.Lagrange.eq_interpolate hvInj hdeg1]
  exact congrArg (_root_.Lagrange.interpolate Finset.univ v) (funext fun k => by
    simpa [v] using eval_plookupInterp hω (fun _ : Fin (d + 2) => (1 : ZMod 97)) k)

/-- Concrete `τ`-independent Fiat-Shamir KZG-Plookup completeness witness over `testPairing`
(`p = 97, d = 2, tSrs = 6, ω = 22`) plus out-of-table negative check: a single merged vector `s`
satisfying `plookupLHS f t = plookupRHS s` gives both cached zero-error completeness (`= 0`) and
empty-cache completeness (`≤ 7 / 97 < 1`) uniformly for all `τ : ZMod 97`, while `fBad` violates
table membership. -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let f : Fin 3 → ZMod 97 := ![1, 3, 2]
    let fBad : Fin 3 → ZMod 97 := ![1, 5, 2]
    (∃ s : Fin ((2 + 1) + 2 + 2) → ZMod 97,
      plookupLHS f t = plookupRHS s ∧
      ∀ τ : ZMod 97,
        (∃ cache : List (FSPlookupQuery (ZMod 97) (ZMod 97) × (ZMod 97 × ZMod 97)),
          Game.advantage
            (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) τ
              ω f t s cache)
            (PMF.pure true) = 0) ∧
        Game.advantage
          (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) τ ω f t s [])
          (PMF.pure true) ≤ (7 : ℝ≥0) / 97) ∧
      ((7 : ℝ≥0) / 97 < 1) ∧
      (¬ ∀ i : Fin 3, fBad i ∈ Set.range t) := by
  intro ω t f fBad
  have hω : IsPrimitiveRoot ω (2 + 2) := isPrimitiveRoot_22_zmod97
  have hf : ∀ i : Fin 3, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  obtain ⟨s, hs, hle⟩ := fsPlookupKZG_complete_rom_advantage_le (P := testPairing) (desc := p97)
    (tSrs := 6) hω (by decide) hf
  let bad : Finset (ZMod 97) :=
    (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₁ s k.castSucc)) ∪
      (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₂ s k.castSucc))
  have hlt : bad.card < (Finset.univ : Finset (ZMod 97)).card := by
    have h1 : (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₁ s k.castSucc)).card ≤ 3 :=
      Finset.card_image_le.trans (by simp)
    have h2 : (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₂ s k.castSucc)).card ≤ 3 :=
      Finset.card_image_le.trans (by simp)
    have hle6 : bad.card ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have huniv : (Finset.univ : Finset (ZMod 97)).card = 97 := by simp [ZMod.card]
    omega
  obtain ⟨γ, _, hγ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hden : ∀ k : Fin 3, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ k ≠ 0 := by
    intro k hk
    simp only [plookupDen, add_zero, mul_one, zero_mul] at hk
    rcases mul_eq_zero.mp hk with h1 | h2
    · exact hγ_not (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h1).symm⟩))
    · exact hγ_not (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h2).symm⟩))
  refine ⟨⟨s, hs, fun τ => ⟨?_, by simpa [testPairing, primeFields] using hle τ⟩⟩,
    by norm_num, fun h => ?_⟩
  · let srs6 := KZGSRS.setup testPairing p97 6 τ
    let q1 : FSPlookupQuery (testPairing.G₀.Carrier p97) (ZMod (testPairing.G₀.order p97)) :=
      .round1 (fsPlookupPubInput srs6 2 ω (kzgCommit srs6 (plookupInterp 2 ω t)))
        (kzgCommit srs6 (plookupInterp 2 ω (Fin.snoc f 0)))
        (kzgCommit srs6 (plookupInterp 2 ω (plookupSplitH₁ s)))
        (kzgCommit srs6 (plookupInterp 2 ω (plookupSplitH₂ s)))
    exact ⟨[(q1, (0, γ))], fsPlookupKZG_complete_rom_of_polyIdentity_of_cache (P := testPairing)
      (desc := p97) (tSrs := 6) hω (by decide) hs τ [(q1, (0, γ))] (0, γ)
      (by simp [q1, srs6]) hden⟩
  · rcases h 1 with ⟨k, hk⟩
    fin_cases k <;> exact absurd hk (by decide)

/-- Public-instance transcript binding and SRS degree check (`p = 97, tSrs = 6, τ = 3`):
1. Distinct `(d, ω)` instances (`(1, 35)` and `(2, 22)`) on constant tables `fun _ => 1` share the
   exact same table commitment `commT = g₀` yet produce distinct `FSPlookupQuery.round1` keys.
2. `fsPlookupKZGVerifyROM` rejects immediately (`= pure false`) when `d + 1 > tSrs` (`d = 6`). -/
example (pf : FSPlookupProof (ZMod 97) (ZMod 97)) :
    let srs6 := KZGSRS.setup testPairing p97 6 (3 : ZMod 97)
    let commT₁ := kzgCommit srs6 (plookupInterp 1 (35 : ZMod 97) (fun _ => 1))
    let commT₂ := kzgCommit srs6 (plookupInterp 2 (22 : ZMod 97) (fun _ => 1))
    commT₁ = commT₂ ∧
      FSPlookupQuery.round1 (fsPlookupPubInput srs6 1 (35 : ZMod 97) commT₁) 0 0 0 ≠
        FSPlookupQuery.round1 (fsPlookupPubInput srs6 2 (22 : ZMod 97) commT₂) 0 0 0 ∧
      fsPlookupKZGVerifyROM srs6 6 (22 : ZMod 97) commT₂ pf = pure false := by
  intro srs6 commT₁ commT₂
  have hc1 : commT₁ = kzgCommit srs6 (C 1) := by
    simp only [commT₁, plookupInterp_const_one_zmod97 isPrimitiveRoot_35_zmod97]
  have hc2 : commT₂ = kzgCommit srs6 (C 1) := by
    simp only [commT₂, plookupInterp_const_one_zmod97 isPrimitiveRoot_22_zmod97]
  refine ⟨hc1.trans hc2.symm, fun h => ?_,
    fsPlookupKZGVerifyROM_eq_pure_false_of_lt srs6 (by decide : 6 < 6 + 1) 22 commT₂ pf⟩
  injection h with hpub
  have hd := congrArg FSPlookupPubInput.d hpub
  simp [fsPlookupPubInput] at hd

/-- Concrete colliding-cache positive witness at `p = 97, d = 2, tSrs = 6 ≥ 2 * d + 2, τ = 3`:
a 1-query algebraic prover querying `C 3` and outputting `X` induces a supported cache collision
(`HasProofCommitCollision`) on which `extractProofCommitCollision` outputs `(C 3, X)` and
`extractProofTrapdoorAnnihilator` outputs `r = C 3 - X` with `r ≠ 0`, `r.natDegree ≤ 6`, and
`r.eval 3 = 0`. -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let srs6 := KZGSRS.setup testPairing p97 6 (3 : ZMod 97)
    let commT := kzgCommit srs6 (plookupInterp 2 ω t)
    let p₁ : DegBoundPoly 6 (ZMod 97) := ⟨C 3, by simp⟩
    let p₂ : DegBoundPoly 6 (ZMod 97) := ⟨X, by simp⟩
    let p₀ : DegBoundPoly 6 (ZMod 97) := ⟨0, by simp⟩
    let pf : FSPlookupAlgProof 6 (ZMod 97) (ZMod 97) :=
      ⟨p₂, p₀, p₀, p₀, p₀, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    let collProver : ProbOracleComp (FSPlookupAlgROSpec 6 (ZMod 97))
        (FSPlookupAlgProof 6 (ZMod 97) (ZMod 97)) := do
      let _ ← ProbOracleComp.query (.algRound1 p₁ p₀ p₀)
      return pf
    ∃ (res : FSPlookupRunResult 6 (ZMod 97) (ZMod 97))
      (cache : FSPlookupAlgCache testPairing p97 6),
      (res, cache) ∈ (fsPlookupAlgRunPMF (P := testPairing) (desc := p97) (tSrs := 6)
        (3 : ZMod 97) ω t collProver).support ∧
      HasProofCommitCollision srs6 2 ω commT cache res.proof res.β res.γ res.v ∧
      extractProofCommitCollision srs6 2 ω commT cache res.proof res.β res.γ res.v =
        some (p₁, p₂) ∧
      ∃ r : Polynomial (ZMod 97),
        extractProofTrapdoorAnnihilator srs6 2 ω commT cache res.proof res.β res.γ res.v =
          some r ∧ r ≠ 0 ∧ r.natDegree ≤ 6 ∧ r.eval (3 : ZMod 97) = 0 := by
  intro ω t srs6 commT p₁ p₂ p₀ pf collProver
  have hcomm12 : kzgCommit srs6 p₁.val = kzgCommit srs6 p₂.val := by
    have h1 := kzgCommit_setup (P := testPairing) (desc := p97) (d := 6) (τ := (3 : ZMod 97))
      (f := C 3) (by simp)
    have h2 := kzgCommit_setup (P := testPairing) (desc := p97) (d := 6) (τ := (3 : ZMod 97))
      (f := X) (by simp)
    simpa [srs6, p₁, p₂] using h1.trans (by simpa using h2.symm)
  have hne12 : p₁ ≠ p₂ := fun h => by
    have hv := congrArg (fun p : DegBoundPoly 6 (ZMod 97) => p.val.eval 0) h
    simp only [p₁, p₂, eval_C, eval_X] at hv
    exact absurd hv (by decide)
  have hkeyEq : commitAlgQuery srs6 2 ω commT (.algRound1 p₁ p₀ p₀) =
      commitAlgQuery srs6 2 ω commT (.algRound1 p₂ p₀ p₀) := by
    simp [commitAlgQuery, hcomm12]
  obtain ⟨⟨res, cache⟩, hmem⟩ := (fsPlookupAlgRunPMF (P := testPairing) (desc := p97) (tSrs := 6)
    (3 : ZMod 97) ω t collProver).support_nonempty
  have hrun := hmem
  simp only [fsPlookupAlgRunPMF, fsPlookupAlgRunProg, collProver, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hrun
  rcases hrun with ⟨⟨pf', c0⟩, ⟨⟨r0, c0'⟩, hq0, hpf0⟩, ⟨bg, c1⟩, hq1, ⟨vP, c2⟩, hq2,
    ⟨zP, c3⟩, hq3, hfin⟩
  rcases Prod.mk.inj hpf0 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hfin with ⟨rfl, rfl⟩
  obtain ⟨⟨rec0, hlu0, _⟩, _, _⟩ := mem_support_fsPlookupAlgHandler hq0
  simp only [fsPlookupAlgHandler, List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq0
  rcases hq0 with ⟨_, _, hstep0⟩
  rcases Prod.mk.inj hstep0 with ⟨rfl, rfl⟩
  have hrec0 : rec0.algQuery = .algRound1 p₁ p₀ p₀ := by
    have htmp := hlu0
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at htmp
    exact congrArg FSPlookupAlgRecord.algQuery htmp.symm
  dsimp only at hq1 hq2 hq3 hmem
  have hluEnd := (mem_support_fsPlookupAlgHandler hq3).2.1 _ _
    ((mem_support_fsPlookupAlgHandler hq2).2.1 _ _
      ((mem_support_fsPlookupAlgHandler hq1).2.1 _ _ hlu0))
  rw [hkeyEq] at hluEnd
  have hcoll : HasProofCommitCollision srs6 2 ω commT cache pf bg.1 bg.2 vP.1 :=
    Or.inl ⟨rec0, hluEnd, fun h => hne12 (by injection (hrec0.symm.trans h))⟩
  have hext : extractProofCommitCollision srs6 2 ω commT cache pf bg.1 bg.2 vP.1 =
      some (p₁, p₂) := by
    simp [extractProofCommitCollision, pf, hluEnd, hrec0, extractAlgQueryCollision, hne12]
  have hvalid := fsPlookupAlgRunPMF_cache_valid (P := testPairing) (desc := p97) (tSrs := 6)
    (3 : ZMod 97) ω t collProver hmem
  exact ⟨⟨pf, bg.1, bg.2, vP.1, zP.1⟩, cache, hmem, hcoll, hext,
    exists_trapdoor_annihilator_of_hasProofCommitCollision hvalid hcoll⟩

/-- Non-colliding `= none` negative witness at `p = 97, d = 2, tSrs = 6, τ = 3`:
on a matching cache without polynomial disagreement, `¬ HasProofCommitCollision`,
`extractProofCommitCollision = none`, and `extractProofTrapdoorAnnihilator = none`. -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let srs6 := KZGSRS.setup testPairing p97 6 (3 : ZMod 97)
    let commT := kzgCommit srs6 (plookupInterp 2 ω t)
    let p₂ : DegBoundPoly 6 (ZMod 97) := ⟨X, by simp⟩
    let p₀ : DegBoundPoly 6 (ZMod 97) := ⟨0, by simp⟩
    let pf : FSPlookupAlgProof 6 (ZMod 97) (ZMod 97) :=
      ⟨p₂, p₀, p₀, p₀, p₀, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
    let cleanCache : FSPlookupAlgCache testPairing p97 6 :=
      [(commitAlgQuery srs6 2 ω commT (.algRound1 p₂ p₀ p₀), ⟨.algRound1 p₂ p₀ p₀, (0, 0)⟩)]
    ¬ HasProofCommitCollision srs6 2 ω commT cleanCache pf 0 0 0 ∧
      extractProofCommitCollision srs6 2 ω commT cleanCache pf 0 0 0 = none ∧
      extractProofTrapdoorAnnihilator srs6 2 ω commT cleanCache pf 0 0 0 = none := by
  intro ω t srs6 commT p₂ p₀ pf cleanCache
  have hnoClean : ¬ HasProofCommitCollision srs6 2 ω commT cleanCache pf 0 0 0 := by
    simp only [HasProofCommitCollision, cleanCache, pf, commitAlgQuery, not_or, not_exists,
      not_and, not_not]
    refine ⟨fun rec h => ?_, fun _ h => ?_, fun _ h => ?_⟩
    · simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      exact congrArg FSPlookupAlgRecord.algQuery h.symm
    · simp only [List.lookup_cons, List.lookup_nil] at h
      split at h
      · exact absurd (eq_of_beq ‹_›) (by simp)
      · cases h
    · simp only [List.lookup_cons, List.lookup_nil] at h
      split at h
      · exact absurd (eq_of_beq ‹_›) (by simp)
      · cases h
  have hnoneClean := extractProofCommitCollision_eq_none hnoClean
  exact ⟨hnoClean, hnoneClean, by simp [extractProofTrapdoorAnnihilator, hnoneClean]⟩

/-- Concrete `Q = 1` algebraic ROM escape soundness (`≤ 76 / 97 < 1`) and 3-query
uncommitted-challenge forgery witness (`Game.advantage = 1` with `plookupKZGExtract = none`) at
`p = 97, d = 2, tSrs = 6, ω = 22, τ = 3`. -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let srs6 := KZGSRS.setup testPairing p97 6 (3 : ZMod 97)
    (∀ (prover : ProbOracleComp (FSPlookupAlgROSpec 6 (ZMod 97))
          (FSPlookupAlgProof 6 (ZMod 97) (ZMod 97))),
        prover.IsQueryBounded 1 →
        Game.advantage
          (fsPlookupKZGEscapeGame (P := testPairing) (desc := p97) (tSrs := 6) (3 : ZMod 97)
            ω t prover)
          (PMF.pure false) ≤ (76 : ℝ≥0) / 97) ∧
      ((76 : ℝ≥0) / 97 < 1) ∧
      ((uncommittedFSForgeProver srs6 (by decide) (by decide) ω t (5 : ZMod 97)).IsQueryBounded 3 ∧
        Game.advantage
          (uncommittedFSPlookupKZGCheatGame (P := testPairing) (desc := p97) (tSrs := 6)
            (3 : ZMod 97) ω t
            (uncommittedFSForgeProver srs6 (by decide) (by decide) ω t (5 : ZMod 97)))
          (PMF.pure false) = 1) := by
  intro ω t srs6
  have hω : IsPrimitiveRoot ω (2 + 2) := isPrimitiveRoot_22_zmod97
  have hyBad : (5 : ZMod 97) ∉ Set.range t := by
    rintro ⟨x, hx⟩
    revert x hx
    decide
  have hunc := uncommittedFSPlookupKZG_forge_advantage_eq_one (P := testPairing) (desc := p97)
    (tSrs := 6) (3 : ZMod 97) (by decide) hω (by decide) t hyBad
  refine ⟨fun prover hQ => ?_, by norm_num, hunc⟩
  refine (fsPlookupKZGEscapeGame_advantage_le (P := testPairing) (desc := p97) (tSrs := 6)
    (3 : ZMod 97) hω (by decide) t hQ).trans_eq ?_
  norm_num [testPairing, primeFields]

end FiatShamirROM

/-! ## Concrete Witnesses for Fiat–Shamir Plookup (`Completeness` and `PolyBounds`) -/

/-- Concrete Fiat–Shamir completeness at `p = 7`, `d = 1`, `tSrs = 4`, `ω = 2`: witnesses both
`plookupFS_complete_of_nonPole` (`plookupFSVerify` and `plookupFSVerifyWord`) and the ROM failure
probability bound `(plookupFSCompleteGame ...).toOuterMeasure {false} ≤ 5 / 7 < 1`. -/
example :
    let srs := KZGSRS.setup testPairing p7 4 (3 : ZMod 7)
    let t : Fin 3 → ZMod 7 := ![1, 3, 5]
    let f : Fin 2 → ZMod 7 := ![3, 1]
    let hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
    (∃ (s : Fin 5 → ZMod 7) (ro : PlookupFSQuery → ZMod 7),
      let prf := plookupFSHonestProveOfMerged testPairing srs 1 2 f t s [] ro
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries [] prf
      let commT := testPairing.G₀.encode p7 (kzgCommit srs (plookupInterp 1 (2 : ZMod 7) t))
      plookupFSVerify testPairing (desc := p7) (tSrs := 4) 3 1 2 t [] prf ro ∧
        plookupFSVerifyWord testPairing p7
          (testPairing.G₁.encode p7 ((3 : ZMod 7) • testPairing.G₁.generator p7))
          commT 1 2 prf (ro kβ).val (ro kγ).val (ro kv).val (ro kζ).val = true) ∧
      (plookupFSCompleteGame testPairing (desc := p7) (tSrs := 4) (3 : ZMod 7) 1 2 f t hf
        []).toOuterMeasure {false} ≤ (5 : ℝ≥0∞) / 7 ∧
      ((5 : ℝ≥0∞) / 7 < 1) := by
  intro srs t f hf
  have hω7 : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l
      · decide
      · decide
  obtain ⟨s, hs⟩ := exists_plookup_polyIdentity_of_subset hf
  let bad : Finset (ZMod 7) :=
    {-plookupSplitH₁ (d := 1) s 0, -plookupSplitH₁ (d := 1) s 1,
      -plookupSplitH₂ (d := 1) s 0, -plookupSplitH₂ (d := 1) s 1}
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod 7)).card := by
    calc bad.card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))
      _ < 7 := by decide
      _ = (Finset.univ : Finset (ZMod 7)).card := by simp [ZMod.card]
  obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  let ro : PlookupFSQuery → ZMod 7
    | .beta _ _ _ _ => 0
    | .gamma _ _ _ _ => γ
    | .v _ _ _ _ _ => 1
    | .zeta _ _ _ _ _ _ => 0
  have hden : ∀ k : Fin 2, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) 0 γ k ≠ 0 := by
    intro k
    have hne : ∀ x : ZMod 7, -x ∈ bad → γ + x ≠ 0 := fun x hx h0 =>
      hγ (by rwa [eq_neg_of_add_eq_zero_left h0])
    fin_cases k
    · simp only [plookupDen, add_zero, mul_one, zero_mul]
      exact mul_ne_zero (hne _ (by simp [bad])) (hne _ (by simp [bad]))
    · simp only [plookupDen, add_zero, mul_one, zero_mul]
      exact mul_ne_zero (hne _ (by simp [bad])) (hne _ (by simp [bad]))
  obtain ⟨hver, _⟩ :=
    plookupFS_complete_of_nonPole (P := testPairing) (desc := p7) (tSrs := 4)
      (3 : ZMod 7) hω7 (by omega) hs [] ro hden
  have hrom := plookupFS_complete_rom (P := testPairing) (desc := p7) (tSrs := 4)
    (3 : ZMod 7) hω7 (by omega) hf []
  refine ⟨⟨s, ro, hver, plookupFSVerifyWord_of_plookupFSVerify hver⟩, ?_, ?_⟩
  · have h7 : ((2 * 1 + 3 : ℕ) : ℝ≥0∞) / testPairing.G₀.order p7 = (5 : ℝ≥0∞) / 7 := by norm_num
    exact hrom.trans h7.le
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

/-- Sharp field-size boundary witness at `p = 7, d = 1, ω = 2` (where `2 * d + 2 = 4 < 7 < 4 * d +
4`): `diffBG_ne_zero`, `toOuterMeasure_diffBG_gamma_zero_le`, and `aggModTensor_slice_ne_zero` all
fire with `< 1` probability bound `4 / 7 < 1`. -/
example :
    let fP : (ZMod 7)[X] := C 2
    let tP : (ZMod 7)[X] := C 1
    let zP : (ZMod 7)[X] := C 1
    let fV : Fin 2 → ZMod 7 := ![2, 2]
    let tV : Fin 3 → ZMod 7 := ![1, 1, 1]
    diffBG fV tV 0 0 ≠ 0 ∧
      aggModTensor 1 (2 : ZMod 7) fP tP 0 0 zP ≠ 0 ∧
      (PMF.uniformOfFintype (ZMod 7)).toOuterMeasure
          {γ | (diffBG fV tV 0 0).eval₂ (RingHom.id (ZMod 7)[X]) (C γ) = 0} ≤
        (4 : ℝ≥0∞) / 7 ∧
      ((4 : ℝ≥0∞) / 7 < 1) := by
  intro fP tP zP fV tV
  have hω7 : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l
      · decide
      · decide
  have hbad : ∃ i : Fin 2, fV i ∉ Set.range tV := ⟨0, by
    rintro ⟨k, hk⟩
    fin_cases k <;> exact absurd hk (by decide)⟩
  have hviol : ∃ i : Fin 2, fP.eval ((2 : ZMod 7) ^ i.val) ∉
      Set.range fun k : Fin 3 => tP.eval ((2 : ZMod 7) ^ k.val) := ⟨0, by
    rintro ⟨k, hk⟩
    simp only [fP, tP, Polynomial.eval_C] at hk
    exact absurd hk (by decide)⟩
  have hne : diffBG fV tV 0 0 ≠ 0 := diffBG_ne_zero hbad 0 0
  have hagg := aggModTensor_slice_ne_zero (d := 1) (by simp [ZMod.card]) hω7
    (fP := fP) (tP := tP) (h₁P := 0) (h₂P := 0) (zP := zP) hviol
  refine ⟨hne, hagg.1, by simpa [ZMod.card] using toOuterMeasure_diffBG_gamma_zero_le hne, ?_⟩
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Concrete `diffBG`, `aggSubTensor`, and `aggModTensor` Schwartz–Zippel witnesses at
`p = 37, d = 1, ω = 10` for `(fP, tP, h₁P, h₂P, zP, qP) = (C 2, C 1, 0, 0, C 1, 0)`. -/
example :
    let fV : Fin 2 → ZMod 37 := ![2, 2]
    let tV : Fin 3 → ZMod 37 := ![1, 1, 1]
    let h₀ : Fin 3 → ZMod 37 := 0
    let D := diffBG fV tV h₀ h₀
    let fP : (ZMod 37)[X] := C 2
    let tP : (ZMod 37)[X] := C 1
    let zP : (ZMod 37)[X] := C 1
    let S := aggSubTensor 1 (10 : ZMod 37) fP tP 0 0 zP 0
    let T := aggModTensor 1 (10 : ZMod 37) fP tP 0 0 zP
    D ≠ 0 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure {β | D.map (evalRingHom β) = 0} ≤
        (4 : ℝ≥0∞) / 37 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure
          {γ | D.eval₂ (RingHom.id (ZMod 37)[X]) (C γ) = 0} ≤ (4 : ℝ≥0∞) / 37 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure
          {γ | plookupEvalLHS fV tV 0 γ = plookupEvalRHS (plookupGlueS h₀ h₀) 0 γ} ≤
        (4 : ℝ≥0∞) / 37 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure
          {β | plookupEvalLHS fV tV β 1 = plookupEvalRHS (plookupGlueS h₀ h₀) β 1} ≤
        (4 : ℝ≥0∞) / 37 ∧
      T ≠ 0 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure {v | sliceV (C v) T = 0} ≤
        (3 : ℝ≥0∞) / 37 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure {β | sliceB (C β) T = 0} ≤
        (2 : ℝ≥0∞) / 37 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure {γ | sliceG (C γ) T = 0} ≤
        (2 : ℝ≥0∞) / 37 ∧
      (plookupAggPoly 1 (10 : ZMod 37) 1 1 1 fP tP 0 0 zP).eval 0 - 0 * (0 ^ 3 - 1) =
        evalTensor 0 (sliceV (C 1) (sliceB (C 1) (sliceG (C 1) S))) 0 0 0 ∧
      (PMF.uniformOfFintype (ZMod 37)).toOuterMeasure {ζ | evalTensor ζ S = 0} ≤
        (7 : ℝ≥0∞) / 37 ∧
      ((7 : ℝ≥0∞) / 37 < 1) := by
  intro fV tV h₀ D fP tP zP S T
  have hbad : ∃ i : Fin 2, fV i ∉ Set.range tV := ⟨0, by
    rintro ⟨k, hk⟩
    fin_cases k <;> exact absurd hk (by decide)⟩
  have hne : D ≠ 0 := diffBG_ne_zero hbad h₀ h₀
  have h01 : plookupEvalLHS fV tV 0 1 - plookupEvalRHS (plookupGlueS h₀ h₀) 0 1 ≠ 0 := by
    simp only [plookupEvalLHS, plookupEvalRHS, plookupGlueS, fV, tV, h₀, Pi.zero_apply,
      Fin.prod_univ_two]
    decide
  have hB0 : D.map (evalRingHom (0 : ZMod 37)) ≠ 0 := fun h0 => by
    have he := congrArg (fun p : (ZMod 37)[X] => p.eval 1) h0
    rw [eval_map, diffBG_eval₂] at he
    exact h01 (by simpa only [eval_zero] using he)
  have hG1 : D.eval₂ (RingHom.id (ZMod 37)[X]) (C (1 : ZMod 37)) ≠ 0 := fun h0 => by
    have he := congrArg (fun p : (ZMod 37)[X] => p.eval 0) h0
    rw [eval_diffBG_at_gamma] at he
    exact h01 (by simpa only [eval_zero] using he)
  have hω37 : IsPrimitiveRoot (10 : ZMod 37) 3 := by
    simpa [agmSpec37] using agmSpec37.isPrimitiveRoot_ω 0 p37 (by simp [agmSpec37])
  have hviol : ∃ i : Fin 2, fP.eval ((10 : ZMod 37) ^ i.val) ∉
      Set.range fun k : Fin 3 => tP.eval ((10 : ZMod 37) ^ k.val) := ⟨0, by
    rintro ⟨k, hk⟩
    simp only [fP, tP, Polynomial.eval_C] at hk
    exact absurd hk (by decide)⟩
  have hT0 : T ≠ 0 := (aggModTensor_slice_ne_zero (d := 1) (by simp [ZMod.card]) hω37
    (fP := fP) (tP := tP) (h₁P := 0) (h₂P := 0) (zP := zP) hviol).1
  have hS0 : S ≠ 0 := fun h0 => hT0 (by
    rw [show T = modTensor (X ^ 3 - 1) S from (modTensor_aggSubTensor 1 10 fP tP 0 0 zP 0).symm,
      h0, modTensor_zero])
  have hdegS : ∀ i a b, (S i a b).natDegree ≤ 7 := fun i a b =>
    natDegree_aggSubTensor_le (d := 1) (D := 2) (10 : ZMod 37) (by decide)
      (by simp [fP]) (by simp [tP]) (by simp) (by simp) (by simp [zP]) (by simp) i a b
  refine ⟨hne, by simpa [ZMod.card] using toOuterMeasure_diffBG_beta_zero_le hne,
    by simpa [ZMod.card] using toOuterMeasure_diffBG_gamma_zero_le hne,
    by simpa [ZMod.card] using toOuterMeasure_diffBG_eval_beta_le hB0,
    by simpa [ZMod.card] using toOuterMeasure_diffBG_eval_gamma_le hG1,
    hT0, by simpa [ZMod.card] using toOuterMeasure_sliceV_poly_zero_le hT0,
    by simpa [ZMod.card] using toOuterMeasure_sliceB_poly_zero_le hT0,
    by simpa [ZMod.card] using toOuterMeasure_sliceG_poly_zero_le hT0, ?_,
    by simpa [ZMod.card] using toOuterMeasure_evalTensor_zero_le hS0 hdegS, ?_⟩
  · simpa only [S, Polynomial.eval_zero] using
      evalTensor_slice_aggSubTensor 1 (10 : ZMod 37) 1 1 1 0 fP tP 0 0 zP 0
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

/-! ## Concrete Witnesses for Fiat–Shamir Plookup (`Reduction` and `BadCache`) -/

private noncomputable def zeroFSAlgProof (P : PairingGroupFamily)
    (pub : PlookupKZGPublicInput P) : PlookupFSAlgProof :=
  let c0 := P.G₀.encode pub.desc 0
  let s0 : PlookupSlotWord := ⟨0, c0⟩
  { proof := ⟨c0, c0, c0, c0, c0, ⟨s0, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩⟩
    coeffsF := [0]
    coeffsH₁ := [0]
    coeffsH₂ := [0]
    coeffsZ := [0]
    coeffsQ := [0] }

private noncomputable def sampleFSProver (P : PairingGroupFamily) : PlookupFSAlgebraicProver P where
  run _ pub := do
    let c0 := P.G₀.encode pub.desc 0
    let q : PlookupFSAlgQuery :=
      .beta ((encPlookupKZGPublicInput P) pub) c0 c0 c0 [0] [0] [0]
    let _ ← List.take 0 <$> Cslib.ProbOracleComp.query ((), encPlookupFSAlgQuery q)
    return zeroFSAlgProof P pub

private theorem sampleFSProver_isPPT (P : PairingGroupFamily) :
    (sampleFSProver P).IsPPT := by
  have hencPub : ComputableInPolyTime (fun x : ℕ × PlookupKZGPublicInput P =>
      (encPlookupKZGPublicInput P) x.2)
      (encProd encUnary (encPlookupKZGPublicInput P)) encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (encPlookupKZGPublicInput P)
        (encPlookupKZGPublicInput P) encBits).comp (by realize_ppt)
  have hencQ : ComputableInPolyTime encPlookupFSAlgQuery encPlookupFSAlgQuery encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hc0 : ComputableInPolyTime (fun x : ℕ × PlookupKZGPublicInput P =>
      P.G₀.encode x.2.desc 0)
      (encProd encUnary (encPlookupKZGPublicInput P)) encBits :=
    P.G₀.computableInPolyTime_encode_zero (by realize_ppt)
  have hq : ComputableInPolyTime (fun x : ℕ × PlookupKZGPublicInput P =>
      encPlookupFSAlgQuery
        (.beta ((encPlookupKZGPublicInput P) x.2) (P.G₀.encode x.2.desc 0)
          (P.G₀.encode x.2.desc 0) (P.G₀.encode x.2.desc 0) [0] [0] [0]))
      (encProd encUnary (encPlookupKZGPublicInput P)) encBits := by
    refine hencQ.comp ?_
    have hbeta : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool × List Bool ×
        List ℕ × List ℕ × List ℕ =>
        PlookupFSAlgQuery.beta t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
          t.2.2.2.2.2.2)
        (encProd encBits (encProd encBits (encProd encBits (encProd encBits
          (encProd (encList encNat) (encProd (encList encNat) (encList encNat)))))))
        encPlookupFSAlgQuery := by
      have hsymm : ComputableInPolyTime plookupFSAlgQueryEquiv.symm
          encPlookupFSAlgQueryPayload encPlookupFSAlgQuery :=
        ComputableInPolyTime.of_eq fun s => by
          change encPlookupFSAlgQueryPayload
            (encPlookupFSAlgQuery_toSum (plookupFSAlgQueryEquiv.symm s)) = _
          have hs : encPlookupFSAlgQuery_toSum = plookupFSAlgQueryEquiv := rfl
          rw [hs, Equiv.apply_symm_apply]
      have hinl : ComputableInPolyTime
          (fun t : List Bool × List Bool × List Bool × List Bool × List ℕ × List ℕ × List ℕ =>
            (Sum.inl t : _))
          (encProd encBits (encProd encBits (encProd encBits (encProd encBits
            (encProd (encList encNat) (encProd (encList encNat) (encList encNat)))))))
          encPlookupFSAlgQueryPayload := by
        dsimp only [encPlookupFSAlgQueryPayload]
        realize_ppt
      exact hsymm.comp hinl
    exact hbeta.comp (hencPub.prod (hc0.prod (hc0.prod (hc0.prod
      ((ComputableInPolyTime.const [0]).prod
        ((ComputableInPolyTime.const [0]).prod (ComputableInPolyTime.const [0])))))))
  have hprf : ComputableInPolyTime (fun x : ℕ × PlookupKZGPublicInput P =>
      zeroFSAlgProof P x.2)
      (encProd encUnary (encPlookupKZGPublicInput P)) encPlookupFSAlgProof := by
    realize_ppt [zeroFSAlgProof]
  rw [PlookupFSAlgebraicProver.IsPPT]
  dsimp only [sampleFSProver]
  exact (Cslib.Probability.IsOraclePPTOn.query_take () hq
    (ComputableInPolyTime.const 0)).bind_with (hprf.comp (by realize_ppt)).isOraclePPTOn

/-- Concrete Part 2 algebraic-prover, statistical-closeness, and unconditional until-bad witnesses
over `testPairing` (`p = 37, d = 1, tSrs = 2, ω = 10`):
1. `sampleFSProver testPairing` satisfies `PlookupFSAlgebraicProver.IsPPT`.
2. `isQueryBounded_fsCombinedComp` bounds `fsCombinedComp` by `5`, and
   `closeTo_runWith_fsSampleExp_fsUnif` gives `≤ 1 / 16 < 1` at `n = 4`.
3. `toOuterMeasure_runWith_fsUnifStep_bad_le` gives `< 1` bad-cache bound `18 / 37 < 1` on `p = 37`
   (`K = 1, d = 1, tSrs = 2`).
4. `cacheRepsValid_runWith_fsUnifStep` holds across all supported executions of `sampleFSProver`. -/
example :
    let powers37 := testPairing.G₀.powerTable p37 2 (3 : ZMod 37)
    let pub37 : PlookupKZGPublicInput testPairing :=
      ⟨p37, powers37, testPairing.G₁.encode p37 (testPairing.G₁.generator p37),
        testPairing.G₁.encode p37 ((3 : ZMod 37) • testPairing.G₁.generator p37), 1, 10, [1, 1, 1]⟩
    let prog := (sampleFSProver testPairing).run 4 pub37
    let tV : Fin 3 → ZMod 37 := ![1, 1, 1]
    let tP : (ZMod 37)[X] := C 1
    (sampleFSProver testPairing).IsPPT ∧
      (fsCombinedComp [] prog).IsQueryBounded 5 ∧
      CloseTo
        (Cslib.ProbOracleComp.runWith
          (fun (_, b) s => ProbComp.eval (fsSampleExpStep testPairing 4 p37 powers37 b s)) prog [])
        (Cslib.ProbOracleComp.runWith (fun (_, b) s => fsUnifStep testPairing p37 powers37 b s)
          prog [])
        ((1 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 4)) ∧
      ((1 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 4) < 1) ∧
      (Cslib.ProbOracleComp.runWith (fun (_, b) s => fsUnifStep testPairing p37 powers37 b s)
        prog []).toOuterMeasure
          {x | @BadCache (testPairing.G₀.order p37) ⟨testPairing.G₀.prime_order p37⟩
            2 1 (10 : ZMod 37) tV tP x.2} ≤ (18 : ℝ≥0∞) / 37 ∧
      ((18 : ℝ≥0∞) / 37 < 1) ∧
      (∀ algPrf c,
        (algPrf, c) ∈ (Cslib.ProbOracleComp.runWith
          (fun (_, b) s => fsUnifStep testPairing p37 powers37 b s) prog []).support →
        CacheRepsValid testPairing p37 2 powers37 c) := by
  intro powers37 pub37 prog tV tP
  have hQ1 : prog.IsQueryBounded 1 := by
    dsimp only [prog, sampleFSProver]
    exact (((Cslib.ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      Cslib.OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
      Cslib.OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hlen37 : powers37.length = 2 + 1 := testPairing.G₀.length_powerTable p37 2 (3 : ZMod 37)
  have hp37 : ∀ e ∈ powers37, e ∈ Set.range (testPairing.G₀.encode p37) := fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨_, (testPairing.G₀.getElem_powerTable p37 2 (3 : ZMod 37) hi).symm⟩
  refine ⟨sampleFSProver_isPPT testPairing,
    isQueryBounded_fsCombinedComp [] hQ1,
    by simpa using closeTo_runWith_fsSampleExp_fsUnif testPairing 4 p37 powers37 hQ1, ?_, ?_, ?_,
    fun _ _ hmem => cacheRepsValid_runWith_fsUnifStep testPairing p37 2 powers37 hlen37 hp37 prog
      hmem⟩
  · rw [one_mul, ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · have hbad := toOuterMeasure_runWith_fsUnifStep_bad_le testPairing p37 2 1 powers37 hlen37 hp37
      (10 : ZMod 37) tV (tP := tP) (by simp [tP]) prog hQ1
    have hnum : ((1 * (4 * 1 + 3 * 2 + 3 * 1 + 5) : ℕ) : ℝ≥0∞) / testPairing.G₀.order p37 =
        (18 : ℝ≥0∞) / 37 := by norm_num
    exact hbad.trans hnum.le
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

/-- Sharp boundary check for `eq_of_pairConflictPoint_none`:
1. In-bounds (`p = 7, tSrs = 2`, `tSrs + 1 = 3 ≤ 7`): `pairConflictPoint 7 3 ([], [1, 2, 0])
   ([], [1, 2]) = none` implies `ofNatCoeffList 7 [1, 2, 0] = ofNatCoeffList 7 [1, 2]`.
2. Out-of-bounds (`p = 3, tSrs = 3`, `tSrs + 1 = 4 > 3`): `X ^ 3 + 2 * X` (`[0, 2, 0, 1]`) and `0`
   (`[]`) agree at every point of `ZMod 3`, so `pairConflictPoint 3 4 ([], [0, 2, 0, 1]) ([], [])
   = none` even though `ofNatCoeffList 3 [0, 2, 0, 1] ≠ ofNatCoeffList 3 []` (proving the
   `tSrs + 1 ≤ q` guard is necessary). -/
example :
    (pairConflictPoint 7 3 ([], [1, 2, 0]) ([], [1, 2]) = none ∧
      Polynomial.ofNatCoeffList 7 [1, 2, 0] = Polynomial.ofNatCoeffList 7 [1, 2]) ∧
    (pairConflictPoint 3 4 ([], [0, 2, 0, 1]) ([], []) = none ∧
      Polynomial.ofNatCoeffList 3 [0, 2, 0, 1] ≠ Polynomial.ofNatCoeffList 3 []) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h7 : pairConflictPoint 7 3 ([], [1, 2, 0]) ([], [1, 2]) = none := by decide
  have h3 : pairConflictPoint 3 4 ([], [0, 2, 0, 1]) ([], []) = none := by decide
  refine ⟨⟨h7, eq_of_pairConflictPoint_none (q := 7) (tSrs := 2) (by decide) [] (by decide)
    (by decide) h7⟩, h3, fun heq => ?_⟩
  have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 3) heq
  simp [Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList] at hc

/-! ## Concrete Witnesses for Fiat–Shamir Soundness (`GoodCache` and `Soundness`) -/

private abbrev p271 : PrimeDesc := ⟨271, by norm_num⟩

private local instance : Fact (Nat.Prime 271) := ⟨p271.property⟩

private noncomputable def agmSpec271 : PlookupKZGSpec testPairing where
  tSrs _ := 4
  tSrs_poly := PolynomiallyBounded.const 4
  setup _ := PMF.pure p271
  d _ := 1
  d_le_tSrs _ := by omega
  d_ppt := ComputableInPolyTime.const 1
  ω _ _ := 28
  ω_ppt := ComputableInPolyTime.const 28
  table _ _ := [1, 1, 1]
  table_ppt := ComputableInPolyTime.const [1, 1, 1]
  isPrimitiveRoot_ω _ desc hdesc := by
    have hEq : desc = p271 := (PMF.mem_support_pure_iff p271 desc).mp hdesc
    subst hEq
    exact IsPrimitiveRoot.mk_of_lt (28 : ZMod 271) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l
      · decide
      · decide
  table_length _ _ _ := rfl

private noncomputable def agmSpec7 : PlookupKZGSpec testPairing where
  tSrs _ := 4
  tSrs_poly := PolynomiallyBounded.const 4
  setup _ := PMF.pure p7
  d _ := 1
  d_le_tSrs _ := by omega
  d_ppt := ComputableInPolyTime.const 1
  ω _ _ := 2
  ω_ppt := ComputableInPolyTime.const 2
  table _ _ := [1, 1, 1]
  table_ppt := ComputableInPolyTime.const [1, 1, 1]
  isPrimitiveRoot_ω _ desc hdesc := by
    have hEq : desc = p7 := (PMF.mem_support_pure_iff p7 desc).mp hdesc
    subst hEq
    exact IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l
      · decide
      · decide
  table_length _ _ _ := rfl

private def cheatFSAlgProof (P : PairingGroupFamily)
    (desc : P.G₀.Desc) : PlookupFSAlgProof :=
  let g := P.G₀.encode desc (P.G₀.generator desc)
  let z := P.G₀.smul (desc, 0, g)
  let s0 : PlookupSlotWord := ⟨0, z⟩
  let s1 : PlookupSlotWord := ⟨1, z⟩
  let opens : PlookupOpenWords := ⟨s0, s1, s1, s0, s0, s0, s0, s1, s1, s0⟩
  ⟨⟨z, z, z, g, z, opens⟩, [], [], [], [1], []⟩

/-- Input-reading uniform strict-PPT algebraic Fiat–Shamir prover (`0` ROM queries): outputs valid
representations for `(f, h₁, h₂, Z, Q) = (0, 0, 0, C 1, 0)` and zero KZG openings. -/
private def cheatFSProver (P : PairingGroupFamily) : PlookupFSAlgebraicProver P :=
  PlookupFSAlgebraicProver.mk fun _ pub => pure (cheatFSAlgProof P pub.desc)

private theorem cheatFSProver_isPPT (P : PairingGroupFamily) : (cheatFSProver P).IsPPT := by
  unfold PlookupFSAlgebraicProver.IsPPT cheatFSProver cheatFSAlgProof
  refine ComputableInPolyTime.isOraclePPTOn ?_
  have hdesc : ComputableInPolyTime
      (fun x : ℕ × PlookupKZGPublicInput P => x.2.desc)
      (encProd encUnary (encPlookupKZGPublicInput P)) P.G₀.encDesc := by realize_ppt
  have hg := P.G₀.computableInPolyTime_encode_generator hdesc
  have hsmul := P.G₀.computableInPolyTime_smul
  realize_ppt

/-- Winning and failing instances of `IsPlookupFSCheat` on `agmSpec37` (`p = 37, τ = 3`):
1. Winning: `cheatFSAlgProof testPairing p37` satisfies `IsPlookupFSCheat` against `roWin`
   (`γ = 0, ζ = 1`).
2. Failing (`γ = 1, v = 1, ζ = 0`): `cheatFSAlgProof` fails `plookupCheckEq` (`100 ≠ 0` mod `37`).
3. Failing (MSM mismatch): corrupting `commF` to `g` violates `IsValidPlookupAlgCommits`.
4. Failing (degree overflow): `coeffsF` of length `6 > tSrs + 1` violates
   `IsValidPlookupAlgCommits`.
5. Failing (honest table polynomial `f = C 1`): no `i` violates `f(ω^i) ∉ range ![1, 1, 1]`. -/
example :
    let roWin : PlookupFSQuery → ZMod (testPairing.G₀.order p37)
      | .zeta _ _ _ _ _ _ => 1
      | _ => 0
    let roLose : PlookupFSQuery → ZMod (testPairing.G₀.order p37)
      | .gamma _ _ _ _ => 1
      | .v _ _ _ _ _ => 1
      | _ => 0
    let prf := cheatFSAlgProof testPairing p37
    let g := testPairing.G₀.encode p37 (testPairing.G₀.generator p37)
    let badComm : PlookupFSAlgProof :=
      { prf with proof := { prf.proof with commF := g } }
    let badDeg : PlookupFSAlgProof :=
      { prf with coeffsF := [0, 0, 0, 0, 0, 0] }
    let honestF : PlookupFSAlgProof :=
      { prf with proof := { prf.proof with commF := g }, coeffsF := [1] }
    IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] prf roWin ∧
      ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] prf roLose ∧
      ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] badComm roWin ∧
      ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] badDeg roWin ∧
      ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] honestF roWin := by
  intro roWin roLose prf g badComm badDeg honestF
  obtain ⟨hrep, hopen, hchk, hviol⟩ := cheatAGMProver_cheat_at_gamma_zero 4 3 0 0 1
  have hWin : IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] prf roWin := by
    have hsm : testPairing.G₀.smul (p37, 0, g) = agmZero37 := by
      simp [g, agmZero37]
    have hrepFS : IsValidPlookupAlgCommits testPairing p37 (agmSpec37.tSrs 4)
        (testPairing.G₀.powerTable p37 (agmSpec37.tSrs 4) 3)
        prf.toCommit₁ prf.toCommit₂ prf.toCommit₃ := by
      simpa only [prf, cheatFSAlgProof, g, hsm,
        PlookupFSAlgProof.toCommit₁, PlookupFSAlgProof.toCommit₂, PlookupFSAlgProof.toCommit₃,
        IsValidPlookupAlgCommits] using hrep
    refine ⟨hrepFS, ⟨?_, ?_⟩, hviol⟩
    · simpa only [prf, cheatFSAlgProof, g, hsm, roWin, plookupFSChallengeQueries,
        PlookupFSProof.toCommitments, agmCheatC₁, agmCheatC₂, agmCheatC₃, agmCheatOp,
        agmCheatS0, agmCheatS1, agmGen37] using hopen
    · simpa only [prf, cheatFSAlgProof, g, hsm, roWin, plookupFSChallengeQueries,
        agmCheatOp, agmCheatS0, agmCheatS1] using hchk
  have hLoseGamma : ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] prf roLose := by
    rintro ⟨_, ⟨_, hchkL⟩, _⟩
    simp only [prf, cheatFSAlgProof, roLose, plookupCheckEq,
      plookupCheckLHS, plookupOpenWordsToEvals, agmSpec37] at hchkL
    norm_num [testPairing, primeFields] at hchkL
    exact absurd hchkL (by decide)
  have hBadComm : ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] badComm roWin := by
    rintro ⟨⟨⟨_, hmsm⟩, _⟩, _⟩
    have hmsm0 : testPairing.G₀.groupMsmWord p37 []
        (testPairing.G₀.powerTable p37 (agmSpec37.tSrs 4) 3) =
        testPairing.G₀.encode p37 (0 : ZMod 37) := by
      simp [PrimeOrderGroupFamily.groupMsmWord]
    have h10 : (1 : ZMod 37) = 0 :=
      testPairing.G₀.encode_injective p37 (hmsm.trans hmsm0)
    exact absurd h10 (by decide)
  have hBadDeg : ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] badDeg roWin := by
    rintro ⟨⟨⟨hlen, _⟩, _⟩, _⟩
    simp [badDeg, PlookupFSAlgProof.toCommit₁, agmSpec37] at hlen
  have hHonestF : ¬ IsPlookupFSCheat testPairing agmSpec37 4 p37 3 [] honestF roWin := by
    rintro ⟨_, _, ⟨i, hi⟩⟩
    exact hi ⟨0, by
      simp [honestF, plookupTableVec, agmSpec37, Polynomial.ofNatCoeffList,
        Polynomial.eval_ofCoeffList]⟩
  exact ⟨hWin, hLoseGamma, hBadComm, hBadDeg, hHonestF⟩

/-- Concrete non-vacuous `< 1` Fiat–Shamir soundness bounds on `agmSpec271` (`p = 271, d = 1,
tSrs = 4, n = 4`), PPT preservation `isPPT_plookupFSToTranscriptBind`, and asymptotic soundness
`plookupFSSound_of_qsdhHard`:
1. `Q = 0` (`cheatFSProver`): concrete ROM + bad-cache slack is `799 / 1084 < 1`.
2. `Q = 1` (`sampleFSProver`, issuing 1 real ROM query): concrete slack is `4235 / 4336 < 1`. -/
example (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (hdescPoly : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ desc ∈ (spec.setup n).support, (P.G₀.encDesc desc).length ≤ upper n)
    (hQSDH : BonehBoyenSig.QSDHHard P spec.setup) :
    (plookupFSToTranscriptBind testPairing agmSpec271 (cheatFSProver testPairing)).IsPPT ∧
      (plookupFSToTranscriptBind testPairing agmSpec271 (sampleFSProver testPairing)).IsPPT ∧
      (plookupFSSoundGame testPairing agmSpec271 (cheatFSProver testPairing) 4).succProbability ≤
        (plookupKZGTranscriptBindGame testPairing agmSpec271.tSrs agmSpec271.setup
          (plookupFSToTranscriptBind testPairing agmSpec271 (cheatFSProver testPairing))
          4).succProbability + (799 : NNReal) / 1084 ∧
      ((799 : NNReal) / 1084 < 1) ∧
      (plookupFSSoundGame testPairing agmSpec271 (sampleFSProver testPairing) 4).succProbability ≤
        (plookupKZGTranscriptBindGame testPairing agmSpec271.tSrs agmSpec271.setup
          (plookupFSToTranscriptBind testPairing agmSpec271 (sampleFSProver testPairing))
          4).succProbability + (4235 : NNReal) / 4336 ∧
      ((4235 : NNReal) / 4336 < 1) ∧
      PlookupFSSound P spec := by
  have hguess : (BonehBoyenSig.qsdhGame testPairing agmSpec271.tSrs agmSpec271.setup
      (BonehBoyenSig.qsdhGuessGen testPairing) 4).succProbability = (1 : NNReal) / 271 := by
    have htrue := BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true testPairing agmSpec271.tSrs
      agmSpec271.setup 4
    have htsum : (∑' desc : testPairing.G₀.Desc,
        (agmSpec271.setup 4) desc * (↑(testPairing.G₀.order desc))⁻¹) = (271 : ℝ≥0∞)⁻¹ := by
      rw [tsum_eq_single p271]
      · simp [agmSpec271, testPairing, primeFields]
      · intro desc hne
        simp [agmSpec271, PMF.pure_apply, hne]
    rw [htsum] at htrue
    simp only [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  have hQ0 : ∀ desc ∈ (agmSpec271.setup 4).support, ∀ τ : ZMod (testPairing.G₀.order desc),
      ((cheatFSProver testPairing).run 4
        ⟨desc, testPairing.G₀.powerTable desc (agmSpec271.tSrs 4) τ,
          testPairing.G₁.encode desc (testPairing.G₁.generator desc),
          testPairing.G₁.encode desc (τ • testPairing.G₁.generator desc),
          agmSpec271.d 4, agmSpec271.ω 4 desc, agmSpec271.table 4 desc⟩).IsQueryBounded 0 :=
    fun _ _ _ => Cslib.OracleComp.IsCostBounded.pure _ 0
  have hQ1 : ∀ desc ∈ (agmSpec271.setup 4).support, ∀ τ : ZMod (testPairing.G₀.order desc),
      ((sampleFSProver testPairing).run 4
        ⟨desc, testPairing.G₀.powerTable desc (agmSpec271.tSrs 4) τ,
          testPairing.G₁.encode desc (testPairing.G₁.generator desc),
          testPairing.G₁.encode desc (τ • testPairing.G₁.generator desc),
          agmSpec271.d 4, agmSpec271.ω 4 desc, agmSpec271.table 4 desc⟩).IsQueryBounded 1 :=
    fun _ _ _ => (((Cslib.ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      Cslib.OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
      Cslib.OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hle0 := plookupFS_soundGame_le testPairing agmSpec271 (cheatFSProver testPairing) 4 0 hQ0
  have hle1 := plookupFS_soundGame_le testPairing agmSpec271 (sampleFSProver testPairing) 4 1 hQ1
  rw [hguess] at hle0 hle1
  have hc0 : ((0 + 4 : ℕ) : NNReal) / 2 ^ 4 +
      (((0 + 4 : ℕ) * (4 * agmSpec271.d 4 + 3 * agmSpec271.tSrs 4 + 3 * 0 + 17) : ℕ) : NNReal) *
        ((1 : NNReal) / 271) = (799 : NNReal) / 1084 := by
    simp [agmSpec271]
    norm_num
  have hc1 : ((1 + 4 : ℕ) : NNReal) / 2 ^ 4 +
      (((1 + 4 : ℕ) * (4 * agmSpec271.d 4 + 3 * agmSpec271.tSrs 4 + 3 * 1 + 17) : ℕ) : NNReal) *
        ((1 : NNReal) / 271) = (4235 : NNReal) / 4336 := by
    simp [agmSpec271]
    norm_num
  refine ⟨isPPT_plookupFSToTranscriptBind testPairing agmSpec271 (cheatFSProver testPairing)
      (cheatFSProver_isPPT testPairing),
    isPPT_plookupFSToTranscriptBind testPairing agmSpec271 (sampleFSProver testPairing)
      (sampleFSProver_isPPT testPairing),
    by simpa only [hc0] using hle0, by norm_num,
    by simpa only [hc1] using hle1, by norm_num,
    plookupFSSound_of_qsdhHard P spec hdescPoly hQSDH⟩

/-- Concrete `[3]` vs `[0, 1]` algebraic representation collision at `p = 37, τ = 3` triggering
`conflictBreak_sound` and producing a valid `IsEncodedPlookupKZGTranscriptBreak`. -/
example (algPrf : PlookupFSAlgProof) :
    let powers := testPairing.G₀.powerTable p37 4 (3 : ZMod (testPairing.G₀.order p37))
    let c3 := testPairing.G₀.encode p37
      ((3 : ZMod (testPairing.G₀.order p37)) • testPairing.G₀.generator p37)
    let p₁ : List Bool × List ℕ := (c3, [3])
    let p₂ : List Bool × List ℕ := (c3, [0, 1])
    let hcol : PlookupFSAlgProof :=
      ⟨⟨c3, c3, c3, c3, c3, algPrf.proof.opens⟩,
        [3], [0, 1], [3], [3], [3]⟩
    findDisagreeingRep 37 powers.length hcol [] = some (p₁, p₂) ∧
      IsEncodedPlookupKZGTranscriptBreak testPairing p37 4 3
        (buildConflictBreak testPairing p37 powers c3 [3] [0, 1]
          ((pairConflictPoint 37 powers.length p₁ p₂).getD 0)) := by
  intro powers c3 p₁ p₂ hcol
  have hmsm3 : c3 = testPairing.G₀.groupMsmWord p37 [3] powers := by
    rw [show powers = testPairing.G₀.powerTable p37 4
      (3 : ZMod (testPairing.G₀.order p37)) from rfl,
      powerTable37_eq_ofFn, PrimeOrderGroupFamily.groupMsmWord_ofFn_nat]
    dsimp only [c3]
    congr 1
  have hmsmX : c3 = testPairing.G₀.groupMsmWord p37 [0, 1] powers := by
    rw [show powers = testPairing.G₀.powerTable p37 4
      (3 : ZMod (testPairing.G₀.order p37)) from rfl,
      powerTable37_eq_ofFn, PrimeOrderGroupFamily.groupMsmWord_ofFn_nat]
    dsimp only [c3]
    congr 1
  have hrepCol : IsValidPlookupAlgCommits testPairing p37 4 powers
      hcol.toCommit₁ hcol.toCommit₂ hcol.toCommit₃ :=
    ⟨⟨by simp [hcol, PlookupFSAlgProof.toCommit₁], hmsm3⟩,
      ⟨by simp [hcol, PlookupFSAlgProof.toCommit₁], hmsmX⟩,
      ⟨by simp [hcol, PlookupFSAlgProof.toCommit₁], hmsm3⟩,
      ⟨by simp [hcol, PlookupFSAlgProof.toCommit₂], hmsm3⟩,
      ⟨by simp [hcol, PlookupFSAlgProof.toCommit₃], hmsm3⟩⟩
  have hc0 : CacheRepsValid testPairing p37 4 powers [] :=
    ⟨List.nodup_nil, fun _ _ _ h => nomatch h⟩
  have hfind : findDisagreeingRep 37 powers.length hcol [] = some (p₁, p₂) := by
    have hlen : powers.length = 5 := by simp [powers]
    have hp11 : (pairConflictPoint 37 5 p₁ p₁).isSome = false := by
      simp [pairConflictPoint, p₁]
    have hp12 : (pairConflictPoint 37 5 p₁ p₂).isSome = true := by
      have h0 : evalModWord 37 [3] 0 ≠ evalModWord 37 [0, 1] 0 := by decide
      simp [pairConflictPoint, p₁, p₂, List.range_succ, h0]
    simp [findDisagreeingRep, allFSCommitPairs, hcol, PlookupFSAlgProof.commitPairs, hlen,
      p₁, p₂, hp11, hp12]
  exact ⟨hfind, conflictBreak_sound testPairing p37 4 3 hcol [] hrepCol hc0 hfind⟩

/-- Sharp `2 * d + 2 < q` boundary application of `not_badCache_contradiction` on `agmSpec7`
(`p = 7, d = 1, tSrs = 4, τ = 3`): `2 * 1 + 2 = 4 < 7` and `4 + 1 = 5 ≤ 7` hold even though
`4 * 1 + 4 = 8 > 7`. -/
example (algPrf : PlookupFSAlgProof) (cache : FSCacheWord)
    (hrep : IsValidPlookupAlgCommits testPairing p7 4 (testPairing.G₀.powerTable p7 4 3)
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid testPairing p7 4 (testPairing.G₀.powerTable p7 4 3) cache)
    (hgood : ¬ BadCache 4 1 (2 : ZMod 7) (plookupTableVec agmSpec7 4 p7)
      (plookupInterp 1 (2 : ZMod 7) (plookupTableVec agmSpec7 4 p7)) cache)
    (hfind : findDisagreeingRep 7 (testPairing.G₀.powerTable p7 4 3).length algPrf cache = none)
    (hkeys : let inp := ⟨p7, testPairing.G₀.powerTable p7 4 3,
        testPairing.G₁.encode p7 ((3 : ZMod 7) • testPairing.G₁.generator p7)⟩
      let pb := (encPlookupKZGPublicInput testPairing) (fsPubInput testPairing agmSpec7 4 inp)
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pb algPrf.proof
      (∃ p, cache.lookup kβ = some p) ∧ (∃ p, cache.lookup kγ = some p) ∧
        (∃ p, cache.lookup kv = some p) ∧ (∃ p, cache.lookup kζ = some p))
    (hver : let inp := ⟨p7, testPairing.G₀.powerTable p7 4 3,
        testPairing.G₁.encode p7 ((3 : ZMod 7) • testPairing.G₁.generator p7)⟩
      let pb := (encPlookupKZGPublicInput testPairing) (fsPubInput testPairing agmSpec7 4 inp)
      plookupFSVerify testPairing (tSrs := 4) 3 1 2 (plookupTableVec agmSpec7 4 p7) pb
        algPrf.proof (fun x => ((repCache 7 cache).lookup x).getD 0))
    (hviol : ∃ i : Fin 2, (ofNatCoeffList 7 algPrf.coeffsF).eval ((2 : ZMod 7) ^ i.val) ∉
      Set.range (plookupTableVec agmSpec7 4 p7))
    (hnobrk : ¬ IsEncodedPlookupKZGTranscriptBreak testPairing p7 4 3
      (buildHonestBreak testPairing agmSpec7 4
        ⟨p7, testPairing.G₀.powerTable p7 4 3,
          testPairing.G₁.encode p7 ((3 : ZMod 7) • testPairing.G₁.generator p7)⟩
        algPrf cache)) : False :=
  not_badCache_contradiction testPairing agmSpec7 4 p7 (by simp [agmSpec7]) 3
    (by decide) (by decide) algPrf cache hrep hc hgood hfind hkeys hver hviol hnobrk
