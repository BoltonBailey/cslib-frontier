/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir
import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.BadCache
import CslibFrontierTests.Crypto.KZG
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Witnesses for KZG-Compiled Plookup, `q`-SDH Binding, and Interactive AGM Soundness

External-module non-vacuity and soundness-experiment tests for
`CslibFrontier.Crypto.Protocols.Plookup.KZG`, `CslibFrontier.Crypto.Protocols.Plookup.AGM`, and
Parts 1–2 of Fiat–Shamir compilation (`Plookup.FiatShamir.Completeness`,
`Plookup.FiatShamir.PolyBounds`, `Plookup.FiatShamir.Reduction`, and
`Plookup.FiatShamir.BadCache`) using `CslibFrontierTests.Crypto.KZG.testPairing`:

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
7. **Fiat–Shamir KZG-Plookup ROM and weak-FS attack (`Plookup.FiatShamir`, `p = 97`, `d = 2`)**:
   zero-error cached completeness (`= 0`), empty-cache completeness (`≤ 7 / 97 < 1`), `Q = 1`
   degree-bounded algebraic ROM escape soundness (`≤ 48 / 97 < 1`), cache validity invariant
   (`fsPlookupAlgRunPMF_cache_valid`), and 3-query weak Fiat–Shamir forgery (`= 1`,
   `plookupKZGExtract = none`).
8. **Fiat–Shamir completeness (`Plookup.FiatShamir.Completeness`, `p = 7`, `d = 1`, `ω = 2`)**:
   `plookupFS_complete_of_nonPole` for both `plookupFSVerify` and `plookupFSVerifyWord`, and ROM
   completeness bound `≤ 5 / 7 < 1`.
9. **Concrete `diffBG`, tensor-slicing, and aggregation non-zeroness (`p = 7`, `p = 37`)**:
   non-vanishing `diffBG` and `aggModTensor` at the `2 * d + 2 < |F|` boundary (`p = 7, d = 1`) and
   at `p = 37, d = 1` with concrete `< 1` Schwartz–Zippel bounds.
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

/-- Concrete Fiat–Shamir KZG-Plookup completeness witnesses over `testPairing` (`p = 97, d = 2,
ω = 22, τ = 3`): zero-error cached completeness (`fsPlookupKZG_complete_rom_of_cache`) and
empty-cache completeness (`≤ 7 / 97 < 1`). -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let f : Fin 3 → ZMod 97 := ![1, 3, 2]
    (∃ (s : Fin ((2 + 1) + 2 + 2) → ZMod 97)
        (cache : List (FSPlookupQuery (ZMod 97) (ZMod 97) × (ZMod 97 × ZMod 97))),
      Game.advantage
        (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) (3 : ZMod 97)
          ω f t s cache)
        (PMF.pure true) = 0) ∧
      (∃ s : Fin ((2 + 1) + 2 + 2) → ZMod 97,
        Game.advantage
          (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) (3 : ZMod 97)
            ω f t s [])
          (PMF.pure true) ≤ (7 : ℝ≥0) / 97) ∧
      ((7 : ℝ≥0) / 97 < 1) := by
  intro ω t f
  have hω : IsPrimitiveRoot ω (2 + 2) := isPrimitiveRoot_22_zmod97
  have hf : ∀ i : Fin 3, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  obtain ⟨sC, hsC⟩ := fsPlookupKZG_complete_rom_of_cache (P := testPairing) (desc := p97)
    (tSrs := 6) (3 : ZMod 97) hω (by decide) hf
  have hcached : ∃ (s : Fin ((2 + 1) + 2 + 2) → ZMod 97)
      (cache : List (FSPlookupQuery (ZMod 97) (ZMod 97) × (ZMod 97 × ZMod 97))),
      Game.advantage
        (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) (3 : ZMod 97)
          ω f t s cache)
        (PMF.pure true) = 0 := by
    let bad : Finset (ZMod 97) :=
      (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₁ sC k.castSucc)) ∪
        (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₂ sC k.castSucc))
    have hlt : bad.card < (Finset.univ : Finset (ZMod 97)).card := by
      have h1 : (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₁ sC k.castSucc)).card ≤ 3 :=
        Finset.card_image_le.trans (by simp)
      have h2 : (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₂ sC k.castSucc)).card ≤ 3 :=
        Finset.card_image_le.trans (by simp)
      have hle : bad.card ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
      have huniv : (Finset.univ : Finset (ZMod 97)).card = 97 := by simp [ZMod.card]
      omega
    obtain ⟨γ, _, hγ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hden : ∀ k : Fin 3, plookupDen (plookupSplitH₁ sC) (plookupSplitH₂ sC) 0 γ k ≠ 0 := by
      intro k hk
      simp only [plookupDen, add_zero, mul_one, zero_mul] at hk
      rcases mul_eq_zero.mp hk with h1 | h2
      · exact hγ_not (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h1).symm⟩))
      · exact hγ_not (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h2).symm⟩))
    let srs6 := KZGSRS.setup testPairing p97 6 (3 : ZMod 97)
    let q1 : FSPlookupQuery (testPairing.G₀.Carrier p97) (ZMod (testPairing.G₀.order p97)) :=
      .round1 (kzgCommit srs6 (plookupInterp 2 ω t))
        (kzgCommit srs6 (plookupInterp 2 ω (Fin.snoc f 0)))
        (kzgCommit srs6 (plookupInterp 2 ω (plookupSplitH₁ sC)))
        (kzgCommit srs6 (plookupInterp 2 ω (plookupSplitH₂ sC)))
    exact ⟨sC, [(q1, (0, γ))], hsC [(q1, (0, γ))] (0, γ) (by simp [q1, srs6]) hden⟩
  obtain ⟨s, hs⟩ := fsPlookupKZG_complete_rom_advantage_le (P := testPairing) (desc := p97)
    (tSrs := 6) (3 : ZMod 97) hω (by decide) hf
  exact ⟨hcached, ⟨s, by simpa [testPairing, primeFields] using hs⟩, by norm_num⟩

/-- Concrete Fiat–Shamir KZG-Plookup soundness, cache-validity, and weak-FS attack witnesses over
`testPairing` (`p = 97, d = 2, ω = 22, τ = 3`): `Q = 1` degree-bounded algebraic ROM escape
soundness (`≤ 48 / 97 < 1`), supported-cache collision-to-annihilator bridge via
`fsPlookupAlgRunPMF_cache_valid`, and explicit 3-query weak Fiat–Shamir forgery
(`Game.advantage = 1` with `plookupKZGExtract = none`). -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let srs3 := KZGSRS.setup testPairing p97 3 (3 : ZMod 97)
    (∀ (prover : ProbOracleComp (FSPlookupAlgROSpec 3 (ZMod 97))
          (FSPlookupAlgProof 3 (ZMod 97) (ZMod 97))),
        prover.IsQueryBounded 1 →
        Game.advantage
          (fsPlookupKZGEscapeGame (P := testPairing) (desc := p97) (tSrs := 3) (3 : ZMod 97)
            ω t prover)
          (PMF.pure false) ≤ (48 : ℝ≥0) / 97) ∧
      ((48 : ℝ≥0) / 97 < 1) ∧
      (∀ (prover : ProbOracleComp (FSPlookupAlgROSpec 3 (ZMod 97))
            (FSPlookupAlgProof 3 (ZMod 97) (ZMod 97)))
          (res : FSPlookupRunResult 3 (ZMod 97) (ZMod 97))
          (cache : FSPlookupAlgCache testPairing p97 3),
        (res, cache) ∈ (fsPlookupAlgRunPMF (P := testPairing) (desc := p97) (tSrs := 3)
          (3 : ZMod 97) ω t prover).support →
        HasProofCommitCollision srs3 (kzgCommit srs3 (plookupInterp 2 ω t)) cache res.proof
          res.β res.γ res.v →
        ∃ r : Polynomial (ZMod 97), r ≠ 0 ∧ r.natDegree ≤ 3 ∧ r.eval (3 : ZMod 97) = 0) ∧
      ((weakFSForgeProver srs3 (by decide) (by decide) ω t (5 : ZMod 97)).IsQueryBounded 3 ∧
        Game.advantage
          (weakFSPlookupKZGCheatGame (P := testPairing) (desc := p97) (tSrs := 3) (3 : ZMod 97)
            ω t (weakFSForgeProver srs3 (by decide) (by decide) ω t (5 : ZMod 97)))
          (PMF.pure false) = 1) := by
  intro ω t srs3
  have hω : IsPrimitiveRoot ω (2 + 2) := isPrimitiveRoot_22_zmod97
  have hyBad : (5 : ZMod 97) ∉ Set.range t := by
    rintro ⟨x, hx⟩
    revert x hx
    decide
  have hweak := weakFSPlookupKZG_forge_advantage_eq_one (P := testPairing) (desc := p97)
    (tSrs := 3) (3 : ZMod 97) (by decide) hω (by decide) t hyBad
  refine ⟨fun prover hQ => ?_, by norm_num, fun prover res cache hmem hcoll => ?_, hweak⟩
  · refine (fsPlookupKZGEscapeGame_advantage_le (P := testPairing) (desc := p97) (tSrs := 3)
      (3 : ZMod 97) hω (by decide) t hQ).trans_eq ?_
    norm_num [testPairing, primeFields]
  · exact exists_trapdoor_annihilator_of_hasProofCommitCollision
      (fsPlookupAlgRunPMF_cache_valid (P := testPairing) (desc := p97) (tSrs := 3)
        (3 : ZMod 97) ω t prover hmem) hcoll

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
