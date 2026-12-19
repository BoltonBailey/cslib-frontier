/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.SpecCompiler
public import CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS

/-!
# Spartan+Spark Fiat–Shamir NIZK in the Two-Channel BCS Random-Oracle Model

This module instantiates the generic `Interactive.Spec` to depth-`0` `BCS.PublicCoinIOP` compiler
(`CslibFrontier.Crypto.Protocols.BCS.SpecCompiler`) on PCS-compiled sparse affine Spartan+Spark
(`CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS`), motivated by Setty ([Setty2020], CRYPTO
2020; original formalization, no locally audited PDF theorem/section locators are claimed — see
`https://github.com/cslib-community/cslib-frontier/issues/13571`).

* `spartanNIZKChal`, `spartanNIZKProj`, `spartanNIZKPerRoundError`, `spartanNIZKIOP`,
  `spartanNIZKExtract`: compiles `spartanSparkPCS k addrEnc PCS randSampler` with uniform challenge
  space `Fin (max (s + 1) 3) → F`, exact round count `4 * s + 6 * k + 16`, and uniform per-round
  escape bound `2 * (2 ^ (s + 1) + 2 ^ k) / |F|`.
* `spartanNIZK_complete_rom`, `spartanNIZK_knowledgeSound_rom`, `spartanNIZK_sound_rom`:
  end-to-end unconditional two-channel BCS ROM completeness, adaptive straight-line zero-rewinding
  knowledge soundness, and adaptive language soundness for sparse affine R1CS satisfiability (with
  verifier Merkle query budget `4 * s + 6 * k + 16` discharged automatically without opening-path
  restrictions).

## Scope and model boundary

* Straight-line ROM knowledge soundness (`spartanNIZK_knowledgeSound_rom`) and language soundness
  (`spartanNIZK_sound_rom`) hold for `spartanNIZKIOP` under `PCS.MultilinearExtractable extract`
  and `2 ^ k < ringChar F` with any injective symbol encoding
  (`Function.LeftInverse decSym encSym`).
* Because `PolyCommitScheme.MultilinearExtractable` implies `commitmentBinding_on_mle` and is
  mutually exclusive with `PolyCommitScheme.PerfectHiding` / non-trivial
  `PolyCommitScheme.StatHiding` (`δ < 1`) over any field `F`, `spartanNIZKIOP` proves ROM
  completeness and knowledge soundness rather than zero knowledge.
* Plain-model HVZK for the composed ZK-blinded Spartan core lives in
  `CslibFrontier.Crypto.Protocols.Spartan.ZKCore`; multi-round transcript-chained programmable-ROM
  zero knowledge, full multi-round BCS salt-based zero knowledge (`#6042`), combining computational
  hiding with computational extractability and succinct hiding PCS evaluation openings, and
  asymptotic PPT runtime certificates (`#5293`) remain follow-up work on `#13571`.

## Main definitions

* `Cslib.Crypto.Protocols.Spartan.spartanNIZKChal`, `.spartanNIZKProj`,
  `.spartanNIZKPerRoundError`, `.spartanNIZKIOP`, `.spartanNIZKExtract`.

## Main results

* `Cslib.Crypto.Protocols.Spartan.length_spartanSparkPCSSpec`, `.spartanNIZKProj_valid`,
  `.spartanNIZKPerRoundError_le`, `.spartanNIZK_complete_rom`,
  `.spartanNIZK_knowledgeSound_rom`, `.spartanNIZK_sound_rom`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
* E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*
  ([BenSassonChiesaSpooner2016]).
* A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems* ([FiatShamir1986]).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.BCS
open Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal

variable {F Rand Commit Proof : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-- Uniform BCS challenge alphabet for PCS-compiled Spartan+Spark: vectors of length
`max (s + 1) 3` over `F`, realizing all verifier challenge types (`F^(s+1)`, `F^3`, `F^2`, `F`) as
exact uniform marginals. -/
abbrev spartanNIZKChal (F : Type) (s : ℕ) : Type :=
  Fin (max (s + 1) 3) → F

private def prefixEmb {m n : ℕ} (h : n ≤ m) : Fin n ↪ Fin m :=
  ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, fun _ _ heq => Fin.ext (Fin.mk.inj heq)⟩

private def sumcheckChalProj (F : Type) [Semiring F] (s : ℕ) :
    (k : ℕ) → ChallengeProj (spartanNIZKChal F s) (iterSpec (fun _ => Sumcheck.roundSpec F) k)
  | 0 => ()
  | k + 1 =>
      PerChallenge.append _ _ (sumcheckChalProj F s k)
        ((fun c : spartanNIZKChal F s => c ⟨0, by omega⟩), ())

omit [DecidableEq F] in
private lemma sumcheckChalProj_valid (k : ℕ) :
    ChallengeProjValid (spartanNIZKChal F s)
      (iterSpec (fun _ => Sumcheck.roundSpec F) k)
      (Sumcheck.samplers F k) (sumcheckChalProj F s k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ih.append ?_
    refine ⟨?_, trivial⟩
    rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_eval]

private def sparkChalProj (F : Type) [Semiring F] (s k : ℕ) :
    ChallengeProj (spartanNIZKChal F s) (sparkSpec F (s + 1) k) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      ((fun c : spartanNIZKChal F s => fun i : Fin 2 => c (prefixEmb (by omega) i)), ())
      (sumcheckChalProj F s k))
    ()

private lemma sparkChalProj_valid (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F) :
    ChallengeProjValid (spartanNIZKChal F s) (sparkSpec F (s + 1) k)
      (sparkVerifier (F := F) (s := s + 1) k addrEnc).samplers (sparkChalProj F s k) := by
  rw [sparkVerifier_samplers]
  refine (ChallengeProjValid.append ?_ (sumcheckChalProj_valid k)).append trivial
  refine ⟨?_, trivial⟩
  rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_comp_embedding]

/-- Per-challenge projections from `spartanNIZKChal F s` onto every verifier round of
`spartanSparkPCSSpec F Commit Proof s k`. -/
def spartanNIZKProj (F Commit Proof : Type) [Semiring F] (s k : ℕ) :
    ChallengeProj (spartanNIZKChal F s) (spartanSparkPCSSpec F Commit Proof s k) :=
  PerChallenge.append (spartanSparkBodySpec F s k) (pcsOpeningTailSpec F Proof)
    (PerChallenge.append (spartanCoreSpec F (s + 1)) (evalSplitSpec F ++ sparkTripleSpec F s k)
      (PerChallenge.append _ _
        (PerChallenge.append _ _
          ((fun c : spartanNIZKChal F s => fun i : Fin (s + 1) => c (prefixEmb (by omega) i)), ())
          (sumcheckChalProj F s (s + 1)))
        (PerChallenge.append _ _
          ((fun c : spartanNIZKChal F s => fun i : Fin 3 => c (prefixEmb (by omega) i)), ())
          (sumcheckChalProj F s (s + 1))))
      (PerChallenge.append (evalSplitSpec F) (sparkTripleSpec F s k) ()
        (PerChallenge.append _ _ (sparkChalProj F s k)
          (PerChallenge.append _ _ (sparkChalProj F s k) (sparkChalProj F s k)))))
    ()

/-- Every verifier challenge sampler of `spartanSparkPCSVerifier` equals the exact uniform marginal
induced by `spartanNIZKProj`. -/
theorem spartanNIZKProj_valid (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof) :
    ChallengeProjValid (spartanNIZKChal F s) (spartanSparkPCSSpec F Commit Proof s k)
      (spartanSparkPCSVerifier k addrEnc PCS).samplers
      (spartanNIZKProj F Commit Proof s k) := by
  change ChallengeProjValid (spartanNIZKChal F s)
    (spartanSparkBodySpec F s k ++ pcsOpeningTailSpec F Proof)
    (spartanSparkPCSVerifier k addrEnc PCS).samplers
    (spartanNIZKProj F Commit Proof s k)
  rw [spartanSparkPCSVerifier, compileWitnessOracleVerifier_samplers, spartanSparkVerifier_samplers,
    spartanCoreVerifier_samplers]
  refine ChallengeProjValid.append ?_ (by trivial : ChallengeProjValid (spartanNIZKChal F s)
    (pcsOpeningTailSpec F Proof) () ())
  refine ChallengeProjValid.append ?_ ?_
  · refine ChallengeProjValid.append ?_ ?_
    · refine ChallengeProjValid.append ⟨?_, trivial⟩ (sumcheckChalProj_valid (s + 1))
      rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_comp_embedding]
    · refine ChallengeProjValid.append ⟨?_, trivial⟩ (sumcheckChalProj_valid (s + 1))
      rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_pi_map_comp_embedding]
  · refine ChallengeProjValid.append (s₁ := evalSplitSpec F) trivial ?_
    have hsp := sparkChalProj_valid (F := F) (s := s) k addrEnc
    exact hsp.append (hsp.append hsp)

/-- Uniform per-round escape probability upper bound for PCS-compiled Spartan+Spark:
`2 * (2 ^ (s + 1) + 2 ^ k) / |F|`, dominating every sumcheck, fold, zero-check, and Spark
memory-check round. -/
@[expose] noncomputable def spartanNIZKPerRoundError (F : Type) [Fintype F] (s k : ℕ) : ℝ≥0∞ :=
  ((2 * (2 ^ (s + 1) + 2 ^ k) : ℕ) : ℝ≥0∞) / Fintype.card F

private lemma nat_le_spartanBound (s k : ℕ) :
    s + 1 ≤ 2 * (2 ^ (s + 1) + 2 ^ k) ∧ 3 ≤ 2 * (2 ^ (s + 1) + 2 ^ k) := by
  have h1 : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ (s + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le s))
  have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

omit [DecidableEq F] in
/-- Every per-challenge error in `spartanSparkPCSRbrError` is bounded above by
`spartanNIZKPerRoundError F s k`. -/
theorem spartanNIZKPerRoundError_le (k : ℕ) :
    PerChallengeLe (spartanNIZKPerRoundError F s k)
      (spartanSparkPCSSpec F Commit Proof s k)
      (spartanSparkPCSRbrError F Commit Proof s k) := by
  obtain ⟨hs, h3⟩ := nat_le_spartanBound s k
  have hdiv {m : ℕ} (hm : m ≤ 2 * (2 ^ (s + 1) + 2 ^ k)) :
      (m : ℝ≥0∞) / Fintype.card F ≤ spartanNIZKPerRoundError F s k := by
    unfold spartanNIZKPerRoundError
    gcongr
  have hspark : PerChallengeLe (spartanNIZKPerRoundError F s k)
      (sparkSpec F (s + 1) k) (sparkRbrError F (s + 1) k) := by
    unfold sparkRbrError
    refine (PerChallengeLe.append (s₁ := sparkMemSpec F (s + 1) k)
      ⟨(le_refl (spartanNIZKPerRoundError F s k)), trivial⟩ ?_).append trivial
    exact PerChallengeLe.iterate fun _ _ => ⟨by simpa only [Nat.cast_ofNat] using hdiv h3, trivial⟩
  change PerChallengeLe (spartanNIZKPerRoundError F s k)
    (spartanSparkBodySpec F s k ++ pcsOpeningTailSpec F Proof)
    (PerChallenge.append (spartanSparkBodySpec F s k) (pcsOpeningTailSpec F Proof)
      (spartanSparkRbrError F s k) ())
  refine PerChallengeLe.append ?_ (by trivial : PerChallengeLe (spartanNIZKPerRoundError F s k)
    (pcsOpeningTailSpec F Proof) ())
  unfold spartanSparkRbrError spartanCoreRbrError sparkTripleRbrError
  refine PerChallengeLe.append ?_ (PerChallengeLe.append (s₁ := evalSplitSpec F) trivial
    (hspark.append (hspark.append hspark)))
  refine PerChallengeLe.append ?_ ?_
  · refine PerChallengeLe.append (s₁ := tauSpec F (s + 1))
      ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hdiv hs, trivial⟩ ?_
    exact PerChallengeLe.iterate fun _ _ => ⟨by simpa only [Nat.cast_ofNat] using hdiv h3, trivial⟩
  · refine PerChallengeLe.append (s₁ := innerFoldSpec F)
      ⟨by simpa only [Nat.cast_one] using hdiv (by omega : 1 ≤ _), trivial⟩ ?_
    exact PerChallengeLe.iterate fun _ _ =>
      ⟨by simpa only [Nat.cast_ofNat] using hdiv (by omega : 2 ≤ _), trivial⟩

private lemma length_iterSpec_roundSpec (F : Type) [Semiring F] (n : ℕ) :
    (iterSpec (fun _ => Sumcheck.roundSpec F) n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [iterSpec, Sumcheck.roundSpec, ih]
    omega

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Exact round count of `spartanSparkPCSSpec F Commit Proof s k`: `4 * s + 6 * k + 16`. -/
theorem length_spartanSparkPCSSpec [Semiring F] (k : ℕ) :
    (spartanSparkPCSSpec F Commit Proof s k).length = 4 * s + 6 * k + 16 := by
  simp only [spartanSparkPCSSpec, pcsCompiledSpec, pcsOpeningTailSpec, spartanSparkBodySpec,
    spartanCoreSpec, tauSpec, sumcheckIterSpec, innerFoldSpec, evalSplitSpec, sparkTripleSpec,
    sparkSpec, sparkMemSpec, sparkSumcheckSpec, List.length_cons, List.length_append,
    List.length_nil, length_iterSpec_roundSpec]
  omega

/-- Two-channel BCS `PublicCoinIOP` obtained by compiling `spartanSparkPCS` with `specToBCS`. -/
@[expose] noncomputable def spartanNIZKIOP (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    PublicCoinIOP (spartanSparkPCSSpec F Commit Proof s k).length 0
      (SparseAffineInstance F s k) ((Fin s → Bool) → F)
      (SpecSym (spartanSparkPCSSpec F Commit Proof s k)) (spartanNIZKChal F s) :=
  specToBCS (spartanSparkPCS k addrEnc PCS randSampler) (spartanNIZKProj F Commit Proof s k)

/-- Straight-line BCS IOP witness extractor for `spartanNIZKIOP`: decodes the Round-0 witness
commitment from oracle `0` and applies the multilinear PCS extractor `extract` (defaulting to the
zero witness if Round 0 is untagged or mistagged). -/
@[expose] def spartanNIZKExtract {k : ℕ} (extract : Commit → (Fin s → Bool) → F) :
    SparseAffineInstance F s k →
      (Fin (spartanSparkPCSSpec F Commit Proof s k).length →
        OracleTable 0 (SpecSym (spartanSparkPCSSpec F Commit Proof s k))) →
      ((Fin s → Bool) → F) :=
  fun _ oracles =>
    match unTagSym (s := spartanSparkPCSSpec F Commit Proof s k)
        ⟨0, Nat.zero_lt_succ _⟩ (oracles ⟨0, Nat.zero_lt_succ _⟩ 0) with
    | some comm => extract comm
    | none => fun _ => 0

omit [Fintype F] [DecidableEq F] in
private lemma spartanNIZKExtract_compat {k : ℕ} (extract : Commit → (Fin s → Bool) → F)
    (x : SparseAffineInstance F s k)
    (oracles : Fin (spartanSparkPCSSpec F Commit Proof s k).length →
      OracleTable 0 (SpecSym (spartanSparkPCSSpec F Commit Proof s k)))
    (chals : Fin (spartanSparkPCSSpec F Commit Proof s k).length → spartanNIZKChal F s)
    (τ : Transcript (spartanSparkPCSSpec F Commit Proof s k))
    (hdec : decodeTranscript (spartanSparkPCSSpec F Commit Proof s k)
      (spartanNIZKProj F Commit Proof s k) (fun i => unTagSym i (oracles i 0)) chals = some τ) :
    spartanNIZKExtract (F := F) (Commit := Commit) (Proof := Proof) (s := s) (k := k)
        extract x oracles =
      spartanSparkPCSExtractor extract x τ () := by
  simp only [spartanNIZKExtract, spartanSparkPCSExtractor]
  unfold spartanSparkPCSSpec pcsCompiledSpec at hdec ⊢
  simp only [decodeTranscript] at hdec
  cases h0 : unTagSym
      (s := .prover Commit (OracleInterface.full Commit) ::
        (spartanSparkBodySpec F s k ++ pcsOpeningTailSpec F Proof))
      ⟨0, Nat.zero_lt_succ _⟩ (oracles ⟨0, Nat.zero_lt_succ _⟩ 0) with
  | none =>
    rw [h0] at hdec
    simp at hdec
  | some comm =>
    rw [h0] at hdec
    obtain ⟨τBody, _, hpair⟩ := Option.map_eq_some_iff.mp hdec
    subst hpair
    rfl

/-- **Perfect completeness of the Spartan+Spark PCS Fiat–Shamir NIZK in the lazy two-channel BCS
ROM**: every satisfying sparse affine R1CS instance-witness pair `(x, w)` is accepted with
probability `1` (`= PMF.pure true`). -/
theorem spartanNIZK_complete_rom (k : ℕ) [DecidableEq (SparseAffineInstance F s k)]
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    (hEval : ∀ p r, PCS.eval p r = MvPolynomial.eval r p)
    (hComp : PCS.EvalComplete)
    (hValid : ∀ w : (Fin s → Bool) → F, PCS.ValidPoly (multilinearExtension w))
    (encSym : SpecSym (spartanSparkPCSSpec F Commit Proof s k) → List Bool)
    {x : SparseAffineInstance F s k} {w : (Fin s → Bool) → F} (hsat : x.Sat w) (σ : ℕ) :
    bcsHonestROMGame (spartanNIZKIOP k addrEnc PCS randSampler) encSym x w σ = PMF.pure true := by
  have hv : (spartanSparkPCS k addrEnc PCS randSampler).verifier =
      spartanSparkPCSVerifier k addrEnc PCS :=
    compileWitnessOracleReduction_verifier (spartanSparkIOP k addrEnc) PCS randSampler
  exact specToBCS_rom_complete
    (spartanSparkPCS_complete k addrEnc PCS randSampler hEval hComp hValid)
    (hv.symm ▸ spartanNIZKProj_valid k addrEnc PCS) encSym hsat σ

/-- **Adaptive straight-line zero-rewinding ROM knowledge soundness of the Spartan+Spark PCS
Fiat–Shamir NIZK**: under `PCS.MultilinearExtractable extract` and `2 ^ k < ringChar F`, any
adaptive cheating prover `P` making at most `t_MT` Merkle hash queries and `t_FS` Fiat–Shamir
queries fails straight-line witness extraction on an accepted proof with probability at most
`(t_FS + r) * (ε_rbr + (t_FS + r) / |F|^(max (s+1) 3)) +`
`(t_MT + r) * ((3 * (t_MT + r) + r * (t_FS + r)) / 2^σ)`,
where `r = 4 * s + 6 * k + 16` and `ε_rbr = 2 * (2 ^ (s + 1) + 2 ^ k) / |F|`. -/
theorem spartanNIZK_knowledgeSound_rom (k : ℕ) [DecidableEq (SparseAffineInstance F s k)]
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F)
    {encSym : SpecSym (spartanSparkPCSSpec F Commit Proof s k) → List Bool}
    {decSym : List Bool → SpecSym (spartanSparkPCSSpec F Commit Proof s k)}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (SparseAffineInstance F s k) (spartanNIZKChal F s))
      (SparseAffineInstance F s k ×
        BCSProof (spartanSparkPCSSpec F Commit Proof s k).length
          (SpecSym (spartanSparkPCSSpec F Commit Proof s k)))}
    {t_MT t_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS) :
    bcsKnowledgeSoundnessGame (spartanNIZKIOP k addrEnc PCS randSampler)
        SparseAffineInstance.Sat (spartanNIZKExtract extract) encSym decSym none P σ true ≤
      ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (spartanNIZKPerRoundError F s k +
            ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (spartanNIZKChal F s))) +
        ((t_MT + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + (4 * s + 6 * k + 16)) +
              (4 * s + 6 * k + 16) * (t_FS + (4 * s + 6 * k + 16)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hv : (spartanSparkPCS k addrEnc PCS randSampler).verifier =
      spartanSparkPCSVerifier k addrEnc PCS :=
    compileWitnessOracleReduction_verifier (spartanSparkIOP k addrEnc) PCS randSampler
  simpa only [spartanNIZKIOP, length_spartanSparkPCSSpec] using
    specToBCS_rom_knowledgeSound
      (R := spartanSparkPCS k addrEnc PCS randSampler)
      (proj := spartanNIZKProj F Commit Proof s k)
      (hv.symm ▸ spartanSparkPCS_rbrKnowledgeSound k addrEnc PCS hExt hk)
      (hv.symm ▸ spartanNIZKProj_valid k addrEnc PCS)
      (spartanNIZKPerRoundError_le (F := F) (Commit := Commit) (Proof := Proof) (s := s) k)
      (iopExtract := spartanNIZKExtract extract) (spartanNIZKExtract_compat extract)
      hdec σ hMT hFS

/-- **Adaptive two-channel BCS ROM soundness of the Spartan+Spark PCS Fiat–Shamir NIZK** on the
language `{x | ∃ w, x.Sat w}` of satisfiable sparse affine R1CS instances. -/
theorem spartanNIZK_sound_rom (k : ℕ) [DecidableEq (SparseAffineInstance F s k)]
    (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F)
    {encSym : SpecSym (spartanSparkPCSSpec F Commit Proof s k) → List Bool}
    {decSym : List Bool → SpecSym (spartanSparkPCSSpec F Commit Proof s k)}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (SparseAffineInstance F s k) (spartanNIZKChal F s))
      (SparseAffineInstance F s k ×
        BCSProof (spartanSparkPCSSpec F Commit Proof s k).length
          (SpecSym (spartanSparkPCSSpec F Commit Proof s k)))}
    {t_MT t_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS) :
    bcsSoundnessGame (spartanNIZKIOP k addrEnc PCS randSampler) encSym
        {x | ∃ w, x.Sat w} P σ true ≤
      ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (spartanNIZKPerRoundError F s k +
            ((t_FS + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (spartanNIZKChal F s))) +
        ((t_MT + (4 * s + 6 * k + 16) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + (4 * s + 6 * k + 16)) +
              (4 * s + 6 * k + 16) * (t_FS + (4 * s + 6 * k + 16)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hv : (spartanSparkPCS k addrEnc PCS randSampler).verifier =
      spartanSparkPCSVerifier k addrEnc PCS :=
    compileWitnessOracleReduction_verifier (spartanSparkIOP k addrEnc) PCS randSampler
  simpa only [spartanNIZKIOP, length_spartanSparkPCSSpec] using
    specToBCS_rom_sound
      (R := spartanSparkPCS k addrEnc PCS randSampler)
      (proj := spartanNIZKProj F Commit Proof s k)
      (hv.symm ▸ (spartanSparkPCS_rbrKnowledgeSound k addrEnc PCS hExt hk).rbrSound)
      (hv.symm ▸ spartanNIZKProj_valid k addrEnc PCS)
      (spartanNIZKPerRoundError_le (F := F) (Commit := Commit) (Proof := Proof) (s := s) k)
      hdec σ hMT hFS

end Cslib.Crypto.Protocols.Spartan
