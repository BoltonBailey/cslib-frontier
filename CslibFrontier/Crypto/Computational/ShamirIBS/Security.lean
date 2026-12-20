/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.Security.Game
import CslibFrontier.Crypto.Computational.ShamirIBS.Security.ForkExtract
import CslibFrontier.Crypto.Computational.ShamirIBS.Security.Presample
import CslibFrontier.Crypto.Computational.ShamirIBS.Security.TargetGuess
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Adaptive EUF-ID-CMA security of RSA Shamir IBS

This module re-exports the adaptive EUF-ID-CMA game and assumption from
`CslibFrontier.Crypto.Computational.ShamirIBS.Security.Game`, defines the strict-PPT RSA
unit-inversion reduction (`shamirToRSAInverter`, `isPPT_shamirToRSAInverter`), and proves the
concrete and asymptotic security reductions to `RSAUnitOneWay` and `RSAOneWay` by chaining the
privately-imported modular game hops in `ShamirIBS/Security/`:

* `ShamirIBS.Security.Game`: public adaptive EUF-ID-CMA game and security notion
  (`ShamirOracleState`, `realH1Query`, `realH2Query`, `realShamirOracle`, `shamirFinishCheck`,
  `shamirIBSEufIdCmaGame`, `EUFIDCMA`).
* `ShamirIBS.Security.Common`: internal reduction implementation (`shamirToRSAInverterImpl`) and
  shared multi-submodule presampled-bank / typed-run scaffolding.
* `ShamirIBS.Security.SimHops`: Hops 1–4 (uniform nonces, `H₁` pre-touches, `H₂` reprogramming via
  `ro_reprogram`, and `u ↦ u ^ e` reindexing with witness-indistinguishable signing).
* `ShamirIBS.Security.Presample`: Hop 5 (saved-coin replay and presampling into `banksOfVals`).
* `ShamirIBS.Security.TargetGuess`: Hop 6 (dyadic target-slot guessing and `y = x ^ e` embedding).
* `ShamirIBS.Security.ForkExtract`: Hop 7 (general forking lemma [PointchevalStern2000], two-pass
  RSA root extraction, and statistical closeness to `shamirToRSAInverter`).
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Internal Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-- Strict-PPT RSA unit-inversion reduction from a Shamir IBS word forger. -/
noncomputable def shamirToRSAInverter {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (challengeWidth : ℕ → ℕ) : RSAInverter :=
  shamirToRSAInverterImpl machine c d keyC keyD challengeWidth

/-- **Strict-PPT witness for `shamirToRSAInverter`.** -/
theorem isPPT_shamirToRSAInverter {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    (shamirToRSAInverter machine c d keyC keyD challengeWidth).IsPPT :=
  isPPT_shamirToRSAInverterImpl machine c d keyC keyD hwidth

/-! ### Combining hops 1–6 and main adaptive EUF-ID-CMA security theorems -/

private noncomputable def idealTargetDesc {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n w : ℕ) (desc : RSADesc) (tape : List Bool) : Game :=
  let B := savedCoinBudget c d keyC keyD n
  (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun x =>
  (ProbComp.eval (ProbComp.sampleDyadicIndex (B + 1))).bind fun targetIdx =>
  (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun uVec =>
  (Probability.PMF.iid (PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (B + 1)).bind fun rVec =>
  (PMF.uniformOfFintype (Fin (B + 1) → BitString w)).bind fun cVec =>
  ((interpret OracleComp.countingUniform (shamirTypedProgram (w := w) machine c d keyC keyD n
    desc.publicKey (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
      (List.replicate (B + 1) [])) tape)).run 0).map
    fun r => decide (0 < r.1.2.forkTag ∧ r.1.2.slot = targetIdx)

private theorem bind_swap_noTarget {α β γ δ : Type} (μ : PMF α) (ν : PMF β) (ρ : PMF γ)
    (f : α → α → β → PMF δ) :
    (μ.bind fun u => μ.bind fun r => ν.bind fun c => f u r c) =
      (ρ.bind fun _ => μ.bind fun r => ν.bind fun c => μ.bind fun u => f u r c) := by
  pmf_swap

private theorem bind_swap_target {α β γ δ ε : Type} (ρ : PMF γ) (σ : PMF δ) (μ : PMF α)
    (ν : PMF β) (f : γ → δ → α → α → β → PMF ε) :
    (ρ.bind fun x => μ.bind fun r => ν.bind fun c => σ.bind fun t => μ.bind fun u =>
        f x t u r c) =
      (ρ.bind fun x => σ.bind fun t => μ.bind fun u => μ.bind fun r => ν.bind fun c =>
        f x t u r c) := by
  pmf_swap

private theorem decide_forkTag_slot_eq (t : ℕ) :
    (fun ((_, res), _) => decide (0 < res.forkTag ∧ res.slot = t)) =
      (fun r : (Option ℕ × ShamirForkResult) × ℕ =>
        decide (0 < r.1.2.forkTag ∧ r.1.2.slot = t)) :=
  funext fun ⟨⟨_, _⟩, _⟩ => rfl

private theorem hop5to6_le_ideal_desc {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n w : ℕ) (desc : RSADesc) (tape : List Bool) :
    (((interpret (simOverwriteOracle w desc) (savedShamirReplay machine
      (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
      c d keyC keyD (n, encRSAPublicKey desc.publicKey, tape))).run ⟨[], [], [], []⟩).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2) true ≤
      (Probability.dyadicSize (savedCoinBudget c d keyC keyD n + 1) : ℝ≥0∞) *
        idealTargetDesc machine c d keyC keyD n w desc tape true := by
  have hm1 : (fun ((_, res), _) => decide (0 < res.forkTag)) =
      (fun r : (Option ℕ × ShamirForkResult) × ℕ => decide (0 < r.1.2.forkTag)) :=
    funext fun ⟨⟨_, _⟩, _⟩ => rfl
  have hbd := isQueryBounded_rawSavedShamirReplay machine c d keyC keyD n
    (encRSAPublicKey desc.publicKey) tape
  have h5 := hop5_simOverwrite_eq_noTargetTyped (w := w) desc
    (List.replicate (savedCoinBudget c d keyC keyD n + 1) []) _ hbd
  rw [hm1] at h5
  rw [h5, bind_swap_noTarget (ρ := PMF.uniformOfFintype (ZMod desc.modulus)ˣ)]
  have hte : ∀ (x : (ZMod desc.modulus)ˣ) (targetIdx : ℕ)
      (uVec rVec : Fin (savedCoinBudget c d keyC keyD n + 1) → (ZMod desc.modulus)ˣ)
      (cVec : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w),
      (interpret OracleComp.countingUniform (shamirTypedProgram (w := w) machine c d keyC keyD n
        desc.publicKey (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
          (List.replicate (savedCoinBudget c d keyC keyD n + 1) [])) tape)).run 0 =
      typedEval w (savedCoinBudget c d keyC keyD n) desc.publicKey
        (banksOfVals desc (zmodUnitToNat (x ^ desc.e)) targetIdx uVec rVec cVec
          (List.replicate (savedCoinBudget c d keyC keyD n + 1) []))
        (savedShamirReplay machine
          (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
          c d keyC keyD (n, encRSAPublicKey desc.publicKey, tape)) initForkState 0 :=
    fun _ _ _ _ _ => by
      simp only [typedEval, typedRun, initForkState, shamirTypedProgram, banksOfVals_answers,
        List.length_replicate, PFunctor.FreeM.bind_eq_bind]
  dsimp only [idealTargetDesc]
  simp_rw [hte]
  rw [← bind_swap_target]
  refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun x _ =>
    Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun rVec _ =>
      Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun cVec _ => ?_
  have h6 := hop6_noTarget_le_dyadic_target (w := w) desc
    (List.replicate (savedCoinBudget c d keyC keyD n + 1) []) _ hbd rVec cVec x
  simp_rw [hm1, decide_forkTag_slot_eq] at h6
  exact h6

private theorem hop1to6_le_idealTarget {k : ℕ} {Control : Type}
    (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ)
    (hkey : ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD)
    (hcoins : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
        (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
              (encProd encUnary encBits (n, pk))) s)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    shamirIBSEufIdCmaGame gen challengeWidth program n true ≤
      (Probability.dyadicSize (savedCoinBudget c d keyC keyD n + 1) : ℝ≥0∞) *
        ((shamirFirstDist gen c d keyC keyD n challengeWidth).bind fun s =>
          ((interpret OracleComp.countingUniform
            (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
              s.zeroBanks s.tape)).run 0).map
            fun r => decide (0 < r.1.2.forkTag ∧ r.1.2.slot = s.targetIdx)) true +
        ((savedCoinBudget c d keyC keyD n : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞) +
          (((2 * savedCoinBudget c d keyC keyD n) * savedCoinBudget c d keyC keyD n +
            (2 * savedCoinBudget c d keyC keyD n).choose 2 : ℕ) : ℝ≥0∞) * (4 / 2 ^ n : ℝ≥0∞)) := by
  let B := savedCoinBudget c d keyC keyD n
  let w := challengeWidth n
  let err : ℝ≥0∞ := (B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞) +
    (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ≥0∞) * (4 / 2 ^ n : ℝ≥0∞)
  let simGame : Game := (gen n).bind fun desc =>
    (BitString.uniformList B).bind fun tape =>
      ((interpret (simOverwriteOracle w desc) (savedShamirReplay machine
        (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
        c d keyC keyD (n, encRSAPublicKey desc.publicKey, tape))).run ⟨[], [], [], []⟩).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2
  have hclose : CloseTo (shamirIBSEufIdCmaGame gen challengeWidth program n) simGame err := by
    dsimp only [shamirIBSEufIdCmaGame, PMF.monad_bind_eq_bind]
    refine (CloseTo.bind_right_tsum (gen n) fun desc hdesc => ?_).mono
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    have hpk := hkey desc hdesc
    rw [runWith_shamir_eq_savedShamirReplay program machine c d keyC keyD hpk
      (realShamirOracle n w desc) ⟨[], [], [], []⟩ (hcoins _ hpk _ _ _), PMF.bind_bind]
    refine ((CloseTo.refl (BitString.uniformList B)).bind fun tape _ => ?_).mono (by rw [zero_add])
    exact hop1to4_closeTo_desc desc (hsize desc hdesc).1 (hsize desc hdesc).2 (hw desc hdesc) _
      (isQueryBounded_rawSavedShamirReplay machine c d keyC keyD n
        (encRSAPublicKey desc.publicKey) tape)
  have h1 := hclose {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h1
  have hsw : ((gen n).bind fun desc => (BitString.uniformList B).bind fun tape =>
        idealTargetDesc machine c d keyC keyD n w desc tape) =
      ((shamirFirstDist gen c d keyC keyD n challengeWidth).bind fun s =>
        ((interpret OracleComp.countingUniform
          (shamirTypedProgram (w := challengeWidth n) machine c d keyC keyD n s.desc.publicKey
            s.zeroBanks s.tape)).run 0).map
          fun r => decide (0 < r.1.2.forkTag ∧ r.1.2.slot = s.targetIdx)) := by
    simp only [shamirFirstDist, idealTargetDesc, ShamirFirstState.zeroBanks, ShamirFirstState.banks,
      pmf_norm]
    pmf_swap
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [← hsw]
  dsimp only [simGame]
  exact Probability.PMF.bind_apply_le_mul_bind_apply_on_support (gen n) fun desc _ =>
    Probability.PMF.bind_apply_le_mul_bind_apply_on_support (BitString.uniformList B) fun tape _ =>
      hop5to6_le_ideal_desc machine c d keyC keyD n w desc tape

/-- Concrete per-parameter adaptive `EUF-ID-CMA` security bound for RSA Shamir IBS: on any
security parameter `n` where keys in `(gen n).support` fit within `keyC * (n + 1) ^ keyD`,
have `n`-bit prime factors, and satisfy `2 ^ challengeWidth n < desc.e.minFac`, the forging
probability of `program` is bounded by the RSA unit-inversion probability of
`shamirToRSAInverter machine c d keyC keyD challengeWidth`. -/
theorem succProbability_shamirIBSEufIdCma_le {k : ℕ} {Control : Type}
    (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ)
    (hkey : ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD)
    (hcoins : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
        (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
              (encProd encUnary encBits (n, pk))) s)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    let B := savedCoinBudget c d keyC keyD n
    let w := challengeWidth n
    let succ := Game.succProbability
      (rsaUnitInversionGame gen (shamirToRSAInverter machine c d keyC keyD challengeWidth) n)
    (Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) : ℝ) ≤
      (B : ℝ) * ((5 : ℝ) / 2 ^ n) +
        (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ) * ((4 : ℝ) / 2 ^ n) +
        (Probability.dyadicSize (B + 1) : ℝ) *
          (((B + 1 : ℕ) : ℝ) / (2 ^ w : ℝ) +
            √(((B + 1 : ℕ) : ℝ) *
              ((succ : ℝ) + 2 * ((B + 1 : ℕ) : ℝ) * ((5 : ℝ) / 2 ^ n : ℝ)))) := by
  intro B w succ
  have h1 := hop1to6_le_idealTarget gen challengeWidth program machine c d keyC keyD n
    hkey hcoins hsize hw
  rw [← Game.coe_succProbability_ennreal] at h1
  have hdiv_ne : ∀ a : ℝ≥0∞, a ≠ ⊤ → a / 2 ^ n ≠ ⊤ := fun _ ha =>
    ENNReal.div_ne_top ha (pow_ne_zero _ two_ne_zero)
  have h5_ne := ENNReal.mul_ne_top (ENNReal.natCast_ne_top B) (hdiv_ne 5 ENNReal.ofNat_ne_top)
  have h4_ne := ENNReal.mul_ne_top (ENNReal.natCast_ne_top ((2 * B) * B + (2 * B).choose 2))
    (hdiv_ne 4 ENNReal.ofNat_ne_top)
  have herr_ne := ENNReal.add_ne_top.mpr ⟨h5_ne, h4_ne⟩
  have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _), herr_ne⟩) h1
  rw [ENNReal.coe_toReal, ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (PMF.apply_ne_top _ _)) herr_ne, add_comm] at h1r
  refine h1r.trans (add_le_add (le_of_eq ?_) (hop7_ideal_toReal_le machine c d keyC keyD n gen
    challengeWidth hsize hw (by
      simp_rw [decide_forkTag_slot_eq]
      exact le_rfl)))
  rw [ENNReal.toReal_add h5_ne h4_ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]

end Cslib.Crypto.ShamirIBS

namespace Cslib.Crypto

open ShamirIBS Turing.MultiTapeTM
open scoped NNReal

/-- Adaptive `EUF-ID-CMA` security of word-level RSA Shamir IBS under `RSAUnitOneWay`:
if `challengeWidth` is unary polynomial-time computable with `1 / 2 ^ challengeWidth n`
negligible, public keys in `(gen n).support` have polynomially bounded encoded length, prime
factors have at least `n` bits eventually, and `2 ^ challengeWidth n < desc.e.minFac` eventually,
then `ShamirIBS.EUFIDCMA gen challengeWidth` holds. -/
theorem RSAUnitOneWay.shamirIBSEufIdCma {gen : RSAGen} (h : RSAUnitOneWay gen)
    {challengeWidth : ℕ → ℕ}
    (hwidth : _root_.Turing.MultiTapeTM.ComputableInPolyTime challengeWidth encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ challengeWidth n : ℝ≥0))
    (hkey : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in Filter.atTop,
      ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ p n)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      2 ^ challengeWidth n < desc.e.minFac) :
    EUFIDCMA gen challengeWidth := by
  intro program hprog
  obtain ⟨p, ⟨keyD, hpd⟩, hpk⟩ := hkey
  obtain ⟨k, Control, hfinite, machine, c, d, -, -, hcoins⟩ :=
    hprog.exists_savedCoins_of_length_le 1 keyD
  have hinv := h _ (isPPT_shamirToRSAInverter machine c d 1 keyD hwidth)
  let B := Probability.savedCoinBudget c d 1 keyD
  have hbudget : PolynomiallyBounded B := Probability.polynomiallyBounded_savedCoinBudget c d 1 keyD
  have hpk' : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ 1 * (n + 1) ^ keyD :=
    (hpk.and hpd).mono fun n ⟨hn1, hn2⟩ desc hdesc => (hn1 desc hdesc).trans <|
      hn2.trans (by rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_succ n) _)
  have hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) : ℝ) ≤
        (B n : ℝ) * ((5 : ℝ) / 2 ^ n) +
          (((2 * B n) * B n + (2 * B n) * (2 * B n) : ℕ) : ℝ) * ((4 : ℝ) / 2 ^ n) +
          ((2 * (B n + 2) : ℕ) : ℝ) *
            (((B n + 1 : ℕ) : ℝ) * ((1 / 2 ^ challengeWidth n : ℝ≥0) : ℝ) +
              √(((B n + 1 : ℕ) : ℝ) *
                ((Game.succProbability (rsaUnitInversionGame gen
                  (shamirToRSAInverter machine c d 1 keyD challengeWidth) n) : ℝ) +
                  2 * ((B n + 1 : ℕ) : ℝ) * ((5 : ℝ) / 2 ^ n : ℝ)))) := by
    refine (hpk'.and (hsize.and hw)).mono fun n ⟨hn_pk, hn_size, hn_w⟩ => ?_
    have hle := succProbability_shamirIBSEufIdCma_le gen challengeWidth program machine
      c d 1 keyD n hn_pk (hcoins n) hn_size hn_w
    have hchR : (((2 * B n) * B n + (2 * B n).choose 2 : ℕ) : ℝ) ≤
        (((2 * B n) * B n + (2 * B n) * (2 * B n) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))) _
    have hdyR : (Probability.dyadicSize (B n + 1) : ℝ) ≤ ((2 * (B n + 2) : ℕ) : ℝ) := by
      exact_mod_cast (Probability.dyadicSize_le (B n + 1)).trans_eq (by omega)
    refine hle.trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hchR (by positivity))) ?_)
    rw [show ((B n + 1 : ℕ) : ℝ) / (2 ^ challengeWidth n : ℝ) =
      ((B n + 1 : ℕ) : ℝ) * ((1 / 2 ^ challengeWidth n : ℝ≥0) : ℝ) by simp [div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_right hdyR (by positivity)
  negligible eventually hbound

/-- Adaptive `EUF-ID-CMA` security of word-level RSA Shamir IBS under the standard `RSAOneWay`
assumption, obtained from `RSAOneWay.rsaUnitOneWay` and `RSAUnitOneWay.shamirIBSEufIdCma`. -/
theorem RSAOneWay.shamirIBSEufIdCma {gen : RSAGen} (h : RSAOneWay gen)
    {challengeWidth : ℕ → ℕ}
    (hwidth : _root_.Turing.MultiTapeTM.ComputableInPolyTime challengeWidth encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ challengeWidth n : ℝ≥0))
    (hkey : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in Filter.atTop,
      ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ p n)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      2 ^ challengeWidth n < desc.e.minFac) :
    EUFIDCMA gen challengeWidth :=
  h.rsaUnitOneWay.shamirIBSEufIdCma hwidth hchallenge hkey hsize hw

end Cslib.Crypto
