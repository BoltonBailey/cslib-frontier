/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Concrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.EqualPlaintextsProtocol
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control and query-bounded security for EqualPlaintextsProtocol

Provides non-asymptotic concrete bounds, asymptotic recovery, and non-vacuity / tightness
refutations across all three protocol layers of
`CslibFrontier/Crypto/Computational/EqualPlaintextsProtocol.lean` (`#4088`, `#5285`):

1. **Interactive Sigma protocol (`PrimeOrderGroupFamily.equalPlaintextsProbFamily`)**:
   * `indistinguishableWithin_chvzkGame_equalPlaintextsProb_parallelRepetition`: concrete
     Attack Game 20.4 SHVZK bound `2 * k n * (1 / 2) ^ n` under `k`-fold parallel repetition.
   * `succWithin_acceptanceGame_equalPlaintextsProb_parallelRepetition`: concrete `k`-fold parallel
     soundness amplification `(1 / F.order (d n)) ^ (k n)` on false equal-plaintexts statements.
   * `equalPlaintextsZeroProver` (`isPPT_equalPlaintextsZeroProver`,
     `le_succProbability_acceptanceGame_equalPlaintextsZeroProver`,
     `not_succWithin_acceptanceGame_equalPlaintextsProb_lt`): word-reading uniform strict-PPT prover
     delegating to `chaumPedersenZeroProver ∘ equalPlaintextsTripleWord` and proving the
     `(1 / F.order (d n)) ^ (k n)` soundness bound is tight.
2. **Query-bounded ROM Fiat–Shamir NIZK** (strictly **query-only** steps over `OracleComp`
   against computationally unbounded adversaries, with uncertified `nizkSimProve` and rewinding
   extractors; [BonehShoup2023], Theorems 20.2–20.3 / Definitions 20.4–20.5 remain open in `#5293`
   and `#5767`):
   * `fiatShamirNIZK_zk_equalPlaintextsProb_withinQueries` and
     `fiatShamirNIZK_zk_equalPlaintextsProb_queryBounded`: adaptive multi-theorem ZK bounds
     `nizkZKError Qp Qro (F.order (d n))⁻¹ + Qp / 2 ^ n` for the fair-coin prover
     `equalPlaintextsProbFamily`.
   * `fiatShamirNIZK_falseStatementSoundness_equalPlaintextsProb_parallelRepetition_withinQueries`:
     `k`-fold parallel fixed false-statement soundness `(Qro + 1) / (F.order (d n)) ^ (k n)`.
   * `fiatShamirNIZK_adaptiveFalseStatementSoundness_equalPlaintexts_withinQueries` and
     `fiatShamirNIZK_adaptiveFalseStatementSoundness_equalPlaintexts_queryBounded`: adaptive
     false-statement soundness `nizkAdaptiveSoundnessError Qp Qro |C n| (q n)⁻¹` for
     `equalPlaintexts ι g`.
   * `equalPlaintextsZeroNIZKProver` (`le_succProbability_fiatShamirNIZKPokGame_zeroNIZKProver`,
     `not_fiatShamirNIZK_falseStatementSoundness_lt`): zero-query tightness witness achieving
     acceptance probability at least `1 / F.order (d n)` at `Qro = 0`.
3. **Finite-control re-encryption + interactive honest-verifier proof under `WithinDDHControl`**
   (`DecodablePrimeOrderGroupFamily`, original witness protocol):
   * `WithinReencryptControl`: two-stage `Encryption.StageControlProfile` admissibility predicate
     for `WordEqualPlaintextsReencryptAdversary F`.
   * `exists_withinDDHControl_equalPlaintextsReencryptToDDH`,
     `equalPlaintextsReencrypt_controlWithin_of_ddh`,
     `ddh_equalPlaintextsReencrypt_of_controlWithin`: self-contained finite-control transfer from
     `WithinDDHControl` (fixed reduction overheads `(kGlue, sGlue, c, d)` independent of adversary
     and security parameter, plus `7 / 2 ^ n` fair-coin error) and asymptotic recovery of
     `DDH.equalPlaintextsReencrypt`.
   * `reencryptZeroTester` (`exists_withinReencryptControl_reencryptZeroTester`,
     `advantage_equalPlaintextsReencrypt_reencryptZeroTester_ge`,
     `not_equalPlaintextsReencrypt_controlWithin_lt`, `not_equalPlaintextsReencrypt_const`):
     explicit PPT distinguisher witnessing the `1 / q - 1 / q² - 3 / 2 ^ n` fixed-group gap.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsZeroProver`: word-reading malicious prover for
  `k`-fold parallel `equalPlaintextsProbFamily` delegating to `chaumPedersenZeroProver`.
* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsZeroNIZKProver`: zero-query ROM prover
  witnessing `1 / q` tightness at `Qro = 0`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WithinReencryptControl`: finite-control two-stage
  admissibility predicate for `WordEqualPlaintextsReencryptAdversary`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.reencryptZeroTester`: uniform strict-PPT
  zero-encryption tester refuting security at fixed or bounded group orders.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily`:
  `indistinguishableWithin_chvzkGame_equalPlaintextsProb_parallelRepetition`,
  `succWithin_acceptanceGame_equalPlaintextsProb_parallelRepetition`,
  `not_succWithin_acceptanceGame_equalPlaintextsProb_lt`: interactive `equalPlaintextsProbFamily`
  concrete SHVZK, parallel soundness, and tightness.
* `Cslib.Crypto.Protocols.SigmaProtocol`:
  `fiatShamirNIZK_adaptiveFalseStatementSoundness_equalPlaintexts_withinQueries`,
  `fiatShamirNIZK_adaptiveFalseStatementSoundness_equalPlaintexts_queryBounded`: query-bounded
  ROM adaptive false-statement soundness for `equalPlaintexts`.
* `Cslib.Crypto.PrimeOrderGroupFamily`:
  `fiatShamirNIZK_zk_equalPlaintextsProb_withinQueries`,
  `fiatShamirNIZK_zk_equalPlaintextsProb_queryBounded`,
  `fiatShamirNIZK_falseStatementSoundness_equalPlaintextsProb_parallelRepetition_withinQueries`,
  `not_fiatShamirNIZK_falseStatementSoundness_lt`: query-bounded ROM Fiat–Shamir NIZK steps for
  `equalPlaintextsProbFamily` and zero-query tightness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily`:
  `exists_withinDDHControl_equalPlaintextsReencryptToDDH`,
  `equalPlaintextsReencrypt_controlWithin_of_ddh`,
  `ddh_equalPlaintextsReencrypt_of_controlWithin`,
  `not_equalPlaintextsReencrypt_controlWithin_lt`, `not_equalPlaintextsReencrypt_const`:
  finite-control re-encryption transfer from `WithinDDHControl`, asymptotic recovery, and concrete /
  fixed-group refutations.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.4–19.6, 20.2–20.4, Example 20.2 (pp. 825–826).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Protocols Protocols.SigmaProtocol Interactive OracleComp
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Interactive equal-plaintexts SHVZK, parallel soundness, and tightness -/

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

section ConcreteInteractive

/-- Concrete Attack Game 20.4 indistinguishability for `k`-fold parallel repetition of the
fair-coin equal-plaintexts protocol `(F.equalPlaintextsProbFamily i).parallelRepetition (k i.1)`
against `parallelSimulator F.equalPlaintextsSimulator (fun i => k i.1)`: advantage is at most
`2 * (k n : ℝ≥0) * (1 / 2) ^ n`. -/
theorem indistinguishableWithin_chvzkGame_equalPlaintextsProb_parallelRepetition
    {σ : Type} {Resource : Type*} (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
        (fun i =>
          F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
        (fun i => Fin (k i.1) → F.Carrier i.2 × F.Carrier i.2)
        (fun i => Fin (k i.1) → ZMod (F.order i.2))
        (fun i => Fin (k i.1) → ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (F.equalPlaintextsProbFamily i).parallelRepetition (k i.1))
        (fun i β y => equalPlaintextsRelation (F.generator i.2) β y)
        (fun n => (setup n).map (n, ·)))
      (chvzkSimGame
        (fun i β y => equalPlaintextsRelation (F.generator i.2) β y)
        (fun n => (setup n).map (n, ·))
        (parallelSimulator F.equalPlaintextsSimulator fun i => k i.1))
      Within (fun n _ => 2 * (k n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) := by
  refine (indistinguishableWithin_chvzkGame_parallelRepetition (fun i => k i.1) k
    (P := F.equalPlaintextsFamily)
    (fun _ => equalPlaintexts_specialHVZK)
    F.simulatorRealizedBy_equalPlaintextsSimulator
    (Within := Within) (εP := fun n _ => (1 / 2 : ℝ≥0) ^ n) (εS := fun n _ => (1 / 2 : ℝ≥0) ^ n)
    (fun n i hi => ?_) (fun n _ i hi x y _ c => ?_) fun n _ i hi => ?_).mono fun n _ => ?_
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact le_rfl
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    have hclose : CloseTo ((F.equalPlaintextsFamily (n, d)).transcript x y c)
        ((F.equalPlaintextsProbFamily (n, d)).transcript x y c) (1 / 2 ^ n : ℝ≥0) := by
      simp only [equalPlaintextsFamily, equalPlaintextsProbFamily, SigmaProtocol.comap_transcript]
      exact F.closeTo_transcript_linearProbFamily
        (fun i (s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2) =>
          (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2)).prod
            (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
        (fun _ => Prod.snd) (fun _ => Function.Embedding.refl _) (n, d) x
        (equalPlaintextsTriple y) c
    refine hclose.mono ?_
    rw [one_div_pow, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
      ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    rw [one_div_pow, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
      ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
  · ring_nf
    exact le_rfl

/-- Concrete `Game.SuccWithin` soundness bound `(1 / F.order (d n)) ^ (k n)` for `k`-fold parallel
fair-coin `equalPlaintextsProbFamily` against `MaliciousProver` on any family of false
equal-plaintexts statements `y n`. -/
theorem succWithin_acceptanceGame_equalPlaintextsProb_parallelRepetition {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc)
    {y : ∀ n, F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
      (F.Carrier (d n) × F.Carrier (d n))}
    (hy : ∀ n, ¬ ∃ β : ZMod (F.order (d n)), equalPlaintextsRelation (F.generator (d n)) β (y n))
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} :
    Game.SuccWithin
      (fun A n =>
        acceptanceGame (fun i => (F.equalPlaintextsProbFamily i).parallelRepetition (k i.1))
          (F.equalPlaintextsEncoding.parallelRepetition fun i => k i.1) A (n, d n) (y n)
          (PMF.uniformOfFintype (Fin (k n) → ZMod (F.order (d n)))))
      Within (fun n _ => (1 / (F.order (d n) : ℝ≥0)) ^ (k n)) := by
  simpa only [ZMod.card] using
    succWithin_acceptanceGame_parallelRepetition
      (P := F.equalPlaintextsProbFamily) (enc := F.equalPlaintextsEncoding)
      (R := fun i β s => equalPlaintextsRelation (F.generator i.2) β s)
      F.efficientSpecialSoundness_equalPlaintextsProb.specialSoundness
      (fun i => k i.1) (idx := fun n => (n, d n)) hy (Within := Within)

/-- Explicit word-reading malicious prover for `k`-fold parallel `equalPlaintextsProbFamily`,
mapping the encoded equal-plaintexts statement via `F.equalPlaintextsTripleWord` and delegating to
`F.chaumPedersenZeroProver k c₀`. -/
@[expose] def equalPlaintextsZeroProver (k : ℕ → ℕ)
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)) :
    MaliciousProver (ℕ × F.Desc) where
  commit i yWord :=
    (F.chaumPedersenZeroProver k c₀).commit i (F.equalPlaintextsTripleWord (i, yWord))
  respond := (F.chaumPedersenZeroProver k c₀).respond

/-- When `k` and `c₀` are computable in polynomial time, `F.equalPlaintextsZeroProver k c₀` is
uniform strict PPT. -/
theorem isPPT_equalPlaintextsZeroProver {k : ℕ → ℕ}
    {c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2)}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hc₀ : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × ℕ => if h : p.2 < k p.1.1 then (c₀ p.1 ⟨p.2, h⟩).val else 0)
      (encProd F.equalPlaintextsEncoding.index encUnary) encNat) :
    (F.equalPlaintextsZeroProver k c₀).IsPPT F.equalPlaintextsEncoding.index := by
  obtain ⟨hcom, hresp⟩ := F.isPPT_chaumPedersenZeroProver hk hc₀
  have _ := F.computableInPolyTime_equalPlaintextsTripleWord
  refine ⟨?_, ?_⟩ <;> realize_ppt [equalPlaintextsZeroProver, equalPlaintextsEncoding,
    chaumPedersenEncoding]

/-- `F.equalPlaintextsZeroProver k c₀` is accepted by the verifier of `k`-fold parallel
`equalPlaintextsProbFamily` with probability at least `(1 / F.order i.2) ^ (k i.1)` on every
statement `y`, showing the parallel soundness bound is tight even on false statements. -/
theorem le_succProbability_acceptanceGame_equalPlaintextsZeroProver
    {i : ℕ × F.Desc} (k : ℕ → ℕ)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c₀ : ∀ j : ℕ × F.Desc, Fin (k j.1) → ZMod (F.order j.2)) :
    (1 / (F.order i.2 : ℝ≥0)) ^ (k i.1) ≤
      Game.succProbability
        (acceptanceGame (fun j => (F.equalPlaintextsProbFamily j).parallelRepetition (k j.1))
          (F.equalPlaintextsEncoding.parallelRepetition fun j => k j.1)
          (F.equalPlaintextsZeroProver k c₀) i y
          (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2)))) := by
  have heq :
      acceptanceGame (fun j => (F.equalPlaintextsProbFamily j).parallelRepetition (k j.1))
        (F.equalPlaintextsEncoding.parallelRepetition fun j => k j.1)
        (F.equalPlaintextsZeroProver k c₀) i y
        (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2))) =
      acceptanceGame (fun j => (F.chaumPedersenProbFamily j).parallelRepetition (k j.1))
        (F.chaumPedersenEncoding.parallelRepetition fun j => k j.1)
        (F.chaumPedersenZeroProver k c₀) i (equalPlaintextsTriple y)
        (PMF.uniformOfFintype (Fin (k i.1) → ZMod (F.order i.2))) := by
    simp only [acceptanceGame, equalPlaintextsZeroProver,
      show (F.equalPlaintextsEncoding.parallelRepetition fun j => k j.1).statement i y =
        F.equalPlaintextsEncoding.statement i y from rfl,
      F.equalPlaintextsTripleWord_realized i y]
    rfl
  rw [heq]
  exact F.le_succProbability_acceptanceGame_chaumPedersenZeroProver k (equalPlaintextsTriple y) c₀

/-- Non-vacuity tightness refutation: for `ε n₀ r₀ < (1 / F.order (d n₀)) ^ (k n₀)` where
`equalPlaintextsZeroProver` is within `Within n₀ r₀`, `Game.SuccWithin` fails for `k`-fold
parallel fair-coin `equalPlaintextsProbFamily`. -/
theorem not_succWithin_acceptanceGame_equalPlaintextsProb_lt {Resource : Type*}
    (k : ℕ → ℕ) (d : ℕ → F.Desc)
    (y : ∀ n, F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
      (F.Carrier (d n) × F.Carrier (d n)))
    (c₀ : ∀ i : ℕ × F.Desc, Fin (k i.1) → ZMod (F.order i.2))
    {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.equalPlaintextsZeroProver k c₀))
    (hlt : ε n₀ r₀ < (1 / (F.order (d n₀) : ℝ≥0)) ^ (k n₀)) :
    ¬ Game.SuccWithin
      (fun A n =>
        acceptanceGame (fun j => (F.equalPlaintextsProbFamily j).parallelRepetition (k j.1))
          (F.equalPlaintextsEncoding.parallelRepetition fun j => k j.1) A (n, d n) (y n)
          (PMF.uniformOfFintype (Fin (k n) → ZMod (F.order (d n)))))
      Within ε := by
  intro hsucc
  exact hlt.not_ge ((F.le_succProbability_acceptanceGame_equalPlaintextsZeroProver (i := (n₀, d n₀))
    k (y n₀) c₀).trans (hsucc n₀ r₀ (F.equalPlaintextsZeroProver k c₀) hw))

end ConcreteInteractive

end PrimeOrderGroupFamily

/-! ### Section 2: Query-bounded ROM Fiat–Shamir NIZK steps and zero-query tightness -/

section FiatShamirConcrete

namespace Protocols.SigmaProtocol

/-- Concrete query-bounded `(Qp, Qro)` adaptive false-statement soundness step after
[BonehShoup2023], Section 20.3.4 (Theorem 20.2, false statements only, `#5293`) for
`equalPlaintexts (ι n) (g n)`. -/
theorem fiatShamirNIZK_adaptiveFalseStatementSoundness_equalPlaintexts_withinQueries
    {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] {G C : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    (ι : ∀ n, C n ↪ ZMod (q n)) (g : ∀ n, G n)
    (valid : ∀ n, ZMod (q n) → (G n × (G n × G n) × (G n × G n)) → Bool)
    (hvalid : ∀ n β y, valid n β y = true → equalPlaintextsRelation (g n) β y)
    (admissible : ∀ n, (G n × (G n × G n) × (G n × G n)) → Bool)
    (hfalse : ∀ n y, admissible n y = true →
      ∀ w : ZMod (q n), ¬ equalPlaintextsRelation (g n) w y)
    (hg : ∀ n, g n ≠ 0) :
    Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKRealExtGameOn (admissible n)
        (equalPlaintexts (ι n) (g n)) (valid n) (A n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKSimProverCalls
        (fun n => ZMod (q n))
        (fun n => G n × (G n × G n) × (G n × G n))
        (fun n => G n × G n) C (fun n => ZMod (q n)))
      (fun n r => nizkAdaptiveSoundnessError r.1 r.2 (Fintype.card (C n)) (q n : ℝ≥0)⁻¹) :=
  fiatShamirNIZK_adaptiveFalseStatementSoundness_withinQueries
    (P := fun n => equalPlaintexts (ι n) (g n))
    (R_honest := fun n (β : ZMod (q n)) y => equalPlaintextsRelation (g n) β y)
    (R := fun n (β : ZMod (q n)) y => equalPlaintextsRelation (g n) β y)
    (simulate := fun n y c =>
      linearSimulate
        (fun s : G n × G n × G n => (LinearMap.toSpanSingleton (ZMod (q n)) (G n) (g n)).prod
          (LinearMap.toSpanSingleton (ZMod (q n)) (G n) s.1))
        Prod.snd (ι n) (equalPlaintextsTriple y) c)
    (extract := fun n y => linearExtract (ι n) (equalPlaintextsTriple y))
    valid (fun n => (q n : ℝ≥0)⁻¹) hvalid
    (fun _ => equalPlaintexts_specialSoundness)
    (fun _ => equalPlaintexts_specialHVZK)
    (fun n => equalPlaintexts_unpredictableCommitments (ι := ι n) (hg n))
    (fun n => equalPlaintextsSimCoinSource (ι n) (g n))
    admissible hfalse

/-- Query-bounded asymptotic adaptive false-statement soundness step for
`equalPlaintexts (ι n) (g n)` (false statements only, uncertified rewinding extractor, `#5293`)
whenever `|C n|⁻¹` is negligible. -/
theorem fiatShamirNIZK_adaptiveFalseStatementSoundness_equalPlaintexts_queryBounded
    {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] {G C : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    (ι : ∀ n, C n ↪ ZMod (q n)) (g : ∀ n, G n)
    (valid : ∀ n, ZMod (q n) → (G n × (G n × G n) × (G n × G n)) → Bool)
    (hvalid : ∀ n β y, valid n β y = true → equalPlaintextsRelation (g n) β y)
    (admissible : ∀ n, (G n × (G n × G n) × (G n × G n)) → Bool)
    (hfalse : ∀ n y, admissible n y = true →
      ∀ w : ZMod (q n), ¬ equalPlaintextsRelation (g n) w y)
    (hg : ∀ n, g n ≠ 0)
    (hC : Negligible fun n => (Fintype.card (C n) : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun A n => fiatShamirNIZKRealExtGameOn (admissible n)
        (equalPlaintexts (ι n) (g n)) (valid n) (A n))
      (fun _ _ => PMF.pure false)
      (fun A => ∃ Qp Qro : ℕ → ℕ, PolynomiallyBounded Qp ∧ PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKSimProverCalls
          (fun m => ZMod (q m))
          (fun m => G m × (G m × G m) × (G m × G m))
          (fun m => G m × G m) C (fun m => ZMod (q m)) n (Qp n, Qro n) A) := by
  have hq : Negligible fun n => (q n : ℝ≥0)⁻¹ := by
    refine negligible_of_le hC fun n => ?_
    have hpos : (0 : ℝ≥0) < Fintype.card (C n) := by exact_mod_cast Fintype.card_pos (α := C n)
    refine inv_anti₀ hpos ?_
    exact_mod_cast (Fintype.card_le_of_injective _ (ι n).injective).trans_eq (ZMod.card (q n))
  exact (fiatShamirNIZK_adaptiveFalseStatementSoundness_equalPlaintexts_withinQueries
      ι g valid hvalid admissible hfalse hg).indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun _ ⟨Qp, Qro, hQp, hQro, hA⟩ =>
      ⟨fun n => (Qp n, Qro n), ⟨hQp, hQro⟩, Filter.Eventually.of_forall hA⟩)
    (fun _ ⟨h1, h2⟩ => by negligible [nizkAdaptiveSoundnessError, nizkZKError])

end Protocols.SigmaProtocol

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- Query-bounded concrete `(Qp, Qro)` adaptive multi-theorem ROM zero-knowledge step toward
[BonehShoup2023], Section 20.3.5 (Theorem 20.3, not the cited asymptotic Definition 20.5 result;
quantifies over computationally unbounded query-bounded distinguishers with uncertified simulator
`nizkSimProve`, `#5293`) for the fair-coin prover `F.equalPlaintextsProbFamily (n, d n)`. -/
theorem fiatShamirNIZK_zk_equalPlaintextsProb_withinQueries
    (d : ℕ → F.Desc)
    (valid : ∀ n, ZMod (F.order (d n)) →
      (F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
        (F.Carrier (d n) × F.Carrier (d n))) → Bool)
    (hvalid : ∀ n β y, valid n β y = true → equalPlaintextsRelation (F.generator (d n)) β y) :
    Game.IndistinguishableWithin
      (fun D n => fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily (n, d n)) (valid n) (D n))
      (fun D n => fiatShamirNIZKSimGame (fun y c =>
        linearSimulate
          (fun s : F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n) =>
            (LinearMap.toSpanSingleton (ZMod (F.order (d n))) (F.Carrier (d n))
              (F.generator (d n))).prod
              (LinearMap.toSpanSingleton (ZMod (F.order (d n))) (F.Carrier (d n)) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c) (valid n) (D n))
      (WithinNIZKCalls
        (fun n => ZMod (F.order (d n)))
        (fun n => F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
          (F.Carrier (d n) × F.Carrier (d n)))
        (fun n => F.Carrier (d n) × F.Carrier (d n))
        (fun n => ZMod (F.order (d n)))
        (fun n => ZMod (F.order (d n))))
      (fun n r =>
        nizkZKError r.1 r.2 (F.order (d n) : ℝ≥0)⁻¹ + (r.1 : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  intro n r D hD
  rw [← NNReal.coe_le_coe]
  have h := F.equalPlaintextsProbFamily_advantage_fiatShamirNIZKRealGame_simGame_le
    (n, d n) (valid n) (hvalid n) hD
  simpa only [nizkZKError, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_mul,
    Nat.cast_add, div_eq_mul_inv, one_mul] using h

/-- Query-bounded asymptotic ROM zero-knowledge step (computationally unbounded polynomially
`(Qp, Qro)`-bounded distinguishers, uncertified simulator `nizkSimProve`, `#5293`) for
`F.equalPlaintextsProbFamily (n, d n)` whenever `(F.order (d n))⁻¹` is negligible. -/
theorem fiatShamirNIZK_zk_equalPlaintextsProb_queryBounded
    (d : ℕ → F.Desc)
    (valid : ∀ n, ZMod (F.order (d n)) →
      (F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
        (F.Carrier (d n) × F.Carrier (d n))) → Bool)
    (hvalid : ∀ n β y, valid n β y = true → equalPlaintextsRelation (F.generator (d n)) β y)
    (hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun D n => fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily (n, d n)) (valid n) (D n))
      (fun D n => fiatShamirNIZKSimGame (fun y c =>
        linearSimulate
          (fun s : F.Carrier (d n) × F.Carrier (d n) × F.Carrier (d n) =>
            (LinearMap.toSpanSingleton (ZMod (F.order (d n))) (F.Carrier (d n))
              (F.generator (d n))).prod
              (LinearMap.toSpanSingleton (ZMod (F.order (d n))) (F.Carrier (d n)) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c) (valid n) (D n))
      (fun D => ∃ Qp Qro : ℕ → ℕ, PolynomiallyBounded Qp ∧ PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKCalls
          (fun m => ZMod (F.order (d m)))
          (fun m => F.Carrier (d m) × (F.Carrier (d m) × F.Carrier (d m)) ×
            (F.Carrier (d m) × F.Carrier (d m)))
          (fun m => F.Carrier (d m) × F.Carrier (d m))
          (fun m => ZMod (F.order (d m)))
          (fun m => ZMod (F.order (d m))) n (Qp n, Qro n) D) :=
  (F.fiatShamirNIZK_zk_equalPlaintextsProb_withinQueries d valid hvalid).indistinguishable
    (fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (fun _ ⟨Qp, Qro, hQp, hQro, hD⟩ =>
      ⟨fun n => (Qp n, Qro n), ⟨hQp, hQro⟩, Filter.Eventually.of_forall hD⟩)
    (fun _ ⟨h1, h2⟩ => by negligible [nizkZKError])

/-- Query-bounded `Qro` fixed false-statement soundness step for `k`-fold parallel fair-coin
`equalPlaintextsProbFamily` (false statements only, uncertified rewinding extractor, `#5293`),
bounding cheating acceptance by `(Qro + 1) / (F.order (d n)) ^ (k n)`. -/
theorem fiatShamirNIZK_falseStatementSoundness_equalPlaintextsProb_parallelRepetition_withinQueries
    (d : ℕ → F.Desc) (k : ℕ → ℕ)
    (y : ∀ n, F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
      (F.Carrier (d n) × F.Carrier (d n)))
    (hfalse : ∀ n (w : ZMod (F.order (d n))),
      ¬ equalPlaintextsRelation (F.generator (d n)) w (y n)) :
    Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKPokGame
        ((F.equalPlaintextsProbFamily (n, d n)).parallelRepetition (k n)) (A n) (y n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKPlainQueries
        (fun n => F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
          (F.Carrier (d n) × F.Carrier (d n)))
        (fun n => Fin (k n) → F.Carrier (d n) × F.Carrier (d n))
        (fun n => Fin (k n) → ZMod (F.order (d n)))
        (fun n => Fin (k n) → ZMod (F.order (d n))) y)
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) / ((F.order (d n) ^ k n : ℕ) : ℝ≥0)) := by
  simpa only [ZMod.card] using
    fiatShamirNIZK_falseStatementSoundness_parallelRepetition_withinQueries
      (P := fun n => F.equalPlaintextsProbFamily (n, d n))
      (R := fun n (w : ZMod (F.order (d n))) s =>
        equalPlaintextsRelation (F.generator (d n)) w s)
      (extract := fun n => F.equalPlaintextsExtract (n, d n)) k
      (fun n => F.efficientSpecialSoundness_equalPlaintextsProb.specialSoundness (n, d n))
      y hfalse

/-- Zero-query `NIZKProver` for `F.equalPlaintextsProbFamily i`: guesses fixed challenge `c₀`,
sets `t = (-c₀ • (v₀ - v₁), -c₀ • (e₀ - e₁))`, and outputs response `0` without querying the
random oracle. -/
@[expose] noncomputable def equalPlaintextsZeroNIZKProver (i : ℕ × F.Desc)
    (c₀ : ZMod (F.order i.2)) :
    NIZKProver
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2)) where
  Coins := Unit
  coins := PMF.pure ()
  prove y _ :=
    let (_, t₁, t₂) := equalPlaintextsTriple y
    pure ((-c₀ • t₁, -c₀ • t₂), 0)

/-- `equalPlaintextsZeroNIZKProver` makes `0` random-oracle queries and succeeds on any
statement `y` with probability at least `(F.order i.2 : ℝ≥0)⁻¹`. -/
theorem le_succProbability_fiatShamirNIZKPokGame_zeroNIZKProver (i : ℕ × F.Desc)
    (c₀ : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
    (∀ s, IsQueryBounded ((F.equalPlaintextsZeroNIZKProver i c₀).prove y s) 0) ∧
      (F.order i.2 : ℝ≥0)⁻¹ ≤
        Game.succProbability (fiatShamirNIZKPokGame (F.equalPlaintextsProbFamily i)
          (F.equalPlaintextsZeroNIZKProver i c₀) y) := by
  refine ⟨fun _ => IsCostBounded.pure _ 0, ?_⟩
  let t : F.Carrier i.2 × F.Carrier i.2 :=
    (-c₀ • (equalPlaintextsTriple y).2.1, -c₀ • (equalPlaintextsTriple y).2.2)
  have hacc : (F.equalPlaintextsProbFamily i).verify y t c₀ 0 = true := by
    change (F.equalPlaintextsProbFamily i).Accepts y t c₀ 0
    simp only [equalPlaintextsProbFamily, chaumPedersenProbFamily, SigmaProtocol.comap,
      linearProbFamily, Accepts, decide_eq_true_eq, LinearMap.prod_apply,
      Function.Embedding.refl_apply]
    ext <;> simp [t]
  have hgame :
      (fiatShamirNIZKPokGame (F.equalPlaintextsProbFamily i)
          (F.equalPlaintextsZeroNIZKProver i c₀) y) true =
        ((PMF.uniformOfFintype (ZMod (F.order i.2))).bind fun c =>
          PMF.pure ((F.equalPlaintextsProbFamily i).verify y t c 0)) true := by
    simp only [fiatShamirNIZKPokGame, equalPlaintextsZeroNIZKProver, t, fiatShamirNIZKVerify,
      interpret_pure, StateT.run_pure, interpret_map, StateT.run_map, interpret_query,
      ROMSignature.oracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map,
      PMF.bind_map, PMF.pure_bind, Function.comp_def]
    dsimp only [StateT.run]
    rw [memoize_nil]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, hgame, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ c₀)
  simp [PMF.uniformOfFintype_apply, ZMod.card, hacc]

/-- Non-vacuity tightness refutation for plain ROM soundness at `Qro = 0`: whenever
`ε n₀ 0 < (F.order (d n₀) : ℝ≥0)⁻¹`, no `Game.IndistinguishableWithin` false-statement soundness
bound `ε` holds against `WithinNIZKPlainQueries`. -/
theorem not_fiatShamirNIZK_falseStatementSoundness_lt (d : ℕ → F.Desc)
    (y : ∀ n, F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
      (F.Carrier (d n) × F.Carrier (d n)))
    {n₀ : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hlt : ε n₀ 0 < (F.order (d n₀) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun A n => fiatShamirNIZKPokGame (F.equalPlaintextsProbFamily (n, d n)) (A n) (y n))
      (fun _ _ => PMF.pure false)
      (WithinNIZKPlainQueries
        (fun n => F.Carrier (d n) × (F.Carrier (d n) × F.Carrier (d n)) ×
          (F.Carrier (d n) × F.Carrier (d n)))
        (fun n => F.Carrier (d n) × F.Carrier (d n))
        (fun n => ZMod (F.order (d n)))
        (fun n => ZMod (F.order (d n))) y)
      ε := by
  intro hind
  rw [Game.indistinguishableWithin_pure_false_iff] at hind
  obtain ⟨hq, hsucc⟩ := F.le_succProbability_fiatShamirNIZKPokGame_zeroNIZKProver
    (n₀, d n₀) 0 (y n₀)
  exact hlt.not_ge
    (hsucc.trans (hind n₀ 0 (fun m => F.equalPlaintextsZeroNIZKProver (m, d m) 0) hq))

end PrimeOrderGroupFamily

end FiatShamirConcrete

/-! ### Section 3: Finite-control re-encryption + interactive proof under DDH -/

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Two-stage finite-control admissibility predicate for `WordEqualPlaintextsReencryptAdversary`,
bounding both `choose` and `guess` via `Encryption.StageControlProfile` (`#5285`). -/
abbrev WithinReencryptControl (n : ℕ) (B : Encryption.StageControlProfile)
    (A : WordEqualPlaintextsReencryptAdversary F) : Prop :=
  WithinControlProfile (encProd encUnary (encProd F.encDesc encBits))
      (encProd encWordElGamalCiphertext encBits) n B.choose (fun x => A.choose x.1 x.2) ∧
    WithinControlProfile (encProd encUnary (encWordEqualPlaintextsReencryptGuessInput F))
      encBool n B.guess (fun x => A.guess x.1 x.2)

/-- Self-contained finite-control lifting for `F.equalPlaintextsReencryptToDDH`: fixed reduction
overheads `(kGlue, sGlue, c, d)` independent of `A` and `n` lift every `WithinReencryptControl`
adversary to `WithinDDHControl F.toPrimeOrderGroupFamily` at
`Encryption.twoStageWrapperControlProfile kGlue sGlue c d B`. -/
theorem exists_withinDDHControl_equalPlaintextsReencryptToDDH :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (A : WordEqualPlaintextsReencryptAdversary F) (B : Encryption.StageControlProfile),
        F.WithinReencryptControl n B A →
        WithinDDHControl F.toPrimeOrderGroupFamily n
          (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.equalPlaintextsReencryptToDDH A) := by
  let prep₁ (x : F.DDHInput) : ℕ × F.Desc × List Bool :=
    (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic)
  let cond (xc : F.DDHInput × (WordElGamalCiphertext × List Bool)) : Bool :=
    F.isElem (xc.1.groupParameters, xc.2.1.v) && F.isElem (xc.1.groupParameters, xc.2.1.e)
  let glue (xc : F.DDHInput × (WordElGamalCiphertext × List Bool)) :
      ProbComp WordEqualPlaintextsProof :=
    let x := xc.1
    let choice := xc.2
    let ct₁ : WordElGamalCiphertext :=
      ⟨F.add (x.groupParameters, choice.1.v, F.encode x.groupParameters x.rightPublic),
        F.add (x.groupParameters, choice.1.e, F.encode x.groupParameters x.candidateShared)⟩
    reencryptSimProof F x.secParam x.groupParameters
      ⟨F.encode x.groupParameters x.leftPublic, choice.1, ct₁⟩
  let prep₂ (w : (F.DDHInput × (WordElGamalCiphertext × List Bool)) × WordEqualPlaintextsProof) :
      ℕ × WordEqualPlaintextsReencryptGuessInput F :=
    let x := w.1.1
    let choice := w.1.2
    let ct₁ : WordElGamalCiphertext :=
      ⟨F.add (x.groupParameters, choice.1.v, F.encode x.groupParameters x.rightPublic),
        F.add (x.groupParameters, choice.1.e, F.encode x.groupParameters x.candidateShared)⟩
    (x.secParam, ⟨choice.2, x.groupParameters, F.encode x.groupParameters x.leftPublic,
      choice.1, ct₁, w.2⟩)
  have hprep₁ : ComputableInPolyTime prep₁ F.encDDHInput
      (encProd encUnary (encProd F.encDesc encBits)) := by
    polytime
  have hcond : ComputableInPolyTime cond
      (encProd F.encDDHInput (encProd encWordElGamalCiphertext encBits)) encBool := by
    polytime
  have hglue : IsPPTOn
      (encProd F.encDDHInput (encProd encWordElGamalCiphertext encBits))
      encWordEqualPlaintextsProof glue := by
    have _ := F.computableInPolyTime_order
    realize_ppt [glue, reencryptSimProof]
  have hprep₂ : ComputableInPolyTime prep₂
      (encProd (encProd F.encDDHInput (encProd encWordElGamalCiphertext encBits))
        encWordEqualPlaintextsProof)
      (encProd encUnary (encWordEqualPlaintextsReencryptGuessInput F)) := by
    polytime
  have hpost : ComputableInPolyTime
      (fun u : ((F.DDHInput × (WordElGamalCiphertext × List Bool)) ×
        WordEqualPlaintextsProof) × Bool => u.2)
      (encProd (encProd (encProd F.encDDHInput (encProd encWordElGamalCiphertext encBits))
        encWordEqualPlaintextsProof) encBool) encBool := by
    polytime
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    Encryption.exists_twoStageMasked_controlTime (fallback := false) hprep₁ hcond hglue hprep₂ hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n A B ⟨hchoose, hguess⟩ => ?_⟩
  refine (hwrap n B (fun x => A.choose x.1 x.2) (fun x => A.guess x.1 x.2)
    hchoose hguess).congr fun x => ?_
  dsimp only [equalPlaintextsReencryptToDDH, prep₁, cond, glue, prep₂]
  simp only [ProbComp.eval_bind, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv :
      (F.isElem (x.groupParameters, choice.1.v) &&
        F.isElem (x.groupParameters, choice.1.e)) = true <;>
    simp [hv]

/-- **Self-contained finite-control re-encryption + honest-proof IND transfer under `DDH`**:
from `WithinDDHControl` advantage `εDDH` against `F.toPrimeOrderGroupFamily`, derives
`Game.IndistinguishableWithin` over `WithinReencryptControl F` between
`equalPlaintextsReencryptRealGame` and `equalPlaintextsReencryptSimGame` with bound
`εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) + 7 / 2 ^ n`. -/
theorem equalPlaintextsReencrypt_controlWithin_of_ddh {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (WithinDDHControl F.toPrimeOrderGroupFamily) εDDH) :
    ∃ kGlue sGlue c d : ℕ, Game.IndistinguishableWithin
      (F.equalPlaintextsReencryptRealGame setup)
      (F.equalPlaintextsReencryptSimGame setup)
      (WithinReencryptControl F)
      (fun n B =>
        εDDH n (Encryption.twoStageWrapperControlProfile kGlue sGlue c d B) + 7 / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, -, -, hctrl⟩ :=
    F.exists_withinDDHControl_equalPlaintextsReencryptToDDH
  refine ⟨kGlue, sGlue, c, d, fun n B A hA => ?_⟩
  exact (F.advantage_equalPlaintextsReencrypt_le_ddh setup A n).trans
    (add_le_add (hDDH n _ _ (hctrl n A B hA)) le_rfl)

/-- Recover asymptotic `DDH.equalPlaintextsReencrypt` security (`A.IsPPT → Negligible ...`) from any
finite-control `WithinReencryptControl` bound negligible on polynomially bounded
`StageControlProfile`s. -/
theorem ddh_equalPlaintextsReencrypt_of_controlWithin {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hsec : Game.IndistinguishableWithin
      (F.equalPlaintextsReencryptRealGame setup)
      (F.equalPlaintextsReencryptSimGame setup)
      (WithinReencryptControl F) ε)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    ∀ {A : WordEqualPlaintextsReencryptAdversary F}, A.IsPPT →
      Negligible fun n =>
        Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
          (F.equalPlaintextsReencryptSimGame setup A n) := by
  intro A ⟨hc, hg⟩
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hc
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hg
  exact negligible_of_le (hneg ⟨B₁, B₂⟩ hB₁ hB₂) fun n => hsec n ⟨B₁, B₂⟩ A ⟨hw₁ n, hw₂ n⟩

/-- Uniform strict-PPT distinguisher choosing canonical `(0, 0)` and testing whether `ct₁` encodes
`(0, 0)`. -/
@[expose] noncomputable def reencryptZeroTester : WordEqualPlaintextsReencryptAdversary F where
  choose _ x := pure (⟨F.encode x.1 0, F.encode x.1 0⟩, [])
  guess _ inp :=
    pure (decide (inp.ct₁.v = F.encode inp.desc 0) && decide (inp.ct₁.e = F.encode inp.desc 0))

/-- Finite-control admissibility witness for `reencryptZeroTester F` across all `n`. -/
theorem exists_withinReencryptControl_reencryptZeroTester :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      ∀ n, F.WithinReencryptControl n B (reencryptZeroTester F) := by
  have hc : IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (encProd encWordElGamalCiphertext encBits)
      (fun x => (reencryptZeroTester F).choose x.1 x.2) :=
    ComputableInPolyTime.isPPTOn (by fun_prop)
  have hg : IsPPTOn (encProd encUnary (encWordEqualPlaintextsReencryptGuessInput F)) encBool
      (fun x => (reencryptZeroTester F).guess x.1 x.2) :=
    ComputableInPolyTime.isPPTOn (by fun_prop)
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hc
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hg
  exact ⟨⟨B₁, B₂⟩, hB₁, hB₂, fun n => ⟨hw₁ n, hw₂ n⟩⟩

private theorem reencryptZeroTester_real_close (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β : ZMod (F.order d) =>
        PMF.pure (decide (β = 0))) ≤ 1 / 2 ^ n := by
  have heval :
      F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun β =>
        PMF.pure (decide ((β : ZMod (F.order d)) = 0)) := by
    simp only [equalPlaintextsReencryptRealGame, Game.withSetup_pure, reencryptZeroTester,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, F.isElem_encode, Bool.and_self,
      ↓reduceIte, F.add_encode, zero_add, (F.encode_injective d).eq_iff,
      smul_eq_zero, F.generator_ne_zero, or_false, ← Bool.decide_and, and_or_left, and_self,
      or_iff_left_of_imp And.left, PMF.bind_const]
  rw [heval]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun β => PMF.pure (decide (β = 0))

private theorem reencryptZeroTester_sim_close (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
          PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))) ≤ 2 / 2 ^ n := by
  have heval :
      F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
          PMF.pure
            (decide ((v₁ : ZMod (F.order d)) = 0) && decide ((e₁ : ZMod (F.order d)) = 0)) := by
    simp only [equalPlaintextsReencryptSimGame, Game.withSetup_pure, reencryptZeroTester,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, F.isElem_encode, Bool.and_self,
      ↓reduceIte, (F.encode_injective d).eq_iff, smul_eq_zero, F.generator_ne_zero, or_false,
      PMF.bind_const]
  rw [heval]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun v₁ e₁ =>
    PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))

/-- Concrete finite-parameter distinguishing lower bound for `reencryptZeroTester F` over any group
description `d`: `(F.order d)⁻¹ - (F.order d)⁻¹ ^ 2 ≤ advantage + 3 / 2 ^ n`. -/
theorem advantage_equalPlaintextsReencrypt_reencryptZeroTester_ge (d : F.Desc) (n : ℕ) :
    ((F.order d : ℝ≥0)⁻¹ - (F.order d : ℝ≥0)⁻¹ ^ 2) ≤
      Game.advantage
        (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
        (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n) +
        3 / 2 ^ n := by
  let q := F.order d
  let pReal := (PMF.uniformOfFintype (ZMod q)).bind fun β : ZMod q => PMF.pure (decide (β = 0))
  let pSim := (PMF.uniformOfFintype (ZMod q)).bind fun v₁ : ZMod q =>
    (PMF.uniformOfFintype (ZMod q)).bind fun e₁ : ZMod q =>
      PMF.pure (decide (v₁ = 0) && decide (e₁ = 0))
  have hreal : Game.advantage pReal
      (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n) ≤
      1 / 2 ^ n := by
    rw [Game.advantage_comm]
    exact F.reencryptZeroTester_real_close d n
  have htri :
      Game.advantage pReal pSim ≤
        Game.advantage
          (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
          (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n) +
          3 / 2 ^ n := by
    game_trans
      (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) (reencryptZeroTester F) n),
      (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) (reencryptZeroTester F) n)
      using [hreal, le_rfl, F.reencryptZeroTester_sim_close d n]
  have hp1 : Game.succProbability pReal = (q : ℝ≥0)⁻¹ := by
    have h := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
    simp only [ZMod.card, eq_comm] at h
    rw [Game.succProbability, ← h, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hp2 : Game.succProbability pSim = (q : ℝ≥0)⁻¹ ^ 2 := by
    have hp2_e : pSim true = ((q : ℝ≥0∞)⁻¹ ^ 2) := by
      simp [pSim, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply,
        ite_and, Finset.sum_ite_eq', sq]
    ennreal_to_nnreal [Game.succProbability] using hp2_e
  have hudiff : ((q : ℝ≥0)⁻¹ - (q : ℝ≥0)⁻¹ ^ 2) ≤ Game.advantage pReal pSim := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hp1, hp2]
    have hle : (q : ℝ≥0)⁻¹ ^ 2 ≤ (q : ℝ≥0)⁻¹ := by
      simpa [sq] using mul_le_of_le_one_right zero_le
        (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d).one_lt.le))
    rw [NNReal.coe_sub hle]
    exact le_abs_self _
  exact hudiff.trans htri

/-- Concrete finite-control refutation for `equalPlaintextsReencrypt`: at any step `n₀` with
group `d n₀` where `reencryptZeroTester F` satisfies `WithinReencryptControl F n₀ B₀`, any
bound strictly tighter than `(F.order (d n₀))⁻¹ - (F.order (d n₀))⁻¹ ^ 2 - 3 / 2 ^ n₀` fails. -/
theorem not_equalPlaintextsReencrypt_controlWithin_lt (d : ℕ → F.Desc)
    {n₀ : ℕ} {B₀ : Encryption.StageControlProfile}
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hw : F.WithinReencryptControl n₀ B₀ (reencryptZeroTester F))
    (hlt : ε n₀ B₀ + 3 / 2 ^ n₀ < (F.order (d n₀) : ℝ≥0)⁻¹ - (F.order (d n₀) : ℝ≥0)⁻¹ ^ 2) :
    ¬ Game.IndistinguishableWithin
      (F.equalPlaintextsReencryptRealGame fun n => PMF.pure (d n))
      (F.equalPlaintextsReencryptSimGame fun n => PMF.pure (d n))
      (WithinReencryptControl F) ε := by
  intro hind
  have hadv := hind n₀ B₀ (reencryptZeroTester F) hw
  have hge := F.advantage_equalPlaintextsReencrypt_reencryptZeroTester_ge (d n₀) n₀
  exact hlt.not_ge (hge.trans (add_le_add hadv le_rfl))

/-- Unconditional fixed-group asymptotic refutation: over any fixed prime-order group `d`, no
protocol security theorem holds for re-encryption + honest `equalPlaintexts` proofs because
`reencryptZeroTester F` achieves advantage `(F.order d)⁻¹ - (F.order d)⁻¹ ^ 2 - 3 / 2 ^ n`. -/
theorem not_equalPlaintextsReencrypt_const (d : F.Desc) :
    ¬ ∀ A : WordEqualPlaintextsReencryptAdversary F, A.IsPPT →
      Negligible fun n =>
        Game.advantage (F.equalPlaintextsReencryptRealGame (fun _ => PMF.pure d) A n)
          (F.equalPlaintextsReencryptSimGame (fun _ => PMF.pure d) A n) := by
  intro hall
  have hneg := hall (reencryptZeroTester F)
    ⟨ComputableInPolyTime.isPPTOn (by fun_prop), ComputableInPolyTime.isPPTOn (by fun_prop)⟩
  have hconst := negligible_of_le (hneg.add (negligible_const_div_two_pow 3))
    (F.advantage_equalPlaintextsReencrypt_reencryptZeroTester_ge d)
  refine not_negligible_const ?_ hconst
  have hq : (2 : ℝ) ≤ F.order d := by exact_mod_cast (F.prime_order d).two_le
  intro hzero
  have hr : (F.order d : ℝ)⁻¹ - (F.order d : ℝ)⁻¹ ^ 2 ≤ 0 := by
    have hle : (F.order d : ℝ≥0)⁻¹ ≤ (F.order d : ℝ≥0)⁻¹ ^ 2 := tsub_eq_zero_iff_le.mp hzero
    have hler : (F.order d : ℝ)⁻¹ ≤ (F.order d : ℝ)⁻¹ ^ 2 := by
      simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using
        NNReal.coe_le_coe.mpr hle
    linarith
  field_simp at hr
  nlinarith

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
