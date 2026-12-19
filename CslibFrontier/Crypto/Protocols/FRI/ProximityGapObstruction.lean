/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.FoldingScheme
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.RoundByRound
public import CslibFrontier.Crypto.Protocols.ZK.Folding
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.CritesStewart

import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.FinsetCard
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# FRI and Folding-Scheme Soundness Obstructions from Crites–Stewart Proximity Gaps

Bridges the Crites–Stewart proximity-gap disproofs and correlated-agreement-to-list-decoding
reduction (`CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.CritesStewart`,
[CritesStewart2026]) directly onto two canonical protocol interfaces in `CslibFrontier`:

1. **Proximity-relaxed Reed–Solomon linear folding (`ZK.FoldingScheme`):** Instantiates
   `Cslib.Crypto.Protocols.ZK.FoldingScheme` at Hamming proximity radius `e`
   (`rsProximityFoldingScheme α k e`, generalizing exact-membership `rsLinearFoldingScheme α k`
   at `e = 0`).
   * `rsProximityCheatingProver_succProbability`: computes the exact `Game.succProbability` of the
     optimal deterministic cheating prover on any `(U₁, U₂)` as `|lineBadSet| / |F|` in `ℝ≥0`.
   * `rsProximityFoldingScheme_soundness_implies_listDecodable`: proves that `FoldingSoundness ε`
     for `rsProximityFoldingScheme α k e` with `ε ≤ E / |F|` and `E * k < |F| - |ι|` implies
     classical combinatorial `Cslib.Code.IsListDecodable` for `reedSolomon α (k + 1)`.
   * `rsProximityFoldingScheme_errorProbOne_break`: over any quadratic finite field `F` of size
     `q ^ 2` (`q = p ^ a ≥ 3`), at `k = 2` and `e = q ^ 2 - (q + 1)` (strictly past the Johnson
     bound and strictly below capacity), `frobPowerDir q 1` is unsatisfiable yet the cheating
     prover achieves `Game.succProbability = 1`, refuting `FoldingSoundness ε` for every `ε < 1`
     and `FoldingKSpecialSoundness m extract` for every `m ≤ q ^ 2`.

2. **Smooth FRI round-by-round weighted curve-gap contracts
   (`CslibFrontier/Crypto/Protocols/FRI/Soundness/RoundByRound.lean`):**
   Contrasts with `CslibFrontier/Crypto/Protocols/FRI/JohnsonSoundness.lean` (which unconditionally
   satisfies `WeightedCurveGapPerRound` up to `1 - √ρ`) by showing that extending binary smooth
   FRI's round-by-round curve-gap contract past the Johnson bound implies classical list
   decodability of the next-round Reed–Solomon code
   (`friSmooth_weightedCurveGap_implies_listDecodable`) and that any list-decoding counterexample
   imposes an explicit lower bound on `WeightedCurveEscapePerRound`
   (`friSmooth_weightedCurveEscape_lower_bound_of_listCounterexample`).

## Main definitions

* `Cslib.Crypto.Protocols.FRI.rsProximityFoldingScheme`: proximity-relaxed Reed–Solomon linear
  folding scheme as a `ZK.FoldingScheme`.
* `Cslib.Crypto.Protocols.FRI.rsProximityCheatingProver`: canonical deterministic cheating prover
  against `rsProximityFoldingScheme`.

## Main results

* `Cslib.Crypto.Protocols.FRI.rsProximityFoldingScheme_zero_rel_iff`,
  `Cslib.Crypto.Protocols.FRI.rsProximityFoldingScheme_exists_rel_iff`: exact compatibility with
  `rsLinearFoldingScheme` at `e = 0` and canonical `reedSolomon` Hamming balls.
* `Cslib.Crypto.Protocols.FRI.rsProximityCheatingProver_succProbability`: exact success probability
  `|lineBadSet| / |F|` in `ZK.FoldingScheme.soundnessGame`.
* `Cslib.Crypto.Protocols.FRI.rsProximityFoldingScheme_soundness_implies_listDecodable`:
  folding soundness with small error implies classical list decoding of `reedSolomon α (k + 1)`.
* `Cslib.Crypto.Protocols.FRI.rsProximityFoldingScheme_errorProbOne_break`: exact error-1 break
  of `FoldingSoundness` and `FoldingKSpecialSoundness` past the Johnson bound.
* `Cslib.Crypto.Protocols.FRI.friSmooth_weightedCurveGap_implies_listDecodable`,
  `Cslib.Crypto.Protocols.FRI.friSmooth_weightedCurveEscape_lower_bound_of_listCounterexample`:
  smooth FRI round-by-round weighted curve-gap and escape bridges to classical list decoding.

## References

* [E. Crites, A. Stewart, *On Reed–Solomon Proximity Gaps Conjectures*][CritesStewart2026]
  (CRYPTO 2026 / ePrint 2025/2046; abstract and secondary citations verified, full PDF gated).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators NNReal ENNReal
open Finset Polynomial Cslib.Code Cslib.Code.Capacity Cslib.Crypto Cslib.Crypto.Protocols
  Cslib.Probability

/-! ### Part 1: Proximity-Relaxed Reed–Solomon Linear Folding (`ZK.FoldingScheme`) -/

section ProximityFolding

variable {F ι : Type*} [Field F]

/-- Proximity-relaxed two-to-one Reed–Solomon random linear combination folding scheme at Hamming
radius `e`: instances are words `U : ι → F`, witnesses are degree-`< k` polynomials within Hamming
distance `e` of `U` on `α`, and folding forms `U₁ + r • U₂`. -/
noncomputable def rsProximityFoldingScheme [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) : ZK.FoldingScheme (ι → F) F[X] Unit F Unit where
  Rel U p := p.degree < k ∧ hammingDist U (fun i => p.eval (α i)) ≤ e
  proverMsg _ _ _ _ _ := ()
  foldInstance U₁ U₂ _ r := U₁ + r • U₂
  foldWitness _ _ p₁ p₂ _ r := p₁ + C r * p₂
  foldVerify U₁ U₂ _ r U := U = U₁ + r • U₂

/-- Defining equation for `(rsProximityFoldingScheme α k e).Rel`. -/
@[simp, scoped grind =]
theorem rsProximityFoldingScheme_rel [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) (U : ι → F) (p : F[X]) :
    (rsProximityFoldingScheme α k e).Rel U p ↔
      p.degree < k ∧ hammingDist U (fun i => p.eval (α i)) ≤ e := Iff.rfl

/-- Defining equation for `(rsProximityFoldingScheme α k e).foldInstance`. -/
@[simp, scoped grind =]
theorem rsProximityFoldingScheme_foldInstance [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) (U₁ U₂ : ι → F) (msg : Unit) (r : F) :
    (rsProximityFoldingScheme α k e).foldInstance U₁ U₂ msg r = U₁ + r • U₂ := rfl

/-- Defining equation for `(rsProximityFoldingScheme α k e).foldWitness`. -/
@[simp, scoped grind =]
theorem rsProximityFoldingScheme_foldWitness [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) (U₁ U₂ : ι → F) (p₁ p₂ : F[X]) (rand : Unit) (r : F) :
    (rsProximityFoldingScheme α k e).foldWitness U₁ U₂ p₁ p₂ rand r = p₁ + C r * p₂ := rfl

/-- Defining equation for `(rsProximityFoldingScheme α k e).foldVerify`. -/
@[simp, scoped grind =]
theorem rsProximityFoldingScheme_foldVerify [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) (U₁ U₂ : ι → F) (msg : Unit) (r : F) (U : ι → F) :
    (rsProximityFoldingScheme α k e).foldVerify U₁ U₂ msg r U ↔ U = U₁ + r • U₂ := Iff.rfl

/-- At radius `e = 0`, `rsProximityFoldingScheme` coincides with exact-membership
`rsLinearFoldingScheme`. -/
theorem rsProximityFoldingScheme_zero_rel_iff [Fintype ι] [DecidableEq F]
    (α : ι → F) (k : ℕ) (U : ι → F) (p : F[X]) :
    (rsProximityFoldingScheme α k 0).Rel U p ↔ (rsLinearFoldingScheme α k).Rel U p := by
  simp only [rsProximityFoldingScheme_rel, rsLinearFoldingScheme, Nat.le_zero,
    hammingDist_eq_zero, funext_iff]
  exact and_congr_right fun _ => forall_congr' fun _ => eq_comm

/-- Witness existence for `rsProximityFoldingScheme α k e` coincides with Hamming proximity `≤ e`
to canonical `Cslib.Code.reedSolomon α k`. -/
theorem rsProximityFoldingScheme_exists_rel_iff [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) (U : ι → F) :
    (∃ p : F[X], (rsProximityFoldingScheme α k e).Rel U p) ↔
      ∃ c ∈ reedSolomon α k, hammingDist U c ≤ e := by
  constructor
  · rintro ⟨p, hdeg, hdist⟩
    exact ⟨fun i => p.eval (α i), eval_mem_reedSolomon α hdeg, hdist⟩
  · rintro ⟨c, hc, hdist⟩
    obtain ⟨p, hdeg, rfl⟩ := mem_reedSolomon.1 hc
    exact ⟨p, hdeg, hdist⟩

/-- Optimal deterministic cheating prover against `rsProximityFoldingScheme α k e`: outputs the
honestly folded instance `U₁ + r • U₂` paired with a nearby degree-`< k` witness whenever one
exists. -/
noncomputable def rsProximityCheatingProver [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) : ZK.FoldingCheatingProver (ι → F) Unit F F[X] where
  State := PUnit
  commit _ _ := PMF.pure ⟨(), PUnit.unit⟩
  respond U₁ U₂ _ r :=
    open scoped Classical in
    PMF.pure ⟨U₁ + r • U₂,
      if h : ∃ p : F[X], (rsProximityFoldingScheme α k e).Rel (U₁ + r • U₂) p then
        Classical.choose h
      else 0⟩

/-- Exact success probability of `rsProximityCheatingProver` in `ZK.FoldingScheme.soundnessGame`:
equals `|lineBadSet (reedSolomon α k) e U₁ U₂| / |F|` in `ℝ≥0`. -/
theorem rsProximityCheatingProver_succProbability [Fintype F] [Fintype ι] [DecidableEq F]
    (α : ι → F) (k e : ℕ) (U₁ U₂ : ι → F) :
    Game.succProbability
      ((rsProximityFoldingScheme α k e).soundnessGame
        (rsProximityCheatingProver α k e) U₁ U₂) =
      ((lineBadSet (reedSolomon α k : Set (ι → F)) e U₁ U₂).card : ℝ≥0) /
        (Fintype.card F : ℝ≥0) := by
  classical
  have hterm : ∀ r : F,
      (((rsProximityCheatingProver α k e).respond U₁ U₂ PUnit.unit r).map fun out =>
        decide ((rsProximityFoldingScheme α k e).foldVerify U₁ U₂ () r out.inst ∧
          (rsProximityFoldingScheme α k e).Rel out.inst out.wit)) true =
      if r ∈ lineBadSet (reedSolomon α k : Set (ι → F)) e U₁ U₂ then 1 else 0 := by
    intro r
    have hmem_iff :
        (∃ p : F[X], (rsProximityFoldingScheme α k e).Rel (U₁ + r • U₂) p) ↔
          r ∈ lineBadSet (reedSolomon α k : Set (ι → F)) e U₁ U₂ := by
      rw [rsProximityFoldingScheme_exists_rel_iff, mem_lineBadSet]; rfl
    dsimp only [rsProximityCheatingProver]
    rw [PMF.map, PMF.pure_bind]
    simp only [Function.comp_apply, PMF.pure_apply, rsProximityFoldingScheme_foldVerify, true_and]
    by_cases hr : r ∈ lineBadSet (reedSolomon α k : Set (ι → F)) e U₁ U₂
    · have hex : ∃ p : F[X], (rsProximityFoldingScheme α k e).Rel (U₁ + r • U₂) p := hmem_iff.2 hr
      have hspec := Classical.choose_spec hex
      simp only [hr, ↓reduceIte, hex, ↓reduceDIte, hspec, decide_true]
    · have hnex : ¬∃ p : F[X], (rsProximityFoldingScheme α k e).Rel (U₁ + r • U₂) p :=
        fun h => hr (hmem_iff.1 h)
      have hnot0 : ¬(rsProximityFoldingScheme α k e).Rel (U₁ + r • U₂) 0 := fun h0 => hnex ⟨0, h0⟩
      simp only [hr, ↓reduceIte, hnex, ↓reduceDIte, hnot0, decide_false, Bool.true_eq_false]
  have henn : ((rsProximityFoldingScheme α k e).soundnessGame
      (rsProximityCheatingProver α k e) U₁ U₂) true =
      ((lineBadSet (reedSolomon α k : Set (ι → F)) e U₁ U₂).card : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) := by
    rw [ZK.FoldingScheme.soundnessGame,
      show (rsProximityCheatingProver α k e).commit U₁ U₂ = PMF.pure ⟨(), PUnit.unit⟩ from rfl,
      PMF.pure_bind, PMF.bind_apply, tsum_fintype]
    simp_rw [hterm, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [Game.succProbability, henn, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_natCast]

/-- **Crites–Stewart Reduction on `ZK.FoldingScheme` ([CritesStewart2026]):** If proximity-relaxed
Reed–Solomon folding `rsProximityFoldingScheme α k e` satisfies `FoldingSoundness ε` with error
`ε ≤ E / |F|` where `E * k < |F| - |ι|` (`k + e < |ι| < |F|`), then `reedSolomon α (k + 1)` is
combinatorially `((e / |ι|), E * (|F| - |ι| - k) / (|F| - |ι| - E * k))`-list-decodable. -/
theorem rsProximityFoldingScheme_soundness_implies_listDecodable
    [Fintype F] [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {k e E : ℕ} {ε : ℝ≥0}
    (hnQ : Fintype.card ι < Fintype.card F) (hke : k + e < Fintype.card ι)
    (hEk : E * k < Fintype.card F - Fintype.card ι)
    (hε : ε ≤ (E : ℝ≥0) / (Fintype.card F : ℝ≥0))
    (hsound : (rsProximityFoldingScheme α k e).FoldingSoundness ε) :
    IsListDecodable (reedSolomon α (k + 1) : Set (ι → F))
      ((e : ℝ) / (Fintype.card ι : ℝ))
      (E * (Fintype.card F - Fintype.card ι - k) / (Fintype.card F - Fintype.card ι - E * k)) := by
  refine critesStewart_listDecodable_of_quotientLine_bound hα hnQ hke hEk fun w β hβ_ne => ?_
  have hunsat : ¬∃ p : F[X], (rsProximityFoldingScheme α k e).Rel (quotientLineDir α β) p := by
    rintro ⟨p, hdeg, hdist⟩
    have hge := quotientLineDir_hammingDist_ge hα hβ_ne (eval_mem_reedSolomon α hdeg)
    omega
  have hprob_le : ((lineBadSet (reedSolomon α k : Set (ι → F)) e
      (quotientLineBase α β w) (quotientLineDir α β)).card : ℝ≥0) / (Fintype.card F : ℝ≥0) ≤
      (E : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
    rw [← rsProximityCheatingProver_succProbability]
    exact (hsound (rsProximityCheatingProver α k e) (quotientLineBase α β w)
      (quotientLineDir α β) (Or.inr hunsat)).trans hε
  have hQpos : (0 : ℝ≥0) < (Fintype.card F : ℝ≥0) := Nat.cast_pos.2 (by omega)
  exact Nat.cast_le.1 ((div_le_div_iff_of_pos_right hQpos).1 hprob_le)

/-- **Exact Error-Probability-1 Break of Proximity-Relaxed RS Linear Folding past Johnson:**
Over any quadratic finite field `F` (`|F| = q ^ 2`, `q = p ^ a ≥ 3`), at `k = 2` and
`e = q ^ 2 - (q + 1)` (strictly past the Johnson bound `(q + 1) ^ 2 < 2 * q ^ 2` and strictly below
capacity `2 < q + 1`), the instance `u₁ = frobPowerDir q 1` (`x ↦ x ^ q`) is unsatisfiable for
`rsProximityFoldingScheme id 2 e`, yet `rsProximityCheatingProver` wins `soundnessGame` on
`(frobPowerBase q 1, frobPowerDir q 1)` with exact probability `1`, refuting `FoldingSoundness ε`
for every `ε < 1` and `FoldingKSpecialSoundness m extract` for every `m ≤ q ^ 2`. -/
theorem rsProximityFoldingScheme_errorProbOne_break [Fintype F] [DecidableEq F]
    {p a : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = (p ^ a) ^ 2) (hq3 : 3 ≤ p ^ a) :
    let q := p ^ a
    let e := q ^ 2 - (q + 1)
    let S := rsProximityFoldingScheme (id : F → F) 2 e
    (q + 1) ^ 2 < 2 * q ^ 2 ∧
    ¬(∃ p : F[X], S.Rel (frobPowerDir q 1) p) ∧
    Game.succProbability
      (S.soundnessGame (rsProximityCheatingProver (id : F → F) 2 e)
        (frobPowerBase q 1) (frobPowerDir q 1)) = 1 ∧
    (∀ ε : ℝ≥0, ε < 1 → ¬S.FoldingSoundness ε) ∧
    (∀ (m : ℕ) (extract : _), m ≤ q ^ 2 → ¬S.FoldingKSpecialSoundness m extract) := by
  intro q e S
  have hcard_q : Fintype.card F = q ^ 2 := hcard
  have hq_sq : q + 1 ≤ q ^ 2 := by have : 3 ≤ q := hq3; nlinarith
  obtain ⟨hJ, _, _, hline_univ, _, _⟩ :=
    critesStewart_errorProbOne_affineLine (F := F) (p := p) (a := a) (r := 1)
      hcard le_rfl (by omega) hq3
  have hunsat : ¬∃ p : F[X], S.Rel (frobPowerDir q 1) p := by
    rintro ⟨g, hg_deg, hg_dist⟩
    let H : F[X] := X ^ q - g
    have hg_nat : g.natDegree < q := by
      by_cases hg0 : g = 0
      · rw [hg0, Polynomial.natDegree_zero]; omega
      · have : g.natDegree < 2 := (Polynomial.natDegree_lt_iff_degree_lt hg0).2 hg_deg
        omega
    have hH_deg : H.natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow q
      · rw [Polynomial.natDegree_X_pow]; exact hg_nat
    have hH_ne : H ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hH_deg; omega
    have hsub : (univ.filter fun x : F => frobPowerDir q 1 x = g.eval x) ⊆
        univ.filter fun x : F => H.eval x = 0 := fun x hx =>
      mem_filter.2 ⟨mem_univ _, by
        have heq := (mem_filter.1 hx).2
        simp only [H, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        simpa [frobPowerDir_apply] using heq⟩
    have hagree_le : (univ.filter fun x : F => frobPowerDir q 1 x = g.eval x).card ≤ q :=
      (Finset.card_le_card hsub).trans
        ((card_filter_eval_eq_zero_le Function.injective_id hH_ne).trans (le_of_eq hH_deg))
    have htot := card_filter_eq_add_hammingDist (frobPowerDir (F := F) q 1) (fun x => g.eval x)
    rw [hcard_q] at htot
    change hammingDist (frobPowerDir (F := F) q 1) (fun x => g.eval x) ≤ q ^ 2 - (q + 1) at hg_dist
    omega
  have hprob1 : Game.succProbability
      (S.soundnessGame (rsProximityCheatingProver (id : F → F) 2 e)
        (frobPowerBase q 1) (frobPowerDir q 1)) = 1 := by
    rw [rsProximityCheatingProver_succProbability, hline_univ, Finset.card_univ,
      div_self (Nat.cast_ne_zero.2 (by rw [hcard_q]; positivity))]
  have hnot_sound : ∀ ε : ℝ≥0, ε < 1 → ¬S.FoldingSoundness ε := fun ε hε hsound => by
    have hle := hsound (rsProximityCheatingProver (id : F → F) 2 e)
      (frobPowerBase q 1) (frobPowerDir q 1) (Or.inr hunsat)
    rw [hprob1] at hle
    exact not_lt_of_ge hle hε
  refine ⟨hJ, hunsat, hprob1, hnot_sound, fun m extract hm hss => ?_⟩
  have hsound := ZK.FoldingScheme.kSpecialSoundness_implies_soundness hss
  have hlt1 : (((m - 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0)) < 1 := by
    rw [div_lt_one (Nat.cast_pos.2 (by rw [hcard_q]; positivity))]
    exact Nat.cast_lt.2 (by rw [hcard_q]; omega)
  exact hnot_sound _ hlt1 hsound

end ProximityFolding

/-! ### Part 2: Smooth FRI Weighted Curve-Gap & Escape Contracts (`FRI/Soundness/RoundByRound`) -/

section SmoothFRIBridge

variable {F : Type} [Field F]

/-- Shared helper for binary smooth FRI rounds (`arity = 2`): evaluates the degree-1 curve
combination of `fun r => if r.val = 0 then u₀ else u₁` as `u₀ + z • u₁`. -/
private theorem binaryPair_curve_eval {n a : ℕ} (ha : a = 2) (u₀ u₁ : Fin n → F) (z : F) :
    (∑ r : Fin a, z ^ r.val • (if r.val = 0 then u₀ else u₁)) = fun j => u₀ j + z * u₁ j := by
  ext j
  rw [Finset.sum_apply, ← Equiv.sum_comp (finCongr ha.symm), Fin.sum_univ_two]
  simp

/-- Shared helper for binary smooth FRI rounds: constant fiber weight `M = 2 ^ cumLog (i + 1)`
sums to `2 ^ d`. -/
private theorem friSmooth_constWeight_sum_le (params : FRISmoothParams F) (i : Fin params.m) :
    ∑ _j : Fin (params.domainSize (i.val + 1)), 2 ^ params.cumLog (i.val + 1) ≤ 2 ^ params.d := by
  have hcum_le : params.cumLog (i.val + 1) ≤ params.d :=
    (params.cumLog_le_totalLog (Nat.succ_le_of_lt i.isLt)).trans params.htotal
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  dsimp only [FRISmoothParams.domainSize]
  rw [← pow_add, Nat.sub_add_cancel hcum_le]

private theorem friSmooth_next_eval_injective
    (params : FRISmoothParams F) (i : Fin params.m) :
    Function.Injective (params.eval (i.val + 1)) :=
  cosetEval_injective params.hg params.hω
    ((params.cumLog_le_totalLog (Nat.succ_le_of_lt i.isLt)).trans params.htotal)

private theorem friSmooth_next_domainSize_lt_card [Fintype F]
    (params : FRISmoothParams F) (i : Fin params.m) :
    params.domainSize (i.val + 1) < Fintype.card F := by
  classical
  have hcum_le : params.cumLog (i.val + 1) ≤ params.d :=
    (params.cumLog_le_totalLog (Nat.succ_le_of_lt i.isLt)).trans params.htotal
  have hinj := friSmooth_next_eval_injective params i
  have hsub : (univ.image (params.eval (i.val + 1))) ⊆ (univ : Finset F).erase 0 := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    exact mem_erase.2 ⟨cosetEval_ne_zero params.hg params.hω hcum_le j, mem_univ _⟩
  dsimp only [FRISmoothParams.domainSize]
  finset_card

/-- Shared binary-round constant-weight bridge from `WeightedCurveEscapePerRound` to an `ℝ≥0∞`
cardinality bound on `lineBadSet`. -/
private theorem friSmooth_card_lineBadSet_le_of_weightedCurveEscape [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) (i : Fin params.m) (hbin : params.stepLog i = 1)
    {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ params.domainSize (i.val + 1))
    {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.cumLog (i.val + 1) * a - 1) ε_commit)
    (u₀ u₁ : Fin (params.domainSize (i.val + 1)) → F)
    (hca : IsCorrelatedAgreeLe
      (params.rsCode (i.val + 1) : Set (Fin (params.domainSize (i.val + 1)) → F))
      u₀ u₁ (a - 1)) :
    ((lineBadSet (params.rsCode (i.val + 1) : Set (Fin (params.domainSize (i.val + 1)) → F))
        (params.domainSize (i.val + 1) - a) u₀ u₁).card : ℝ≥0∞) ≤
      ε_commit i * (Fintype.card F : ℝ≥0∞) := by
  classical
  let M := 2 ^ params.cumLog (i.val + 1)
  let n₁ := params.domainSize (i.val + 1)
  have hM_pos : 0 < M := pow_pos (by norm_num) _
  have harity : params.arity i = 2 := by simp [FRISmoothParams.arity, hbin]
  let uPair : Fin (params.arity i) → Fin n₁ → F := fun r => if r.val = 0 then u₀ else u₁
  have hno_corr : ∀ v : Fin (params.arity i) → Fin n₁ → F,
      (∀ r, v r ∈ params.rsCode (i.val + 1)) →
      (∑ _j ∈ univ.filter (fun j => ∀ r : Fin (params.arity i), uPair r j = v r j), M) ≤
        M * a - 1 := by
    intro v hv
    rw [Finset.sum_const, smul_eq_mul]
    set T := univ.filter (fun j : Fin n₁ => ∀ r : Fin (params.arity i), uPair r j = v r j)
    have hT_le : T.card ≤ a - 1 :=
      hca T (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (hv _) (hv _) fun j hj => by
        have hall := (mem_filter.1 hj).2
        have h0 := hall ⟨0, by omega⟩
        have h1 := hall ⟨1, by omega⟩
        simp only [uPair, ↓reduceIte, Nat.one_ne_zero] at h0 h1
        exact ⟨h0, h1⟩
    have h1 : M * (T.card + 1) ≤ M * a := Nat.mul_le_mul_left M (by omega)
    rw [mul_add, mul_one, mul_comm M T.card] at h1
    omega
  have hmeas := hesc i (fun _ => M) (fun _ => le_rfl)
    (friSmooth_constWeight_sum_le params i) uPair hno_corr
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype] at hmeas
  have hsub : lineBadSet (params.rsCode (i.val + 1) : Set (Fin n₁ → F)) (n₁ - a) u₀ u₁ ⊆
      univ.filter (fun z : F => ∃ v ∈ params.rsCode (i.val + 1),
        M * a - 1 < ∑ _j ∈ univ.filter
          (fun j => (∑ r : Fin (params.arity i), z ^ r.val • uPair r) j = v j), M) := by
    intro z hz
    obtain ⟨v, hv, hdist⟩ := mem_lineBadSet.1 hz
    refine mem_filter.2 ⟨mem_univ _, v, hv, ?_⟩
    rw [binaryPair_curve_eval harity u₀ u₁ z]
    dsimp only
    rw [Finset.sum_const, smul_eq_mul]
    have htot := card_filter_eq_add_hammingDist (fun j => u₀ j + z * u₁ j) v
    rw [Fintype.card_fin] at htot
    have hge : a ≤ (univ.filter fun j : Fin n₁ => u₀ j + z * u₁ j = v j).card := by
      dsimp only [n₁, FRISmoothParams.domainSize] at htot han hdist ⊢; omega
    have hmul : a * M ≤ (univ.filter fun j : Fin n₁ => u₀ j + z * u₁ j = v j).card * M :=
      Nat.mul_le_mul_right M hge
    rw [mul_comm a M] at hmul
    have hpos : 0 < M * a := Nat.mul_pos hM_pos ha1
    omega
  have hQne : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 :
      ((lineBadSet (params.rsCode (i.val + 1) : Set (Fin n₁ → F)) (n₁ - a) u₀ u₁).card : ℝ≥0∞) *
        (Fintype.card F : ℝ≥0∞)⁻¹ ≤ ε_commit i :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsub)) zero_le).trans hmeas
  calc ((lineBadSet (params.rsCode (i.val + 1) : Set (Fin n₁ → F)) (n₁ - a) u₀ u₁).card : ℝ≥0∞)
      = ((lineBadSet (params.rsCode (i.val + 1) : Set (Fin n₁ → F)) (n₁ - a) u₀ u₁).card : ℝ≥0∞) *
          (Fintype.card F : ℝ≥0∞)⁻¹ * (Fintype.card F : ℝ≥0∞) := by
        rw [mul_assoc, ENNReal.inv_mul_cancel hQne (ENNReal.natCast_ne_top _), mul_one]
    _ ≤ ε_commit i * (Fintype.card F : ℝ≥0∞) := mul_le_mul_of_nonneg_right h1 zero_le

/-- Auxiliary binary-round weighted curve-gap specialization: at a binary smooth FRI folding round
(`params.stepLog i = 1`), constant fiber weight `M = 2 ^ params.cumLog (i + 1)` turns
`WeightedCurveGapPerRound params (M * a - 1) B_commit` into unweighted line correlated agreement
`HasLineCorrelatedAgreement (params.rsCode (i + 1)) (n₁ - a) (B_commit i)`. -/
private theorem hasLineCorrelatedAgreement_of_friSmooth_weightedCurveGap [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) (i : Fin params.m) (hbin : params.stepLog i = 1)
    {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ params.domainSize (i.val + 1))
    {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params (2 ^ params.cumLog (i.val + 1) * a - 1) B_commit) :
    HasLineCorrelatedAgreement
      (params.rsCode (i.val + 1) : Set (Fin (params.domainSize (i.val + 1)) → F))
      (params.domainSize (i.val + 1) - a) (B_commit i) := by
  intro u₀ u₁ hgt
  by_contra hno
  have hca : IsCorrelatedAgreeLe
      (params.rsCode (i.val + 1) : Set (Fin (params.domainSize (i.val + 1)) → F))
      u₀ u₁ (a - 1) := fun T v₀ v₁ hv₀ hv₁ hT => by
    by_contra hge
    exact hno ⟨T, v₀, v₁, hv₀, hv₁, by rw [Fintype.card_fin]; omega, hT⟩
  have hle := friSmooth_card_lineBadSet_le_of_weightedCurveEscape params i hbin ha1 han
    (weightedCurveEscapePerRound_of_gapPerRound params hgap) u₀ u₁ hca
  have hQne : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [ENNReal.div_mul_cancel hQne (ENNReal.natCast_ne_top _)] at hle
  have hnat : (lineBadSet
      (params.rsCode (i.val + 1) : Set (Fin (params.domainSize (i.val + 1)) → F))
      (params.domainSize (i.val + 1) - a) u₀ u₁).card ≤ B_commit i := Nat.cast_le.1 hle
  omega

/-- **Crites–Stewart Reduction on Smooth FRI Round-by-Round Soundness ([CritesStewart2026]):**
If a smooth FRI instance `params` satisfies
`WeightedCurveGapPerRound params (2 ^ cumLog (i + 1) * a - 1) B_commit` at a binary folding round
`i` (`params.stepLog i = 1`) with `B_commit i * dim (i + 1) < |F| - domainSize (i + 1)`, then the
round-`(i + 1)` Reed–Solomon code `reedSolomon (params.eval (i + 1)) (params.dim (i + 1) + 1)` must
be classically list-decodable at radius `(domainSize (i + 1) - a) / domainSize (i + 1)`. -/
theorem friSmooth_weightedCurveGap_implies_listDecodable [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) (i : Fin params.m) (hbin : params.stepLog i = 1)
    {a : ℕ} (hka : params.dim (i.val + 1) < a) (han : a ≤ params.domainSize (i.val + 1))
    {B_commit : Fin params.m → ℕ}
    (hBk : B_commit i * params.dim (i.val + 1) <
      Fintype.card F - params.domainSize (i.val + 1))
    (hgap : WeightedCurveGapPerRound params (2 ^ params.cumLog (i.val + 1) * a - 1) B_commit) :
    IsListDecodable
      (reedSolomon (params.eval (i.val + 1)) (params.dim (i.val + 1) + 1) :
        Set (Fin (params.domainSize (i.val + 1)) → F))
      (((params.domainSize (i.val + 1) - a : ℕ) : ℝ) / (params.domainSize (i.val + 1) : ℝ))
      (B_commit i * (Fintype.card F - params.domainSize (i.val + 1) - params.dim (i.val + 1)) /
        (Fintype.card F - params.domainSize (i.val + 1) -
          B_commit i * params.dim (i.val + 1))) := by
  have hca := hasLineCorrelatedAgreement_of_friSmooth_weightedCurveGap params i hbin
    (by omega) han hgap
  have hld := critesStewart_correlatedAgreement_implies_listDecodable
    (friSmooth_next_eval_injective params i)
    (by simpa only [Fintype.card_fin] using friSmooth_next_domainSize_lt_card params i)
    (by simp only [Fintype.card_fin]; dsimp only [FRISmoothParams.domainSize] at han ⊢; omega)
    (by simpa only [Fintype.card_fin] using hBk) hca
  simpa only [Fintype.card_fin] using hld

/-- **Direct Escape-Probability Lower Bound on Smooth FRI (`WeightedCurveEscapePerRound`):**
Any finite list `L` of codewords in `reedSolomon (params.eval (i + 1)) (params.dim (i + 1) + 1)`
within Hamming distance `domainSize (i + 1) - a` of a received word `u` enforces a lower bound on
the binary-round escape probability `ε_commit i` in `ℝ≥0∞`. -/
theorem friSmooth_weightedCurveEscape_lower_bound_of_listCounterexample [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) (i : Fin params.m) (hbin : params.stepLog i = 1)
    {a : ℕ} (hka : params.dim (i.val + 1) < a) (han : a ≤ params.domainSize (i.val + 1))
    {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.cumLog (i.val + 1) * a - 1) ε_commit)
    (u : Fin (params.domainSize (i.val + 1)) → F)
    (L : Finset (Fin (params.domainSize (i.val + 1)) → F))
    (hL_mem : ∀ c ∈ L,
      c ∈ reedSolomon (params.eval (i.val + 1)) (params.dim (i.val + 1) + 1) ∧
      hammingDist u c ≤ params.domainSize (i.val + 1) - a) :
    let n₁ := params.domainSize (i.val + 1)
    let k₁ := params.dim (i.val + 1)
    ((L.card * (Fintype.card F - n₁) : ℕ) : ℝ≥0∞) ≤
      (ε_commit i * (Fintype.card F : ℝ≥0∞)) *
        (((Fintype.card F - n₁) + (L.card - 1) * k₁ : ℕ) : ℝ≥0∞) := by
  intro n₁ k₁
  obtain ⟨β, _, hca_line, _, hbound⟩ := critesStewart_listCounterexample_to_lineBadSet
    (friSmooth_next_eval_injective params i)
    (by simpa only [Fintype.card_fin] using friSmooth_next_domainSize_lt_card params i)
    (by simp only [Fintype.card_fin]; dsimp only [FRISmoothParams.domainSize] at han ⊢; omega)
    u L hL_mem
  rw [Fintype.card_fin] at hbound
  have hcard_le := friSmooth_card_lineBadSet_le_of_weightedCurveEscape params i hbin
    (by omega) han hesc (quotientLineBase (params.eval (i.val + 1)) β u)
    (quotientLineDir (params.eval (i.val + 1)) β)
    (fun T v₀ v₁ hv₀ hv₁ hT => (hca_line T v₀ v₁ hv₀ hv₁ hT).trans (by omega))
  have hbound_enn : ((L.card * (Fintype.card F - n₁) : ℕ) : ℝ≥0∞) ≤
      ((lineBadSet (params.rsCode (i.val + 1) : Set (Fin n₁ → F)) (n₁ - a)
        (quotientLineBase (params.eval (i.val + 1)) β u)
        (quotientLineDir (params.eval (i.val + 1)) β)).card : ℝ≥0∞) *
        (((Fintype.card F - n₁) + (L.card - 1) * k₁ : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hbound
  exact hbound_enn.trans (mul_le_mul_of_nonneg_right hcard_le zero_le)

end SmoothFRIBridge

/-- Concrete `𝔽₉ = GaloisField 3 2` non-vacuity witness for
`rsProximityFoldingScheme_errorProbOne_break`. -/
private example :
    let F := GaloisField 3 2
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    Game.succProbability
      ((rsProximityFoldingScheme (id : F → F) 2 5).soundnessGame
        (rsProximityCheatingProver (id : F → F) 2 5)
        (frobPowerBase 3 1) (frobPowerDir 3 1)) = 1 ∧
    ¬(rsProximityFoldingScheme (id : F → F) 2 5).FoldingSoundness ((8 : ℝ≥0) / 9) ∧
    ∀ extract, ¬(rsProximityFoldingScheme (id : F → F) 2 5).FoldingKSpecialSoundness 9 extract := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (3 ^ 1) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]
    decide
  obtain ⟨_, _, hprob1, hnsound, hnkss⟩ :=
    rsProximityFoldingScheme_errorProbOne_break (F := F) (p := 3) (a := 1) hcard (by decide)
  exact ⟨hprob1, hnsound ((8 : ℝ≥0) / 9) (by norm_num), fun extract => hnkss 9 extract (by decide)⟩

end Cslib.Crypto.Protocols.FRI
