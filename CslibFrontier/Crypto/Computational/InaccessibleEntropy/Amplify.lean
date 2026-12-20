/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.EntropyReduction
public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.OneWay
public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.Repetition
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Tactic.LinarithCast

/-!
# Gap amplification and candidate grid for logarithmic-bit shrinking collision resistance

Combining parallel repetition (`Repetition.lean`, Lemma 5.3), two-universal input hashing, and
$(\lfloor \log_2 n \rfloor + 1)$-bit shrinking output hashing (`EntropyReduction.lean`, Lemmas 5.4
and 5.5), this module formalizes STEPS 1–3 of `[HHRVW2020]`, Section 5.1.5, Proof of Theorem 5.1
(pp. 30–31):

1. **Concrete parameter schedule** (`ampSlack`, `ampReps`, `ampGridCount`, `ampShrinkLen`): from any
   `AdversaryInaccessibleEntropyFamily` $F$ (`[HHRVW2020]`, Definition 3.9, p. 15) with input width
   $n_0(n)$ and gap denominator $D(n) \ge 1$, set
   $$\Delta(n) = 3 (n + 2) D(n) (n_0(n) + 1)^2, \qquad
     t(n) = 6 D(n) \Delta(n), \qquad
     \kappa(n) = 6 D(n) (n_0(n) + 1) + 3,$$
   and logarithmic output shrinkage $s(n) = \lfloor \log_2 n \rfloor + 1$ (`ampShrinkLen n`).
   None of these schedules or evaluators mention any accessible-set family. At security parameters
   $n \ge N_0$ where $H(Z \mid F_0(Z)) - \mathbb{E}[\log_2 |L_A(Z)|] \ge 1 / D(n)$, repeating
   $t(n)$ times amplifies the expected entropy gap to at least $6 \Delta(n)$, while the Hoeffding
   exponent $2 \Delta(n)^2 / (t(n) \cdot n_0(n)^2)$ exceeds $n + 2$, and the output-hash factor
   $2^{s(n)} \le 2(n + 1)$ leaves total error $(4 n + 6) \cdot 2^{-n}$ negligible.
2. **Uniform polynomial-time candidate grid** (`ShrinkingCollisionGrid`): because the real entropy
   $k_0(n) = H(Z \mid F_0(Z))$ need not be efficiently computable and the accessible-set family
   $L_A$ may depend on the collision-finder, the grid exposes $\kappa(n)$ uniformly polynomial-time
   candidates $F_3^{(q \cdot \Delta(n))}$ ($0 \le q < \kappa(n)$), all sharing the same input width
   `inLen n`, output width `outLen n`, and shrinkage `shrinkLen n ≥ 1` with
   `outLen n + shrinkLen n = inLen n` and `n + 1 ≤ outLen n`.
3. **Adversary-dependent collision-resistant candidate on random inputs**
   (`AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log`,
   `AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid`,
   `InaccessibleEntropyFamily.exists_shrinkingCollisionGrid`,
   `OneWay.exists_shrinkingCollisionGrid`): because neither `shrunkHashEscapeInverter` nor
   `repEscapeInverter` reads the candidate index, each uniform strict-PPT adversary `B` against the
   grid induces a single uniform strict-PPT adversary $A_0(B)$ against $F_0$; applying Definition
   3.9 to $A_0(B)$ yields a witnessing family $L_{A_0(B)}$ whose mean $a_0(n)$ places
   $q^*_B(n) = \lfloor t(n) a_0(n) / \Delta(n) \rfloor_+ + 3 < \kappa(n)$ inside
   $[t a_0 + 2 \Delta, t k_0 - 3 \Delta]$, making candidate $q^*_B(n)$ collision-resistant on random
   inputs against `B`. Target shifts, Shoup-masked cascades, and $\kappa(n)$-way concatenation for
   target collision resistance and Rompel's signature theorem build on `ShrinkingCollisionGrid` in
   `CslibFrontier.Crypto.Computational.InaccessibleEntropy.TargetCollision` and
   `CslibFrontier.Crypto.Computational.Rompel`.

## Main definitions

* `Cslib.Crypto.ampSlack`, `Cslib.Crypto.ampReps`, `Cslib.Crypto.ampGridCount`,
  `Cslib.Crypto.ampShrinkLen`, `Cslib.Crypto.ampConcreteGoodIdx`: pure-`ℕ` amplification,
  shrinkage, grid-size schedule, and concrete candidate-grid truncation index for an
  `AdversaryInaccessibleEntropyFamily`.
* `Cslib.Crypto.ShrinkingCollisionGrid`: uniform polynomial-time grid of shrinking candidates
  (`shrinkLen n ≥ 1`) admitting an adversary-dependent collision-resistant candidate sequence on
  random inputs.
* `Cslib.Crypto.AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log`:
  `log n`-bit shrinking grid witness (`shrinkLen n = Nat.log 2 n + 1`).

## Main results

* `Cslib.Crypto.ampConcreteGoodIdx_lt_ampGridCount`: unconditionally bounds
  `ampConcreteGoodIdx F accSet n` strictly below `ampGridCount F n`.
* `Cslib.Crypto.succProbability_randomCollisionGame_amp_le`: unconditional concrete HHRVW
  gap-amplification collision bound for `ampConcreteGoodIdx F accSet`.
* `Cslib.Crypto.AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log`,
  `Cslib.Crypto.InaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log`,
  `Cslib.Crypto.OneWay.exists_shrinkingCollisionGrid_log`: STEPS 1–3 of Theorem 5.1 from Definition
  3.9, fixed `InaccessibleEntropyFamily`, and `OneWay` with `shrinkLen n = Nat.log 2 n + 1`.
* `Cslib.Crypto.AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid`,
  `Cslib.Crypto.InaccessibleEntropyFamily.exists_shrinkingCollisionGrid`,
  `Cslib.Crypto.OneWay.exists_shrinkingCollisionGrid`: `Nonempty ShrinkingCollisionGrid` (`1 ≤
  shrinkLen n`) corollaries.

## References

* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*, Sections 5.1.1–5.1.3 and 5.1.5, Theorem 5.1 STEPS 1–3,
  pp. 26–31][HHRVW2020]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Finset Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Amplification parameter schedule and candidate-grid interface -/

/-- Concentration and hash-truncation slack
$\Delta(n) = 3 (n + 2) D(n) (n_0(n) + 1)^2$ (`[HHRVW2020]`, Section 5.1.5, STEP 1, p. 30). -/
@[expose] def ampSlack (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) : ℕ :=
  3 * (n + 2) * F.denom n * ((F.inLen n + 1) * (F.inLen n + 1))

/-- Parallel repetition count $t(n) = 6 D(n) \Delta(n)$ (`[HHRVW2020]`, Section 5.1.5, STEP 1,
p. 30). -/
@[expose] def ampReps (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) : ℕ :=
  6 * F.denom n * ampSlack F n

/-- Number of candidate truncation indices $\kappa(n) = 6 D(n) (n_0(n) + 1) + 3$ (`[HHRVW2020]`,
Section 5.1.5, STEP 5, p. 31). -/
@[expose] def ampGridCount (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) : ℕ :=
  6 * F.denom n * (F.inLen n + 1) + 3

/-- Logarithmic output shrinkage $\lfloor \log_2 n \rfloor + 1$ bits (`[HHRVW2020]`, Section 5.1.3,
Lemma 5.5, p. 29, and Section 5.1.5, STEP 3, p. 31). Reuses `rompelTruncWidth`. -/
@[expose] def ampShrinkLen (n : ℕ) : ℕ := rompelTruncWidth n

/-- Effective repeated input bit width: equals `ampReps F n * F.inLen n` whenever `1 ≤ F.inLen n`
(in particular for all `n ≥ N₀`), with a fallback `n + 2` when `F.inLen n = 0` so nontrivial
shrinkage holds unconditionally at every `n : ℕ`. -/
@[expose] def ampRepInLen (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) : ℕ :=
  if F.inLen n = 0 then n + 2 else ampReps F n * F.inLen n

/-- Effective repeated output bit width matching `ampRepInLen`. -/
@[expose] def ampRepOutLen (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) : ℕ :=
  if F.inLen n = 0 then n + 2 else ampReps F n * F.outLen n

/-- Effective repeated word evaluator matching `ampRepInLen` and `ampRepOutLen`. -/
@[expose] def ampRepEvalWord (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) (u : List Bool) :
    List Bool :=
  if F.inLen n = 0 then List.replicate (n + 2) false
  else repEvalWord (ampReps F n) (F.inLen n) (F.evalWord n) u

/-- A uniform polynomial-time candidate grid of shrinking hash functions
$F_3^{(n, q)} : \{0, 1\}^{\mathrm{inLen}(n)} \to \{0, 1\}^{\mathrm{outLen}(n)}$ ($0 \le q <
\mathrm{gridCount}(n)$) with shrinkage `shrinkLen n ≥ 1` such that every uniform strict-PPT
adversary `B` has an in-range candidate sequence `goodIdx` (which may depend on `B`) that is
collision-resistant on random inputs against `B` (`[HHRVW2020]`, Section 5.1.5, STEPS 1–3 and
STEP 5, pp. 30–31). -/
structure ShrinkingCollisionGrid where
  /-- Input bit width $N_3(n)$ shared by all candidates at security parameter $n$. -/
  inLen : ℕ → ℕ
  /-- Output bit width $M_3(n) = N_3(n) - \mathrm{shrinkLen}(n)$ shared by all candidates. -/
  outLen : ℕ → ℕ
  /-- Per-evaluation bit shrinkage $s(n) \ge 1$ shared by all candidates. -/
  shrinkLen : ℕ → ℕ
  /-- Polynomially bounded number of candidate indices $\kappa(n) \ge 1$. -/
  gridCount : ℕ → ℕ
  /-- Uniform word-level evaluator `(n, q, raw) ↦ evalGrid n q raw`. -/
  evalGrid : ℕ → ℕ → List Bool → List Bool
  /-- Plain polynomial-time unary input-length certificate. -/
  polyTime_inLen : ComputableInPolyTime inLen encUnary encUnary
  /-- Plain polynomial-time unary output-length certificate. -/
  polyTime_outLen : ComputableInPolyTime outLen encUnary encUnary
  /-- Plain polynomial-time unary shrinkage-width certificate. -/
  polyTime_shrinkLen : ComputableInPolyTime shrinkLen encUnary encUnary
  /-- Plain polynomial-time unary grid-count certificate. -/
  polyTime_gridCount : ComputableInPolyTime gridCount encUnary encUnary
  /-- Plain polynomial-time uniform grid-evaluation certificate. -/
  polyTime_evalGrid : ComputableInPolyTime
    (fun ⟨n, q, raw⟩ => evalGrid n q raw)
    (encProd encUnary (encProd encUnary encBits)) encBits
  /-- Nonempty candidate range at every security parameter. -/
  gridCount_pos : ∀ n, 1 ≤ gridCount n
  /-- Strict positive shrinkage (`≥ 1` bit) at every security parameter. -/
  shrinkLen_pos : ∀ n, 1 ≤ shrinkLen n
  /-- Nontrivial output length growing with the security parameter. -/
  le_outLen : ∀ n, n + 1 ≤ outLen n
  /-- Exact `shrinkLen n`-bit shrinkage at every security parameter. -/
  outLen_add_shrink : ∀ n, outLen n + shrinkLen n = inLen n
  /-- Exact output length `outLen n` for every candidate and raw word. -/
  length_evalGrid : ∀ n q raw, (evalGrid n q raw).length = outLen n
  /-- Every uniform strict-PPT adversary `B` admits an in-range candidate sequence `goodIdx` that is
  collision-resistant on random inputs against `B`. -/
  exists_good_candidate :
    ∀ B : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits B →
      ∃ goodIdx : ℕ → ℕ, (∀ n, goodIdx n < gridCount n) ∧
        Negligible (fun n =>
          Game.succProbability (ProbComp.eval
            (randomCollisionGame (fun k => evalGrid k (goodIdx k)) inLen B n)))

/-! ### Polynomial-time certificates and dimension bounds -/

attribute [local fun_prop] AdversaryInaccessibleEntropyFamily.polyTime_inLen
  AdversaryInaccessibleEntropyFamily.polyTime_outLen
  AdversaryInaccessibleEntropyFamily.polyTime_denom
  AdversaryInaccessibleEntropyFamily.polyTime_evalWord

@[fun_prop]
theorem computableInPolyTime_ampSlack (F : AdversaryInaccessibleEntropyFamily) :
    ComputableInPolyTime (ampSlack F) encUnary encUnary := by
  realize_ppt [ampSlack]

@[fun_prop]
theorem computableInPolyTime_ampReps (F : AdversaryInaccessibleEntropyFamily) :
    ComputableInPolyTime (ampReps F) encUnary encUnary := by
  realize_ppt [ampReps]

@[fun_prop]
theorem computableInPolyTime_ampGridCount (F : AdversaryInaccessibleEntropyFamily) :
    ComputableInPolyTime (ampGridCount F) encUnary encUnary := by
  realize_ppt [ampGridCount]

@[fun_prop]
theorem computableInPolyTime_ampShrinkLen :
    ComputableInPolyTime ampShrinkLen encUnary encUnary :=
  computableInPolyTime_rompelTruncWidth

theorem ampShrinkLen_pos (n : ℕ) : 1 ≤ ampShrinkLen n :=
  Nat.succ_pos _

theorem ampShrinkLen_le (n : ℕ) : ampShrinkLen n ≤ n + 1 :=
  Nat.add_le_add_right (Nat.log_le_self 2 n) 1

theorem two_pow_ampShrinkLen_le (n : ℕ) : 2 ^ ampShrinkLen n ≤ 2 * (n + 1) :=
  two_pow_rompelTruncWidth_le n

@[fun_prop]
theorem computableInPolyTime_ampRepInLen (F : AdversaryInaccessibleEntropyFamily) :
    ComputableInPolyTime (ampRepInLen F) encUnary encUnary := by
  realize_ppt [ampRepInLen]

@[fun_prop]
theorem computableInPolyTime_ampRepOutLen (F : AdversaryInaccessibleEntropyFamily) :
    ComputableInPolyTime (ampRepOutLen F) encUnary encUnary := by
  realize_ppt [ampRepOutLen]

@[fun_prop]
theorem computableInPolyTime_ampRepEvalWord (F : AdversaryInaccessibleEntropyFamily) :
    ComputableInPolyTime (fun p : ℕ × List Bool => ampRepEvalWord F p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [ampRepEvalWord]

private theorem le_ampSlack (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) :
    3 * (n + 2) ≤ ampSlack F n :=
  (Nat.le_mul_of_pos_right _ (F.denom_pos n)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

private theorem ampReps_pos (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) :
    0 < ampReps F n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (F.denom_pos n))
    (lt_of_lt_of_le (by omega) (le_ampSlack F n))

private theorem le_ampRepInLen (F : AdversaryInaccessibleEntropyFamily) (n : ℕ) :
    n + 2 ≤ ampRepInLen F n := by
  unfold ampRepInLen ampReps
  split_ifs with h0
  · exact le_rfl
  · have hpos : 1 ≤ 6 * F.denom n * F.inLen n := by
      nlinarith [Nat.pos_of_ne_zero h0, F.denom_pos n]
    nlinarith [le_ampSlack F n]

private theorem add_ampShrinkLen_le_inputHashInLen (F : AdversaryInaccessibleEntropyFamily)
    (n : ℕ) : n + 1 + ampShrinkLen n ≤ inputHashInLen (ampRepInLen F n) := by
  unfold inputHashInLen
  nlinarith [le_ampRepInLen F n, ampShrinkLen_le n]

/-! ### Main grid theorem: STEPS 1–3 of Theorem 5.1 -/

/-- Explicit concrete HHRVW candidate-grid truncation index at parameter `n` for an
`AdversaryInaccessibleEntropyFamily` `F` and accessible-set family `accSet`. -/
@[expose] noncomputable def ampConcreteGoodIdx (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n)))
    (n : ℕ) : ℕ :=
  Nat.floor (((ampReps F n : ℝ) * accessibleSetExpectation (accSet n)) / (ampSlack F n : ℝ)) + 3

/-- Unconditional bound `ampConcreteGoodIdx F accSet n < ampGridCount F n`, since
`#(accSet n z) ≤ 2 ^ F.inLen n` implies `accessibleSetExpectation (accSet n) ≤ F.inLen n`. -/
theorem ampConcreteGoodIdx_lt_ampGridCount (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n))) (n : ℕ) :
    ampConcreteGoodIdx F accSet n < ampGridCount F n := by
  have ha_le : accessibleSetExpectation (accSet n) ≤ F.inLen n := by
    have hpt : ∀ z : BitString (F.inLen n),
        Real.logb 2 #(accSet n z) ≤ (F.inLen n : ℝ) := fun z => by
      by_cases h0 : #(accSet n z) = 0
      · simp [h0]
      · refine (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero h0)
          (by exact_mod_cast (accSet n z).card_le_univ :
            (#(accSet n z) : ℝ) ≤ Fintype.card (BitString (F.inLen n)))).trans_eq ?_
        simp [Real.logb_pow]
    have hsum1 :
        (∑ z : BitString (F.inLen n),
          ((PMF.uniformOfFintype (BitString (F.inLen n))) z).toReal) = 1 := by
      simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    calc accessibleSetExpectation (accSet n)
      _ ≤ ∑ z : BitString (F.inLen n),
          ((PMF.uniformOfFintype (BitString (F.inLen n))) z).toReal * (F.inLen n : ℝ) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) ENNReal.toReal_nonneg
      _ = F.inLen n := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hΔ_pos : (0 : ℝ) < ampSlack F n :=
    Nat.cast_pos.2 (lt_of_lt_of_le (by omega) (le_ampSlack F n))
  refine Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.floor_le_of_le (n := 6 * F.denom n * F.inLen n) ?_) 3) ?_
  · simp only [ampReps, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_assoc, mul_comm (ampSlack F n : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ hΔ_pos.ne']
    gcongr
  · rw [ampGridCount, mul_add]; linarith [F.denom_pos n]

private theorem amp_hoeffding_exponent_le (F : AdversaryInaccessibleEntropyFamily) {n : ℕ}
    (hw₀_pos : 1 ≤ F.inLen n) :
    -2 * (ampSlack F n : ℝ) ^ 2 / ((ampReps F n : ℝ) * (F.inLen n : ℝ) ^ 2) ≤ -(n : ℝ) := by
  have hD : (1 : ℝ) ≤ F.denom n := by exact_mod_cast F.denom_pos n
  have hw : (1 : ℝ) ≤ F.inLen n := by exact_mod_cast hw₀_pos
  have hΔ : (0 : ℝ) < ampSlack F n := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) (le_ampSlack F n))
  have ht : (ampReps F n : ℝ) = 6 * (F.denom n : ℝ) * (ampSlack F n : ℝ) := by
    push_cast [ampReps]; rfl
  rw [div_le_iff₀ (by rw [ht]; positivity)]
  have hkey :=
    calc (n : ℝ) * ((ampReps F n : ℝ) * (F.inLen n : ℝ) ^ 2)
      _ ≤ ((n : ℝ) + 2) * ((6 * (F.denom n : ℝ) * (ampSlack F n : ℝ)) *
          ((F.inLen n : ℝ) + 1) ^ 2) := by
            rw [← ht]
            gcongr <;> nlinarith
      _ = 2 * (ampSlack F n : ℝ) ^ 2 := by
            unfold ampSlack
            push_cast; ring
  linarith

/-- **Unconditional concrete HHRVW gap-amplification inequality** (`[HHRVW2020]`, Section 5.1.5,
STEPS 1–3, pp. 30–31): at any security parameter `n` where `accSet n` witnesses the
`1 / F.denom n` entropy gap, `randomCollisionGame` on candidate `ampConcreteGoodIdx F accSet` has
success probability at most `dyadicSize (ampReps F n)` times the single-copy escape probability of
`repEscapeInverter ... (shrunkHashEscapeInverter ... B)` plus
`((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n`. -/
theorem succProbability_randomCollisionGame_amp_le
    (F : AdversaryInaccessibleEntropyFamily)
    (accSet : (n : ℕ) → BitString (F.inLen n) → Finset (BitString (F.inLen n)))
    {n : ℕ} (hself : ∀ z, z ∈ accSet n z)
    (hgap : accessibleSetExpectation (accSet n) ≤
      PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString (F.inLen n))).map fun z =>
        (wordToFinMap (F.inLen n) (F.outLen n) (F.evalWord n) z, z)) - 1 / (F.denom n : ℝ))
    (B : ℕ → List Bool → ProbComp (List Bool)) :
    Game.succProbability (ProbComp.eval
      (randomCollisionGame
        (fun k => shrunkHashEvalWord (ampRepInLen F k) (ampRepOutLen F k)
          (ampRepEvalWord F k) (ampConcreteGoodIdx F accSet k * ampSlack F k) (ampShrinkLen k))
        (fun k => shrunkHashInLen (ampRepInLen F k) (ampRepOutLen F k) (ampShrinkLen k)) B n)) ≤
      (dyadicSize (ampReps F n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (accessibleEscapeGame F.evalWord F.inLen accSet
            (repEscapeInverter (ampReps F) F.inLen
              (shrunkHashEscapeInverter
                (fun k => ampReps F k * F.inLen k)
                (fun k => ampReps F k * F.outLen k) ampShrinkLen B)) n)) +
      ((4 * n + 6 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
  let n₁True (k : ℕ) : ℕ := ampReps F k * F.inLen k
  let m₁True (k : ℕ) : ℕ := ampReps F k * F.outLen k
  let w₀ := F.inLen n
  let t := ampReps F n
  let Δ := ampSlack F n
  let a₀ := accessibleSetExpectation (accSet n)
  let k₀ := PMF.conditionalEntropy ((PMF.uniformOfFintype (BitString w₀)).map fun z =>
    (wordToFinMap w₀ (F.outLen n) (F.evalWord n) z, z))
  have ha₀_nonneg : 0 ≤ a₀ := accessibleSetExpectation_nonneg _
  have hk₀_le : k₀ ≤ (w₀ : ℝ) :=
    (PMF.conditionalEntropy_le_log_card _).trans_eq (by simp [Real.logb_pow])
  have hD_pos : (0 : ℝ) < F.denom n := by exact_mod_cast F.denom_pos n
  have hw₀_ne_zero : w₀ ≠ 0 := fun h0 => by
    linarith [hgap, div_pos zero_lt_one hD_pos, (Nat.cast_eq_zero (R := ℝ)).mpr h0]
  have hn₁_eq : ampRepInLen F n = n₁True n := ite_eq_right hw₀_ne_zero
  have hm₁_eq : ampRepOutLen F n = m₁True n := ite_eq_right hw₀_ne_zero
  have heval₁_eq : ampRepEvalWord F n = repEvalWord t w₀ (F.evalWord n) :=
    funext fun _ => ite_eq_right hw₀_ne_zero
  have hs_le : ampShrinkLen n ≤ inputHashInLen (n₁True n) :=
    hn₁_eq ▸ Nat.le_of_add_left_le (add_ampShrinkLen_le_inputHashInLen F n)
  let A_max : ℝ := (t : ℝ) * a₀ + (Δ : ℝ)
  let K_min : ℝ := (t : ℝ) * k₀ - (Δ : ℝ)
  have hcoll := shrunkHash_randomCollision_le m₁True
    (fun k => ampConcreteGoodIdx F accSet k * ampSlack F k) ampShrinkLen
    (fun k => repEvalWord (ampReps F k) (F.inLen k) (F.evalWord k))
    (fun k => repBitAccessibleSet (ampReps F k) (F.inLen k) (accSet k))
    B n hs_le (fun u _ => length_repEvalWord (F.length_evalWord n) u) A_max K_min
  have hrep_esc := repEscape_le_dyadicSize_mul_escape (ampReps F) F.outLen F.evalWord
    accSet (shrunkHashEscapeInverter n₁True m₁True ampShrinkLen B) n (F.length_evalWord n)
  have hΔ_pos : (0 : ℝ) < Δ := by cast_linarith [le_ampSlack F n]
  have hgap_scaled : 6 * (Δ : ℝ) ≤ (t : ℝ) * k₀ - (t : ℝ) * a₀ := by
    rw [← mul_sub]
    calc 6 * (Δ : ℝ) = (t : ℝ) * (1 / (F.denom n : ℝ)) := by
          simp only [t, Δ, ampReps, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hD_pos.ne']
      _ ≤ (t : ℝ) * (k₀ - a₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hgap]) (Nat.cast_nonneg t)
  let qFloor := Nat.floor (((t : ℝ) * a₀) / (Δ : ℝ))
  have hfloor_le : (qFloor : ℝ) * (Δ : ℝ) ≤ (t : ℝ) * a₀ :=
    (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (by positivity))
  have hlt_floor_succ : (t : ℝ) * a₀ < ((qFloor : ℝ) + 1) * (Δ : ℝ) :=
    (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one _)
  let j₀ : ℕ := ampConcreteGoodIdx F accSet n * Δ
  have hj₀_real : (j₀ : ℝ) = ((qFloor : ℝ) + 3) * (Δ : ℝ) := by
    simp only [j₀, ampConcreteGoodIdx, t, a₀, Δ, qFloor]; push_cast; ring
  have hmin_eq : (min j₀ (n₁True n) : ℝ) = (j₀ : ℝ) := min_eq_left <| by
    dsimp only [n₁True]
    cast_nlinarith [hk₀_le]
  have hhoeff_exp := amp_hoeffding_exponent_le F (Nat.pos_of_ne_zero hw₀_ne_zero)
  have htail_acc := (repBitAccessibleSet_le_logb_card_prob (ampReps_pos F n)
    (Nat.pos_of_ne_zero hw₀_ne_zero) (accSet n) hself hΔ_pos.le).trans
      (Real.exp_le_half_pow n hhoeff_exp)
  have htail_ent := (repEvalWord_realSampleEntropy_le_prob (ampReps_pos F n)
    (Nat.pos_of_ne_zero hw₀_ne_zero) (F.length_evalWord n) hΔ_pos.le).trans
      (Real.exp_le_half_pow n hhoeff_exp)
  have hpow_in : (2 : ℝ) ^ (A_max - (min j₀ (n₁True n) : ℝ)) ≤ (1 / 2 : ℝ) ^ n :=
    Real.two_rpow_le_half_pow n (by rw [hmin_eq]; cast_linarith [le_ampSlack F n])
  have hpow_out : (2 : ℝ) ^ ((min j₀ (n₁True n) : ℝ) - K_min) ≤ (1 / 2 : ℝ) ^ n :=
    Real.two_rpow_le_half_pow n (by rw [hmin_eq]; cast_linarith [le_ampSlack F n])
  have hout_term := (mul_le_mul
    (mod_cast two_pow_ampShrinkLen_le n : (2 : ℝ) ^ ampShrinkLen n ≤ 2 * (n + 1))
    (add_le_add htail_ent hpow_out) (by positivity) (by positivity)).trans_eq
      (by ring : _ = 4 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)
  simp only [randomCollisionGame, hn₁_eq, hm₁_eq, heval₁_eq, t, w₀]
  dsimp only [randomCollisionGame, n₁True, m₁True, t, w₀, j₀, Δ]
    at hcoll hrep_esc htail_acc hpow_in hout_term ⊢
  cast_linarith only [hcoll, hrep_esc, htail_acc, hpow_in, hout_term]

/-- **`[HHRVW2020]`, Section 5.1.5, Proof of Theorem 5.1, STEPS 1–3 (pp. 30–31) from Definition
3.9**: every `AdversaryInaccessibleEntropyFamily` yields a uniform polynomial-time
`ShrinkingCollisionGrid` of strictly `(Nat.log 2 n + 1)`-bit shrinking hash candidates. -/
theorem AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log
    (F : AdversaryInaccessibleEntropyFamily) :
    ∃ G : ShrinkingCollisionGrid, ∀ n, G.shrinkLen n = Nat.log 2 n + 1 := by
  refine ⟨{
    inLen := fun n => shrunkHashInLen (ampRepInLen F n) (ampRepOutLen F n) (ampShrinkLen n)
    outLen := fun n => shrunkHashOutLen (ampRepInLen F n) (ampRepOutLen F n) (ampShrinkLen n)
    shrinkLen := ampShrinkLen
    gridCount := ampGridCount F
    evalGrid := fun n q raw =>
      shrunkHashEvalWord (ampRepInLen F n) (ampRepOutLen F n)
        (ampRepEvalWord F n) (q * ampSlack F n) (ampShrinkLen n) raw
    polyTime_inLen := by
      realize_ppt [shrunkHashInLen, outHashLen, inputHashInLen, inputHashOutLen]
    polyTime_outLen := by
      realize_ppt [shrunkHashOutLen, outHashLen, inputHashInLen, inputHashOutLen]
    polyTime_shrinkLen := computableInPolyTime_ampShrinkLen
    polyTime_gridCount := computableInPolyTime_ampGridCount F
    polyTime_evalGrid := by realize_ppt
    gridCount_pos := fun n => by unfold ampGridCount; omega
    shrinkLen_pos := ampShrinkLen_pos
    le_outLen := fun n => by
      have := add_ampShrinkLen_le_inputHashInLen F n
      unfold shrunkHashOutLen outHashLen; omega
    outLen_add_shrink := fun n => shrunkHashOutLen_add_shrink
      (Nat.le_of_add_left_le (add_ampShrinkLen_le_inputHashInLen F n)) _
    length_evalGrid := fun _ _ _ => length_shrunkHashEvalWord _ _ _ _ _ _
    exists_good_candidate := fun B hB => by
      obtain ⟨accSet, hself, _, ⟨N₀, hN₀⟩, hesc_neg⟩ := F.exists_accessibleSet
        (isPPT_repEscapeInverter (t := ampReps F) (inLen₀ := F.inLen)
          (by realize_ppt) (by realize_ppt)
          (isPPT_shrunkHashEscapeInverter (n₁ := fun k => ampReps F k * F.inLen k)
            (m₁ := fun k => ampReps F k * F.outLen k) (s := ampShrinkLen)
            (by realize_ppt) (by realize_ppt) (by realize_ppt) hB))
      refine ⟨ampConcreteGoodIdx F accSet, ampConcreteGoodIdx_lt_ampGridCount F accSet, ?_⟩
      have _ := dyadicSize_polynomiallyBounded.comp
        (computableInPolyTime_ampReps F).polynomiallyBounded
      negligible eventually Filter.eventually_atTop.mpr ⟨N₀, fun n hn =>
        succProbability_randomCollisionGame_amp_le F accSet (hself n) (hN₀ n hn) B⟩
  }, fun _ => rfl⟩

/-- Specialization of `AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log` to a
fixed `InaccessibleEntropyFamily`, preserving `G.shrinkLen n = Nat.log 2 n + 1`. -/
theorem InaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log
    (F : InaccessibleEntropyFamily) :
    ∃ G : ShrinkingCollisionGrid, ∀ n, G.shrinkLen n = Nat.log 2 n + 1 :=
  F.toAdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log

/-- **`[HHRVW2020]`, Section 4.2, Theorem 4.5 (p. 21) composed with Section 5.1.5, Theorem 5.1,
STEPS 1–3 (pp. 30–31)**: every uniform `OneWay` function yields a uniform polynomial-time
`ShrinkingCollisionGrid` with `G.shrinkLen n = Nat.log 2 n + 1`. -/
theorem OneWay.exists_shrinkingCollisionGrid_log {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ G : ShrinkingCollisionGrid, ∀ n, G.shrinkLen n = Nat.log 2 n + 1 :=
  hf.exists_inaccessibleEntropyFamily.elim fun F => F.exists_shrinkingCollisionGrid_log

/-- `Nonempty ShrinkingCollisionGrid` (`1 ≤ shrinkLen n`) corollary of
`AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid_log`, forgetting the explicit
`Nat.log 2 n + 1` shrinkage equation. -/
theorem AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid
    (F : AdversaryInaccessibleEntropyFamily) :
    Nonempty ShrinkingCollisionGrid :=
  F.exists_shrinkingCollisionGrid_log.elim fun G _ => ⟨G⟩

/-- `Nonempty ShrinkingCollisionGrid` (`1 ≤ shrinkLen n`) specialization of
`AdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid` to a fixed
`InaccessibleEntropyFamily`. -/
theorem InaccessibleEntropyFamily.exists_shrinkingCollisionGrid (F : InaccessibleEntropyFamily) :
    Nonempty ShrinkingCollisionGrid :=
  F.toAdversaryInaccessibleEntropyFamily.exists_shrinkingCollisionGrid

/-- `Nonempty ShrinkingCollisionGrid` (`1 ≤ shrinkLen n`) corollary of
`OneWay.exists_shrinkingCollisionGrid_log`, forgetting the explicit `Nat.log 2 n + 1` shrinkage
equation. -/
theorem OneWay.exists_shrinkingCollisionGrid {f : List Bool → List Bool} (hf : OneWay f) :
    Nonempty ShrinkingCollisionGrid :=
  hf.exists_inaccessibleEntropyFamily.elim fun F => F.exists_shrinkingCollisionGrid

end Cslib.Crypto
