/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.Gradecast
public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.LinearAlgebra.Lagrange

/-!
# Feldman–Micali Graded Verifiable Secret Sharing (`GradedVSS`)

This module formalizes **static-fault intermediate steps** toward Protocol
`GradedVSS = (GradedSV, GradedR)` and Theorem 2 of [Feldman and Micali][FeldmanMicali1997]
(§6.2–6.3, Definitions 12–13, Lemma 2, Protocols `GradedSV` and `GradedR`, and Theorem 2, printed
pp. 896–909) directly on top of `Cslib.Distributed.Byzantine.Gradecast`, as a downstream consumer
of `Gradecast` for `#11037`. Adaptive mid-execution corruption, the expected-polynomial-time clause
of Theorem 2 (`gradedROutput` is `noncomputable`), and results-inventory registration remain open
under `#11037`.

## Source-to-Lean mapping

* **Bivariate polynomials (`BivarPoly K t`, Lemma 2, pp. 899–900, and Claim T2-1, p. 903):**
  Degree-`(t, t)` asymmetric bivariate polynomials
  `f(X, Y) = ∑ i ≤ t, ∑ j ≤ t, coeff i j X^i Y^j` over a field `K` with non-zero injective party
  evaluation points `α : P ↪ K` (`∀ i, α i ≠ 0`). `rowVec` and `colVec` extract the degree-`≤ t`
  row and column share polynomials `P_i(Y) = f(α i, Y)` and `Q_i(X) = f(X, α i)`;
  `bivarInterpolate` and `existsUnique_bivarPoly_of_consistent` combine Lemma 2 (pp. 899–900) with
  Claim T2-1 (p. 903) for unique interpolation from `t + 1` pairwise-consistent rows and columns.
  Unlike `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly`
  (`CslibFrontier/Crypto/Protocols/SecretSharing/Shamir/Bivariate.lean`), which enforces
  `coeff i j = coeff j i` by construction for symmetric BGW bivariate sharing (one univariate
  sub-share `rowPoly (α i)` per party), Feldman–Micali's `GradedSV` requires asymmetric
  degree-`(t, t)` bivariate polynomials with `(t + 1)^2 - 1` independent non-secret coefficients
  and distinct row/column shares `(P_i, Q_i)`.
* **Protocol `GradedSV` (p. 901):** Given a static faulty set `F : Finset P` (`F.card ≤ t`,
  `3 * t < Fintype.card P`), dealer `dealer : P`, and schedule `sched : GradedSVSchedule P K t`:
  - Step 2 (`step2Share`): honest dealer distributes `⟨f.rowVec (α i), f.colVec (α i)⟩`; faulty
    dealer distributes `sched.byzStep2 i`.
  - Step 3 (`step3Val`): each honest `j` sends `Q_j(α i)` to `i`.
  - Step 4 (`step4Out`): each party `k` gradecasts `disagree(j)` via `Gradecast.gradecastOutput`
    when its row share disagrees with `j`'s Step-3 value (or either is absent).
  - Step 5 (`step5Out`): dealer gradecasts `Q_j(α k)` via `Gradecast.gradecastOutput` whenever it
    hears (`grade ≥ 1`) `disagree(j)` from `k` in Step 4.
  - Step 6 (`step6Out`): each party `i` gradecasts `badshare` via `Gradecast.gradecastOutput` if it
    accepts (`grade = 2`) `disagree(j)` from `k` in Step 4 and either fails to accept the dealer's
    Step-5 reply or sees an inconsistency with its own share (`k = i` or `j = i`).
  - Step 7 (`step7Out`): dealer gradecasts `(P_s, Q_s)` via `Gradecast.gradecastOutput` whenever it
    hears (`grade ≥ 1`) `badshare` from `s` in Step 6.
  - Step 8 (`step8BadshareHonest`, `step8Inbox`): honest `i` distributes `badshare` if (a) it
    gradecasted `badshare` in Step 6, (b) it accepted `badshare` from more than `t` parties, or
    (c) for some `j` whose Step-6 `badshare` it accepted, it did not accept a consistent Step-7
    reply from the dealer.
  - Step 9 (`step9RecoverableHonest`, `step9Inbox`): honest `i` distributes `recoverable` iff at
    most `t` parties sent `badshare` in Step 8.
  - Step 10 (`gradedSVOutput`): outputs grade `2` if `≥ |P| - t` parties sent `recoverable`, `1`
    else if `≥ t + 1` parties sent `recoverable`, and `0` otherwise.
* **Protocol `GradedR` (p. 902):** Honest parties distribute their Step-2 shares, override party
  `j`'s share with the dealer's Step-7 gradecast whenever they accepted `badshare` from `j` in
  Step 6 and heard the dealer in Step 7 (`finalShareView`), count pairwise consistencies
  (`recoverCount`), interpolate from any `t + 1` parties with `recoverCount ≥ |P| - t`, and output
  `F(0, 0)` (`gradedROutput`).
* **Static-fault intermediate steps for Definition 13 / Theorem 2 (pp. 896–897, 900–909):**
  1. `gradedSV_semiunanimity` (Semiunanimity, pp. 896, 900, 902)
  2. `gradedSV_acceptance` (Acceptance of good secrets, pp. 897, 900–902)
  3. `finalShareView_eq_of_satisfied` (Claim T2-3, pp. 903–904),
     `gradedR_output_eq_of_honest_finalShareView` (Claim T2-4, p. 904), and
     `gradedVSS_verifiability` (Verifiability, pp. 897, 900, 902–905: secret fixed at end of
     `GradedSV` across all `GradedR` schedules, equaling `dealerPoly.secret` when `dealer ∉ F`)
  4. `gradedSVAdvView_dist_eq` and `gradedSV_unpredictability` (Unpredictability, Definition 13(4)
     and Claims T2-5–T2-7, pp. 897, 900, 905–909: exact `1 / Fintype.card K` adversarial guessing
     probability under uniform secret and uniform polynomial randomness, even when Steps 3–9
     Byzantine tables adapt to the adversary's Step-2 shares).

## Deviations from [FeldmanMicali1997] §6.2–6.3

1. **Field `K` vs. smallest prime `p > max(n, m)` and `mod m`:** Works over any field `K` with
   non-zero injective evaluation points `α : P ↪ K`, outputting `F(0, 0) : K` directly (with
   candidate-secret set `K` in `gradedSV_unpredictability` over `[Fintype K]`).
2. **Thresholds (`|P| - t` and `t + 1` vs. `2t + 1` and `t + 1`):** Uses `Fintype.card P - t`
   for high-confidence thresholds (matching `Gradecast`'s convention for all `3 * t < |P|`,
   coinciding with `2t + 1` at `|P| = 3t + 1`).
3. **Adversary model and running time:** Fixes the static corrupted set `F` (`F.card ≤ t`) and
   per-step Byzantine message tables (with Step 3–9 tables allowed to depend arbitrarily on `F`'s
   Step-2 shares in `gradedSV_unpredictability`). Adaptive mid-execution corruption and the
   expected-polynomial-time clause of Theorem 2 are not formalized here (`#11037`).

## Main definitions

* `Cslib.Distributed.Byzantine.GradedVSS.BivarPoly`, `SharePair`, `polyEval`, `bivarInterpolate`:
  asymmetric degree-`(t, t)` bivariate polynomial algebra and interpolation.
* `Cslib.Distributed.Byzantine.GradedVSS.ByzGradecastTable`, `GradedSVSchedule`,
  `GradedRSchedule`: schedule types for `GradedSV` and `GradedR`.
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSVOutput`, `gradedROutput`: outputs of `GradedSV`
  and `GradedR`.
* `Cslib.Distributed.Byzantine.GradedVSS.GradedSVAdvView`, `gradedSVAdvView`: complete adversarial
  observable view across Steps 2–9 of `GradedSV`.

## Main results

* `Cslib.Distributed.Byzantine.GradedVSS.existsUnique_bivarPoly_of_consistent`: bivariate
  interpolation and uniqueness (combining Lemma 2, [FeldmanMicali1997], pp. 899–900, with
  Claim T2-1, p. 903).
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSV_semiunanimity`: static-fault intermediate step
  toward Definition 13(1) / Theorem 2 (pp. 896, 900, 902; `#11037`).
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSV_acceptance`: static-fault intermediate step
  toward Definition 13(2) / Theorem 2 (pp. 897, 900–902; `#11037`).
* `Cslib.Distributed.Byzantine.GradedVSS.finalShareView_eq_of_satisfied`,
  `Cslib.Distributed.Byzantine.GradedVSS.gradedR_output_eq_of_honest_finalShareView`,
  `Cslib.Distributed.Byzantine.GradedVSS.gradedVSS_verifiability`: static-fault intermediate steps
  toward Claim T2-3, Claim T2-4, and Definition 13(3) / Theorem 2 (pp. 897, 900, 902–905;
  `#11037`).
* `Cslib.Distributed.Byzantine.GradedVSS.exists_gradedSV_secret_shift`: deterministic secret-shift
  invariance of `F`'s Step-2 shares and `gradedSVAdvView`, reused by `gradedSVAdvView_dist_eq` and
  concurrent `GradedSV` composition in `ObliviousCommonCoin`.
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSVAdvView_dist_eq`,
  `Cslib.Distributed.Byzantine.GradedVSS.gradedSV_unpredictability`: static-fault intermediate
  steps toward Definition 13(4)/(4') and Theorem 2 Unpredictability (Claims T2-5–T2-7, pp. 897,
  900, 905–909; `#11037`).

## References

* [P. Feldman, S. Micali, *An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement*][FeldmanMicali1997]
-/

public section

namespace Cslib.Distributed.Byzantine.GradedVSS

open Cslib.Distributed.Byzantine Cslib.Distributed.Byzantine.Gradecast Cslib.Probability.PMF Finset

/-! ### 1. Degree-`≤ t` Univariate and Asymmetric Bivariate Polynomials (Lemma 2) -/

/-- Evaluate the degree-`≤ t` polynomial with coefficient vector `c : Fin (t + 1) → K` at `x`. -/
@[expose] def polyEval {K : Type*} [Semiring K] {t : ℕ} (c : Fin (t + 1) → K) (x : K) : K :=
  ∑ d : Fin (t + 1), c d * x ^ d.val

private noncomputable def toPoly {K : Type*} [Semiring K] {t : ℕ} (c : Fin (t + 1) → K) :
    Polynomial K :=
  ∑ d : Fin (t + 1), Polynomial.C (c d) * Polynomial.X ^ d.val

private theorem polyVec_eq_of_eval_eq_on {P K : Type*} [Field K] {t : ℕ}
    {S : Finset P} (hS : t + 1 ≤ S.card) (α : P ↪ K) {c₁ c₂ : Fin (t + 1) → K}
    (heq : ∀ j ∈ S, polyEval c₁ (α j) = polyEval c₂ (α j)) :
    c₁ = c₂ := by
  have hdeg (c : Fin (t + 1) → K) : (toPoly c).natDegree ≤ t :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ =>
      (Polynomial.natDegree_C_mul_X_pow_le (c d) d.val).trans (Nat.lt_succ_iff.mp d.isLt)
  have heqP := Polynomial.eq_of_natDegree_lt_card_of_eval_eq (toPoly c₁) (toPoly c₂)
    (α.injective.comp Subtype.val_injective)
    (fun j => by simpa [toPoly, Polynomial.eval_finsetSum, polyEval] using heq j.val j.property)
    (Fintype.card_coe S ▸ (max_le (hdeg c₁) (hdeg c₂)).trans_lt hS)
  exact funext fun d => by
    simpa [toPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] using
      congrArg (·.coeff d.val) heqP

/-- Asymmetric degree-`(t, t)` bivariate polynomial over `K`:
`f(X, Y) = ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), coeff i j * X ^ i * Y ^ j`. -/
@[ext]
structure BivarPoly (K : Type*) (t : ℕ) where
  /-- Coefficient of `X^i * Y^j`. -/
  coeff : Fin (t + 1) → Fin (t + 1) → K
  deriving @[expose] DecidableEq

namespace BivarPoly

/-- Constant term `f(0, 0)`, representing the dealer's secret. -/
@[expose] def secret {K : Type*} {t : ℕ} (f : BivarPoly K t) : K :=
  f.coeff 0 0

/-- Row polynomial `P_x(Y) = f(x, Y)` as a degree-`≤ t` coefficient vector. -/
@[expose] def rowVec {K : Type*} [Semiring K] {t : ℕ} (f : BivarPoly K t) (x : K) :
    Fin (t + 1) → K :=
  fun j => ∑ i : Fin (t + 1), f.coeff i j * x ^ i.val

/-- Column polynomial `Q_y(X) = f(X, y)` as a degree-`≤ t` coefficient vector. -/
@[expose] def colVec {K : Type*} [Semiring K] {t : ℕ} (f : BivarPoly K t) (y : K) :
    Fin (t + 1) → K :=
  fun i => ∑ j : Fin (t + 1), f.coeff i j * y ^ j.val

/-- Pairwise consistency of any bivariate polynomial: `P_x(y) = Q_y(x)`. -/
theorem polyEval_rowVec_eq_colVec {K : Type*} [CommSemiring K] {t : ℕ} (f : BivarPoly K t)
    (x y : K) : polyEval (f.rowVec x) y = polyEval (f.colVec y) x := by
  simp only [polyEval, rowVec, colVec, sum_mul]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

instance {K : Type*} [Add K] {t : ℕ} : Add (BivarPoly K t) where
  add f g := ⟨fun i j => f.coeff i j + g.coeff i j⟩

instance {K : Type*} [SMul K K] {t : ℕ} : SMul K (BivarPoly K t) where
  smul c f := ⟨fun i j => c • f.coeff i j⟩

end BivarPoly

/-- Lagrange-interpolated degree-`(t, t)` bivariate polynomial matching `rows k` at `X = α k`
for all `k ∈ S` when `S.card = t + 1` ([FeldmanMicali1997], Lemma 2, pp. 899–900). -/
noncomputable def bivarInterpolate {P K : Type*} [DecidableEq P] [Field K] {t : ℕ}
    (S : Finset P) (α : P ↪ K) (rows : P → Fin (t + 1) → K) : BivarPoly K t where
  coeff a b := ∑ k ∈ S, (Lagrange.basis S α k).coeff a.val * rows k b

/-- Interpolating on `S` (`S.card = t + 1`) reproduces `rows k` at every node `k ∈ S`. -/
theorem rowVec_bivarInterpolate {P K : Type*} [DecidableEq P] [Field K] {t : ℕ}
    {S : Finset P} (hS : S.card = t + 1) (α : P ↪ K) (rows : P → Fin (t + 1) → K)
    {k : P} (hk : k ∈ S) :
    (bivarInterpolate S α rows).rowVec (α k) = rows k := by
  funext b
  simp only [BivarPoly.rowVec, bivarInterpolate, sum_mul]
  rw [sum_comm, sum_congr (g := fun l => (Lagrange.basis S α l).eval (α k) * rows l b) rfl
      fun l hl => by
        have hdeg : (Lagrange.basis S α l).natDegree < t + 1 := Nat.lt_succ_of_le <|
          (Polynomial.natDegree_le_iff_degree_le.mpr
            (Lagrange.degree_basis (s := S) (v := α) α.injective.injOn hl).le).trans (by omega)
        simp_rw [mul_right_comm _ (rows l b), ← sum_mul,
          Fin.sum_univ_eq_sum_range (fun i => (Lagrange.basis S α l).coeff i * (α k) ^ i),
          ← Polynomial.eval_eq_sum_range' hdeg],
    sum_eq_single k (fun l _ hlk => by rw [Lagrange.eval_basis_of_ne hlk hk, zero_mul])
      (fun h => absurd hk h), Lagrange.eval_basis_self α.injective.injOn hk, one_mul]

/-- Uniqueness of a degree-`(t, t)` bivariate polynomial from `t + 1` row polynomials
([FeldmanMicali1997], Lemma 2, pp. 899–900). -/
theorem bivarPoly_eq_of_rowVec_eq_on {P K : Type*} [Field K] {t : ℕ}
    {S : Finset P} (hS : t + 1 ≤ S.card) (α : P ↪ K) {f₁ f₂ : BivarPoly K t}
    (heq : ∀ k ∈ S, f₁.rowVec (α k) = f₂.rowVec (α k)) :
    f₁ = f₂ :=
  BivarPoly.ext <| funext₂ fun a b => congrFun (polyVec_eq_of_eval_eq_on hS α fun k hk => by
    simpa [polyEval, BivarPoly.rowVec] using congrFun (heq k hk) b) a

/-- Algebraic building block combining Lemma 2 ([Feldman and Micali][FeldmanMicali1997], §6.3,
pp. 899–900) with Claim T2-1 (p. 903): any pairwise-consistent family of row and column
degree-`≤ t` polynomials on `G` with `t + 1 ≤ G.card` uniquely determines a bivariate polynomial
`f : BivarPoly K t` matching all rows and columns on `G`. -/
theorem existsUnique_bivarPoly_of_consistent {P K : Type*} [Field K] {t : ℕ}
    {G : Finset P} (hG : t + 1 ≤ G.card) (α : P ↪ K)
    (rows cols : P → Fin (t + 1) → K)
    (hcons : ∀ i ∈ G, ∀ j ∈ G, polyEval (rows i) (α j) = polyEval (cols j) (α i)) :
    ∃! f : BivarPoly K t, ∀ i ∈ G, f.rowVec (α i) = rows i ∧ f.colVec (α i) = cols i := by
  classical
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG
  let f := bivarInterpolate S α rows
  have hGcol (j : P) (hj : j ∈ G) : f.colVec (α j) = cols j := polyVec_eq_of_eval_eq_on
    hScard.symm.le α fun k hk => by rw [← f.polyEval_rowVec_eq_colVec,
      rowVec_bivarInterpolate hScard α rows hk, hcons k (hSG hk) j hj]
  have hGrow (i : P) (hi : i ∈ G) : f.rowVec (α i) = rows i := polyVec_eq_of_eval_eq_on hG α
    fun j hj => by rw [f.polyEval_rowVec_eq_colVec, hGcol j hj, hcons i hi j hj]
  exact ⟨f, fun i hi => ⟨hGrow i hi, hGcol i hi⟩, fun g hg =>
    bivarPoly_eq_of_rowVec_eq_on hG α fun i hi => (hg i hi).1.trans (hGrow i hi).symm⟩

/-! ### 2. Protocol `GradedSV` and `GradedR` Definitions (§6.3, pp. 901–902) -/

/-- Pair `(P_i, Q_i)` of row and column degree-`≤ t` share polynomials over `K`. -/
@[ext]
structure SharePair (K : Type*) (t : ℕ) where
  /-- Row share polynomial `P_i(Y) = f(α i, Y)`. -/
  row : Fin (t + 1) → K
  /-- Column share polynomial `Q_i(X) = f(X, α i)`. -/
  col : Fin (t + 1) → K
  deriving @[expose] DecidableEq

instance {K : Type*} [Zero K] {t : ℕ} : Inhabited (SharePair K t) :=
  ⟨⟨0, 0⟩⟩

/-- Byzantine message table for a single `Gradecast` invocation (rounds 1–3 only); the honest
sender's input is supplied by the enclosing protocol. -/
structure ByzGradecastTable (P Val : Type*) where
  /-- Per-receiver round-1 values injected when the gradecast sender is faulty. -/
  byzR1 : P → Option Val
  /-- Round-2 echo messages injected by faulty parties `s ∈ F`. -/
  byzR2 : P → P → Option Val
  /-- Round-3 vote messages injected by faulty parties `s ∈ F`. -/
  byzR3 : P → P → Option Val

/-- Assemble a full `GradecastSchedule` from a protocol-determined honest `dealerInput` and a
Byzantine message table. -/
@[expose] def ByzGradecastTable.toSchedule {P Val : Type*} (tbl : ByzGradecastTable P Val)
    (dealerInput : Option Val) : GradecastSchedule P Val where
  dealerInput := dealerInput
  byzR1 := tbl.byzR1
  byzR2 := tbl.byzR2
  byzR3 := tbl.byzR3

/-- Byzantine message tables for Steps 2–9 of `GradedSV` (independent of the honest dealer's
polynomial `dealerPoly`). -/
structure GradedSVByz (P K : Type*) (t : ℕ) where
  /-- Step-2 shares sent by a faulty dealer to each party. -/
  byzStep2 : P → Option (SharePair K t)
  /-- Step-3 values `Q_j(α i)` sent by faulty party `j` to `i`. -/
  byzStep3 : P → P → Option K
  /-- Step-4 Byzantine gradecast tables for `k`'s gradecast of `disagree(j)`. -/
  byzStep4 : P → P → ByzGradecastTable P Unit
  /-- Step-5 Byzantine gradecast tables for the dealer's reply to `(k, j)`. -/
  byzStep5 : P → P → ByzGradecastTable P K
  /-- Step-6 Byzantine gradecast tables for `s`'s gradecast of `badshare`. -/
  byzStep6 : P → ByzGradecastTable P Unit
  /-- Step-7 Byzantine gradecast tables for the dealer's share reveal for `s`. -/
  byzStep7 : P → ByzGradecastTable P (SharePair K t)
  /-- Step-8 `badshare` flags sent by faulty `s` to `i`. -/
  byzStep8 : P → P → Bool
  /-- Step-9 `recoverable` flags sent by faulty `s` to `i`. -/
  byzStep9 : P → P → Bool

/-- Complete execution schedule for `GradedSV`: the honest dealer's bivariate polynomial paired
with the Byzantine message tables `byz`. -/
structure GradedSVSchedule (P K : Type*) (t : ℕ) where
  /-- Degree-`(t, t)` bivariate polynomial chosen by an honest dealer. -/
  dealerPoly : BivarPoly K t
  /-- Byzantine message tables for Steps 2–9. -/
  byz : GradedSVByz P K t

/-- Byzantine message schedule for `GradedR` Step 1: shares sent by faulty `j` to `i`. -/
structure GradedRSchedule (P K : Type*) (t : ℕ) where
  /-- Shares distributed by faulty party `j` to receiver `i` in `GradedR` Step 1. -/
  byzShare : P → P → Option (SharePair K t)

section Protocol

variable {P K : Type*} [Fintype P] [DecidableEq P] [Field K] [DecidableEq K]

/-- Step 2 of `GradedSV`: share pair received by party `i` from `dealer`. -/
@[expose] def step2Share {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Option (SharePair K t) :=
  if dealer ∈ F then sched.byz.byzStep2 i
  else some ⟨sched.dealerPoly.rowVec (α i), sched.dealerPoly.colVec (α i)⟩

/-- Step 3 of `GradedSV`: value received by `i` from `j` (honest `j` sends `Q_j(α i)`). -/
@[expose] def step3Val {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i j : P) : Option K :=
  if j ∈ F then sched.byz.byzStep3 j i
  else (step2Share α F dealer sched j).map fun sp => polyEval sp.col (α i)

/-- Step 4 honest input: party `k` gradecasts `disagree(j)` (`some ()`) iff `P_k(α j) ≠ Q_j(α k)`
or either share/value is missing. -/
@[expose] def step4DisagreeInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j : P) : Option Unit :=
  match step2Share α F dealer sched k, step3Val α F dealer sched k j with
  | some sp, some v => if polyEval sp.row (α j) = v then none else some ()
  | _, _ => some ()

/-- Step 4 Gradecast output at party `i` for `k`'s gradecast of `disagree(j)`. -/
@[expose] def step4Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j i : P) : GradecastOutput Unit :=
  gradecastOutput F k t
    ((sched.byz.byzStep4 k j).toSchedule (step4DisagreeInput α F dealer sched k j)) i

/-- Step 5 honest dealer input: if `dealer` heard (`grade ≥ 1`) `disagree(j)` from `k` in Step 4,
it gradecasts `f(α k, α j) = Q_j(α k)`. -/
@[expose] def step5DealerInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j : P) : Option K :=
  if 1 ≤ (step4Out α F dealer sched k j dealer).grade.val then
    some (polyEval (sched.dealerPoly.colVec (α j)) (α k))
  else none

/-- Step 5 Gradecast output at party `i` for the dealer's response to `(k, j)`. -/
@[expose] def step5Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j i : P) : GradecastOutput K :=
  @gradecastOutput P K _ _ _ ⟨0⟩ F dealer t
    ((sched.byz.byzStep5 k j).toSchedule (step5DealerInput α F dealer sched k j)) i

/-- Step 6 honest input: party `i` gradecasts `badshare` (`some ()`) if for some `(k, j)` it
accepted `disagree(j)` from `k` in Step 4 and either failed to accept the dealer's Step-5 reply or
found it inconsistent with its own share (`k = i` or `j = i`). -/
@[expose] def step6BadshareInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Option Unit :=
  if ∃ k j : P, (step4Out α F dealer sched k j i).grade = 2 ∧
      ((step5Out α F dealer sched k j i).grade ≠ 2 ∨
       (k = i ∧ (match step2Share α F dealer sched i with
         | none => true
         | some sp => decide (polyEval sp.row (α j) ≠ (step5Out α F dealer sched k j i).val)) =
           true) ∨
       (j = i ∧ (match step2Share α F dealer sched i with
         | none => true
         | some sp => decide (polyEval sp.col (α k) ≠ (step5Out α F dealer sched k j i).val)) =
           true))
  then some () else none

/-- Step 6 Gradecast output at party `i` for party `s`'s `badshare` gradecast. -/
@[expose] def step6Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (s i : P) : GradecastOutput Unit :=
  gradecastOutput F s t
    ((sched.byz.byzStep6 s).toSchedule (step6BadshareInput α F dealer sched s)) i

/-- Step 7 honest dealer input: if `dealer` heard (`grade ≥ 1`) `badshare` from `s` in Step 6, it
gradecasts `s`'s share pair `(P_s, Q_s)`. -/
@[expose] def step7DealerInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (s : P) : Option (SharePair K t) :=
  if 1 ≤ (step6Out α F dealer sched s dealer).grade.val then
    some ⟨sched.dealerPoly.rowVec (α s), sched.dealerPoly.colVec (α s)⟩
  else none

/-- Step 7 Gradecast output at party `i` for the dealer's share reveal for `s`. -/
@[expose] def step7Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (s i : P) : GradecastOutput (SharePair K t) :=
  gradecastOutput F dealer t
    ((sched.byz.byzStep7 s).toSchedule (step7DealerInput α F dealer sched s)) i

/-- Step 8 honest predicate: party `i` distributes `badshare` (`true`) iff (a) it gradecasted
`badshare` in Step 6, (b) it accepted `badshare` from strictly more than `t` parties in Step 6, or
(c) some party `j` whose Step-6 `badshare` it accepted lacks an accepted, consistent Step-7
reveal from the dealer. -/
@[expose] def step8BadshareHonest {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Bool :=
  (step6BadshareInput α F dealer sched i).isSome ||
  decide (t < (Finset.univ.filter fun j : P => (step6Out α F dealer sched j i).grade = 2).card) ||
  decide (∃ j : P, (step6Out α F dealer sched j i).grade = 2 ∧
    ((step7Out α F dealer sched j i).grade ≠ 2 ∨
     (match step2Share α F dealer sched i with
      | none => true
      | some sp =>
          decide (polyEval sp.col (α j) ≠ polyEval (step7Out α F dealer sched j i).val.row (α i) ∨
            polyEval sp.row (α j) ≠ polyEval (step7Out α F dealer sched j i).val.col (α i))) =
       true))

/-- Step 8 inbox of receiver `i` indexed by sender `s`. -/
@[expose] def step8Inbox {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i s : P) : Bool :=
  if s ∈ F then sched.byz.byzStep8 s i else step8BadshareHonest α F dealer sched s

/-- Step 9 honest predicate: party `i` distributes `recoverable` (`true`) iff at most `t` senders
sent `badshare` in Step 8. -/
@[expose] def step9RecoverableHonest {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Bool :=
  decide ((Finset.univ.filter fun s : P => step8Inbox α F dealer sched i s = true).card ≤ t)

/-- Step 9 inbox of receiver `i` indexed by sender `s`. -/
@[expose] def step9Inbox {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i s : P) : Bool :=
  if s ∈ F then sched.byz.byzStep9 s i else step9RecoverableHonest α F dealer sched s

/-- Step 10 (`GradedSV` output): party `i`'s verification grade in `{0, 1, 2}`:
- `2` if at least `Fintype.card P - t` parties sent `recoverable` in Step 9;
- `1` otherwise if at least `t + 1` parties sent `recoverable`;
- `0` otherwise. -/
@[expose] def gradedSVOutput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Fin 3 :=
  let cnt := (Finset.univ.filter fun s : P => step9Inbox α F dealer sched i s = true).card
  if Fintype.card P - t ≤ cnt then 2
  else if t + 1 ≤ cnt then 1
  else 0

/-- `GradedR` Step 1–2 final share view of party `i` for party `j`: overrides `j`'s Step-1
distributed share with the dealer's Step-7 reveal whenever `i` accepted `badshare` from `j` in
Step 6 and heard (`grade ≥ 1`) the dealer in Step 7. -/
@[expose] def finalShareView {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i j : P) :
    Option (SharePair K t) :=
  if (step6Out α F dealer sched j i).grade = 2 ∧
      1 ≤ (step7Out α F dealer sched j i).grade.val then
    some (step7Out α F dealer sched j i).val
  else if j ∈ F then rsched.byzShare j i
  else step2Share α F dealer sched j

/-- `GradedR` Step 2 consistency count for party `j` in `i`'s view: number of parties `k` whose
final column share agrees with `j`'s final row share at `(α j, α k)`. -/
@[expose] def recoverCount {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i j : P) : ℕ :=
  (Finset.univ.filter fun k : P =>
    (match finalShareView α F dealer sched rsched i j,
        finalShareView α F dealer sched rsched i k with
    | some spj, some spk => decide (polyEval spj.row (α k) = polyEval spk.col (α j))
    | _, _ => false) = true).card

/-- Candidate set of parties achieving at least `Fintype.card P - t` consistency votes in `i`'s
`GradedR` view. -/
@[expose] def recoverCandidates {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i : P) : Finset P :=
  Finset.univ.filter fun k : P => Fintype.card P - t ≤ recoverCount α F dealer sched rsched i k

/-- Output of `GradedR` for party `i`: if `t + 1 ≤ (recoverCandidates ... i).card`, interpolates
the bivariate polynomial from a `(t + 1)`-subset of `recoverCandidates` and outputs `F(0, 0)`;
otherwise outputs `0`. -/
noncomputable def gradedROutput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i : P) : K :=
  if h : t + 1 ≤ (recoverCandidates α F dealer sched rsched i).card then
    let S := (Finset.exists_subset_card_eq h).choose
    (bivarInterpolate S α fun k =>
      (finalShareView α F dealer sched rsched i k).elim 0 SharePair.row).secret
  else 0

/-! ### 3. Static-Fault Intermediate Steps for Properties 1–3 of Theorem 2 (pp. 896–897, 900–905) -/

private theorem gradecast_heard_of_acc {Val : Type*} [DecidableEq Val] [Inhabited Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    {d : P} {sched : GradecastSchedule P Val} {i j : P}
    (h2 : (gradecastOutput F d t sched i).grade = 2) :
    1 ≤ (gradecastOutput F d t sched j).grade.val :=
  Nat.le_of_succ_le_succ (by simpa [h2] using grade_gap_le_one h3t hF d sched i j)

private theorem gradecast_ne_two_of_none {Val : Type*} [DecidableEq Val] [Inhabited Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    {d : P} (hd : d ∉ F) {sched : GradecastSchedule P Val}
    (hnone : sched.dealerInput = none) (i : P) :
    (gradecastOutput F d t sched i).grade ≠ 2 := by
  simp [gradecastOutput_eq_zero_of_none h3t hF hd sched hnone i]

private theorem gradecast_not_pos_of_none {Val : Type*} [DecidableEq Val] [Inhabited Val]
    {t : ℕ} (h3t : 3 * t < Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    {d : P} (hd : d ∉ F) {sched : GradecastSchedule P Val}
    (hnone : sched.dealerInput = none) (i : P) :
    ¬ 1 ≤ (gradecastOutput F d t sched i).grade.val := by
  simp [gradecastOutput_eq_zero_of_none h3t hF hd sched hnone i]

private theorem gradecastOutput_congr_of_notMem {Val : Type*} [DecidableEq Val] [Inhabited Val]
    {F : Finset P} (d : P) (t : ℕ) (tbl : ByzGradecastTable P Val)
    {inp₁ inp₂ : Option Val} (h : d ∉ F → inp₁ = inp₂) (i : P) :
    gradecastOutput F d t (tbl.toSchedule inp₁) i =
      gradecastOutput F d t (tbl.toSchedule inp₂) i := by
  by_cases hd : d ∈ F
  · have h2 : round2Inbox F d (tbl.toSchedule inp₁) = round2Inbox F d (tbl.toSchedule inp₂) :=
      funext₂ fun _ _ => by simp [round2Inbox, round1Inbox, ByzGradecastTable.toSchedule, hd]
    exact congrArg (decideOutput t) (funext fun _ => by
      simp only [round3Inbox, round3HonestVote, h2]
      rfl)
  · rw [h hd]

/-- Static-fault intermediate step toward Property 1 (Semiunanimity) of Theorem 2
([Feldman and Micali][FeldmanMicali1997], Definition 13(1) and Theorem 2, pp. 896, 900, 902;
adaptive corruption and expected polynomial time remain open under `#11037`): if
`3 * t < Fintype.card P`, `F.card ≤ t`, and any party `i` outputs verification grade `2`, then
every party `j` outputs verification grade at least `1`. -/
theorem gradedSV_semiunanimity {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {i : P} (hi : gradedSVOutput α F dealer sched i = 2) (j : P) :
    1 ≤ (gradedSVOutput α F dealer sched j).val := by
  have hle := (card_filter_le_sdiff_add (F := F) (m := step9Inbox α F dealer sched i)
    (g := step9Inbox α F dealer sched j) (fun s hs => by simp [step9Inbox, hs]) true).trans
    (Nat.add_le_add_right (card_le_card (filter_subset_filter _ sdiff_subset)) _)
  dsimp only [gradedSVOutput] at hi ⊢
  split_ifs at hi ⊢ <;> first | decide | omega

private theorem honestDealer_step6_none {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    (sched : GradedSVSchedule P K t) (i : P) :
    step6BadshareInput α F dealer sched i = none := by
  let _ : Inhabited K := ⟨0⟩
  simp only [step6BadshareInput, ite_eq_right_iff, reduceCtorEq, imp_false, not_exists, not_and]
  intro k j h4acc hfail
  have h5acc : step5Out α F dealer sched k j i =
      ⟨polyEval (sched.dealerPoly.colVec (α j)) (α k), 2⟩ := validity h3t hF hd _ (by
    simp [ByzGradecastTable.toSchedule, step5DealerInput,
      show 1 ≤ (step4Out α F dealer sched k j dealer).grade.val from
        gradecast_heard_of_acc h3t hF h4acc]) i
  rcases hfail with h5ne | ⟨rfl, hrow⟩ | ⟨rfl, hcol⟩ <;>
    simp_all [step2Share, sched.dealerPoly.polyEval_rowVec_eq_colVec]

private theorem honestDealer_step8_false {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    (sched : GradedSVSchedule P K t) (i : P) :
    step8BadshareHonest α F dealer sched i = false := by
  have h6none := honestDealer_step6_none h3t α hF hd sched
  simp only [step8BadshareHonest, h6none i, Option.isSome_none, Bool.false_or,
    Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_exists, not_and]
  refine ⟨(card_le_card fun j hj => by_contra fun hjF =>
    gradecast_ne_two_of_none h3t hF hjF (h6none j) i (mem_filter.mp hj).2).trans hF,
    fun j h6acc hbad => ?_⟩
  have h7acc : step7Out α F dealer sched j i =
      ⟨⟨sched.dealerPoly.rowVec (α j), sched.dealerPoly.colVec (α j)⟩, 2⟩ := validity h3t hF hd _
    (by simp [ByzGradecastTable.toSchedule, step7DealerInput,
      show 1 ≤ (step6Out α F dealer sched j dealer).grade.val from
        gradecast_heard_of_acc h3t hF h6acc]) i
  rcases hbad with h7ne | hne <;>
    simp_all [step2Share, sched.dealerPoly.polyEval_rowVec_eq_colVec]

/-- Static-fault intermediate step toward Property 2 (Acceptance of good secrets) of Theorem 2
([Feldman and Micali][FeldmanMicali1997], Definition 13(2) and Theorem 2, pp. 897, 900–902;
adaptive corruption and expected polynomial time remain open under `#11037`): when
`3 * t < Fintype.card P`, `F.card ≤ t`, and the dealer is honest (`dealer ∉ F`), every party `i`
outputs verification grade `2`. -/
theorem gradedSV_acceptance {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    (sched : GradedSVSchedule P K t) (i : P) :
    gradedSVOutput α F dealer sched i = 2 := by
  have hcnt : Fintype.card P - t ≤ (univ.filter (step9Inbox α F dealer sched i · = true)).card := by
    refine (show Fintype.card P - t ≤ (univ \ F).card by finset_card).trans
      (card_le_card fun s h => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    simp only [step9Inbox, (mem_sdiff.1 h).2, ↓reduceIte, step9RecoverableHonest, decide_eq_true_eq]
    refine (card_le_card fun u hu => by_contra fun huF => ?_).trans hF
    simp [step8Inbox, huF, honestDealer_step8_false h3t α hF hd sched u] at hu
  simp [gradedSVOutput, hcnt]

private theorem step2Share_isSome_of_step6_none {t : ℕ} (h3t : 3 * t < Fintype.card P) {α : P ↪ K}
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} {sched : GradedSVSchedule P K t}
    {g : P} (hg : g ∉ F) (h6 : step6BadshareInput α F dealer sched g = none) :
    ∃ sp, step2Share α F dealer sched g = some sp := by
  cases h2 : step2Share α F dealer sched g with
  | some sp => exact ⟨sp, rfl⟩
  | none =>
      have h4acc : (step4Out α F dealer sched g g g).grade = 2 := congrArg GradecastOutput.grade
        (validity h3t hF hg _ (v := ())
          (by simp [ByzGradecastTable.toSchedule, step4DisagreeInput, h2]) g)
      simp only [step6BadshareInput, ite_eq_right_iff, reduceCtorEq, imp_false, not_exists] at h6
      exact absurd h4acc (by simpa [h2] using h6 g g)

private theorem step2Share_consistent_of_step6_none {t : ℕ} (h3t : 3 * t < Fintype.card P)
    {α : P ↪ K} {F : Finset P} (hF : F.card ≤ t) {dealer : P} {sched : GradedSVSchedule P K t}
    {i j : P} (hi : i ∉ F) (hj : j ∉ F)
    (h6i : step6BadshareInput α F dealer sched i = none)
    (h6j : step6BadshareInput α F dealer sched j = none)
    {spi spj : SharePair K t}
    (h2i : step2Share α F dealer sched i = some spi)
    (h2j : step2Share α F dealer sched j = some spj) :
    polyEval spi.row (α j) = polyEval spj.col (α i) := by
  let _ : Inhabited K := ⟨0⟩
  by_contra hneq
  have h4 (p : P) : (step4Out α F dealer sched i j p).grade = 2 :=
    congrArg GradecastOutput.grade (validity h3t hF hi _ (v := ())
      (by simp [ByzGradecastTable.toSchedule, step4DisagreeInput, step3Val, hj, h2i, h2j, hneq]) p)
  simp only [step6BadshareInput, ite_eq_right_iff, reduceCtorEq, imp_false, not_exists, not_and,
    not_or, not_not] at h6i h6j
  obtain ⟨⟨h5ig, h5iv, -⟩, ⟨h5jg, -, h5jv⟩⟩ := And.intro (h6i i j (h4 i)) (h6j i j (h4 j))
  obtain ⟨hi5, hj5⟩ := And.intro (h5iv rfl) (h5jv rfl)
  simp only [h2i, h2j, decide_eq_true_eq, not_ne_iff] at hi5 hj5
  exact hneq (hi5.trans ((agreement_of_pos_grade h3t hF dealer _
    (gradecast_heard_of_acc h3t hF h5ig) (gradecast_heard_of_acc h3t hF h5jg)).trans hj5.symm))

private theorem step6_none_of_step8_false {t : ℕ} {α : P ↪ K} {F : Finset P} {dealer : P}
    {sched : GradedSVSchedule P K t} {g : P}
    (h8 : step8BadshareHonest α F dealer sched g = false) :
    step6BadshareInput α F dealer sched g = none := by
  simp_all [step8BadshareHonest]

/-- Static-fault intermediate step for Claim T2-3 ([Feldman and Micali][FeldmanMicali1997], §6.3,
pp. 903–904; `#11037`): if at least `t + 1` honest parties are satisfied at Step 8 and `FS` fits
every satisfied honest party's Step-2 share, then under any `GradedR` schedule `rsched`, every
party `G`'s `finalShareView` of every honest party `g ∉ F` equals
`some ⟨FS.rowVec (α g), FS.colVec (α g)⟩`. -/
theorem finalShareView_eq_of_satisfied {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {FS : BivarPoly K t}
    (hSatCard : t + 1 ≤ ((Finset.univ \ F).filter fun g =>
      step8BadshareHonest α F dealer sched g = false).card)
    (hFSfit : ∀ i ∈ (Finset.univ \ F).filter
        (fun g => step8BadshareHonest α F dealer sched g = false),
      FS.rowVec (α i) = (step2Share α F dealer sched i).elim 0 SharePair.row ∧
      FS.colVec (α i) = (step2Share α F dealer sched i).elim 0 SharePair.col)
    (rsched : GradedRSchedule P K t) (G : P) {g : P} (hgF : g ∉ F) :
    finalShareView α F dealer sched rsched G g = some ⟨FS.rowVec (α g), FS.colVec (α g)⟩ := by
  let Sat := (univ \ F).filter fun g => step8BadshareHonest α F dealer sched g = false
  have hhon {i : P} (hi : i ∈ Sat) : i ∉ F := (mem_sdiff.mp (mem_filter.mp hi).1).2
  have hSat6 {i : P} (hi : i ∈ Sat) := step6_none_of_step8_false (mem_filter.mp hi).2
  have hSat2 {i : P} (hi : i ∈ Sat) :
      step2Share α F dealer sched i = some ⟨FS.rowVec (α i), FS.colVec (α i)⟩ := by
    obtain ⟨spi, h2i⟩ := step2Share_isSome_of_step6_none h3t hF (hhon hi) (hSat6 hi)
    simpa [h2i, SharePair.ext_iff] using And.imp Eq.symm Eq.symm (hFSfit i hi)
  obtain ⟨spg, hview, hcons⟩ : ∃ spg : SharePair K t,
      finalShareView α F dealer sched rsched G g = some spg ∧
      ∀ i ∈ Sat, polyEval (FS.colVec (α i)) (α g) = polyEval spg.row (α i) ∧
        polyEval (FS.rowVec (α i)) (α g) = polyEval spg.col (α i) := by
    rcases h6 : step6BadshareInput α F dealer sched g with _ | ⟨⟩
    · obtain ⟨spg, h2g⟩ := step2Share_isSome_of_step6_none h3t hF hgF h6
      exact ⟨spg, by simp [finalShareView, show (step6Out α F dealer sched g G).grade ≠ 2 from
        gradecast_ne_two_of_none h3t hF hgF h6 G, hgF, h2g], fun i hi =>
        ⟨(step2Share_consistent_of_step6_none h3t hF hgF (hhon hi) h6 (hSat6 hi) h2g
           (hSat2 hi)).symm,
         step2Share_consistent_of_step6_none h3t hF (hhon hi) hgF (hSat6 hi) h6 (hSat2 hi) h2g⟩⟩
    · have h6p (p : P) : (step6Out α F dealer sched g p).grade = 2 :=
        congrArg GradecastOutput.grade (validity h3t hF hgF _ h6 p)
      have hSat7 {i : P} (hi : i ∈ Sat) := by
        have hi8 := (mem_filter.mp hi).2
        simp only [step8BadshareHonest, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists,
          not_and, not_or, not_not] at hi8
        exact hi8.2 g (h6p i)
      obtain ⟨i₁, hi₁⟩ := card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos t) hSatCard)
      have h7G : 1 ≤ (step7Out α F dealer sched g G).grade.val :=
        gradecast_heard_of_acc h3t hF (hSat7 hi₁).1
      exact ⟨(step7Out α F dealer sched g G).val, by simp [finalShareView, h6p G, h7G],
        fun i hi => by
          have h7eq : (step7Out α F dealer sched g i).val = (step7Out α F dealer sched g G).val :=
            agreement_of_pos_grade h3t hF dealer _
              (gradecast_heard_of_acc h3t hF (j := i) (hSat7 hi).1) h7G
          simpa [hSat2 hi, h7eq] using (hSat7 hi).2⟩
  exact hview ▸ congrArg some (SharePair.ext
    (polyVec_eq_of_eval_eq_on hSatCard α fun i hi =>
      (hcons i hi).1.symm.trans (FS.polyEval_rowVec_eq_colVec ..).symm)
    (polyVec_eq_of_eval_eq_on hSatCard α fun i hi =>
      (hcons i hi).2.symm.trans (FS.polyEval_rowVec_eq_colVec ..)))

/-- Static-fault intermediate step for Claim T2-4 and `GradedR` recovery
([Feldman and Micali][FeldmanMicali1997], §6.3, p. 904; `#11037`): if every honest party's
`finalShareView` in party `G`'s view lies on `FS`, then every `k ∈ recoverCandidates ... G` has
row polynomial `FS.rowVec (α k)`, every honest party lies in `recoverCandidates`, and
`gradedROutput ... G = FS.secret`. -/
theorem gradedR_output_eq_of_honest_finalShareView {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    (rsched : GradedRSchedule P K t) (G : P) {FS : BivarPoly K t}
    (hT23 : ∀ g ∉ F,
      finalShareView α F dealer sched rsched G g = some ⟨FS.rowVec (α g), FS.colVec (α g)⟩) :
    gradedROutput α F dealer sched rsched G = FS.secret := by
  have hT24 (k : P) (hk : k ∈ recoverCandidates α F dealer sched rsched G) :
      (finalShareView α F dealer sched rsched G k).elim 0 SharePair.row = FS.rowVec (α k) := by
    let M := univ.filter fun j => (match finalShareView α F dealer sched rsched G k,
        finalShareView α F dealer sched rsched G j with
      | some spk, some spj => decide (polyEval spk.row (α j) = polyEval spj.col (α k))
      | _, _ => false) = true
    have hMcard : Fintype.card P - t ≤ M.card := (mem_filter.mp hk).2
    have hMH : t + 1 ≤ (M \ F).card := by finset_card
    cases hvk : finalShareView α F dealer sched rsched G k with
    | none => simp [M, hvk] at hMH
    | some spk =>
      exact polyVec_eq_of_eval_eq_on hMH α fun j hj => by
        simpa [M, hvk, hT23 j (mem_sdiff.mp hj).2, FS.polyEval_rowVec_eq_colVec] using
          (mem_filter.mp (mem_sdiff.mp hj).1).2
  have hHsub : univ \ F ⊆ recoverCandidates α F dealer sched rsched G := fun g hg =>
    mem_filter.mpr ⟨mem_univ _, (show Fintype.card P - t ≤ (univ \ F).card by finset_card).trans
      (card_le_card fun j hj => by
        simp [hT23 _ (mem_sdiff.1 hg).2, hT23 _ (mem_sdiff.1 hj).2, FS.polyEval_rowVec_eq_colVec])⟩
  have hCands : t + 1 ≤ (recoverCandidates α F dealer sched rsched G).card := by finset_card
  simp only [gradedROutput, hCands, ↓reduceDIte]
  obtain ⟨hSsub, hScard⟩ := (exists_subset_card_eq hCands).choose_spec
  exact congrArg BivarPoly.secret (bivarPoly_eq_of_rowVec_eq_on hScard.symm.le α fun k hk =>
    (rowVec_bivarInterpolate hScard α _ hk).trans (hT24 k (hSsub hk)))

/-- Static-fault intermediate step toward Property 3 (Verifiability) of Theorem 2
([Feldman and Micali][FeldmanMicali1997], Definition 13(3) and Theorem 2, pp. 897, 900, 902–905;
adaptive corruption and expected polynomial time remain open under `#11037`): whenever
`3 * t < Fintype.card P`, `F.card ≤ t`, and some party `i₀` outputs verification grade `≥ 1` at the
end of `GradedSV`, there exists a secret `a : K` determined solely by `GradedSV` such that for
every `GradedR` schedule `rsched` and every party `G : P` (in particular every honest party
`G ∉ F`), `gradedROutput ... rsched G = a`; moreover, if the dealer is honest (`dealer ∉ F`),
`a = sched.dealerPoly.secret`. -/
theorem gradedVSS_verifiability {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {i₀ : P} (hver : 1 ≤ (gradedSVOutput α F dealer sched i₀).val) :
    ∃ a : K,
      (∀ (rsched : GradedRSchedule P K t) (G : P),
        gradedROutput α F dealer sched rsched G = a) ∧
      (dealer ∉ F → a = sched.dealerPoly.secret) := by
  have h9cnt : t + 1 ≤ (univ.filter fun s => step9Inbox α F dealer sched i₀ s = true).card := by
    dsimp only [gradedSVOutput] at hver
    split_ifs at hver <;> omega
  obtain ⟨h₀, hh₀Mem, hh₀Hon⟩ : ∃ h₀ ∈ univ.filter
      (fun s => step9Inbox α F dealer sched i₀ s = true), h₀ ∉ F := by finset_card
  have hbad_le : ((univ \ F).filter (step8BadshareHonest α F dealer sched · = true)).card ≤ t :=
    (card_le_card (t := univ.filter (step8Inbox α F dealer sched h₀ · = true)) fun g hg =>
      mem_filter.mpr ⟨mem_univ _, by
        simp [step8Inbox, (mem_sdiff.mp (mem_filter.mp hg).1).2, (mem_filter.mp hg).2]⟩).trans
      (by simpa [step9Inbox, hh₀Hon, step9RecoverableHonest] using (mem_filter.mp hh₀Mem).2)
  have hSatCard : t + 1 ≤ ((univ \ F).filter fun g =>
      step8BadshareHonest α F dealer sched g = false).card := by finset_card
  obtain ⟨FS, hFSfit, hFSuniq⟩ := existsUnique_bivarPoly_of_consistent hSatCard α
    (fun i => (step2Share α F dealer sched i).elim 0 SharePair.row)
    (fun i => (step2Share α F dealer sched i).elim 0 SharePair.col) fun i hi j hj => by
      obtain ⟨⟨-, hiF⟩, h8i⟩ := And.imp_left mem_sdiff.1 (mem_filter.1 hi)
      obtain ⟨⟨-, hjF⟩, h8j⟩ := And.imp_left mem_sdiff.1 (mem_filter.1 hj)
      obtain ⟨si, h2i⟩ := step2Share_isSome_of_step6_none h3t hF hiF (step6_none_of_step8_false h8i)
      obtain ⟨sj, h2j⟩ := step2Share_isSome_of_step6_none h3t hF hjF (step6_none_of_step8_false h8j)
      simpa [h2i, h2j] using step2Share_consistent_of_step6_none h3t hF hiF hjF
        (step6_none_of_step8_false h8i) (step6_none_of_step8_false h8j) h2i h2j
  exact ⟨FS.secret, fun rsched G => gradedR_output_eq_of_honest_finalShareView h3t α hF dealer
      sched rsched G fun g hg => finalShareView_eq_of_satisfied h3t α hF dealer sched hSatCard
        hFSfit rsched G hg, fun hd =>
    congrArg BivarPoly.secret (hFSuniq sched.dealerPoly fun i _ => by simp [step2Share, hd]).symm⟩

/-! ### 4. Static-Fault Intermediate Steps for Property 4 (Unpredictability, pp. 897, 905–909) -/

/-- Non-secret coefficient index `(i, j) ≠ (0, 0)` of a degree-`(t, t)` bivariate polynomial. -/
abbrev BivarRandomIndex (t : ℕ) := { p : Fin (t + 1) × Fin (t + 1) // p ≠ (0, 0) }

/-- Non-secret coefficient randomness for sampling a uniform degree-`(t, t)` bivariate polynomial
with a prescribed secret `s = f(0, 0)`. -/
abbrev BivarRandomness (K : Type*) (t : ℕ) := BivarRandomIndex t → K

/-- Construct the bivariate polynomial with secret `s` and non-secret coefficients `r`. -/
@[expose] def BivarPoly.ofSecret {K : Type*} {t : ℕ} (s : K) (r : BivarRandomness K t) :
    BivarPoly K t where
  coeff i j := if h : (i, j) = (0, 0) then s else r ⟨(i, j), h⟩

@[simp] theorem BivarPoly.secret_ofSecret {K : Type*} {t : ℕ} (s : K) (r : BivarRandomness K t) :
    (BivarPoly.ofSecret s r).secret = s := by
  simp [BivarPoly.ofSecret, BivarPoly.secret]

/-- Complete adversarial observable view across Steps 2–9 of `GradedSV` for the corrupted set `F`:
Step-2 shares of `b ∈ F`, Step-3 messages delivered to `b ∈ F`, every honest Gradecast input across
Steps 4–7 (which determines all messages sent by honest parties inside those Gradecasts), and every
honest broadcast in Steps 8–9. -/
@[ext]
structure GradedSVAdvView (P K : Type*) (t : ℕ) (F : Finset P) where
  /-- Step-2 shares received by each faulty party `b ∈ F`. -/
  step2Shares : F → Option (SharePair K t)
  /-- Step-3 values delivered to each faulty party `b ∈ F` from every party `j`. -/
  step3ToAdv : F → P → Option K
  /-- Honest Step-4 `disagree` gradecast inputs for all `(k, j)`. -/
  step4Inputs : P → P → Option Unit
  /-- Honest Step-5 dealer gradecast inputs for all `(k, j)`. -/
  step5Inputs : P → P → Option K
  /-- Honest Step-6 `badshare` gradecast inputs for all `s`. -/
  step6Inputs : P → Option Unit
  /-- Honest Step-7 dealer gradecast inputs for all `s`. -/
  step7Inputs : P → Option (SharePair K t)
  /-- Honest Step-8 `badshare` broadcasts. -/
  step8Honest : P → Bool
  /-- Honest Step-9 `recoverable` broadcasts. -/
  step9Honest : P → Bool

/-- Extract the complete adversarial observable view of a `GradedSV` execution. -/
@[expose] def gradedSVAdvView {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) : GradedSVAdvView P K t F where
  step2Shares b := step2Share α F dealer sched b.val
  step3ToAdv b j := step3Val α F dealer sched b.val j
  step4Inputs k j := if k ∈ F then none else step4DisagreeInput α F dealer sched k j
  step5Inputs k j := if dealer ∈ F then none else step5DealerInput α F dealer sched k j
  step6Inputs s := if s ∈ F then none else step6BadshareInput α F dealer sched s
  step7Inputs s := if dealer ∈ F then none else step7DealerInput α F dealer sched s
  step8Honest s := if s ∈ F then false else step8BadshareHonest α F dealer sched s
  step9Honest s := if s ∈ F then false else step9RecoverableHonest α F dealer sched s

private theorem gradedSVAdvView_eq_of_shares_eq {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    {f₁ f₂ : BivarPoly K t}
    (hrow : ∀ b ∈ F, f₁.rowVec (α b) = f₂.rowVec (α b))
    (hcol : ∀ b ∈ F, f₁.colVec (α b) = f₂.colVec (α b))
    (byz : GradedSVByz P K t) :
    gradedSVAdvView α F dealer ⟨f₁, byz⟩ = gradedSVAdvView α F dealer ⟨f₂, byz⟩ := by
  have h6 := honestDealer_step6_none h3t α hF hd
  have h8 := honestDealer_step8_false h3t α hF hd
  have hstep4 (k : P) (_ : k ∉ F) (j : P) : step4DisagreeInput α F dealer ⟨f₁, byz⟩ k j =
      step4DisagreeInput α F dealer ⟨f₂, byz⟩ k j := by
    simp only [step4DisagreeInput, step2Share, step3Val, hd, ↓reduceIte]
    split_ifs with hj
    · cases byz.byzStep3 j k <;>
        simp [f₁.polyEval_rowVec_eq_colVec, f₂.polyEval_rowVec_eq_colVec, hcol j hj]
    · simp [f₁.polyEval_rowVec_eq_colVec, f₂.polyEval_rowVec_eq_colVec]
  refine GradedSVAdvView.ext
    (funext fun ⟨b, hb⟩ => by simp [gradedSVAdvView, step2Share, hd, hrow b hb, hcol b hb])
    (funext₂ fun ⟨b, hb⟩ j => by by_cases hj : j ∈ F <;>
      simp [gradedSVAdvView, step3Val, step2Share, hd, hj, ← f₁.polyEval_rowVec_eq_colVec,
        ← f₂.polyEval_rowVec_eq_colVec, hrow b hb])
    (funext₂ fun k j => by by_cases hk : k ∈ F <;> simp [gradedSVAdvView, hk, hstep4])
    (funext₂ fun k j => ?_) (funext fun s => by simp [gradedSVAdvView, h6])
    (funext fun s => ?_) (funext fun s => by simp [gradedSVAdvView, h8])
    (funext fun s => by simp [gradedSVAdvView, step9RecoverableHonest, step8Inbox, h8])
  · simp only [gradedSVAdvView, hd, ↓reduceIte, step5DealerInput, step4Out,
      gradecastOutput_congr_of_notMem k t (byz.byzStep4 k j) (fun hk => hstep4 k hk j) dealer]
    refine ite_congr rfl (fun hheard => ?_) (fun _ => rfl)
    by_cases hj : j ∈ F
    · simp [hcol j hj]
    · by_cases hk : k ∈ F
      · simp [← f₁.polyEval_rowVec_eq_colVec, ← f₂.polyEval_rowVec_eq_colVec, hrow k hk]
      · exact absurd hheard (gradecast_not_pos_of_none h3t hF hk (by
          simp [ByzGradecastTable.toSchedule, step4DisagreeInput, step2Share, step3Val, hd, hj,
            f₂.polyEval_rowVec_eq_colVec]) dealer)
  · simp only [gradedSVAdvView, hd, ↓reduceIte, step7DealerInput, step6Out,
      gradecastOutput_congr_of_notMem s t (byz.byzStep6 s)
        (fun _ => (h6 ⟨f₁, byz⟩ s).trans (h6 ⟨f₂, byz⟩ s).symm) dealer]
    refine ite_congr rfl (fun hheard => ?_) (fun _ => rfl)
    by_cases hs : s ∈ F
    · simp [hrow s hs, hcol s hs]
    · exact absurd hheard (gradecast_not_pos_of_none h3t hF hs (h6 ⟨f₂, byz⟩ s) dealer)

/-- Deterministic secret-shift invariance for a single honest-dealer `GradedSV` execution: for any
shift `δ : K`, there exists non-secret polynomial randomness `rΔ : BivarRandomness K t` (depending
only on `α`, `F`, and `δ`) such that shifting `(s, r) ↦ (s + δ, r + rΔ)` leaves every faulty party
`b ∈ F`'s Step-2 row and column shares unchanged and preserves `gradedSVAdvView` for every honest
dealer `dealer ∉ F` and every Byzantine table `byz : GradedSVByz P K t`. -/
theorem exists_gradedSV_secret_shift {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t) (δ : K) :
    ∃ rΔ : BivarRandomness K t,
      ∀ (s : K) (r : BivarRandomness K t),
        (∀ b ∈ F,
          (BivarPoly.ofSecret (s + δ) (r + rΔ)).rowVec (α b) =
            (BivarPoly.ofSecret s r).rowVec (α b) ∧
          (BivarPoly.ofSecret (s + δ) (r + rΔ)).colVec (α b) =
            (BivarPoly.ofSecret s r).colVec (α b)) ∧
        ∀ {dealer : P}, dealer ∉ F → ∀ byz : GradedSVByz P K t,
          gradedSVAdvView α F dealer ⟨BivarPoly.ofSecret (s + δ) (r + rΔ), byz⟩ =
            gradedSVAdvView α F dealer ⟨BivarPoly.ofSecret s r, byz⟩ := by
  let u := ((Lagrange.nodal F α).eval 0)⁻¹ • Lagrange.nodal F α
  let Δ : BivarPoly K t := ⟨fun i j => δ * (u.coeff i.val * u.coeff j.val)⟩
  let rΔ : BivarRandomness K t := fun idx => Δ.coeff idx.val.1 idx.val.2
  have hu0 : u.eval 0 = 1 := by
    simp [u, inv_mul_cancel₀ (Lagrange.eval_nodal_not_at_node fun i _ => (hα₀ i).symm)]
  have hdeg : u.natDegree < t + 1 := Nat.lt_succ_of_le <|
    (Polynomial.natDegree_smul_le _ _).trans (Lagrange.natDegree_nodal.le.trans hF)
  have hΔ0 (b : P) (hb : b ∈ F) (c : K) :
      ∑ i : Fin (t + 1), δ * (u.coeff i.val * c) * (α b) ^ i.val = 0 := by
    rw [show _ = δ * c * ∑ i : Fin (t + 1), u.coeff i.val * (α b) ^ i.val from
        (sum_congr rfl fun _ _ => by ring).trans (mul_sum ..).symm,
      Fin.sum_univ_eq_sum_range (fun i => u.coeff i * (α b) ^ i),
      ← Polynomial.eval_eq_sum_range' hdeg]
    simp [u, Lagrange.eval_nodal_at_node hb]
  have hcoeff (s : K) (r : BivarRandomness K t) (i j : Fin (t + 1)) :
      (BivarPoly.ofSecret (s + δ) (r + rΔ)).coeff i j =
        (BivarPoly.ofSecret s r).coeff i j + Δ.coeff i j := by
    simp only [BivarPoly.ofSecret, Pi.add_apply]
    split_ifs with h
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      simp [Δ, Polynomial.coeff_zero_eq_eval_zero, hu0]
    · rfl
  refine ⟨rΔ, fun s r => ?_⟩
  have hrow (b : P) (hb : b ∈ F) : (BivarPoly.ofSecret (s + δ) (r + rΔ)).rowVec (α b) =
      (BivarPoly.ofSecret s r).rowVec (α b) := funext fun j => by
    simp [BivarPoly.rowVec, hcoeff, add_mul, sum_add_distrib, Δ, hΔ0 b hb (u.coeff j.val)]
  have hcol (b : P) (hb : b ∈ F) : (BivarPoly.ofSecret (s + δ) (r + rΔ)).colVec (α b) =
      (BivarPoly.ofSecret s r).colVec (α b) := funext fun i => by
    simp only [BivarPoly.colVec, hcoeff, add_mul, sum_add_distrib, Δ]
    simp_rw [mul_comm (u.coeff i.val), hΔ0 b hb (u.coeff i.val), add_zero]
  exact ⟨fun b hb => ⟨hrow b hb, hcol b hb⟩,
    fun hd byz => gradedSVAdvView_eq_of_shares_eq h3t α hF hd hrow hcol byz⟩

/-- Static-fault intermediate step toward exact view invariance (Definition 13(4') and Theorem 2
Unpredictability, Claims T2-5–T2-7, [Feldman and Micali][FeldmanMicali1997], pp. 897, 900,
905–909; adaptive corruption and expected polynomial time remain open under `#11037`): when
`3 * t < Fintype.card P`, `F.card ≤ t`, `dealer ∉ F`, and `[Fintype K]`, for any two secrets
`s₁, s₂ : K` and any adaptive Byzantine message strategy
`advByz : (F → SharePair K t) → GradedSVByz P K t` choosing Steps 3–9 Byzantine messages from the
adversary's Step-2 shares, the `PMF` distribution of the entire adversarial observable view
`gradedSVAdvView` is identical under `s₁` and `s₂`. -/
theorem gradedSVAdvView_dist_eq [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    {dealer : P} (hd : dealer ∉ F)
    (advByz : (F → SharePair K t) → GradedSVByz P K t) (s₁ s₂ : K) :
    (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map
        (fun r =>
          let f := BivarPoly.ofSecret s₁ r
          gradedSVAdvView α F dealer
            ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) =
      (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map
        (fun r =>
          let f := BivarPoly.ofSecret s₂ r
          gradedSVAdvView α F dealer
            ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) := by
  obtain ⟨rΔ, hrΔ⟩ := exists_gradedSV_secret_shift h3t α hα₀ hF (s₂ - s₁)
  let view (s : K) (r : BivarRandomness K t) := let f := BivarPoly.ofSecret s r
    gradedSVAdvView α F dealer ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩
  change (uniformOfFintype _).map (view s₁) = (uniformOfFintype _).map (view s₂)
  rw [show view s₁ = fun r => view s₂ (r + rΔ) from funext fun r => by
    obtain ⟨hrc, hview⟩ := hrΔ s₁ r
    rw [add_sub_cancel] at hrc hview
    simpa [view, funext fun b : F => congrArg₂ SharePair.mk (hrc b.val b.property).1
        (hrc b.val b.property).2] using (hview hd (advByz _)).symm]
  relabel_uniform (Equiv.addRight rΔ)

/-- Static-fault intermediate step toward Property 4 (Unpredictability) of Theorem 2
([Feldman and Micali][FeldmanMicali1997], Definition 13(4) and Theorem 2, pp. 897, 900, 905–909;
adaptive corruption and expected polynomial time remain open under `#11037`): when a secret `s` is
chosen uniformly in `K` and shared via `GradedSV` with an honest dealer (`dealer ∉ F`) and at most
`t` corrupted parties (`F.card ≤ t`, `3 * t < Fintype.card P`), any adversarial predictor `guess`
(even after an adaptive Step 3–9 strategy `advByz` depending on `F`'s Step-2 shares) guesses `s`
with probability exactly `(Fintype.card K : ENNReal)⁻¹`. -/
theorem gradedSV_unpredictability [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    {dealer : P} (hd : dealer ∉ F)
    (advByz : (F → SharePair K t) → GradedSVByz P K t)
    (guess : GradedSVAdvView P K t F → K) :
    ((Cslib.Probability.PMF.uniformOfFintype K).bind fun s =>
      (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map fun r =>
        let f := BivarPoly.ofSecret s r
        decide (guess (gradedSVAdvView α F dealer
          ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) = s)) true =
      (Fintype.card K : ENNReal)⁻¹ := by
  let view (s : K) (r : BivarRandomness K t) := let f := BivarPoly.ofSecret s r
    gradedSVAdvView α F dealer ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩
  let pv := (uniformOfFintype (BivarRandomness K t)).map (view 0)
  have hinner (s : K) : ((uniformOfFintype (BivarRandomness K t)).map
      fun r => decide (guess (view s r) = s)) = pv.map fun v => decide (guess v = s) :=
    (PMF.map_comp ..).symm.trans <| congrArg (PMF.map fun v => decide (guess v = s))
      (gradedSVAdvView_dist_eq h3t α hα₀ hF hd advByz s 0)
  have hpt (v : GradedSVAdvView P K t F) : ((uniformOfFintype K).map fun s =>
      decide (guess v = s)) true = (Fintype.card K : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single (guess v) (fun s hs => by simp [Ne.symm hs])]
    simp [uniformOfFintype_apply]
  change ((uniformOfFintype K).bind fun s =>
    (uniformOfFintype (BivarRandomness K t)).map fun r => decide (guess (view s r) = s)) true = _
  have hcomm : ((uniformOfFintype K).bind fun s => pv.map fun v => decide (guess v = s)) =
      pv.bind fun v => (uniformOfFintype K).map fun s => decide (guess v = s) := PMF.bind_comm ..
  simp_rw [hinner, hcomm, PMF.bind_apply, hpt, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Protocol

end Cslib.Distributed.Byzantine.GradedVSS
