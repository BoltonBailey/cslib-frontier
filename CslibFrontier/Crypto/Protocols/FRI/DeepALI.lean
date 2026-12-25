/-
Copyright (c) 2026 Mayank Rathee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.BatchJohnsonSoundness
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.OfFn
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.NatDegree

/-!
# Coset-Folding Correlated Agreement, Out-of-Domain DEEP Quotienting, and DEEP-ALI Soundness

This module connects the Reed–Solomon proximity-gap and batched FRI IOP developments of
`CslibFrontier.Crypto.Protocols.FRI` to algebraic constraint linking and out-of-domain ("sampling
outside the box") polynomial protocols across three layers:

1. **General `a`-to-1 coset-folding correlated-agreement soundness** (`FoldSoundness`):
   `CslibFrontier.Crypto.Protocols.FRI.Folding` defines arbitrary-arity fiberwise coset folding
   `foldWord g ω f z : Fin N → F` for any `a ≥ 1` with `(a : F) ≠ 0` and proves fiberwise lifting
   (`exists_mem_reedSolomon_weighted_agree_lift`), while `FRI.Soundness` / `FRI.JohnsonSoundness`
   specialize folding soundness to power-of-two schedules `2 ^ stepLog i`. Here we establish
   standalone single-step folding soundness bounds directly on `foldWord g ω f z` for **arbitrary**
   positive arity `a` (including odd and composite radices) in both the unique-decoding regime
   (`toOuterMeasure_foldWord_reedSolomon_close_le_unique`) and the integer-weighted Guruswami–Sudan
   Johnson regime (`toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact`).

2. **Out-of-domain DEEP quotienting, degree restoration, and Johnson list bounds** (`DeepQuotient`):
   formalizes polynomial quotienting `deepQuotientPoly p z = p /ₘ (X - C z)` and word-level virtual
   quotienting `deepQuotientWord α f z y = fun s => (f s - y) / (α s - z)` following the DEEP
   (*Domain Extending for Eliminating Pretenders*) technique of
   [BenSassonGoldbergKoppartySaraf2020]. Proves Reed–Solomon closure
   (`deepQuotientWord_mem_reedSolomon`), exact degree restoration and out-of-domain evaluation
   pinning from correlated agreement on any subset `D'` avoiding `z`
   (`exists_poly_of_deepQuotientWord_agree`), unique interpolation on `D'`
   (`eq_of_degree_lt_of_eval_eq_on`), and finite candidate-polynomial list bounds `agreePolyList`
   across both the unique-decoding radius (`card_agreePolyList_le_one_of_unique`) and the exact
   integer Johnson radius `|ι| * (k - 1) < a ^ 2` (`card_agreePolyList_le_of_johnson`, via
   [Johnson1962]).

3. **DEEP-ALI (Algebraic Linking IOP with Out-of-Domain Sampling) & Batched FRI Bridge**
   (`DeepALI`): formalizes multi-column masked polynomial constraint systems `DeepALISystem` (with
   monic zerofiers `Z_m(X)`, multiplicative trace shifts `maskShift u * X`, split
   composition-quotient chunks via `polyDegreeChunk`, and an out-of-domain sampling set `oodDom`),
   the interactive protocol game `deepALIGame` delegating low-degree testing of all mask and
   quotient-chunk DEEP words to a single `(m + 2)`-round `friSmoothBatchIOP` execution
   ([BenSassonCarmonIshaiKoppartySaraf2020], Section 8.2), the honest prover `honestDeepALIProver`
   with perfect completeness (`deepALIGame_honest_eq_pure_true`), deterministic correlated-agreement
   witness extraction (`exists_polys_of_batchStmt_mem_proximityLang`), and **unconditional adaptive
   interactive soundness** in both the unique-decoding regime (`deepALIGame_le_of_unique`) and the
   `1 - √ρ - η` Johnson list-decoding regime (`deepALIGame_le_of_johnson_eta`, using this library's
   explicit Siegel constants for batched FRI; internal theorem and page locators of
   [BenSassonGoldbergKoppartySaraf2020] were not re-verified against the primary PDF). Binary 2-to-1
   schedules are instantiated directly via `FRISmoothParams.binary`.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.deepQuotientPoly`, `Cslib.Crypto.Protocols.FRI.deepQuotientWord`:
  out-of-domain polynomial and evaluation-word DEEP quotient operators.
* `Cslib.Crypto.Protocols.FRI.agreePolyList`: finite candidate list of polynomials of degree `< k`
  agreeing with a word `w : ι → F` on at least `a` coordinates.
* `Cslib.Crypto.Protocols.FRI.constraintDegBound`, `Cslib.Crypto.Protocols.FRI.polyDegreeChunk`:
  tight univariate degree bound for masked multivariate constraints and degree-`(k + 1)` chunk
  decomposition of composition quotients.
* `Cslib.Crypto.Protocols.FRI.DeepALISystem`, `Cslib.Crypto.Protocols.FRI.deepALIBadOodSet`,
  `Cslib.Crypto.Protocols.FRI.deepALIOodDom`, `Cslib.Crypto.Protocols.FRI.DeepALIOpening`,
  `Cslib.Crypto.Protocols.FRI.DeepALIProver`, `Cslib.Crypto.Protocols.FRI.deepALIGame`,
  `Cslib.Crypto.Protocols.FRI.honestDeepALIProver`: masked algebraic constraint system, candidate
  out-of-domain sampling domain builder (safe for nonzero zerofiers), out-of-domain opening record,
  adaptive prover strategy, interactive DEEP-ALI + batched FRI game, and honest prover.

## Main results

* `Cslib.Crypto.Protocols.FRI.toOuterMeasure_foldWord_reedSolomon_close_le_unique`,
  `Cslib.Crypto.Protocols.FRI.toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact`:
  standalone arbitrary-arity `a`-to-1 coset-folding proximity-gap and weighted correlated-agreement
  soundness bounds.
* `Cslib.Crypto.Protocols.FRI.mul_deepQuotientPoly_add_eval`,
  `Cslib.Crypto.Protocols.FRI.degree_deepQuotientPoly_lt`,
  `Cslib.Crypto.Protocols.FRI.deepQuotientWord_mem_reedSolomon`,
  `Cslib.Crypto.Protocols.FRI.exists_poly_of_deepQuotientWord_agree`: algebraic identity, degree
  drop, Reed–Solomon closure, and correlated-agreement degree restoration with evaluation pinning at
  the out-of-domain point.
* `Cslib.Crypto.Protocols.FRI.card_agreePolyList_le_one_of_unique`,
  `Cslib.Crypto.Protocols.FRI.card_agreePolyList_le_of_johnson`: unique-decoding (`≤ 1`) and exact
  integer Johnson (`≤ n * (a - (k - 1)) / (a ^ 2 - n * (k - 1))`) candidate list-size bounds.
* `Cslib.Crypto.Protocols.FRI.sum_X_pow_mul_polyDegreeChunk`,
  `Cslib.Crypto.Protocols.FRI.DeepALISystem.natDegree_evalMaskPoly_le`,
  `Cslib.Crypto.Protocols.FRI.DeepALISystem.prod_X_sub_C_dvd_evalMaskPoly_iff`: exact chunk
  reconstruction, tight masked-constraint degree bound, and pointwise subgroup/root-set constraint
  characterization.
* `Cslib.Crypto.Protocols.FRI.card_deepALIBadOodSet_le`,
  `Cslib.Crypto.Protocols.FRI.card_deepALIOodDom_ge`,
  `Cslib.Crypto.Protocols.FRI.deepALIOodDom_avoids_coset`,
  `Cslib.Crypto.Protocols.FRI.deepALIOodDom_avoids_mask`,
  `Cslib.Crypto.Protocols.FRI.deepALIOodDom_avoids_zerofier`: cardinality and avoidance bounds for
  the canonical out-of-domain sampling set `deepALIOodDom`.
* `Cslib.Crypto.Protocols.FRI.deepALIGame_honest_eq_pure_true`: perfect completeness of DEEP-ALI
  composed with smooth batched FRI.
* `Cslib.Crypto.Protocols.FRI.exists_polys_of_batchStmt_mem_proximityLang`,
  `Cslib.Crypto.Protocols.FRI.deepALIGame_le_of_unique`,
  `Cslib.Crypto.Protocols.FRI.deepALIGame_le_of_johnson_eta`: correlated-agreement
  polynomial extraction and unconditional adaptive soundness of DEEP-ALI across the unique-decoding
  and `1 - √ρ - η` Johnson list-decoding regimes.

## References

* [E. Ben-Sasson, L. Goldberg, S. Kopparty, S. Saraf,
  *DEEP-FRI: Sampling Outside the Box Improves Soundness*][BenSassonGoldbergKoppartySaraf2020]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [S. M. Johnson, *A new upper bound for error-correcting codes*][Johnson1962]
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open Finset Polynomial Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Part 1: Standalone `a`-to-1 Coset-Folding Correlated-Agreement Soundness Bridge -/

section FoldSoundness

private lemma foldWord_eq_finCongr_sum {F : Type*} [Field F] (g ω : F) {a N : ℕ} (ha : 1 ≤ a)
    (f : Fin (a * N) → F) (z : F) :
    (∑ r : Fin ((a - 1) + 1), z ^ r.val • foldComp g ω f (finCongr (Nat.sub_add_cancel ha) r)) =
      foldWord g ω f z :=
  (Equiv.sum_comp (finCongr (Nat.sub_add_cancel ha)) fun r : Fin a =>
    z ^ r.val • foldComp g ω f r).trans (foldWord_eq_sum_smul g ω f z).symm

private lemma exists_lift_weighted_agree_of_finCongr {F : Type*} [Field F] [DecidableEq F]
    {g ω : F} {a N k : ℕ} (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N)
    (hω : IsPrimitiveRoot ω (a * N)) (ha_pos : 0 < a) (f : Fin (a * N) → F)
    (W : Fin (a * N) → ℕ) {D' : Finset (Fin N)} {v' : Fin ((a - 1) + 1) → Fin N → F}
    (hv' : ∀ r, v' r ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k)
    (hagree : ∀ j ∈ D', ∀ r,
      foldComp g ω f (finCongr (Nat.sub_add_cancel ha_pos) r) j = v' r j) :
    ∃ c ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k),
      (∑ j ∈ D', pushWeight W j) ≤ ∑ i ∈ Finset.univ.filter (fun i => f i = c i), W i := by
  obtain ⟨c, hc_mem, _, hsum⟩ := exists_mem_reedSolomon_weighted_agree_lift hg ha hN hω f
    (fun r => v' ((finCongr (Nat.sub_add_cancel ha_pos)).symm r)) (fun r => hv' _) W
  exact ⟨c, hc_mem, (Finset.sum_le_sum_of_subset fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, fun r => by
      simpa only [Equiv.apply_symm_apply] using
        hagree j hj ((finCongr (Nat.sub_add_cancel ha_pos)).symm r)⟩).trans hsum⟩

/-- **Standalone `a`-to-1 coset-folding soundness in the unique-decoding regime**
(`2 * (e / a) + k ≤ N`, derived from [BenSassonCarmonIshaiKoppartySaraf2020, Theorems 1.5 and 6.1]
and `exists_mem_reedSolomon_weighted_agree_lift`): for any field `F`, nonzero coset offset `g`,
positive folding arity `a` with `(a : F) ≠ 0`, target size `N > 0`, and primitive `(a * N)`-th root
of unity `ω`, if `f : Fin (a * N) → F` has Hamming distance strictly greater than `e` from
`reedSolomon (cosetPoint g ω (a * N)) (a * k)`, then `foldWord g ω f z` lies within Hamming distance
`e / a` of `reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k` with probability at most
`((a - 1) * N) / |F|` over uniform `z : F`. -/
theorem toOuterMeasure_foldWord_reedSolomon_close_le_unique
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g ω : F} {a N k e : ℕ}
    (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (huniq : 2 * (e / a) + k ≤ N)
    {f : Fin (a * N) → F}
    (hfar : ∀ c ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k), e < hammingDist f c) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {z : F | ∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
          hammingDist (foldWord g ω f z) c' ≤ e / a} ≤
      (((a - 1) * N : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => ha (by simp [h])
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (le_of_not_gt fun hgt => ?_)) _
  obtain ⟨D', hD'_card, v', hv', hD'_agree⟩ := exists_correlatedAgreement_curve_unique
    (cosetPoint_pow_injective hg ha_pos hω) (by simpa only [Fintype.card_fin] using huniq)
    (fun r => foldComp g ω f (finCongr (Nat.sub_add_cancel ha_pos) r)) _
    (by simpa only [Fintype.card_fin] using hgt) fun z hz => by
      simpa only [Set.mem_ofPred_eq, foldWord_eq_finCongr_sum g ω ha_pos f z] using
        (Finset.mem_filter.mp hz).2
  obtain ⟨c, hc_mem, hsum⟩ :=
    exists_lift_weighted_agree_of_finCongr hg ha hN hω ha_pos f (fun _ => 1) hv' hD'_agree
  have h1 := (Nat.sub_le_sub_left (Nat.mul_div_le e a) (a * N)).trans <|
    (Nat.mul_sub a N (e / a) ▸ Nat.mul_le_mul_left a (Fintype.card_fin N ▸ hD'_card)).trans <| by
      simpa [pushWeight, mul_comm] using hsum
  have h2 := Fintype.card_fin (a * N) ▸ card_filter_eq_add_hammingDist f c
  exact absurd (hfar c hc_mem) (by omega)

/-- **Standalone integer-weighted `a`-to-1 coset-folding correlated-agreement bound in the
Guruswami–Sudan Johnson regime** (in the setting of
[BenSassonCarmonIshaiKoppartySaraf2020, Theorems 1.5, 6.2, and 7.2]): for arbitrary folding arity
`a ≥ 1` with `(a : F) ≠ 0`, weights `W : Fin (a * N) → ℕ` bounded pointwise by `M₀ > 0` with sum at
most `W_tot`, and Guruswami–Sudan parameters `(m_GS, D)` at fiber cap `a * M₀`, if no codeword in
`reedSolomon (cosetPoint g ω (a * N)) (a * k)` achieves `W`-weighted agreement `> B` with `f`, then
`foldWord g ω f z` achieves `(pushWeight W)`-weighted agreement `> B` with a codeword in
`reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k` with probability at most
`johnsonCurveBound N m_GS (k - 1) D (a - 1) W_tot / |F|`. -/
theorem toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g ω : F} {a N k m_GS D M₀ W_tot B : ℕ}
    (hg : g ≠ 0) (ha : (a : F) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (hk : 1 ≤ k) (hm_GS : 1 ≤ m_GS) (hM₀ : 0 < M₀)
    {W : Fin (a * N) → ℕ} (hW_le : ∀ i, W i ≤ M₀) (hW_sum : ∑ i, W i ≤ W_tot)
    (hk_le : k ≤ (B + 1 + a * M₀ - 1) / (a * M₀))
    (hinterp : N * (m_GS * (m_GS + 1) / 2) < #(Sudan.monomials (k - 1) D))
    (hroot : D < m_GS * ((B + 1 + a * M₀ - 1) / (a * M₀)))
    {f : Fin (a * N) → F}
    (hfar : ∀ c ∈ reedSolomon (cosetPoint g ω (a * N)) (a * k),
      (∑ i ∈ Finset.univ.filter (fun i => f i = c i), W i) ≤ B) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {z : F | ∃ c' ∈ reedSolomon (cosetPoint (g ^ a) (ω ^ a) N) k,
          B < ∑ j ∈ Finset.univ.filter (fun j => foldWord g ω f z j = c' j), pushWeight W j} ≤
      (ProximityGap.johnsonCurveBound N m_GS (k - 1) D (a - 1) W_tot : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) := by
  classical
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => ha (by simp [h])
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (le_of_not_gt fun hgt => ?_)) _
  obtain ⟨D', hD'_wt, v', hv', hD'_agree⟩ :=
    exists_weighted_correlatedAgreement_curve_johnson (W := pushWeight W) (M := a * M₀)
      (W_tot := W_tot) (B_W := B + 1) (cosetPoint_pow_injective hg ha_pos hω) hk hm_GS
      (Nat.mul_pos ha_pos hM₀) (pushWeight_le hW_le) ((sum_pushWeight W).trans_le hW_sum) hk_le
      (by simpa only [Fintype.card_fin] using hinterp) hroot
      (fun r => foldComp g ω f (finCongr (Nat.sub_add_cancel ha_pos) r)) _
      (by simpa only [Fintype.card_fin] using hgt) fun z hz => by
        obtain ⟨c', hc', hwt⟩ := (Finset.mem_filter.mp hz).2
        exact foldWord_eq_finCongr_sum g ω ha_pos f z ▸ ⟨c', hc', Nat.succ_le_of_lt hwt⟩
  obtain ⟨c, hc_mem, hsum⟩ :=
    exists_lift_weighted_agree_of_finCongr hg ha hN hω ha_pos f W hv' hD'_agree
  exact Nat.not_succ_le_self B (hD'_wt.trans (hsum.trans (hfar c hc_mem)))

end FoldSoundness

/-! ### Part 2: Out-of-Domain DEEP Quotienting, Degree Restoration, and List Size Bounds -/

section DeepQuotient

/-- **Out-of-domain DEEP polynomial quotient**: divides `p` by the monic linear factor `X - C z`
(`(p - C (p.eval z)) / (X - C z)`), lowering the degree by `1` while recording `p.eval z`. -/
@[expose] noncomputable def deepQuotientPoly {F : Type*} [Field F] (p : F[X]) (z : F) : F[X] :=
  p /ₘ (Polynomial.X - Polynomial.C z)

/-- **Exact polynomial division identity for `deepQuotientPoly`**:
`(X - C z) * deepQuotientPoly p z + C (p.eval z) = p`. -/
theorem mul_deepQuotientPoly_add_eval {F : Type*} [Field F] (p : F[X]) (z : F) :
    (Polynomial.X - Polynomial.C z) * deepQuotientPoly p z + Polynomial.C (p.eval z) = p := by
  rw [deepQuotientPoly, add_comm, ← modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div p (Polynomial.X - Polynomial.C z)

/-- **Degree drop of `deepQuotientPoly`**: if `deg(p) < k + 1`, then
`deg(deepQuotientPoly p z) < k`. -/
theorem degree_deepQuotientPoly_lt {F : Type*} [Field F] {p : F[X]} {k : ℕ}
    (hp : p.degree < (k + 1 : ℕ)) (z : F) :
    (deepQuotientPoly p z).degree < k := by
  rcases eq_or_ne (deepQuotientPoly p z) 0 with h0 | h0
  · simp [h0]
  · have hle : ((Polynomial.X - Polynomial.C z) * deepQuotientPoly p z).natDegree ≤ k := by
      rw [eq_sub_of_add_eq (mul_deepQuotientPoly_add_eval p z)]
      nat_degree
    rw [natDegree_mul (X_sub_C_ne_zero z) h0, natDegree_X_sub_C] at hle
    exact (degree_eq_natDegree h0).trans_lt (Nat.cast_lt.mpr (by omega))

/-- **Word-level DEEP quotient oracle**: virtual evaluation word `s ↦ (f s - y) / (α s - z)`
testing simultaneously that `f` comes from a low-degree polynomial `p` and that `p.eval z = y`
([BenSassonGoldbergKoppartySaraf2020]). -/
@[expose] def deepQuotientWord {F ι : Type*} [Field F]
    (α : ι → F) (f : ι → F) (z y : F) : ι → F :=
  fun s => (f s - y) / (α s - z)

/-- On any domain `α : ι → F` avoiding `z`, `deepQuotientWord` of an honest evaluation word
`s ↦ p.eval (α s)` at `y = p.eval z` coincides pointwise with evaluating `deepQuotientPoly p z`. -/
theorem deepQuotientWord_eval_eq {F ι : Type*} [Field F] {α : ι → F} (p : F[X]) {z : F}
    (hz : ∀ s : ι, α s ≠ z) :
    deepQuotientWord α (fun s => p.eval (α s)) z (p.eval z) =
      fun s => (deepQuotientPoly p z).eval (α s) := by
  funext s
  rw [deepQuotientWord, div_eq_iff (sub_ne_zero.mpr (hz s)), mul_comm]
  exact sub_eq_of_eq_add (by
    simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C] using
      (congrArg (Polynomial.eval (α s)) (mul_deepQuotientPoly_add_eval p z)).symm)

/-- **Reed–Solomon completeness of DEEP quotienting**: if `deg(p) < k + 1` and `z` lies outside the
evaluation domain `α`, then `deepQuotientWord α (fun s => p.eval (α s)) z (p.eval z)` belongs to
`reedSolomon α k`. -/
theorem deepQuotientWord_mem_reedSolomon {F ι : Type*} [Field F] {α : ι → F} {p : F[X]} {k : ℕ}
    (hp : p.degree < (k + 1 : ℕ)) {z : F} (hz : ∀ s : ι, α s ≠ z) :
    deepQuotientWord α (fun s => p.eval (α s)) z (p.eval z) ∈ reedSolomon α k := by
  rw [deepQuotientWord_eval_eq p hz]
  exact eval_mem_reedSolomon α (degree_deepQuotientPoly_lt hp z)

/-- **DEEP correlated-agreement degree restoration and evaluation pinning**: if `z` avoids `α '' D'`
and `deepQuotientWord α f z y` agrees on `D'` with a codeword `v ∈ reedSolomon α k`, then there
exists a polynomial `p` of degree `< k + 1` that evaluates to `y` at `z` and agrees with `f` on all
of `D'`. -/
theorem exists_poly_of_deepQuotientWord_agree {F ι : Type*} [Field F] {α : ι → F}
    {f v : ι → F} {z y : F} {k : ℕ} {D' : Finset ι}
    (hz : ∀ s ∈ D', α s ≠ z) (hv : v ∈ reedSolomon α k)
    (hagree : ∀ s ∈ D', deepQuotientWord α f z y s = v s) :
    ∃ p : F[X], p.degree < (k + 1 : ℕ) ∧ p.eval z = y ∧ ∀ s ∈ D', f s = p.eval (α s) := by
  obtain ⟨q, hq_deg, rfl⟩ := mem_reedSolomon.mp hv
  refine ⟨(Polynomial.X - Polynomial.C z) * q + Polynomial.C y,
    (degree_add_le _ _).trans_lt (max_lt
      (by simpa only [degree_mul, degree_X_sub_C, add_comm, Nat.cast_add, Nat.cast_one] using
        WithBot.add_lt_add_right (by simp : (1 : WithBot ℕ) ≠ ⊥) hq_deg)
      (degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos k))),
    by simp, fun s hs => by
      simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C, mul_comm (α s - z)] using
        eq_add_of_sub_eq ((div_eq_iff (sub_ne_zero.mpr (hz s hs))).mp (hagree s hs))⟩

/-- Two polynomials of degree `< k` that agree on `D'` of size `≥ k` along an injective domain map
`α : ι → F` are identical. -/
theorem eq_of_degree_lt_of_eval_eq_on {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} {D' : Finset ι} (hcard : k ≤ D'.card)
    {p₁ p₂ : F[X]} (hp₁ : p₁.degree < k) (hp₂ : p₂.degree < k)
    (heq : ∀ s ∈ D', p₁.eval (α s) = p₂.eval (α s)) :
    p₁ = p₂ :=
  sub_eq_zero.mp <| Lagrange.eq_zero_of_degree_lt_of_eval_eq_zero
    (fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hα.ne hij)))
    (((degree_sub_le p₁ p₂).trans_lt (max_lt hp₁ hp₂)).trans_le (Nat.cast_le.mpr hcard))
    fun s hs => by rw [eval_sub, sub_eq_zero]; exact heq s hs

/-- Embedding of coefficient vectors `Fin k → F` as polynomials of degree `< k` over a semiring. -/
private noncomputable def coeffVecEquivPoly {F : Type*} [Semiring F] [DecidableEq F] (k : ℕ) :
    (Fin k → F) ↪ F[X] :=
  ⟨Polynomial.ofFn k, Polynomial.injective_ofFn k⟩

/-- Finite list of all polynomials `p : F[X]` of degree `< k` agreeing with `w : ι → F` on at least
`a` coordinates of `α : ι → F`. -/
noncomputable def agreePolyList {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (α : ι → F) (k : ℕ) (w : ι → F) (a : ℕ) : Finset F[X] :=
  open Classical in
  ((Finset.univ : Finset (Fin k → F)).map (coeffVecEquivPoly k)).filter fun p =>
    a ≤ (Finset.univ.filter fun s : ι => p.eval (α s) = w s).card

/-- Membership in `agreePolyList α k w a` characterizes `p.degree < k` with agreement `≥ a`. -/
@[simp]
theorem mem_agreePolyList {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {α : ι → F} {k a : ℕ} {w : ι → F} {p : F[X]} :
    p ∈ agreePolyList α k w a ↔
      p.degree < k ∧ a ≤ (Finset.univ.filter fun s : ι => p.eval (α s) = w s).card := by
  classical
  simp only [agreePolyList, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
    coeffVecEquivPoly, Function.Embedding.coeFn_mk]
  exact and_congr_left fun _ => ⟨fun ⟨v, hv⟩ => hv ▸ Polynomial.ofFn_degree_lt v, fun hp =>
    (eq_or_ne p 0).elim (fun h0 => ⟨0, h0.symm ▸ Polynomial.ofFn_zero k⟩) fun hp0 =>
      ⟨Polynomial.toFn k p,
        Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hp0).mpr hp)⟩⟩

private lemma card_inter_agree_lt {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (w : ι → F) {p₁ p₂ : F[X]} (hp₁ : p₁.degree < k) (hp₂ : p₂.degree < k) (hne : p₁ ≠ p₂) :
    ((Finset.univ.filter fun s => p₁.eval (α s) = w s) ∩
      (Finset.univ.filter fun s => p₂.eval (α s) = w s)).card < k :=
  lt_of_not_ge fun hge => hne <| eq_of_degree_lt_of_eval_eq_on hα hge hp₁ hp₂ fun _ hs =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).2.trans
      (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2.symm

/-- **Unique-decoding list-size bound (`#agreePolyList ≤ 1`)**: when `Fintype.card ι + k ≤ 2 * a`,
at most one polynomial of degree `< k` agrees with `w` on `≥ a` points. -/
theorem card_agreePolyList_le_one_of_unique {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k a : ℕ}
    (huniq : Fintype.card ι + k ≤ 2 * a) (w : ι → F) :
    (agreePolyList α k w a).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => by_contra fun hne => ?_
  obtain ⟨hd₁, ha₁⟩ := mem_agreePolyList.mp hp₁
  obtain ⟨hd₂, ha₂⟩ := mem_agreePolyList.mp hp₂
  have := ((Nat.add_le_add ha₁ ha₂).trans_eq (Finset.card_union_add_card_inter _ _).symm).trans
    (Nat.add_le_add_right (card_le_univ _) _)
  have := card_inter_agree_lt hα w hd₁ hd₂ hne
  omega

/-- **Exact integer Johnson list-size bound for `agreePolyList`** ([Johnson1962], via
`Cslib.Code.card_mul_sub_le_of_le_card_of_card_inter_le`): for `1 ≤ k` and
`|ι| * (k - 1) < a ^ 2`, the number of polynomials of degree `< k` agreeing with `w` on at least `a`
points of `α` is at most `(|ι| * (a - (k - 1))) / (a ^ 2 - |ι| * (k - 1))`. -/
theorem card_agreePolyList_le_of_johnson {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k a : ℕ} (hk : 1 ≤ k)
    (hjohnson : Fintype.card ι * (k - 1) < a ^ 2) (w : ι → F) :
    (agreePolyList α k w a).card ≤
      (Fintype.card ι * (a - (k - 1))) / (a ^ 2 - Fintype.card ι * (k - 1)) := by
  classical
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hjohnson)).mpr <|
    card_mul_sub_le_of_le_card_of_card_inter_le (agreePolyList α k w a)
      (fun p => Finset.univ.filter fun s : ι => p.eval (α s) = w s)
      (fun _ hp => (mem_agreePolyList.mp hp).2) fun _ hp₁ _ hp₂ hne =>
        (Nat.le_sub_iff_add_le hk).mpr <| card_inter_agree_lt hα w
          (mem_agreePolyList.mp hp₁).1 (mem_agreePolyList.mp hp₂).1 hne

end DeepQuotient

/-! ### Part 3: DEEP-ALI Protocol & Correlated-Agreement Soundness Bridge to Batched FRI -/

section DeepALI

/-- Tight univariate `natDegree` upper bound on a multivariate constraint polynomial
`p : MvPolynomial (Option (Fin M)) F` when `none` substitutes `X` and `some u` substitutes a masked
polynomial of `natDegree ≤ k`. -/
@[expose] noncomputable def constraintDegBound {F : Type*} [CommSemiring F] {M : ℕ}
    (p : MvPolynomial (Option (Fin M)) F) (k : ℕ) : ℕ :=
  p.support.sup fun μ => μ none + k * ∑ u : Fin M, μ (some u)

@[simp]
theorem constraintDegBound_zero {F : Type*} [CommSemiring F] {M : ℕ} (k : ℕ) :
    constraintDegBound (0 : MvPolynomial (Option (Fin M)) F) k = 0 := by
  simp only [constraintDegBound, MvPolynomial.support_zero, Finset.sup_empty, bot_eq_zero']

@[simp]
theorem constraintDegBound_C {F : Type*} [CommSemiring F] {M : ℕ} (c : F) (k : ℕ) :
    constraintDegBound (MvPolynomial.C c : MvPolynomial (Option (Fin M)) F) k = 0 := by
  classical
  rw [constraintDegBound, MvPolynomial.support_C]
  split_ifs <;> simp

@[simp]
theorem constraintDegBound_X_none {F : Type*} [CommSemiring F] [Nontrivial F] {M : ℕ} (k : ℕ) :
    constraintDegBound (MvPolynomial.X none : MvPolynomial (Option (Fin M)) F) k = 1 := by
  rw [constraintDegBound, MvPolynomial.support_X, Finset.sup_singleton]
  simp

@[simp]
theorem constraintDegBound_X_some {F : Type*} [CommSemiring F] [Nontrivial F] {M : ℕ}
    (u : Fin M) (k : ℕ) :
    constraintDegBound (MvPolynomial.X (some u) : MvPolynomial (Option (Fin M)) F) k = k := by
  rw [constraintDegBound, MvPolynomial.support_X, Finset.sup_singleton,
    Finset.sum_eq_single u (fun _ _ h => Finsupp.single_eq_of_ne (by simp [h])) (by simp)]
  simp

theorem constraintDegBound_add_le {F : Type*} [CommSemiring F] {M : ℕ}
    (p q : MvPolynomial (Option (Fin M)) F) (k : ℕ) :
    constraintDegBound (p + q) k ≤ max (constraintDegBound p k) (constraintDegBound q k) :=
  (Finset.sup_mono MvPolynomial.support_add).trans (le_of_eq Finset.sup_union)

@[simp]
theorem constraintDegBound_neg {F : Type*} [CommRing F] {M : ℕ}
    (p : MvPolynomial (Option (Fin M)) F) (k : ℕ) :
    constraintDegBound (-p) k = constraintDegBound p k :=
  congrArg (Finset.sup · _) <| Finset.ext fun _ => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, ← neg_one_smul F p,
      AddMonoidAlgebra.coeff_smul_apply, neg_one_smul, neg_ne_zero]

theorem constraintDegBound_sub_le {F : Type*} [CommRing F] {M : ℕ}
    (p q : MvPolynomial (Option (Fin M)) F) (k : ℕ) :
    constraintDegBound (p - q) k ≤ max (constraintDegBound p k) (constraintDegBound q k) := by
  simpa only [sub_eq_add_neg, constraintDegBound_neg] using constraintDegBound_add_le p (-q) k

theorem constraintDegBound_mul_le {F : Type*} [CommSemiring F] {M : ℕ}
    (p q : MvPolynomial (Option (Fin M)) F) (k : ℕ) :
    constraintDegBound (p * q) k ≤ constraintDegBound p k + constraintDegBound q k := by
  refine Finset.sup_le fun μ hμ => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hμ
  obtain ⟨⟨μ₁, μ₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [← Finset.mem_antidiagonal.mp hanti]
  simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib, mul_add, constraintDegBound]
  let f (ν : Option (Fin M) →₀ ℕ) := ν none + k * ∑ u : Fin M, ν (some u)
  refine (add_add_add_comm ..).le.trans (add_le_add
    (Finset.le_sup (f := f) (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
    (Finset.le_sup (f := f) (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))))

/-- Extract the `j`-th degree-`B` chunk `∑_{t < B} coeff(p, j * B + t) X^t` of `p : F[X]`. -/
@[expose] noncomputable def polyDegreeChunk {F : Type*} [Semiring F] (B : ℕ) (p : F[X])
    (j : ℕ) : F[X] :=
  open Classical in
  Polynomial.ofFn B fun t : Fin B => p.coeff (j * B + t.val)

/-- Every chunk `polyDegreeChunk (k + 1) p j` has degree strictly less than `k + 1`. -/
theorem degree_polyDegreeChunk_lt {F : Type*} [Semiring F] (k : ℕ) (p : F[X]) (j : ℕ) :
    (polyDegreeChunk (k + 1) p j).degree < (k + 1 : ℕ) := by
  classical
  exact Polynomial.ofFn_degree_lt _

/-- **Exact degree-chunk decomposition**: any polynomial `p` of degree `< numChunks * (k + 1)`
equals `∑ j : Fin numChunks, X ^ (j * (k + 1)) * polyDegreeChunk (k + 1) p j`. -/
theorem sum_X_pow_mul_polyDegreeChunk {F : Type*} [Semiring F] {numChunks k : ℕ} {p : F[X]}
    (hp : p.degree < (numChunks * (k + 1) : ℕ)) :
    (∑ j : Fin numChunks, Polynomial.X ^ (j.val * (k + 1)) * polyDegreeChunk (k + 1) p j.val) =
      p := by
  classical
  simp only [polyDegreeChunk, Polynomial.ofFn_eq_sum_monomial, Finset.mul_sum, X_pow_mul_monomial]
  rw [← Fintype.sum_prod_type', show (∑ x : Fin numChunks × Fin (k + 1), _) =
      ∑ x, monomial (finProdFinEquiv x).val (p.coeff (finProdFinEquiv x).val) from
    Finset.sum_congr rfl fun _ _ => by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, add_comm, mul_comm],
    Equiv.sum_comp finProdFinEquiv fun i => monomial i.val (p.coeff i.val)]
  exact (Polynomial.sum_fin (fun n a => monomial n a) monomial_zero_right hp).trans
    p.sum_monomial_eq

/-- **Masked Algebraic Constraint System for DEEP-ALI**: specifies smooth FRI parameters `params`
(fixing initial Reed–Solomon dimension `k = params.dim 0` and trace/chunk degree bound `< k + 1`),
`w` trace columns, `M` multiplicative trace mask entries `(maskCol u, maskShift u)`, `c_num`
polynomial constraints `constraintPoly m` with monic zerofier divisors `zerofier m`, `q_extra + 1`
composition-quotient chunks satisfying the tight degree budget `hquot_deg`, and a nonempty
out-of-domain sampling set `oodDom` disjoint from the FRI coset, its inverse mask shifts, and the
zerofier roots. -/
structure DeepALISystem (F : Type) [Field F] (w M c_num q_extra : ℕ) where
  /-- Underlying smooth FRI parameters on coset `cosetEval g ω d 0` of size `2 ^ d`. -/
  params : FRISmoothParams F
  /-- Trace column index read by each mask entry `u : Fin M`. -/
  maskCol : Fin M → Fin w
  /-- Multiplicative domain shift `γ_u` applied to the evaluation point in mask entry `u`. -/
  maskShift : Fin M → F
  /-- Multivariate polynomial constraint `C_m(X, Y_0, …, Y_{M-1})` for `m : Fin c_num`. -/
  constraintPoly : Fin c_num → MvPolynomial (Option (Fin M)) F
  /-- Monic zerofier / vanishing divisor `Z_m(X)` for constraint `m : Fin c_num`. -/
  zerofier : Fin c_num → F[X]
  /-- Non-emptiness / monicity of every constraint zerofier. -/
  hzerofier_monic : ∀ m : Fin c_num, (zerofier m).Monic
  /-- Tight quotient degree budget ensuring every valid witness quotient fits in `q_extra + 1`
  chunks of degree `< params.dim 0 + 1`. -/
  hquot_deg : ∀ m : Fin c_num,
    constraintDegBound (constraintPoly m) (params.dim 0) <
      (zerofier m).natDegree + (q_extra + 1) * (params.dim 0 + 1)
  /-- Finite out-of-domain sampling set ("outside the box"). -/
  oodDom : Finset F
  /-- `oodDom` is nonempty. -/
  hood_nonempty : oodDom.Nonempty
  /-- `oodDom` avoids the FRI evaluation coset `L₀`. -/
  hood_coset : ∀ z ∈ oodDom, ∀ s : Fin (2 ^ params.d),
    cosetEval params.g params.ω params.d 0 s ≠ z
  /-- Every shifted out-of-domain query `maskShift u * z` also avoids `L₀`. -/
  hood_mask : ∀ z ∈ oodDom, ∀ u : Fin M, ∀ s : Fin (2 ^ params.d),
    cosetEval params.g params.ω params.d 0 s ≠ maskShift u * z
  /-- No zerofier vanishes on `oodDom`. -/
  hood_zerofier : ∀ z ∈ oodDom, ∀ m : Fin c_num, (zerofier m).eval z ≠ 0

/-- Excluded out-of-domain points for a `DeepALISystem`: the evaluation coset `L₀`, inverse-shifted
cosets `(maskShift u)⁻¹ • L₀` for every nonzero `maskShift u` (zero shifts are skipped rather than
excluding `0`, since `0 ∉ L₀` already holds by `cosetEval_ne_zero`), and the roots of every
zerofier `zerofier m`.

Because `Polynomial.roots (0 : F[X]) = 0`, `deepALIBadOodSet` only records roots of nonzero
zerofiers (`zerofier m ≠ 0`); a zero zerofier vanishes identically and cannot be avoided. -/
noncomputable def deepALIBadOodSet {F : Type} [Field F] [DecidableEq F]
    {M c_num : ℕ} (params : FRISmoothParams F) (maskShift : Fin M → F)
    (zerofier : Fin c_num → F[X]) : Finset F :=
  (Finset.univ.image (cosetEval params.g params.ω params.d 0) ∪
    Finset.univ.biUnion fun u : Fin M =>
      if maskShift u = 0 then ∅
      else
        Finset.univ.image fun s : Fin (2 ^ params.d) =>
          (maskShift u)⁻¹ * cosetEval params.g params.ω params.d 0 s) ∪
    Finset.univ.biUnion fun m : Fin c_num => (zerofier m).roots.toFinset

/-- Upper bound on the cardinality of `deepALIBadOodSet`. -/
theorem card_deepALIBadOodSet_le {F : Type} [Field F] [DecidableEq F]
    {M c_num : ℕ} (params : FRISmoothParams F) (maskShift : Fin M → F)
    (zerofier : Fin c_num → F[X]) :
    (deepALIBadOodSet params maskShift zerofier).card ≤
      (1 + M) * 2 ^ params.d + ∑ m : Fin c_num, (zerofier m).natDegree := by
  unfold deepALIBadOodSet
  refine ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans ?_
  rw [Nat.add_mul, one_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · exact Finset.card_image_le.trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_zero])
  · refine Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum (g := fun _ => 2 ^ params.d) fun u _ => ?_).trans_eq ?_
    · split_ifs
      · simp only [Finset.card_empty, Nat.zero_le]
      · exact Finset.card_image_le.trans_eq (by simp only [Finset.card_univ, Fintype.card_fin])
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · exact Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun m _ => Polynomial.card_roots_toFinset_le (zerofier m)

/-- Candidate out-of-domain sampling set `Finset.univ \ deepALIBadOodSet` (safe for nonzero
zerofiers). Every `z ∈ deepALIOodDom` avoids `L₀` (`deepALIOodDom_avoids_coset`), satisfies
`maskShift u * z ∉ L₀` for every shift including zero shifts (`deepALIOodDom_avoids_mask`), and
avoids the roots of every **nonzero** zerofier (`deepALIOodDom_avoids_zerofier`). Because
`Polynomial.roots (0 : F[X]) = 0`, any caller using `deepALIOodDom` as `DeepALISystem.oodDom` must
separately verify `zerofier m ≠ 0` (for instance via `Monic`). -/
noncomputable def deepALIOodDom {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M c_num : ℕ} (params : FRISmoothParams F) (maskShift : Fin M → F)
    (zerofier : Fin c_num → F[X]) : Finset F :=
  Finset.univ \ deepALIBadOodSet params maskShift zerofier

/-- Lower bound on `(deepALIOodDom params maskShift zerofier).card`. Positivity of this bound
establishes `deepALIOodDom.Nonempty`, but does not by itself certify zerofier non-vanishing unless
every `zerofier m ≠ 0` (since `Polynomial.roots (0 : F[X]) = 0`). -/
theorem card_deepALIOodDom_ge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M c_num : ℕ} (params : FRISmoothParams F) (maskShift : Fin M → F)
    (zerofier : Fin c_num → F[X]) :
    Fintype.card F - ((1 + M) * 2 ^ params.d + ∑ m : Fin c_num, (zerofier m).natDegree) ≤
      (deepALIOodDom params maskShift zerofier).card := by
  rw [deepALIOodDom, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  exact Nat.sub_le_sub_left (card_deepALIBadOodSet_le params maskShift zerofier) _

/-- Every point `z ∈ deepALIOodDom` avoids the FRI evaluation coset `L₀`. -/
theorem deepALIOodDom_avoids_coset {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M c_num : ℕ} (params : FRISmoothParams F) (maskShift : Fin M → F)
    (zerofier : Fin c_num → F[X]) {z : F} (hz : z ∈ deepALIOodDom params maskShift zerofier)
    (s : Fin (2 ^ params.d)) :
    cosetEval params.g params.ω params.d 0 s ≠ z := by
  intro heq
  rw [deepALIOodDom, Finset.mem_sdiff] at hz
  apply hz.2
  unfold deepALIBadOodSet
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, heq⟩

/-- Every point `z ∈ deepALIOodDom` satisfies `maskShift u * z ∉ L₀`. -/
theorem deepALIOodDom_avoids_mask {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M c_num : ℕ} (params : FRISmoothParams F) (maskShift : Fin M → F)
    (zerofier : Fin c_num → F[X]) {z : F} (hz : z ∈ deepALIOodDom params maskShift zerofier)
    (u : Fin M) (s : Fin (2 ^ params.d)) :
    cosetEval params.g params.ω params.d 0 s ≠ maskShift u * z := by
  intro heq
  by_cases hu : maskShift u = 0
  · rw [hu, zero_mul] at heq
    exact cosetEval_ne_zero params.hg params.hω (Nat.zero_le params.d) s heq
  · rw [deepALIOodDom, Finset.mem_sdiff] at hz
    apply hz.2
    unfold deepALIBadOodSet
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
    simp only [hu, ↓reduceIte]
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

/-- Every point `z ∈ deepALIOodDom` avoids all roots of any nonzero zerofier `zerofier m`. -/
theorem deepALIOodDom_avoids_zerofier {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M c_num : ℕ} (params : FRISmoothParams F) (maskShift : Fin M → F)
    (zerofier : Fin c_num → F[X]) {z : F} (hz : z ∈ deepALIOodDom params maskShift zerofier)
    {m : Fin c_num} (hzero : zerofier m ≠ 0) :
    (zerofier m).eval z ≠ 0 := by
  intro hev
  rw [deepALIOodDom, Finset.mem_sdiff] at hz
  apply hz.2
  unfold deepALIBadOodSet
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, ?_⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hzero, Polynomial.IsRoot.def]
  exact hev

-- Zero-shift boundary witness: skipping zero mask shifts keeps `0` in `deepALIOodDom` whenever no
-- zerofier vanishes at `0` (since `0 ∉ L₀` automatically via `cosetEval_ne_zero`).
private example {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) :
    (0 : F) ∈ deepALIOodDom params (fun _ : Fin 1 => (0 : F))
      (fun _ : Fin 1 => Polynomial.X - Polynomial.C (1 : F)) := by
  rw [deepALIOodDom, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ 0, fun hbad => ?_⟩
  unfold deepALIBadOodSet at hbad
  rcases Finset.mem_union.mp hbad with hL | hZ
  · rcases Finset.mem_union.mp hL with h0 | hSh
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h0
      exact cosetEval_ne_zero params.hg params.hω (Nat.zero_le params.d) s hs
    · obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hSh
      simp only [↓reduceIte, Finset.notMem_empty] at hmem
  · obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hZ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (X_sub_C_ne_zero (1 : F)),
      Polynomial.IsRoot.def, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hmem
    exact one_ne_zero hmem

namespace DeepALISystem

variable {F : Type} [Field F] {w M c_num q_extra : ℕ}

/-- Initial FRI evaluation coset `L₀ : Fin (2 ^ d) → F` of `sys`. -/
@[expose] def evalDom (sys : DeepALISystem F w M c_num q_extra) : Fin (2 ^ sys.params.d) → F :=
  cosetEval sys.params.g sys.params.ω sys.params.d 0

/-- Injectivity of `sys.evalDom`. -/
theorem evalDom_injective (sys : DeepALISystem F w M c_num q_extra) :
    Function.Injective sys.evalDom :=
  cosetEval_injective sys.params.hg sys.params.hω (Nat.zero_le sys.params.d)

/-- Pointwise evaluation `C_m(x, y_mask)` of constraint `m` at point `x` and mask values `y_mask`.
-/
@[expose] noncomputable def evalConstraintPoint (sys : DeepALISystem F w M c_num q_extra)
    (m : Fin c_num) (x : F) (y_mask : Fin M → F) : F :=
  MvPolynomial.eval (Option.elim' x y_mask) (sys.constraintPoly m)

/-- Univariate polynomial `C_m(X, P_{maskCol 0}(maskShift 0 · X), …)` obtained by substituting the
shifted trace polynomials `P : Fin w → F[X]` into constraint `m`. -/
@[expose] noncomputable def evalMaskPoly (sys : DeepALISystem F w M c_num q_extra)
    (m : Fin c_num) (P : Fin w → F[X]) : F[X] :=
  MvPolynomial.eval₂ Polynomial.C
    (Option.elim' Polynomial.X fun u =>
      (P (sys.maskCol u)).comp (Polynomial.C (sys.maskShift u) * Polynomial.X))
    (sys.constraintPoly m)

/-- Evaluating `sys.evalMaskPoly m P` at `x : F` coincides with `sys.evalConstraintPoint m x` on the
shifted evaluations `u ↦ (P (maskCol u)).eval (maskShift u * x)`. -/
theorem eval_evalMaskPoly (sys : DeepALISystem F w M c_num q_extra)
    (m : Fin c_num) (P : Fin w → F[X]) (x : F) :
    (sys.evalMaskPoly m P).eval x =
      sys.evalConstraintPoint m x (fun u => (P (sys.maskCol u)).eval (sys.maskShift u * x)) := by
  change Polynomial.eval₂RingHom (RingHom.id F) x (sys.evalMaskPoly m P) = _
  rw [evalMaskPoly, MvPolynomial.hom_eval₂, evalConstraintPoint, MvPolynomial.eval,
    MvPolynomial.coe_eval₂Hom]
  exact congrArg₂ (MvPolynomial.eval₂ · · _) (RingHom.ext fun _ => by simp)
    (_root_.funext fun v => by cases v <;> simp)

/-- **Tight univariate degree bound for `evalMaskPoly`**: when every `P i` has degree
`< sys.params.dim 0 + 1`, `(sys.evalMaskPoly m P).natDegree` is at most
`constraintDegBound (sys.constraintPoly m) (sys.params.dim 0)`. -/
theorem natDegree_evalMaskPoly_le (sys : DeepALISystem F w M c_num q_extra)
    (m : Fin c_num) {P : Fin w → F[X]}
    (hP : ∀ i : Fin w, (P i).degree < (sys.params.dim 0 + 1 : ℕ)) :
    (sys.evalMaskPoly m P).natDegree ≤
      constraintDegBound (sys.constraintPoly m) (sys.params.dim 0) := by
  classical
  have hterm (v : Option (Fin M)) : (Option.elim' (Polynomial.X : F[X]) (fun u =>
      (P (sys.maskCol u)).comp (Polynomial.C (sys.maskShift u) * Polynomial.X)) v).natDegree ≤
      Option.elim' 1 (fun _ => sys.params.dim 0) v := by
    cases v <;> dsimp only [Option.elim'] <;> nat_degree
  rw [evalMaskPoly, MvPolynomial.eval₂_eq, constraintDegBound]
  nat_degree
  rename_i μ hμ
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans ?_
  simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, mul_one,
    mul_comm _ (sys.params.dim 0), ← Finset.mul_sum]
  exact Finset.le_sup
    (f := fun μ : Option (Fin M) →₀ ℕ => μ none + sys.params.dim 0 * ∑ u, μ (some u)) hμ

/-- **Pointwise root-set characterization of zerofier divisibility**: when `zerofier m =
∏ x ∈ H, (X - C x)` for a subset `H : Finset F`, divisibility `zerofier m ∣ evalMaskPoly m P` holds
if and only if the algebraic constraint vanishes at every `x ∈ H`. -/
theorem prod_X_sub_C_dvd_evalMaskPoly_iff
    (sys : DeepALISystem F w M c_num q_extra) (m : Fin c_num) (H : Finset F)
    (hZ : sys.zerofier m = ∏ x ∈ H, (Polynomial.X - Polynomial.C x)) (P : Fin w → F[X]) :
    sys.zerofier m ∣ sys.evalMaskPoly m P ↔
      ∀ x ∈ H,
        sys.evalConstraintPoint m x (fun u => (P (sys.maskCol u)).eval (sys.maskShift u * x)) =
          0 := by
  have hdiv := Lagrange.nodal_dvd_iff_eval_eq_zero (f := sys.evalMaskPoly m P)
    (s := H) (v := id) fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij)
  simpa only [hZ, Lagrange.nodal_eq, id_eq, sys.eval_evalMaskPoly] using hdiv

/-- A polynomial tuple `P : Fin w → F[X]` is a valid witness for `sys` when each `P i` has degree
`< params.dim 0 + 1` and every constraint `evalMaskPoly m P` is divisible by `zerofier m`. -/
@[expose] def IsValidWitness (sys : DeepALISystem F w M c_num q_extra) (P : Fin w → F[X]) : Prop :=
  (∀ i : Fin w, (P i).degree < (sys.params.dim 0 + 1 : ℕ)) ∧
    ∀ m : Fin c_num, sys.zerofier m ∣ sys.evalMaskPoly m P

/-- Algebraic satisfiability of `sys`: existence of a low-degree polynomial tuple satisfying all
constraints. -/
@[expose] def Satisfiable (sys : DeepALISystem F w M c_num q_extra) : Prop :=
  ∃ P : Fin w → F[X], sys.IsValidWitness P

/-- Explicit algebraic-linking degree bound
`D_ALI = (q_extra + 1) * (params.dim 0 + 1) - 1 + ∑ m, (zerofier m).natDegree` governing the
out-of-domain DEEP soundness error. -/
@[expose] def linkDegBound (sys : DeepALISystem F w M c_num q_extra) : ℕ :=
  (q_extra + 1) * (sys.params.dim 0 + 1) - 1 + ∑ m : Fin c_num, (sys.zerofier m).natDegree

/-- Exact integer Johnson list-size bound `max 1 ((2 ^ d * (⌈α * 2 ^ d⌉₊ - k)) / ((⌈α * 2 ^ d⌉₊) ^ 2
- 2 ^ d * k))` for degree-`< k + 1` trace and quotient-chunk polynomials at relative agreement
threshold `α`. -/
@[expose] noncomputable def johnsonListBound (sys : DeepALISystem F w M c_num q_extra)
    (α : ℝ) : ℕ :=
  let n : ℕ := 2 ^ sys.params.d
  let k : ℕ := sys.params.dim 0
  let a : ℕ := ⌈α * (n : ℝ)⌉₊
  max 1 ((n * (a - k)) / (a ^ 2 - n * k))

end DeepALISystem

/-- Prover's out-of-domain evaluation claims in DEEP-ALI: `maskVals u` claims
`P_{maskCol u}(maskShift u * z)` and `quotVals j` claims `Q_j(z)`. -/
@[ext] structure DeepALIOpening (F : Type) (M q_extra : ℕ) where
  /-- Claimed evaluations at the `M` shifted out-of-domain points `maskShift u * z`. -/
  maskVals : Fin M → F
  /-- Claimed evaluations of the `q_extra + 1` composition-quotient chunks at `z`. -/
  quotVals : Fin (q_extra + 1) → F

namespace DeepALISystem

variable {F : Type} [Field F] {w M c_num q_extra : ℕ}

/-- Boolean algebraic linking check at out-of-domain challenge `z` and constraint weights `β`:
verifies `∑ m, β_m * C_m(z, maskVals) / Z_m(z) = ∑ j, z ^ (j * (k + 1)) * quotVals j`. -/
@[expose] noncomputable def linkCheck [DecidableEq F]
    (sys : DeepALISystem F w M c_num q_extra)
    (β : Fin c_num → F) (z : F) (op : DeepALIOpening F M q_extra) : Bool :=
  decide
    ((∑ m : Fin c_num,
        β m * (sys.evalConstraintPoint m z op.maskVals / (sys.zerofier m).eval z)) =
      ∑ j : Fin (q_extra + 1), z ^ (j.val * (sys.params.dim 0 + 1)) * op.quotVals j)

/-- Virtual `(M + q_extra)`-term `FRIBatchStmt` produced by DEEP quotienting:
* `base` is the `0`-th composition-quotient chunk's DEEP word
  `(Q_orc 0 s - quotVals 0) / (α s - z)`.
* `terms` packs the `M` mask DEEP words `(T (maskCol u) s - maskVals u) / (α s - maskShift u * z)`
  followed by the `q_extra` higher composition-quotient DEEP words. -/
@[expose] def batchStmt (sys : DeepALISystem F w M c_num q_extra)
    (T : Fin w → OracleTable sys.params.d F)
    (Q_orc : Fin (q_extra + 1) → OracleTable sys.params.d F)
    (z : F) (op : DeepALIOpening F M q_extra) :
    FRIBatchStmt F sys.params.d (M + q_extra) where
  base := deepQuotientWord sys.evalDom (Q_orc 0) z (op.quotVals 0)
  terms := Fin.addCases
    (fun u : Fin M =>
      deepQuotientWord sys.evalDom (T (sys.maskCol u)) (sys.maskShift u * z) (op.maskVals u))
    (fun j : Fin q_extra =>
      deepQuotientWord sys.evalDom (Q_orc j.succ) z (op.quotVals j.succ))

end DeepALISystem

/-- Adaptive (possibly randomized) cheating prover for `DeepALISystem`:
1. commits trace evaluation tables `T : Fin w → OracleTable d F`,
2. upon receiving random constraint-linking scalars `β : Fin c_num → F`, commits
   composition-quotient chunk tables `Q_orc : Fin (q_extra + 1) → OracleTable d F`, and
3. upon receiving out-of-domain sample `z ∈ oodDom`, outputs claimed evaluations `DeepALIOpening`
   together with an adaptive interactive prover for `friSmoothBatchIOP`. -/
structure DeepALIProver {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) where
  /-- Round-0 randomized trace oracle commitment. -/
  commitTrace : PMF (Fin w → OracleTable sys.params.d F)
  /-- Round-1 adaptive randomized composition-quotient chunk commitment given `(T, β)`. -/
  commitQuot :
    (Fin w → OracleTable sys.params.d F) → (Fin c_num → F) →
      PMF (Fin (q_extra + 1) → OracleTable sys.params.d F)
  /-- Round-2 adaptive randomized OOD opening and batched FRI continuation given `(T, β, Q_orc, z)`.
  -/
  openOOD :
    (Fin w → OracleTable sys.params.d F) → (Fin c_num → F) →
      (Fin (q_extra + 1) → OracleTable sys.params.d F) → F →
      PMF (DeepALIOpening F M q_extra ×
        InteractiveIOPProver sys.params.d F
          (FRIBatchChal F sys.params.d sys.params.q (M + q_extra)))

/-- **Interactive DEEP-ALI + Smooth Batched FRI Game**: runs `adv` across trace commitment, uniform
constraint linking `β : Fin c_num → F`, quotient commitment, uniform out-of-domain sampling
`z ∈ sys.oodDom`, the algebraic linking check `sys.linkCheck β z op`, and the `(m + 2)`-round
batched smooth FRI IOP `friSmoothBatchIOP sys.params (M + q_extra)`. -/
@[expose] noncomputable def deepALIGame {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) (adv : DeepALIProver sys) : PMF Bool :=
  adv.commitTrace.bind fun T =>
    (PMF.uniformOfFintype (Fin c_num → F)).bind fun β =>
      (adv.commitQuot T β).bind fun Q_orc =>
        (PMF.uniformOfFinset sys.oodDom sys.hood_nonempty).bind fun z =>
          (adv.openOOD T β Q_orc z).bind fun ⟨op, P_fri⟩ =>
            if sys.linkCheck β z op = true then
              iopInteractiveGame (friSmoothBatchIOP sys.params (M + q_extra))
                (sys.batchStmt T Q_orc z op) P_fri
            else
              PMF.pure false

/-- Honest combined composition-quotient polynomial
`∑ m, C (β m) * (evalMaskPoly m P /ₘ zerofier m)` formed from a polynomial tuple
`P : Fin w → F[X]`. -/
@[expose] noncomputable def honestCombinedQuot {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) (P : Fin w → F[X]) (β : Fin c_num → F) : F[X] :=
  ∑ m : Fin c_num, Polynomial.C (β m) * (sys.evalMaskPoly m P /ₘ sys.zerofier m)

/-- **Honest DEEP-ALI prover** given any polynomial tuple `P : Fin w → F[X]`: commits the coset
evaluations of `P`, commits the `(q_extra + 1)` degree-`(k + 1)` chunks of `honestCombinedQuot`,
opens their exact evaluations at `z`, and executes the honest causal `friSmoothBatchIOP` prover. -/
@[expose] noncomputable def honestDeepALIProver {F : Type} [Field F] [DecidableEq F]
    {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) (P : Fin w → F[X]) : DeepALIProver sys where
  commitTrace := PMF.pure fun i s => (P i).eval (sys.evalDom s)
  commitQuot _ β :=
    let Q_comb := honestCombinedQuot sys P β
    PMF.pure fun j s =>
      (polyDegreeChunk (sys.params.dim 0 + 1) Q_comb j.val).eval (sys.evalDom s)
  openOOD T β Q_orc z :=
    let Q_comb := honestCombinedQuot sys P β
    let op : DeepALIOpening F M q_extra :=
      { maskVals := fun u => (P (sys.maskCol u)).eval (sys.maskShift u * z)
        quotVals := fun j =>
          (polyDegreeChunk (sys.params.dim 0 + 1) Q_comb j.val).eval z }
    let stmt := sys.batchStmt T Q_orc z op
    PMF.pure
      (op, InteractiveIOPProver.ofCausal fun r hist =>
        (friSmoothBatchIOP sys.params (M + q_extra)).proveRound r stmt () hist)

/-- **Perfect completeness of DEEP-ALI + Smooth Batched FRI**: for every valid witness `P`
(`sys.IsValidWitness P`), `deepALIGame sys (honestDeepALIProver sys P)` outputs `true` with
probability `1`. -/
theorem deepALIGame_honest_eq_pure_true {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) {P : Fin w → F[X]} (hP : sys.IsValidWitness P) :
    deepALIGame sys (honestDeepALIProver sys P) = PMF.pure true := by
  simp only [deepALIGame, honestDeepALIProver, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun β _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun z hz_supp => ?_
  have hz : z ∈ sys.oodDom := (PMF.mem_support_uniformOfFinset_iff _ _).mp hz_supp
  let op : DeepALIOpening F M q_extra := ⟨fun u => (P (sys.maskCol u)).eval (sys.maskShift u * z),
    fun j => (polyDegreeChunk (sys.params.dim 0 + 1) (honestCombinedQuot sys P β) j.val).eval z⟩
  have hQdeg : (honestCombinedQuot sys P β).degree <
      ((q_extra + 1) * (sys.params.dim 0 + 1) : ℕ) := by
    have := Nat.mul_pos (Nat.add_one_pos q_extra) (Nat.add_one_pos (sys.params.dim 0))
    nat_degree [honestCombinedQuot]
    rename_i m _
    rw [natDegree_divByMonic _ (sys.hzerofier_monic m)]
    have := (sys.natDegree_evalMaskPoly_le m hP.1).trans_lt (sys.hquot_deg m)
    omega
  have hlink : sys.linkCheck β z op = true := by
    have hsum := congrArg (Polynomial.eval z) (sum_X_pow_mul_polyDegreeChunk hQdeg)
    simp only [DeepALISystem.linkCheck, decide_eq_true_eq, op, eval_finsetSum, eval_mul, eval_pow,
      eval_X] at hsum ⊢
    rw [hsum, honestCombinedQuot, eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨q, hq⟩ := hP.2 m
    simp [hq, mul_divByMonic_cancel_left _ (sys.hzerofier_monic m), ← sys.eval_evalMaskPoly,
      mul_div_cancel_left₀ _ (sys.hood_zerofier z hz m)]
  rw [ite_eq_left hlink, iopInteractiveGame_ofCausal_eq]
  refine (congrArg (PMF.map · _) (funext ?_)).trans (PMF.map_const _ true)
  exact friSmoothBatchIOP_complete sys.params (M + q_extra) _ ()
    ⟨deepQuotientWord_mem_reedSolomon (degree_polyDegreeChunk_lt (sys.params.dim 0) _ 0)
        (sys.hood_coset z hz),
      Fin.addCases
        (fun u => by
          simp only [DeepALISystem.batchStmt, Fin.addCases_left]
          exact deepQuotientWord_mem_reedSolomon (hP.1 _) (sys.hood_mask z hz u))
        (fun j => by
          simp only [DeepALISystem.batchStmt, Fin.addCases_right]
          exact deepQuotientWord_mem_reedSolomon
            (degree_polyDegreeChunk_lt (sys.params.dim 0) _ j.succ.val) (sys.hood_coset z hz))⟩

/-- Candidate polynomial list for trace column `i : Fin w` at agreement threshold `a`: equals
`agreePolyList sys.evalDom (k + 1) (T i) a` when column `i` is referenced by at least one mask
entry, and `{0}` otherwise. -/
@[expose] noncomputable def traceColCandList {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ} (sys : DeepALISystem F w M c_num q_extra)
    (T : Fin w → OracleTable sys.params.d F) (a : ℕ) (i : Fin w) : Finset F[X] :=
  if ∃ u : Fin M, sys.maskCol u = i then
    agreePolyList sys.evalDom (sys.params.dim 0 + 1) (T i) a
  else
    {0}

/-- Membership characterization for `traceColCandList`. -/
theorem mem_traceColCandList {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ} (sys : DeepALISystem F w M c_num q_extra)
    (T : Fin w → OracleTable sys.params.d F) (a : ℕ) (i : Fin w) (p : F[X]) :
    p ∈ traceColCandList sys T a i ↔
      if ∃ u : Fin M, sys.maskCol u = i then
        p ∈ agreePolyList sys.evalDom (sys.params.dim 0 + 1) (T i) a
      else p = 0 := by
  unfold traceColCandList
  split_ifs <;> simp

/-- Cardinality bound for `traceColCandList`: at most `L` whenever column `i`'s candidate list
has cardinality at most `L` and `1 ≤ L`. -/
theorem card_traceColCandList_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ} (sys : DeepALISystem F w M c_num q_extra)
    (T : Fin w → OracleTable sys.params.d F) {a L : ℕ} (i : Fin w) (hL1 : 1 ≤ L)
    (hcard : (agreePolyList sys.evalDom (sys.params.dim 0 + 1) (T i) a).card ≤ L) :
    (traceColCandList sys T a i).card ≤ L := by
  unfold traceColCandList
  split_ifs <;> simp [hcard, hL1]

private lemma degree_lt_of_mem_traceColCandList {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ} {sys : DeepALISystem F w M c_num q_extra}
    {T : Fin w → OracleTable sys.params.d F} {a : ℕ} {i : Fin w} {p : F[X]}
    (hp : p ∈ traceColCandList sys T a i) :
    p.degree < (sys.params.dim 0 + 1 : ℕ) := by
  rw [mem_traceColCandList] at hp
  split_ifs at hp
  · exact (mem_agreePolyList.mp hp).1
  · exact hp.symm ▸ WithBot.bot_lt_coe _

/-- **Deterministic correlated-agreement extraction bridge from `batchStmt ∈ batchProximityLang` to
candidate trace and quotient-chunk polynomials**: whenever `z ∈ sys.oodDom`,
`sys.params.dim 0 + 1 ≤ 2 ^ d - e`, and `sys.batchStmt T Q_orc z op ∈
sys.params.batchProximityLang (M + q_extra) e`, there exist:
1. a trace polynomial tuple `P : Fin w → F[X]` with `P i ∈ traceColCandList sys T (2 ^ d - e) i`,
   `deg(P i) < k + 1`, and `(P (maskCol u)).eval (maskShift u * z) = op.maskVals u` for all `u`, and
2. a quotient-chunk tuple `Q_poly : Fin (q_extra + 1) → F[X]` with
   `Q_poly j ∈ agreePolyList sys.evalDom (k + 1) (Q_orc j) (2 ^ d - e)`, `deg(Q_poly j) < k + 1`,
   and `(Q_poly j).eval z = op.quotVals j` for all `j`. -/
theorem exists_polys_of_batchStmt_mem_proximityLang {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra e : ℕ}
    (sys : DeepALISystem F w M c_num q_extra)
    {T : Fin w → OracleTable sys.params.d F}
    {Q_orc : Fin (q_extra + 1) → OracleTable sys.params.d F}
    {z : F} (hz : z ∈ sys.oodDom) {op : DeepALIOpening F M q_extra}
    (hinterp_card : sys.params.dim 0 + 1 ≤ 2 ^ sys.params.d - e)
    (hmem : sys.batchStmt T Q_orc z op ∈ sys.params.batchProximityLang (M + q_extra) e) :
    ∃ (P : Fin w → F[X]) (Q_poly : Fin (q_extra + 1) → F[X]),
      P ∈ Fintype.piFinset (traceColCandList sys T (2 ^ sys.params.d - e)) ∧
      Q_poly ∈ Fintype.piFinset
        (fun j => agreePolyList sys.evalDom (sys.params.dim 0 + 1) (Q_orc j)
          (2 ^ sys.params.d - e)) ∧
      (∀ i : Fin w, (P i).degree < (sys.params.dim 0 + 1 : ℕ)) ∧
      (∀ j : Fin (q_extra + 1), (Q_poly j).degree < (sys.params.dim 0 + 1 : ℕ)) ∧
      (∀ u : Fin M, (P (sys.maskCol u)).eval (sys.maskShift u * z) = op.maskVals u) ∧
      (∀ j : Fin (q_extra + 1), (Q_poly j).eval z = op.quotVals j) := by
  classical
  obtain ⟨D', hD'_card, v₀, hv₀, v, hv, hagree⟩ := hmem
  have hQ (j : Fin (q_extra + 1)) : ∃ qj : F[X], qj.degree < (sys.params.dim 0 + 1 : ℕ) ∧
      qj.eval z = op.quotVals j ∧ ∀ s ∈ D', Q_orc j s = qj.eval (sys.evalDom s) :=
    j.cases (exists_poly_of_deepQuotientWord_agree (fun s _ => sys.hood_coset z hz s) hv₀
      fun s hs => (hagree s hs).1) fun j => exists_poly_of_deepQuotientWord_agree
        (fun s _ => sys.hood_coset z hz s) (hv (Fin.natAdd M j)) fun s hs => by
          simpa only [DeepALISystem.batchStmt, Fin.addCases_right] using
            (hagree s hs).2 (Fin.natAdd M j)
  choose Q_poly hQ_deg hQ_eval hQ_ag using hQ
  choose pm hpm_deg hpm_eval hpm_ag using fun u : Fin M =>
    exists_poly_of_deepQuotientWord_agree (α := sys.evalDom) (fun s _ => sys.hood_mask z hz u s)
      (hv (Fin.castAdd q_extra u)) fun s hs => by
        simpa only [DeepALISystem.batchStmt, Fin.addCases_left] using
          (hagree s hs).2 (Fin.castAdd q_extra u)
  let P : Fin w → F[X] := Function.extend sys.maskCol pm 0
  have hP_mask : ∀ u : Fin M, P (sys.maskCol u) = pm u := Function.FactorsThrough.extend_apply
    (fun u₁ u₂ hcol => eq_of_degree_lt_of_eval_eq_on sys.evalDom_injective
      (hinterp_card.trans hD'_card) (hpm_deg u₁) (hpm_deg u₂) fun s hs =>
        (hpm_ag u₁ s hs).symm.trans <| (congrArg (T · s) hcol).trans (hpm_ag u₂ s hs)) 0
  have hmem_ag {f : OracleTable sys.params.d F} {p : F[X]}
      (hdeg : p.degree < (sys.params.dim 0 + 1 : ℕ))
      (hag : ∀ s ∈ D', f s = p.eval (sys.evalDom s)) :=
    mem_agreePolyList.mpr ⟨hdeg, hD'_card.trans <| Finset.card_le_card fun s hs =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, (hag s hs).symm⟩⟩
  have hP_mem : P ∈ Fintype.piFinset (traceColCandList sys T (2 ^ sys.params.d - e)) :=
    Fintype.mem_piFinset.mpr fun i => (mem_traceColCandList ..).mpr <| by
      split_ifs with hi
      · exact hi.elim fun u hu => hu ▸ hP_mask u ▸ hmem_ag (hpm_deg u) (hpm_ag u)
      · exact Function.extend_apply' _ _ _ hi
  exact ⟨P, Q_poly, hP_mem, Fintype.mem_piFinset.mpr fun j => hmem_ag (hQ_deg j) (hQ_ag j),
    fun i => degree_lt_of_mem_traceColCandList (Fintype.mem_piFinset.mp hP_mem i), hQ_deg,
    fun u => hP_mask u ▸ hpm_eval u, hQ_eval⟩

/-- Full zerofier product `∏ m, sys.zerofier m`. -/
private noncomputable def zerofierProd {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) : F[X] :=
  ∏ m : Fin c_num, sys.zerofier m

/-- Cofactor `∏_{m' ≠ m} sys.zerofier m'` of constraint `m`. -/
private noncomputable def zerofierCofactor {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) (m : Fin c_num) : F[X] :=
  ∏ m' ∈ Finset.univ.erase m, sys.zerofier m'

/-- Clearing-denominators numerator `∑ m, C (β m) * evalMaskPoly m P * zerofierCofactor m`. -/
private noncomputable def linkNumerator {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) (P : Fin w → F[X]) (β : Fin c_num → F) : F[X] :=
  ∑ m : Fin c_num, Polynomial.C (β m) * sys.evalMaskPoly m P * zerofierCofactor sys m

/-- Assembled composition-quotient polynomial `∑ j, X ^ (j * (k + 1)) * Q_poly j`. -/
private noncomputable def assembleQuotPoly {F : Type} [Field F] {q_extra : ℕ} (k : ℕ)
    (Q_poly : Fin (q_extra + 1) → F[X]) : F[X] :=
  ∑ j : Fin (q_extra + 1), Polynomial.X ^ (j.val * (k + 1)) * Q_poly j

private lemma monic_zerofierCofactor {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) (m : Fin c_num) :
    (zerofierCofactor sys m).Monic :=
  monic_prod_of_monic _ _ fun m' _ => sys.hzerofier_monic m'

private lemma zerofier_mul_cofactor {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) (m : Fin c_num) :
    sys.zerofier m * zerofierCofactor sys m = zerofierProd sys :=
  Finset.mul_prod_erase Finset.univ sys.zerofier (Finset.mem_univ m)

/-- **Single-tuple ALI divisibility escape bound (`≤ 1 / |F|`)**: for any `P : Fin w → F[X]` that
violates at least one constraint `¬ (sys.zerofier m₀ ∣ sys.evalMaskPoly m₀ P)`, at most
`|F| ^ (c_num - 1)` vectors `β : Fin c_num → F` satisfy `zerofierProd sys ∣ linkNumerator sys P β`.
-/
private lemma toOuterMeasure_zerofierProd_dvd_linkNumerator_le
    {F : Type} [Field F] [Fintype F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra) {P : Fin w → F[X]}
    {m₀ : Fin c_num} (hnot_dvd : ¬ (sys.zerofier m₀ ∣ sys.evalMaskPoly m₀ P)) :
    (PMF.uniformOfFintype (Fin c_num → F)).toOuterMeasure
        {β | zerofierProd sys ∣ linkNumerator sys P β} ≤
      (1 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  refine PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update m₀ _ fun β => ?_
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr <| Finset.card_le_one.mpr fun _ hb₁ _ hb₂ =>
    by_contra fun hne => ?_) _).trans_eq (by simp)
  have hdvd := dvd_sub (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2
  rw [← zerofier_mul_cofactor sys m₀, linkNumerator, linkNumerator, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single m₀ (fun _ _ hm => by simp [hm]) (by simp)] at hdvd
  simp only [Function.update_self, ← sub_mul, ← C_sub] at hdvd
  exact hnot_dvd <| (IsUnit.dvd_mul_left (isUnit_C.mpr (sub_ne_zero.mpr hne).isUnit)).mp <|
    (mul_dvd_mul_iff_right (monic_zerofierCofactor sys m₀).ne_zero).mp hdvd

private lemma natDegree_linkDiff_le {F : Type} [Field F] {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra)
    {P : Fin w → F[X]} (hP : ∀ i : Fin w, (P i).degree < (sys.params.dim 0 + 1 : ℕ))
    {Q_poly : Fin (q_extra + 1) → F[X]}
    (hQ : ∀ j : Fin (q_extra + 1), (Q_poly j).degree < (sys.params.dim 0 + 1 : ℕ))
    (β : Fin c_num → F) :
    (linkNumerator sys P β -
      assembleQuotPoly (sys.params.dim 0) Q_poly * zerofierProd sys).natDegree ≤
        sys.linkDegBound := by
  have := Nat.mul_pos (Nat.add_one_pos q_extra) (Nat.add_one_pos (sys.params.dim 0))
  rw [DeepALISystem.linkDegBound, ← natDegree_prod_of_monic _ _ fun m _ => sys.hzerofier_monic m]
  nat_degree [linkNumerator, assembleQuotPoly]
  · rename_i m _
    have := (sys.hzerofier_monic m).natDegree_mul (monic_zerofierCofactor sys m)
    rw [zerofier_mul_cofactor, zerofierProd] at this
    have := (sys.natDegree_evalMaskPoly_le m hP).trans_lt (sys.hquot_deg m)
    omega
  · refine Nat.add_le_add_right ?_ _
    nat_degree
    rename_i j _
    have := Nat.add_mul j.val 1 (sys.params.dim 0 + 1) ▸ Nat.mul_le_mul_right _ j.isLt
    omega

private lemma eval_linkDiff_eq_zero_of_linkCheck {F : Type} [Field F] [DecidableEq F]
    {w M c_num q_extra : ℕ}
    (sys : DeepALISystem F w M c_num q_extra)
    {P : Fin w → F[X]} {Q_poly : Fin (q_extra + 1) → F[X]}
    {β : Fin c_num → F} {z : F} (hz : z ∈ sys.oodDom) {op : DeepALIOpening F M q_extra}
    (hlink : sys.linkCheck β z op = true)
    (hP_eval : ∀ u : Fin M, (P (sys.maskCol u)).eval (sys.maskShift u * z) = op.maskVals u)
    (hQ_eval : ∀ j : Fin (q_extra + 1), (Q_poly j).eval z = op.quotVals j) :
    (linkNumerator sys P β -
      assembleQuotPoly (sys.params.dim 0) Q_poly * zerofierProd sys).eval z = 0 := by
  simp only [DeepALISystem.linkCheck, decide_eq_true_eq] at hlink
  rw [eval_sub, eval_mul, sub_eq_zero, linkNumerator, assembleQuotPoly,
    eval_finsetSum, eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_X, hQ_eval, ← hlink, Finset.sum_mul, eval_C,
    sys.eval_evalMaskPoly, hP_eval]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← zerofier_mul_cofactor sys m, eval_mul]
  field_simp [sys.hood_zerofier z hz m]

/-- Master list-parameterized adaptive soundness theorem for `deepALIGame`: given candidate list cap
`L ≥ 1` at agreement `2 ^ d - e ≥ k + 1` and batched FRI soundness budget `ε_fri` on statements
outside `batchProximityLang`, bounds the total acceptance probability of any adaptive prover `adv`
on an unsatisfiable constraint system `sys`. -/
private lemma deepALIGame_le_of_listBound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra e L : ℕ} {ε_fri : ℝ≥0∞}
    (sys : DeepALISystem F w M c_num q_extra)
    (hunsat : ¬ sys.Satisfiable) (hL1 : 1 ≤ L)
    (hinterp_card : sys.params.dim 0 + 1 ≤ 2 ^ sys.params.d - e)
    (hlist : ∀ v : OracleTable sys.params.d F,
      (agreePolyList sys.evalDom (sys.params.dim 0 + 1) v (2 ^ sys.params.d - e)).card ≤ L)
    (hfri : ∀ (stmt : FRIBatchStmt F sys.params.d (M + q_extra)),
      stmt ∉ sys.params.batchProximityLang (M + q_extra) e →
      ∀ P_fri : InteractiveIOPProver sys.params.d F
        (FRIBatchChal F sys.params.d sys.params.q (M + q_extra)),
        iopInteractiveGame (friSmoothBatchIOP sys.params (M + q_extra)) stmt P_fri true ≤ ε_fri)
    (adv : DeepALIProver sys) :
    deepALIGame sys adv true ≤
      ((L ^ w : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ((L ^ (w + (q_extra + 1)) * sys.linkDegBound : ℕ) : ℝ≥0∞) /
          (sys.oodDom.card : ℝ≥0∞) +
        ε_fri := by
  classical
  rw [← PMF.toOuterMeasure_apply_singleton, deepALIGame, add_assoc]
  have hUnion {α β : Type} (p : PMF α) (S : Finset β) (P : β → α → Prop) {M c : ℕ} {d : ℝ≥0∞}
      (hM : S.card ≤ M) (hB : ∀ a ∈ S, p.toOuterMeasure {x | ¬ P a x} ≤ (c : ℝ≥0∞) / d) :
      p.toOuterMeasure {x | ∀ a ∈ S, P a x}ᶜ ≤ ((M * c : ℕ) : ℝ≥0∞) / d := by
    refine ((MeasureTheory.measure_mono fun _ hx => by simpa [not_forall] using hx).trans <|
      (MeasureTheory.measure_biUnion_finset_le S _).trans
        (Finset.sum_le_card_nsmul S _ _ hB)).trans ?_
    rw [nsmul_eq_mul, mul_div_assoc', ← Nat.cast_mul]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right c hM)) d
  have hpi {m} (f : Fin m → Finset F[X]) (hf : ∀ i, (f i).card ≤ L) :
      (Fintype.piFinset f).card ≤ L ^ m := by
    simpa [Fintype.card_piFinset] using Finset.prod_le_pow_card Finset.univ _ L fun i _ => hf i
  refine PMF.toOuterMeasure_bind_le adv.commitTrace _ {true} fun T => ?_
  let L_P := Fintype.piFinset (traceColCandList sys T (2 ^ sys.params.d - e))
  have hLP := hpi _ fun i => card_traceColCandList_le sys T i hL1 (hlist (T i))
  have hdegP {P} (hP : P ∈ L_P) i :=
    degree_lt_of_mem_traceColCandList (Fintype.mem_piFinset.mp hP i)
  refine (PMF.toOuterMeasure_bind_failure_le (PMF.uniformOfFintype _) _
    {β | ∀ P ∈ L_P, ¬ (zerofierProd sys ∣ linkNumerator sys P β)} {true} _
    fun β _ hβ_good => PMF.toOuterMeasure_bind_le (adv.commitQuot T β) _ {true}
      fun Q_orc => ?_).trans (add_le_add ?_ le_rfl)
  · let L_Q := Fintype.piFinset fun j =>
      agreePolyList sys.evalDom (sys.params.dim 0 + 1) (Q_orc j) (2 ^ sys.params.d - e)
    refine (PMF.toOuterMeasure_bind_failure_le (PMF.uniformOfFinset sys.oodDom sys.hood_nonempty) _
      {z | ∀ pq ∈ L_P ×ˢ L_Q, (linkNumerator sys pq.1 β -
        assembleQuotPoly (sys.params.dim 0) pq.2 * zerofierProd sys).eval z ≠ 0} {true} ε_fri
      fun z hz_supp hz_good => PMF.toOuterMeasure_bind_le (adv.openOOD T β Q_orc z) _ {true}
        fun ⟨op, P_fri⟩ => by
          dsimp only
          split_ifs with hlink
          · have hz_ood := (PMF.mem_support_uniformOfFinset_iff _ _).mp hz_supp
            exact (PMF.toOuterMeasure_apply_singleton ..).trans_le <| hfri _ (fun hmem =>
              let ⟨P, Q_poly, hP_mem, hQ_mem, _, _, hP_eval, hQ_eval⟩ :=
                exists_polys_of_batchStmt_mem_proximityLang sys hz_ood hinterp_card hmem
              hz_good (P, Q_poly) (Finset.mem_product.mpr ⟨hP_mem, hQ_mem⟩)
                (eval_linkDiff_eq_zero_of_linkCheck sys hz_ood hlink hP_eval hQ_eval)) P_fri
          · simp).trans (add_le_add ?_ le_rfl)
    exact hUnion _ (L_P ×ˢ L_Q) _ (Finset.card_product L_P L_Q ▸ pow_add L w (q_extra + 1) ▸
      Nat.mul_le_mul hLP (hpi _ fun j => hlist (Q_orc j))) fun pq hpq => by
        obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hpq
        simp only [PMF.toOuterMeasure_uniformOfFinset, ← div_eq_mul_inv, Set.mem_ofPred_eq, not_not]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr <| (Polynomial.card_filter_eval_eq_zero_le
          (fun h0 => hβ_good pq.1 hP ⟨_, by rw [sub_eq_zero.mp h0, mul_comm]⟩) sys.oodDom).trans <|
          natDegree_linkDiff_le sys (hdegP hP)
            (fun j => (mem_agreePolyList.mp (Fintype.mem_piFinset.mp hQ j)).1) β) _
  · simpa only [mul_one] using hUnion _ L_P _ (c := 1) hLP fun P hP => by
      obtain ⟨m₀, hm₀⟩ := not_forall.mp fun hall => hunsat ⟨P, hdegP hP, hall⟩
      simpa only [not_not, Nat.cast_one] using
        toOuterMeasure_zerofierProd_dvd_linkNumerator_le sys hm₀

/-- **Unconditional adaptive soundness of DEEP-ALI + Smooth Batched FRI across the unique-decoding
radius** (`2 * e + (sys.params.dim 0 + 1) ≤ 2 ^ d`): if `sys` is unsatisfiable, every adaptive
prover `adv` convinces the verifier with probability at most
`1 / |F| + sys.linkDegBound / #sys.oodDom + (2 * 2^d - 2^(d - totalLog)) / |F| +
((2^d - e - 1) / 2^d) ^ q`. -/
theorem deepALIGame_le_of_unique {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra e : ℕ}
    (sys : DeepALISystem F w M c_num q_extra)
    (hunsat : ¬ sys.Satisfiable)
    (huniq : 2 * e + (sys.params.dim 0 + 1) ≤ 2 ^ sys.params.d)
    (adv : DeepALIProver sys) :
    deepALIGame sys adv true ≤
      (1 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        (sys.linkDegBound : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) +
        (((2 * 2 ^ sys.params.d - 2 ^ (sys.params.d - sys.params.totalLog) : ℕ) : ℝ≥0∞) /
            (Fintype.card F : ℝ≥0∞) +
          (((2 ^ sys.params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ sys.params.d : ℝ≥0∞)) ^
            sys.params.q) := by
  simpa only [one_pow, one_mul, Nat.cast_one] using
    deepALIGame_le_of_listBound (e := e) (L := 1) sys hunsat le_rfl (by omega)
      (fun v => card_agreePolyList_le_one_of_unique sys.evalDom_injective
        (by rw [Fintype.card_fin]; omega) v)
      (fun stmt hfar P_fri =>
        friSmoothBatchIOP_interactiveGame_proximity_le_of_unique sys.params (M + q_extra)
          (by omega) hfar P_fri)
      adv

/-- **Unconditional adaptive soundness of DEEP-ALI + Smooth Batched FRI up to the Johnson bound**
(`√ρ + η ≤ α ≤ 1`, `k + 1 ≤ ⌈α * 2 ^ d⌉₊`, `2 ^ d * k < (⌈α * 2 ^ d⌉₊) ^ 2`): if `sys` is
unsatisfiable, every adaptive prover `adv` convinces the verifier with probability at most
`(L ^ w) / |F| + (L ^ (w + q_extra + 1) * sys.linkDegBound) / #sys.oodDom +
ENNReal.ofReal (friSmoothBatchJohnsonEtaCommitError sys.params η + α ^ q)`, where
`L = sys.johnsonListBound α` (using this library's explicit Siegel constants for batched FRI). -/
theorem deepALIGame_le_of_johnson_eta {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w M c_num q_extra : ℕ} {η α : ℝ}
    (sys : DeepALISystem F w M c_num q_extra)
    (hunsat : ¬ sys.Satisfiable) (hη : 0 < η)
    (hα_ge : Real.sqrt ((sys.params.dim 0 : ℝ) / (2 ^ sys.params.d : ℝ)) + η ≤ α)
    (hα_le : α ≤ 1)
    (hinterp_card : sys.params.dim 0 + 1 ≤ ⌈α * (2 ^ sys.params.d : ℝ)⌉₊)
    (hjohnson : 2 ^ sys.params.d * sys.params.dim 0 < ⌈α * (2 ^ sys.params.d : ℝ)⌉₊ ^ 2)
    (adv : DeepALIProver sys) :
    let L := sys.johnsonListBound α
    deepALIGame sys adv true ≤
      ((L ^ w : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ((L ^ (w + (q_extra + 1)) * sys.linkDegBound : ℕ) : ℝ≥0∞) /
          (sys.oodDom.card : ℝ≥0∞) +
        ENNReal.ofReal
          (friSmoothBatchJohnsonEtaCommitError sys.params η + α ^ sys.params.q) := by
  intro L
  let a : ℕ := ⌈α * (2 ^ sys.params.d : ℝ)⌉₊
  have hsub : 2 ^ sys.params.d - (2 ^ sys.params.d - a) = a :=
    Nat.sub_sub_self <| Nat.ceil_le.mpr (by simpa using hα_le)
  refine deepALIGame_le_of_listBound (e := 2 ^ sys.params.d - a) (L := L) sys hunsat
    (le_max_left 1 _) (by rwa [hsub]) (fun v => (card_agreePolyList_le_of_johnson
      sys.evalDom_injective (Nat.succ_pos _) (by simpa [Fintype.card_fin, hsub, a] using hjohnson)
      v).trans <| by simp [L, DeepALISystem.johnsonListBound, hsub, a])
    (fun _ hfar => friSmoothBatchIOP_interactiveGame_le_of_johnson_eta sys.params _ hη hα_ge
      (by rwa [FRISmoothParams.batchCorrAgreeLang,
        friBatchCorrAgreeLang_eq_proximityLang sys.params.initialCode _ hα_le])) adv

end DeepALI

end Cslib.Crypto.Protocols.FRI
