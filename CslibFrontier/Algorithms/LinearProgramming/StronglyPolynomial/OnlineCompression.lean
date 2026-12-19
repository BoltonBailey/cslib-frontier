/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.Reduced
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.MinorCompression
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.OfflineCompression
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.RAM
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SignRounding
public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Size
import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGameModel
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Minor Compression Requests, LLL Lattice Search, and Hybrid Proxy Bit-Sizes

This module formalizes the online request-and-restart engine of Section 3.2–3.4 of
[OpenAI2026StronglyPolynomialLP], unified onto `Cslib.Algorithms.LatticeReduction.IsReduced`
via `lll_short_prefix_of_coefficients` (`SignRounding`) and `RAM.ratBits` (`RAM`):

1. **Online restart trace and dissociation invariant** (`MinorRequest`, `RequestTrace`,
   `RestartTest`, `RequestTrace.replay_invariants`, `RequestTrace.restarts_le`,
   `RequestTrace.common_assignment`, `minor_request_restarts_le`): any online minor request
   sequence whose restarts grow a dissociated generator family restarts at most
   `(7 N² + 8) log₂(N + 1)` times, and admits a single global assignment explaining every reply in
   the active epoch.
2. **Lattice graph test and binary-search residual grid** (`requestForm`, `requestGraph`,
   `requestCutoff`, `RequestSigns`, `dissociated_of_request_search_empty`, `requestGridSearch`,
   `requestGridRun`, `request_grid_affine_approx`, `requestCandidate`, `runMinorRequest`,
   `runMinorRequest_spec`): reduces online minor requests to checking a `(3 / 4)`-LLL-reduced basis
   of the rational graph lattice plus binary search via an exact affine-sign oracle.
3. **Hybrid small/large logarithmic proxy comparison and binary powering bit-bounds**
   (`clearedProxyOffset`, `proxyProduct`, `proxyAffine`, `compareProxyAffine`,
   `compareProxyAffine_correct`, `binaryPowerTrace`, `signedPowerTrace`, `powerProductTrace`,
   `proxyPowerTrace`, `rational_det_height`, `rational_det_bits`, `rational_minor_bits_lpInput`,
   `abs_logb_rat_le_bits`): exact rational comparison of mixed grid-and-symbolic logarithmic forms
   with explicit polynomial bit-length bounds on all intermediate powers and rational minors.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.MinorRequest`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RequestTrace`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RestartTest`: online request transcript
  and restart invariant.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.requestForm`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.requestGraph`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.requestCutoff`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RequestSigns`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.requestGridRun`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.runMinorRequest`: rational graph-lattice
  candidate search and residual grid binary search.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.clearedProxyOffset`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.proxyProduct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.proxyAffine`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.compareProxyAffine`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.proxyPowerTrace`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.matrixEncodingLength`: hybrid proxy
  comparison and rational minor bit-length accounting.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RequestTrace.restarts_le`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RequestTrace.common_assignment`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.minor_request_restarts_le`: restart cap
  and common-assignment consistency for online minor compression.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.runMinorRequest_spec`: soundness of both
  the restart branch (certifying dissociation via `IsReduced (3 / 4)`) and the affine-fit branch
  (approximating `v (Fin.last n)` within `1 / q`).
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.compareProxyAffine_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.proxyPowerTrace_intermediate`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rational_minor_bits_lpInput`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rational_minor_abs_log`: exact hybrid
  sign testing and polynomial bit-length bounds on rational minors and power traces.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 3.2–3.4
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Compression.{Online,Restart,Request}`,
  `OAI.Optimization.LinearProgramming.Compression.{RequestGrid,RequestAlgorithm,Proxy}`, and
  `OAI.Optimization.LinearProgramming.Compression.{PowerBits,RationalMinorSize}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Cslib.Algorithms.LatticeReduction RAM
open scoped BigOperators Matrix

section OnlineTranscript

variable {ι : Type*} [DecidableEq ι]

/-- Online minor request procedure: `none` requests a restart and adjoins `u` to the generator
set `J`; `some q` returns a committed rational log approximation `q`. -/
abbrev MinorRequest (ι : Type*) := Finset ι → ι → Option ℚ

/-- State of an online minor-compression transcript. -/
structure RequestTrace (ι : Type*) where
  /-- Current dissociated generator set. -/
  generators : Finset ι
  /-- Total number of restarts so far. -/
  restarts : ℕ
  /-- Accepted `(minor, value)` replies since the latest restart. -/
  replies : List (ι × ℚ)

/-- Empty initial request trace. -/
@[expose] def RequestTrace.start : RequestTrace ι := ⟨∅, 0, []⟩

/-- Single online request transition. -/
@[expose] def RequestTrace.step (request : MinorRequest ι) (st : RequestTrace ι) (u : ι) :
    RequestTrace ι :=
  match request st.generators u with
  | none => ⟨insert u st.generators, st.restarts + 1, []⟩
  | some q => { st with replies := (u, q) :: st.replies }

/-- Replay a list of requested minor indices from `RequestTrace.start`. -/
@[expose] def RequestTrace.replay (request : MinorRequest ι) (indices : List ι) : RequestTrace ι :=
  indices.foldl (RequestTrace.step request) RequestTrace.start

/-- Elementary restart soundness: every `none` response certifies a fresh index extending
dissociation. -/
structure RestartTest (proxy : ι → ℝ) (request : MinorRequest ι) : Prop where
  /-- A restart index is not already in the generator set. -/
  fresh : ∀ J u, IsDissociated proxy J → request J u = none → u ∉ J
  /-- Adjoining a restart index preserves dissociation. -/
  independent : ∀ J u, IsDissociated proxy J → request J u = none →
    IsDissociated proxy (insert u J)

/-- Replay invariants: generators stay dissociated, their cardinality equals the restart count,
and every reply in the current epoch matches `request st.generators`. -/
theorem RequestTrace.replay_invariants (proxy : ι → ℝ) (request : MinorRequest ι)
    (htest : RestartTest proxy request) (indices : List ι) :
    let st := RequestTrace.replay request indices
    IsDissociated proxy st.generators ∧ st.generators.card = st.restarts ∧
      ∀ u q, (u, q) ∈ st.replies → request st.generators u = some q := by
  let invariant := fun st : RequestTrace ι =>
    IsDissociated proxy st.generators ∧ st.generators.card = st.restarts ∧
      ∀ u q, (u, q) ∈ st.replies → request st.generators u = some q
  have starting : invariant RequestTrace.start := by
    refine ⟨?_, rfl, by simp [RequestTrace.start]⟩
    intro A hA B hB hne
    change A ⊆ ∅ at hA
    change B ⊆ ∅ at hB
    exact (hne ((Finset.subset_empty.mp hA).trans (Finset.subset_empty.mp hB).symm)).elim
  have one_step (st : RequestTrace ι) (u : ι) (hs : invariant st) :
      invariant (st.step request u) := by
    obtain ⟨hJ, hcard, hlog⟩ := hs
    cases he : request st.generators u with
    | none =>
      have hu := htest.fresh _ _ hJ he
      exact ⟨by simpa [RequestTrace.step, he] using htest.independent _ _ hJ he,
        by simp [RequestTrace.step, he, Finset.card_insert_of_notMem hu, hcard],
        by simp [RequestTrace.step, he]⟩
    | some q =>
      refine ⟨by simpa [RequestTrace.step, he] using hJ,
        by simpa [RequestTrace.step, he] using hcard, ?_⟩
      intro v r hvr
      simp only [RequestTrace.step, he, List.mem_cons, Prod.mk.injEq] at hvr
      simp only [RequestTrace.step, he]
      rcases hvr with ⟨rfl, rfl⟩ | ht
      · exact he
      · exact hlog _ _ ht
  have fold (qs : List ι) (st : RequestTrace ι) (hs : invariant st) :
      invariant (qs.foldl (RequestTrace.step request) st) := by
    induction qs generalizing st with
    | nil => exact hs
    | cons u us ih => exact ih _ (one_step _ _ hs)
  exact fold _ _ starting

/-- Any bound on dissociated subset cardinality bounds the total restart count of any prefix. -/
theorem RequestTrace.restarts_le (proxy : ι → ℝ) (request : MinorRequest ι)
    (htest : RestartTest proxy request) (bound : ℝ)
    (hbound : ∀ J : Finset ι, IsDissociated proxy J → (J.card : ℝ) ≤ bound)
    (indices : List ι) : ((RequestTrace.replay request indices).restarts : ℝ) ≤ bound := by
  obtain ⟨hJ, hcard, _⟩ := RequestTrace.replay_invariants proxy request htest indices
  rw [← hcard]
  exact hbound _ hJ

/-- Any per-epoch valid assignment explaining `request J` explains the entire active reply log. -/
theorem RequestTrace.common_assignment (proxy : ι → ℝ) (request : MinorRequest ι)
    (htest : RestartTest proxy request) (valid : (ι → ℚ) → Prop)
    (hlocal : ∀ J : Finset ι, IsDissociated proxy J →
      ∃ f : ι → ℚ, valid f ∧ ∀ u q, request J u = some q → f u = q)
    (indices : List ι) :
    ∃ f : ι → ℚ, valid f ∧ ∀ u q, (u, q) ∈ (RequestTrace.replay request indices).replies →
      f u = q := by
  obtain ⟨hJ, _, hlog⟩ := RequestTrace.replay_invariants proxy request htest indices
  obtain ⟨f, hf, h⟩ := hlocal _ hJ
  exact ⟨f, hf, fun u q huq => h _ _ (hlog u q huq)⟩

/-- Lemma 3.1 bounds the total number of online minor restarts by `(7 N² + 8) log₂(N + 1)`. -/
theorem minor_request_restarts_le {rD rE N : ℕ}
    (D : Matrix (Fin rD) (Fin N) ℚ) (E : Matrix (Fin rE) (Fin N) ℚ)
    (hN : 1 ≤ N) (hrows : rD + rE = N)
    (l : NonzeroPairMinor D E → ℝ)
    (herr : ∀ i, |l i - Real.logb 2 (|((pairMinorValue D E i.val : ℚ) : ℝ)|)| ≤
      1 / 2 ^ (100 * (N + 1) ^ 3 + 7 : ℕ))
    [DecidableEq (NonzeroPairMinor D E)]
    (request : MinorRequest (NonzeroPairMinor D E)) (htest : RestartTest l request)
    (indices : List (NonzeroPairMinor D E)) :
    ((RequestTrace.replay request indices).restarts : ℝ) ≤
      (7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1) := by
  apply RequestTrace.restarts_le l request htest
  intro J hd
  exact dissociated_nonzeroPairMinor_card_le D E hN hrows (Rat.castHom ℝ)
    Rat.cast_injective J l (fun i _ => herr i) hd

end OnlineTranscript

section LatticeRequestTest

/-- Integer linear form `∑ i, z i * x i` on proxy logarithms. -/
@[expose] def requestForm {d : ℕ} (x : Fin d → ℝ) (z : Fin d → ℤ) : ℝ := ∑ i, z i * x i

@[simp, scoped grind =]
theorem requestForm_neg {d : ℕ} (v : Fin d → ℝ) (z : Fin d → ℤ) :
    requestForm v (-z) = -requestForm v z := by
  simp [requestForm, Finset.sum_neg_distrib]

/-- Scalar multiplication of an integer vector commutes with `requestForm`. -/
theorem requestForm_int_mul {d : ℕ} (v : Fin d → ℝ) (z : Fin d → ℤ) (q : ℤ) :
    requestForm v (fun i => q * z i) = (q : ℝ) * requestForm v z := by
  simp only [requestForm, Int.cast_mul, Finset.mul_sum, mul_assoc]

/-- Real Euclidean realization of the rational graph lattice vector `(z, z ⬝ w)`. -/
@[expose] noncomputable def requestGraph {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i => (z i : ℝ)) (requestForm (fun i => w i) z))

@[simp, scoped grind =]
theorem requestGraph_castSucc {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) (i : Fin d) :
    requestGraph w z i.castSucc = z i := by
  simp [requestGraph]

@[simp, scoped grind =]
theorem requestGraph_last {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) :
    requestGraph w z (Fin.last d) = requestForm (fun i => w i) z := by
  simp [requestGraph]

/-- Any ternary relation with residual `≤ 2` has squared graph norm at most `d + 4`. -/
theorem requestGraph_norm_sq_le {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ)
    (hcoeff : ∀ i, |(z i : ℝ)| ≤ 1) (hform : |requestForm (fun i => w i) z| ≤ 2) :
    ‖requestGraph w z‖ ^ 2 ≤ d + 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [requestGraph_castSucc, requestGraph_last]
  have hsum : ∑ i, (z i : ℝ) ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoeff i) 2
  have hsum' : ∑ i, (z i : ℝ) ^ 2 ≤ d := by simpa using hsum
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hform 2
  rw [sq_abs] at hsq
  linarith

/-- Norm bound on `requestGraph w z` bounds every integer coordinate and the residual form. -/
theorem requestGraph_coords_le {d : ℕ} {w : Fin d → ℚ} {z : Fin d → ℤ} {K : ℝ}
    (h : ‖requestGraph w z‖ ≤ K) :
    (∀ i, |(z i : ℝ)| ≤ K) ∧ |requestForm (fun i => w i) z| ≤ K := by
  constructor
  · intro i
    simpa only [Real.norm_eq_abs, requestGraph_castSucc] using
      (PiLp.norm_apply_le (requestGraph w z) i.castSucc).trans h
  · simpa only [Real.norm_eq_abs, requestGraph_last] using
      (PiLp.norm_apply_le (requestGraph w z) (Fin.last d)).trans h

/-- Norm cutoff `2 ^ (d + 2) * (d + 3)` for scanning the LLL-reduced graph basis. -/
@[expose] def requestCutoff (d : ℕ) : ℕ := 2 ^ (d + 2) * (d + 3)

/-- The `2 ^ d` LLL approximation factor on a squared-norm `≤ d + 4` vector fits `requestCutoff`. -/
theorem requestGraph_reduction_bound {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ ^ 2 ≤ d + 4) : (2 : ℝ) ^ d * ‖x‖ ≤ requestCutoff d := by
  have hn : ‖x‖ ≤ 4 * ((d : ℝ) + 3) := by
    nlinarith [norm_nonneg x, sq_nonneg ((d : ℝ) + 2), sq_nonneg (‖x‖ - 1)]
  have h := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2 : ℝ) ^ d)
  push_cast [requestCutoff, pow_add]
  linarith only [h]

/-- If an LLL prefix spans a short vector with `z last ≠ 0`, some inspected basis vector satisfies
`g i last ≠ 0` and `‖requestGraph w (g i)‖ ≤ requestCutoff d`. -/
theorem exists_short_request_basis_vector {d : ℕ} (w : Fin d → ℚ) (g : Fin d → Fin d → ℤ)
    (z : Fin d → ℤ) (last : Fin d) (hz : z last ≠ 0)
    (hshort : ‖requestGraph w z‖ ^ 2 ≤ d + 4)
    (hprefix : ∃ j : Fin d, requestGraph w z ∈
      Submodule.span ℝ ((fun i => requestGraph w (g i)) '' Set.Iic j) ∧
      ∀ i ≤ j, ‖requestGraph w (g i)‖ ≤ 2 ^ d * ‖requestGraph w z‖) :
    ∃ i, g i last ≠ 0 ∧ ‖requestGraph w (g i)‖ ≤ requestCutoff d := by
  obtain ⟨j, hspan, hsmall⟩ := hprefix
  have any : ∃ i ≤ j, g i last ≠ 0 := by
    by_contra! hall
    let ev : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ :=
      PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) => ℝ) last.castSucc
    have hker : Submodule.span ℝ ((fun i => requestGraph w (g i)) '' Set.Iic j) ≤
        LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change requestGraph w (g i) last.castSucc = 0
      simp [hall i hi]
    have hx := hker hspan
    change requestGraph w z last.castSucc = 0 at hx
    rw [requestGraph_castSucc, Int.cast_eq_zero] at hx
    exact hz hx
  obtain ⟨i, hi, hne⟩ := any
  exact ⟨i, hne, (hsmall i hi).trans (requestGraph_reduction_bound hshort)⟩

/-- Agreement of nonnegativity for all integer affine forms with `ℓ₁` budget at most `M`. -/
@[expose] def RequestSigns {d : ℕ} (v w : Fin d → ℝ) (M : ℕ) : Prop :=
  ∀ (z : Fin d → ℤ) (c : ℤ), (∑ i, |(z i : ℝ)|) + |(c : ℝ)| ≤ M →
    (0 ≤ requestForm v z + c ↔ 0 ≤ requestForm w z + c)

/-- `RequestSigns` preserves two-sided `|requestForm · z| ≤ K` bounds within budget `M`. -/
theorem RequestSigns.abs_iff {d M : ℕ} {v w : Fin d → ℝ} (h : RequestSigns v w M)
    (z : Fin d → ℤ) (K : ℕ) (hbudget : (∑ i, |(z i : ℝ)|) + K ≤ M) :
    |requestForm v z| ≤ K ↔ |requestForm w z| ≤ K := by
  have hp := h z K (by simpa using hbudget)
  have hm := h (-z) K (by simpa using hbudget)
  simp only [requestForm_neg, Int.cast_natCast] at hp hm
  rw [abs_le, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith only [hp.mp (by linarith only [hlo])],
      by linarith only [hm.mp (by linarith only [hhi])]⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith only [hp.mpr (by linarith only [hlo])],
      by linarith only [hm.mpr (by linarith only [hhi])]⟩

/-- Empty candidate search certifies dissociation of the enlarged proxy family. -/
theorem dissociated_of_request_search_empty {d : ℕ} (v : Fin d → ℝ) (w : Fin d → ℚ)
    (g : Fin d → Fin d → ℤ) (last : Fin d)
    (hprev : IsDissociated v (Finset.univ.erase last))
    (hsign : RequestSigns v (fun i => w i) ((d + 2) * (requestCutoff d + 3)))
    (hlll : ∀ z : Fin d → ℤ, z last ≠ 0 → ∃ j : Fin d, requestGraph w z ∈
      Submodule.span ℝ ((fun i => requestGraph w (g i)) '' Set.Iic j) ∧
      ∀ i ≤ j, ‖requestGraph w (g i)‖ ≤ 2 ^ d * ‖requestGraph w z‖)
    (hnone : ¬ ∃ i, g i last ≠ 0 ∧ ‖requestGraph w (g i)‖ ≤ requestCutoff d) :
    IsDissociated v Finset.univ := by
  by_contra hbad
  have hins : insert last (Finset.univ.erase last) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ _)
  obtain ⟨z, hz, hn, hr⟩ := exists_signed_of_not_isDissociated_insert v _ last
    (Finset.notMem_erase _ _) hprev (by rwa [hins])
  rw [hins] at hz hr
  have hone (i : Fin d) : |(z i : ℝ)| ≤ 1 := by
    rcases hz i (by simp) with hi | hi | hi <;> simp [hi]
  have hsum : ∑ i, |(z i : ℝ)| ≤ d := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hone i
  change |requestForm v z| ≤ 2 at hr
  have hwr := (hsign.abs_iff z 2 (by
    cast_nlinarith [Nat.cast_nonneg (α := ℝ) (requestCutoff d)])).mp hr
  exact hnone (exists_short_request_basis_vector w g z last hn
    (requestGraph_norm_sq_le w z hone hwr) (hlll z hn))

/-- A short basis vector in the rounded graph lattice has residual `≤ requestCutoff d` on `v`. -/
theorem abs_requestForm_le_of_basis {d : ℕ} (v : Fin d → ℝ) (w : Fin d → ℚ)
    (z : Fin d → ℤ) (hsign : RequestSigns v (fun i => w i) ((d + 2) * (requestCutoff d + 3)))
    (hshort : ‖requestGraph w z‖ ≤ requestCutoff d) :
    |requestForm v z| ≤ requestCutoff d := by
  obtain ⟨hc, hr⟩ := requestGraph_coords_le hshort
  have hsum : ∑ i, |(z i : ℝ)| ≤ d * (requestCutoff d : ℝ) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
  exact (hsign.abs_iff z (requestCutoff d) (by
    cast_nlinarith [Nat.cast_nonneg (α := ℝ) d,
      Nat.cast_nonneg (α := ℝ) (requestCutoff d)])).mpr hr

/-- Exact rational slope obtained by solving `z ⬝ v = r` for `v (Fin.last n)`. -/
@[expose] def requestSlope {n : ℕ} (z : Fin (n + 1) → ℤ) (i : Fin n) : ℚ :=
  -(z i.castSucc : ℚ) / z (Fin.last n)

/-- Exact decomposition of `v (Fin.last n)` into its `requestSlope` combination plus residual. -/
theorem request_affine_identity {n : ℕ} (v : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℤ)
    (hz : z (Fin.last n) ≠ 0) :
    v (Fin.last n) = ∑ i : Fin n, (requestSlope z i : ℝ) * v i.castSucc +
      requestForm v z / (z (Fin.last n) : ℝ) := by
  have hn : (z (Fin.last n) : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [requestForm, Fin.sum_univ_castSucc]
  simp only [requestSlope, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, neg_div,
    div_mul_eq_mul_div, neg_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
  field_simp
  ring

/-- Dividing by a nonzero integer `z last` cannot increase `|requestForm v z|`. -/
theorem request_residual_le {d : ℕ} (v : Fin d → ℝ) (z : Fin d → ℤ) (last : Fin d)
    {K : ℝ} (hz : z last ≠ 0) (hform : |requestForm v z| ≤ K) :
    |requestForm v z / (z last : ℝ)| ≤ K := by
  have hden : (1 : ℝ) ≤ |(z last : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [abs_div, div_le_iff₀ (by linarith only [hden])]
  have hK := (abs_nonneg (requestForm v z)).trans hform
  nlinarith [mul_nonneg hK (sub_nonneg.mpr hden)]

/-- Binary threshold search returning `(floor, queriedThresholds)` over `[lo, lo + 2 ^ depth)`. -/
@[expose] def requestGridSearch (below : ℤ → Bool) : ℕ → ℤ → ℤ × List ℤ
  | 0, lo => (lo, [])
  | k + 1, lo =>
    let mid := lo + 2 ^ k
    let next := requestGridSearch below k (if below mid then lo else mid)
    (next.1, mid :: next.2)

@[simp, scoped grind =]
theorem requestGridSearch_queries (below : ℤ → Bool) (depth : ℕ) (lo : ℤ) :
    (requestGridSearch below depth lo).2.length = depth := by
  induction depth generalizing lo with
  | zero => rfl
  | succ k ih => simp [requestGridSearch, ih]

/-- Correctness of `requestGridSearch` when `below k = true ↔ t < k`. -/
theorem requestGridSearch_correct (below : ℤ → Bool) (t : ℝ)
    (ht : ∀ k : ℤ, below k = true ↔ t < k) (depth : ℕ) (lo : ℤ)
    (hlo : (lo : ℝ) ≤ t) (hhi : t < lo + (2 : ℝ) ^ depth) :
    ((requestGridSearch below depth lo).1 : ℝ) ≤ t ∧
      t < (requestGridSearch below depth lo).1 + 1 := by
  induction depth generalizing lo with
  | zero => simpa [requestGridSearch] using And.intro hlo hhi
  | succ k ih =>
    let mid := lo + (2 : ℤ) ^ k
    have hm : (mid : ℝ) = lo + (2 : ℝ) ^ k := by simp [mid]
    rw [pow_succ] at hhi
    by_cases ht' : below mid = true
    · have hm' := (ht mid).mp ht'
      rw [hm] at hm'
      dsimp [mid] at ht'
      simpa [requestGridSearch, ht'] using ih lo hlo hm'
    · have hm' := le_of_not_gt fun h => ht' ((ht mid).mpr h)
      have hb : below mid = false := Bool.eq_false_iff.mpr ht'
      dsimp [mid] at hb
      simpa [requestGridSearch, hb, mid] using ih mid hm' (by rw [hm]; linarith)

/-- Sign-cleared oracle query testing `(q : ℝ) * requestForm v z / z last < k`. -/
@[expose] def requestGridBelow {d : ℕ} (oracle : (Fin d → ℤ) → ℤ → Bool) (z : Fin d → ℤ)
    (last : Fin d) (q : ℕ) (k : ℤ) : Bool :=
  if 0 < z last then oracle (fun i => (q : ℤ) * z i) (-k * z last)
  else oracle (fun i => -(q : ℤ) * z i) (k * z last)

/-- Correctness of `requestGridBelow` under a strict-negativity affine sign oracle. -/
theorem requestGridBelow_correct {d : ℕ} (v : Fin d → ℝ)
    (oracle : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0)
    (z : Fin d → ℤ) (last : Fin d) (hne : z last ≠ 0) (q : ℕ) (k : ℤ) :
    requestGridBelow oracle z last q k = true ↔
      (q : ℝ) * requestForm v z / (z last : ℝ) < k := by
  by_cases hz : 0 < z last
  · have hp : 0 < (z last : ℝ) := by exact_mod_cast hz
    simp only [requestGridBelow, hz, ↓reduceIte, ho, requestForm_int_mul, div_lt_iff₀ hp]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  · have hn : (z last : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (le_of_not_gt hz) hne
    simp only [requestGridBelow, hz, ↓reduceIte, ho, requestForm_int_mul, div_lt_iff_of_neg hn]
    push_cast
    constructor <;> intro h <;> linarith only [h]

/-- Binary grid search over `[-K, K]` at resolution `1 / q`. -/
@[expose] def requestGridRun {d : ℕ} (oracle : (Fin d → ℤ) → ℤ → Bool) (z : Fin d → ℤ)
    (last : Fin d) (q K : ℕ) : ℤ × List ℤ :=
  requestGridSearch (requestGridBelow oracle z last q) ((2 * K * q).log2 + 1) (-(K * q : ℕ))

@[simp, scoped grind =]
theorem requestGridRun_queries {d : ℕ} (oracle : (Fin d → ℤ) → ℤ → Bool) (z : Fin d → ℤ)
    (last : Fin d) (q K : ℕ) :
    (requestGridRun oracle z last q K).2.length = (2 * K * q).log2 + 1 :=
  requestGridSearch_queries _ _ _

/-- `requestGridRun` returns the exact floor `⌊q * requestForm v z / z last⌋`. -/
theorem requestGridRun_correct {d : ℕ} (v : Fin d → ℝ)
    (oracle : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0)
    (z : Fin d → ℤ) (last : Fin d) (hne : z last ≠ 0) (q K : ℕ)
    (hres : |requestForm v z / (z last : ℝ)| ≤ K) :
    (requestGridRun oracle z last q K).1 = ⌊(q : ℝ) * (requestForm v z / (z last : ℝ))⌋ := by
  let e := requestForm v z / (z last : ℝ)
  obtain ⟨hl, hu⟩ := abs_le.mp hres
  have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) q)
  have hu' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)
  have hpow : (2 : ℝ) * K * q < 2 ^ ((2 * K * q).log2 + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := 2 * K * q))
  have h := requestGridSearch_correct (requestGridBelow oracle z last q) ((q : ℝ) * e)
    (fun k => by simpa [e, mul_div_assoc] using requestGridBelow_correct v oracle ho z last hne q k)
    ((2 * K * q).log2 + 1) (-(K * q : ℕ))
    (by dsimp [e]; cast_linarith [hl'])
    (by dsimp [e]; cast_linarith [hu', hpow])
  exact (Int.floor_eq_iff.mpr h).symm

/-- Accepted request yields a rational affine fit within `1 / q` using only sign queries. -/
theorem request_grid_affine_approx {n : ℕ} (v : Fin (n + 1) → ℝ)
    (oracle : (Fin (n + 1) → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0)
    (z : Fin (n + 1) → ℤ) (hne : z (Fin.last n) ≠ 0) (q K : ℕ) (hq : 0 < q)
    (hr : |requestForm v z / (z (Fin.last n) : ℝ)| ≤ K) :
    let e' : ℚ := ((requestGridRun oracle z (Fin.last n) q K).1 : ℚ) / q
    |v (Fin.last n) - (∑ i : Fin n, (requestSlope z i : ℝ) * v i.castSucc + e')| <
      (1 : ℝ) / q := by
  dsimp only
  rw [requestGridRun_correct v oracle ho z (Fin.last n) hne q K hr]
  let e := requestForm v z / (z (Fin.last n) : ℝ)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have heq := request_affine_identity v z hne
  change v (Fin.last n) = _ + e at heq
  rw [heq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  change |(_ + e) - (_ + (⌊(q : ℝ) * e⌋ : ℝ) / q)| < (1 : ℝ) / q
  have hlo := Int.floor_le ((q : ℝ) * e)
  have hhi := Int.lt_floor_add_one ((q : ℝ) * e)
  rw [add_sub_add_left_eq_sub, abs_lt]
  constructor
  · rw [← neg_div, div_lt_iff₀ hq', sub_mul, div_mul_cancel₀ _ hq'.ne']
    nlinarith only [hlo]
  · rw [lt_div_iff₀ hq', sub_mul, div_mul_cancel₀ _ hq'.ne']
    nlinarith only [hhi]

/-- Numerator magnitude bound `|num| ≤ K * q` for `requestGridRun`. -/
theorem requestGridRun_num_bound {d : ℕ} (v : Fin d → ℝ)
    (oracle : (Fin d → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0)
    (z : Fin d → ℤ) (last : Fin d) (hne : z last ≠ 0) (q K : ℕ)
    (hres : |requestForm v z / (z last : ℝ)| ≤ K) :
    |(requestGridRun oracle z last q K).1| ≤ (K * q : ℕ) := by
  rw [requestGridRun_correct v oracle ho z last hne q K hres, abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp hres
  have hlo := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) q)
  have hhi := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)
  constructor
  · apply Int.le_floor.mpr
    cast_linarith [hlo]
  · have hf := Int.floor_le_floor hhi
    simpa only [← Nat.cast_mul, Int.floor_natCast, Nat.mul_comm q K] using hf

/-- Exact rational squared norm of `requestGraph w z`. -/
@[expose] def requestGraphSquare {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) : ℚ :=
  ∑ i, (z i : ℚ) ^ 2 + (∑ i, (z i : ℚ) * w i) ^ 2

/-- Cast of `requestGraphSquare` equals `‖requestGraph w z‖ ^ 2`. -/
theorem requestGraphSquare_eq {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) :
    (requestGraphSquare w z : ℝ) = ‖requestGraph w z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [requestGraphSquare, requestForm]

/-- Scan basis vectors in index order for a short vector with nonzero `last` coordinate. -/
@[expose] def requestCandidate {d : ℕ} (w : Fin d → ℚ) (g : Fin d → Fin d → ℤ) (last : Fin d) :
    Option (Fin d) :=
  (List.finRange d).find? fun i => decide (g i last ≠ 0 ∧
    requestGraphSquare w (g i) ≤ (requestCutoff d : ℚ) ^ 2)

/-- Equivalence between rational squared-norm test and real norm bound `requestCutoff d`. -/
theorem requestGraphSquare_le_iff {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) :
    requestGraphSquare w z ≤ (requestCutoff d : ℚ) ^ 2 ↔
      ‖requestGraph w z‖ ≤ requestCutoff d := by
  have hcast : requestGraphSquare w z ≤ (requestCutoff d : ℚ) ^ 2 ↔
      (requestGraphSquare w z : ℝ) ≤ (requestCutoff d : ℝ) ^ 2 := by norm_cast
  rw [hcast, requestGraphSquare_eq, sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)]

/-- Soundness of `requestCandidate = some i`. -/
theorem requestCandidate_some {d : ℕ} {w : Fin d → ℚ} {g : Fin d → Fin d → ℤ}
    {last i : Fin d} (h : requestCandidate w g last = some i) :
    g i last ≠ 0 ∧ ‖requestGraph w (g i)‖ ≤ requestCutoff d := by
  have hs := List.find?_some h
  simpa only [decide_eq_true_eq, requestGraphSquare_le_iff] using hs

/-- Soundness of `requestCandidate = none`. -/
theorem requestCandidate_none {d : ℕ} {w : Fin d → ℚ} {g : Fin d → Fin d → ℤ}
    {last : Fin d} (h : requestCandidate w g last = none) :
    ¬ ∃ i, g i last ≠ 0 ∧ ‖requestGraph w (g i)‖ ≤ requestCutoff d := by
  rintro ⟨i, hn, hs⟩
  have him := List.find?_eq_none.mp h i (List.mem_finRange i)
  exact him (by simpa only [decide_eq_true_eq, requestGraphSquare_le_iff] using And.intro hn hs)

/-- Any integer vector with `z last ≠ 0` has nonzero graph vector. -/
theorem requestGraph_ne_zero {d : ℕ} (w : Fin d → ℚ) (z : Fin d → ℤ) (last : Fin d)
    (hn : z last ≠ 0) : requestGraph w z ≠ 0 := by
  intro h
  have he := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x last.castSucc) h
  have he' : z last = 0 := by simpa [requestGraph_castSucc] using he
  exact hn he'

/-- Unified directly onto `Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)`: when
`requestCandidate = none` on a reduced integer basis spanning the graph lattice, the extended
proxy family is dissociated. -/
theorem requestCandidate_none_dissociated {n : ℕ} (v : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℚ) (g : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hprev : IsDissociated v (Finset.univ.erase (Fin.last n)))
    (hsign : RequestSigns v (fun i => w i) (((n + 1) + 2) * (requestCutoff (n + 1) + 3)))
    (hr : IsReduced (3 / 4) (fun i => requestGraph w (g i)))
    (hspan : ∀ z : Fin (n + 1) → ℤ, ∃ a : Fin (n + 1) → ℤ,
      requestGraph w z = ∑ i, (a i : ℝ) • requestGraph w (g i))
    (hempty : requestCandidate w g (Fin.last n) = none) :
    IsDissociated v Finset.univ := by
  apply dissociated_of_request_search_empty v w g (Fin.last n) hprev hsign _
    (requestCandidate_none hempty)
  intro z hn
  obtain ⟨a, ha⟩ := hspan z
  exact lll_short_prefix_of_coefficients hr a ha (requestGraph_ne_zero w z (Fin.last n) hn)

/-- Execute one online minor request on a rounded proxy vector `w`, reduced basis `g`, and exact
affine sign oracle: `none` requests a restart; `some (slope, offset)` returns the rational affine
representation. -/
@[expose] def runMinorRequest {n : ℕ} (w : Fin (n + 1) → ℚ) (g : Fin (n + 1) → Fin (n + 1) → ℤ)
    (oracle : (Fin (n + 1) → ℤ) → ℤ → Bool) (q : ℕ) : Option ((Fin n → ℚ) × ℚ) :=
  (requestCandidate w g (Fin.last n)).map fun i =>
    (requestSlope (g i),
      ((requestGridRun oracle (g i) (Fin.last n) q (requestCutoff (n + 1))).1 : ℚ) / q)

/-- Full specification of `runMinorRequest` on any `Cslib.Algorithms.LatticeReduction.IsReduced
(3 / 4)` spanning basis of the rational graph lattice. -/
theorem runMinorRequest_spec {n : ℕ} (v : Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℚ)
    (g : Fin (n + 1) → Fin (n + 1) → ℤ) (oracle : (Fin (n + 1) → ℤ) → ℤ → Bool)
    (ho : ∀ z c, oracle z c = true ↔ requestForm v z + c < 0) (q : ℕ) (hq : 0 < q)
    (hprev : IsDissociated v (Finset.univ.erase (Fin.last n)))
    (hsign : RequestSigns v (fun i => w i) (((n + 1) + 2) * (requestCutoff (n + 1) + 3)))
    (hr : IsReduced (3 / 4) (fun i => requestGraph w (g i)))
    (hspan : ∀ z : Fin (n + 1) → ℤ, ∃ a : Fin (n + 1) → ℤ,
      requestGraph w z = ∑ i, (a i : ℝ) • requestGraph w (g i)) :
    match runMinorRequest w g oracle q with
    | none => IsDissociated v Finset.univ
    | some (slope, offset) =>
      |v (Fin.last n) - (∑ i, (slope i : ℝ) * v i.castSucc + offset)| < (1 : ℝ) / q := by
  unfold runMinorRequest
  cases h : requestCandidate w g (Fin.last n) with
  | none => exact requestCandidate_none_dissociated v w g hprev hsign hr hspan h
  | some i =>
    obtain ⟨hne, hshort⟩ := requestCandidate_some h
    apply request_grid_affine_approx v oracle ho (g i) hne q _ hq
    exact request_residual_le v (g i) (Fin.last n) hne
      (abs_requestForm_le_of_basis v w _ hsign hshort)

end LatticeRequestTest

section HybridProxyAndBitBounds

section ProxyComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cleared integer offset combining `c` with all grid-quantized small-log coordinates. -/
@[expose] def clearedProxyOffset (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ) : ℤ :=
  D * c + ∑ i ∈ Finset.univ \ large, a i * grid i

/-- Exact rational product whose base-2 log equals `D * proxyAffine`. -/
@[expose] def proxyProduct (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ)
    (mag : ι → ℚ) : ℚ :=
  2 ^ clearedProxyOffset large D c a grid * ∏ i ∈ large, mag i ^ ((D : ℤ) * a i)

/-- Real affine form mixing symbolic `log₂ (mag i)` on `large` with `grid i / D` off `large`. -/
@[expose] noncomputable def proxyAffine (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ)
    (mag : ι → ℚ) : ℝ :=
  c + ∑ i, (a i : ℝ) * (if i ∈ large then Real.logb 2 (mag i) else (grid i : ℝ) / D)

private theorem logb_zpow' (x : ℝ) (n : ℤ) :
    Real.logb 2 (x ^ n) = n * Real.logb 2 x := by
  simp [Real.logb, Real.log_zpow, mul_div_assoc]

private theorem clearedProxyOffset_add (large : Finset ι) (D : ℕ) (hD : 0 < D)
    (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ) :
    (clearedProxyOffset large D c a grid : ℝ) +
      ∑ i ∈ large, ((D : ℝ) * a i) * Real.logb 2 (mag i) =
    D * proxyAffine large D c a grid mag := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [proxyAffine, mul_add, Finset.mul_sum, ← Finset.sum_sdiff (Finset.subset_univ large)]
  simp only [clearedProxyOffset, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  have hsmall :
      (∑ i ∈ Finset.univ \ large, (D : ℝ) * ((a i : ℝ) *
        (if i ∈ large then Real.logb 2 (mag i) else (grid i : ℝ) / D))) =
       ∑ i ∈ Finset.univ \ large, (a i : ℝ) * grid i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]
    field_simp
  have hlarge :
      (∑ i ∈ large, (D : ℝ) * ((a i : ℝ) *
        (if i ∈ large then Real.logb 2 (mag i) else (grid i : ℝ) / D))) =
       ∑ i ∈ large, ((D : ℝ) * a i) * Real.logb 2 (mag i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_left hi, mul_assoc]
  rw [hsmall, hlarge, add_assoc]

/-- Exact base-2 logarithm identity for `proxyProduct`. -/
theorem logb_proxyProduct (large : Finset ι) (D : ℕ) (hD : 0 < D)
    (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ) (hmag : ∀ i ∈ large, 0 < mag i) :
    Real.logb 2 (proxyProduct large D c a grid mag) = D * proxyAffine large D c a grid mag := by
  have hpow (i) (hi : i ∈ large) : (0 : ℝ) < (mag i : ℝ) ^ ((D : ℤ) * a i) :=
    zpow_pos (by exact_mod_cast hmag i hi) _
  unfold proxyProduct
  push_cast
  rw [Real.logb_mul (by positivity) (Finset.prod_pos fun i hi => hpow i hi).ne',
    logb_zpow', Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_prod _ _ (fun i hi => (hpow i hi).ne')]
  simp only [logb_zpow', Int.cast_mul, Int.cast_natCast]
  exact clearedProxyOffset_add large D hD c a grid mag

private theorem pos_mul_neg_iff {x y : ℝ} (hx : 0 < x) : x * y < 0 ↔ y < 0 := by
  constructor
  · intro h; by_contra! hn; exact (mul_nonneg hx.le hn).not_gt h
  · exact mul_neg_of_pos_of_neg hx

/-- Purely rational sign comparison of `proxyAffine` against `0`. -/
@[expose] def compareProxyAffine (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ)
    (mag : ι → ℚ) : Ordering :=
  if large.Nonempty then
    let p := proxyProduct large D c a grid mag
    if p < 1 then .lt else if 1 < p then .gt else .eq
  else
    let k := clearedProxyOffset large D c a grid
    if k < 0 then .lt else if 0 < k then .gt else .eq

/-- Exact correctness of `compareProxyAffine` across all three orderings (`<`, `>`, `=`). -/
theorem compareProxyAffine_correct (large : Finset ι) (D : ℕ) (hD : 0 < D)
    (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ) (hmag : ∀ i ∈ large, 0 < mag i) :
    compareProxyAffine large D c a grid mag =
      (if proxyAffine large D c a grid mag < 0 then .lt
       else if 0 < proxyAffine large D c a grid mag then .gt else .eq) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  by_cases hl : large.Nonempty
  · rw [compareProxyAffine, ite_eq_left hl]
    have hp : 0 < proxyProduct large D c a grid mag :=
      mul_pos (zpow_pos (by norm_num) _) (Finset.prod_pos fun i hi => zpow_pos (hmag i hi) _)
    have hr : (0 : ℝ) < proxyProduct large D c a grid mag := by exact_mod_cast hp
    have hn := Real.logb_neg_iff (by norm_num : (1 : ℝ) < 2) hr
    have hpos := Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) hr
    rw [logb_proxyProduct large D hD c a grid mag hmag, pos_mul_neg_iff hD'] at hn
    rw [logb_proxyProduct large D hD c a grid mag hmag, mul_pos_iff_of_pos_left hD'] at hpos
    have hn' : proxyAffine large D c a grid mag < 0 ↔ proxyProduct large D c a grid mag < 1 := by
      exact_mod_cast hn
    have hpos' : 0 < proxyAffine large D c a grid mag ↔ 1 < proxyProduct large D c a grid mag := by
      exact_mod_cast hpos
    simp only [hn', hpos']
  · rw [compareProxyAffine, ite_eq_right hl]
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hl
    subst large
    have he := clearedProxyOffset_add (∅ : Finset ι) D hD c a grid mag
    simp only [Finset.sum_empty, add_zero] at he
    have hn : (clearedProxyOffset ∅ D c a grid : ℝ) < 0 ↔ proxyAffine ∅ D c a grid mag < 0 := by
      rw [he, pos_mul_neg_iff hD']
    have hp : (0 : ℝ) < clearedProxyOffset ∅ D c a grid ↔ 0 < proxyAffine ∅ D c a grid mag := by
      rw [he, mul_pos_iff_of_pos_left hD']
    have hn' : clearedProxyOffset ∅ D c a grid < 0 ↔ proxyAffine ∅ D c a grid mag < 0 := by
      exact_mod_cast hn
    have hp' : 0 < clearedProxyOffset ∅ D c a grid ↔ 0 < proxyAffine ∅ D c a grid mag := by
      exact_mod_cast hp
    simp only [hn', hp']

end ProxyComparison

section PowerTraces

/-- Bit-length bound for natural powers `q ^ n`. -/
theorem ratBits_natPow_le (q : ℚ) (n : ℕ) : ratBits (q ^ n) ≤ 3 + n * ratBits q := by
  induction n with
  | zero => simp [ratBits_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact (ratBits_mul_le_add _ _).trans (Nat.add_le_add_right ih _)

/-- Bit-length bound for integer powers `q ^ z`. -/
theorem ratBits_intPow_le (q : ℚ) (z : ℤ) : ratBits (q ^ z) ≤ 3 + z.natAbs * ratBits q := by
  cases z with
  | ofNat n => simpa using ratBits_natPow_le q n
  | negSucc n => simpa [zpow_negSucc] using ratBits_natPow_le q (n + 1)

/-- Bit-length bound for finite rational products. -/
theorem ratBits_partial_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ratBits (∏ i ∈ s, f i) ≤ 3 + ∑ i ∈ s, ratBits (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratBits_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (ratBits_mul_le_add _ _).trans (by omega)

/-- Bit-length bound for `2 ^ k * ∏ i ∈ s, (x i) ^ (e i)`. -/
theorem ratBits_weighted_product_le {ι : Type*} (s : Finset ι) (x : ι → ℚ) (e : ι → ℤ)
    (k : ℤ) : ratBits ((2 : ℚ) ^ k * ∏ i ∈ s, (x i) ^ (e i)) ≤
      9 + 4 * k.natAbs + ∑ i ∈ s, (3 + (e i).natAbs * ratBits (x i)) := by
  have ht : ratBits 2 = 4 := rfl
  have h₀ := ratBits_intPow_le 2 k
  rw [ht, Nat.mul_comm] at h₀
  have h₁ := (ratBits_partial_prod_le s (fun i => (x i) ^ (e i))).trans
    (Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ratBits_intPow_le (x i) (e i)) 3)
  exact (ratBits_mul_le_add _ _).trans (by omega)

/-- Bit-length bound for `proxyProduct`. -/
theorem ratBits_proxyProduct_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ)
    (K E B : ℕ) (hk : (clearedProxyOffset large D c a grid).natAbs ≤ K)
    (he : ∀ i ∈ large, ((D : ℤ) * a i).natAbs ≤ E)
    (hb : ∀ i ∈ large, ratBits (mag i) ≤ B) :
    ratBits (proxyProduct large D c a grid mag) ≤ 9 + 4 * K + large.card * (3 + E * B) := by
  apply (ratBits_weighted_product_le large mag (fun i => (D : ℤ) * a i) _).trans
  apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) 9)
  simpa using Finset.sum_le_sum (s := large) (g := fun _ => 3 + E * B)
    fun i hi => Nat.add_le_add_left (Nat.mul_le_mul (he i hi) (hb i hi)) 3

/-- Natural number decoded from LSB-first binary digits. -/
@[expose] def exponentDigits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (exponentDigits bs)

@[simp, scoped grind =]
theorem exponentDigits_bits (n : ℕ) : exponentDigits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, exponentDigits, ih]

/-- Repeated squaring recording every intermediate scalar. -/
@[expose] def binaryPowerTrace (q : ℚ) : List Bool → ℚ × List ℚ
  | [] => (1, [])
  | false :: bs =>
      let p := binaryPowerTrace q bs
      let sq := p.1 * p.1
      (sq, sq :: p.2)
  | true :: bs =>
      let p := binaryPowerTrace q bs
      let sq := p.1 * p.1
      let value := sq * q
      (value, value :: sq :: p.2)

/-- Result value of `binaryPowerTrace`. -/
@[simp, scoped grind =]
theorem binaryPowerTrace_value (q : ℚ) (bs : List Bool) :
    (binaryPowerTrace q bs).1 = q ^ exponentDigits bs := by
  induction bs with
  | nil => simp [exponentDigits, binaryPowerTrace]
  | cons b bs ih =>
    cases b <;> simp [exponentDigits, binaryPowerTrace, Nat.bit_val, two_mul, pow_add, ih]

/-- Trace length bound `≤ 2 * bs.length` for `binaryPowerTrace`. -/
theorem binaryPowerTrace_length (q : ℚ) (bs : List Bool) :
    (binaryPowerTrace q bs).2.length ≤ 2 * bs.length := by
  induction bs with
  | nil => simp [binaryPowerTrace]
  | cons b bs ih => cases b <;> simp only [binaryPowerTrace, List.length_cons] <;> omega

/-- Every intermediate scalar in `binaryPowerTrace` is a power `q ^ k` with `k ≤ exponent`. -/
theorem binaryPowerTrace_intermediate (q : ℚ) (bs : List Bool) :
    ∀ z ∈ (binaryPowerTrace q bs).2, ∃ k ≤ exponentDigits bs, z = q ^ k := by
  induction bs with
  | nil => simp [binaryPowerTrace]
  | cons b bs ih =>
    have hp := binaryPowerTrace_value q bs
    have hsq : (binaryPowerTrace q bs).1 * (binaryPowerTrace q bs).1 =
        q ^ (2 * exponentDigits bs) := by rw [hp, two_mul, pow_add]
    intro z hz
    cases b with
    | false =>
      change z ∈ _ :: (binaryPowerTrace q bs).2 at hz
      rcases List.mem_cons.mp hz with he | h
      · exact ⟨_, by simp [exponentDigits, Nat.bit_val], he.trans hsq⟩
      · obtain ⟨k, hk, hval⟩ := ih z h
        exact ⟨k, by simp [exponentDigits, Nat.bit_val]; omega, hval⟩
    | true =>
      change z ∈ _ :: _ :: (binaryPowerTrace q bs).2 at hz
      rcases List.mem_cons.mp hz with he | h
      · exact ⟨_, le_rfl, he.trans (binaryPowerTrace_value q (true :: bs))⟩
      · rcases List.mem_cons.mp h with he | h'
        · exact ⟨_, by simp [exponentDigits, Nat.bit_val], he.trans hsq⟩
        · obtain ⟨k, hk, hval⟩ := ih z h'
          exact ⟨k, by simp [exponentDigits, Nat.bit_val]; omega, hval⟩

/-- Signed integer binary powering with a single reciprocal for negative exponents. -/
@[expose] def signedPowerTrace (q : ℚ) : ℤ → ℚ × List ℚ
  | .ofNat n => binaryPowerTrace q n.bits
  | .negSucc n =>
      let p := binaryPowerTrace q (n + 1).bits
      (p.1⁻¹, p.1⁻¹ :: p.2)

@[simp, scoped grind =]
theorem signedPowerTrace_value (q : ℚ) (e : ℤ) : (signedPowerTrace q e).1 = q ^ e := by
  cases e <;> simp [signedPowerTrace, binaryPowerTrace_value, zpow_negSucc]

/-- Operation count bound `≤ 2 * e.natAbs.size + 1` for `signedPowerTrace`. -/
theorem signedPowerTrace_length (q : ℚ) (e : ℤ) :
    (signedPowerTrace q e).2.length ≤ 2 * e.natAbs.size + 1 := by
  cases e with
  | ofNat n =>
    simpa [signedPowerTrace, Nat.size_eq_bits_len] using
      (binaryPowerTrace_length q n.bits).trans (Nat.le_succ _)
  | negSucc n =>
    simpa [signedPowerTrace, Nat.size_eq_bits_len] using
      Nat.succ_le_succ (binaryPowerTrace_length q (n + 1).bits)

/-- Every intermediate scalar in `signedPowerTrace` has bit-length `≤ 3 + |e| * ratBits q`. -/
theorem signedPowerTrace_intermediate (q : ℚ) (e : ℤ) :
    ∀ z ∈ (signedPowerTrace q e).2, ratBits z ≤ 3 + e.natAbs * ratBits q := by
  have hpos (n : ℕ) (z : ℚ) (hz : z ∈ (binaryPowerTrace q n.bits).2) :
      ratBits z ≤ 3 + n * ratBits q := by
    obtain ⟨k, hk, rfl⟩ := binaryPowerTrace_intermediate q n.bits z hz
    rw [exponentDigits_bits] at hk
    exact (ratBits_natPow_le q k).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  cases e with
  | ofNat n => exact hpos n
  | negSucc n =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · simpa [ratBits_inv_eq, binaryPowerTrace_value] using ratBits_natPow_le q (n + 1)
    · exact hpos (n + 1) z h

/-- Product of signed powers recording every intermediate scalar. -/
@[expose] def powerProductTrace : List (ℚ × ℤ) → ℚ × List ℚ
  | [] => (1, [])
  | (q, e) :: ps =>
      let previous := powerProductTrace ps
      let factor := signedPowerTrace q e
      let value := factor.1 * previous.1
      (value, value :: (factor.2 ++ previous.2))

@[simp, scoped grind =]
theorem powerProductTrace_value (ps : List (ℚ × ℤ)) :
    (powerProductTrace ps).1 = (ps.map fun p => p.1 ^ p.2).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨q, e⟩
    simp [powerProductTrace, signedPowerTrace_value, ih]

/-- Operation count bound for `powerProductTrace`. -/
theorem powerProductTrace_length (ps : List (ℚ × ℤ)) :
    (powerProductTrace ps).2.length ≤ (ps.map fun p => 2 * p.2.natAbs.size + 2).sum := by
  induction ps with
  | nil => simp [powerProductTrace]
  | cons p ps ih =>
    rcases p with ⟨q, e⟩
    simp only [powerProductTrace, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons]
    have h := signedPowerTrace_length q e
    omega

/-- Bit-length bound for the output and every intermediate scalar of `powerProductTrace`. -/
theorem powerProductTrace_bitBounds (ps : List (ℚ × ℤ)) :
    ratBits (powerProductTrace ps).1 ≤ 3 + (ps.map fun p => 3 + p.2.natAbs * ratBits p.1).sum ∧
    ∀ z ∈ (powerProductTrace ps).2, ratBits z ≤
      3 + (ps.map fun p => 3 + p.2.natAbs * ratBits p.1).sum := by
  induction ps with
  | nil => simp [powerProductTrace]
  | cons p ps ih =>
    rcases p with ⟨q, e⟩
    let budget := (ps.map fun p => 3 + p.2.natAbs * ratBits p.1).sum
    have h₁ : ratBits (powerProductTrace ps).1 ≤ 3 + budget := ih.1
    have h₂ : ratBits (signedPowerTrace q e).1 ≤ 3 + e.natAbs * ratBits q := by
      simpa only [signedPowerTrace_value] using ratBits_intPow_le q e
    have h₃ := ratBits_mul_le_add (signedPowerTrace q e).1 (powerProductTrace ps).1
    have hval : ratBits ((signedPowerTrace q e).1 * (powerProductTrace ps).1) ≤
        3 + (3 + e.natAbs * ratBits q + budget) := by omega
    refine ⟨hval, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hval
    · change ratBits z ≤ 3 + (3 + e.natAbs * ratBits q + budget)
      rcases List.mem_append.mp hz with h | h
      · have := signedPowerTrace_intermediate q e z h; omega
      · have : ratBits z ≤ 3 + budget := ih.2 z h; omega

/-- Evaluate `proxyProduct` via binary powering on an enumeration of `large`. -/
@[expose] noncomputable def proxyPowerTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ) : ℚ × List ℚ :=
  powerProductTrace ((2, clearedProxyOffset large D c a grid) ::
    large.toList.map fun i => (mag i, (D : ℤ) * a i))

/-- Value correctness of `proxyPowerTrace`. -/
theorem proxyPowerTrace_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ) :
    (proxyPowerTrace large D c a grid mag).1 = proxyProduct large D c a grid mag := by
  simp [proxyPowerTrace, powerProductTrace_value, List.map_map, Function.comp_def,
    Finset.prod_map_toList, proxyProduct]

/-- Length bound for `proxyPowerTrace`. -/
theorem proxyPowerTrace_length {ι : Type*} [Fintype ι] [DecidableEq ι]
    (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ) :
    (proxyPowerTrace large D c a grid mag).2.length ≤
      2 * (clearedProxyOffset large D c a grid).natAbs.size + 2 +
      ∑ i ∈ large, (2 * ((D : ℤ) * a i).natAbs.size + 2) := by
  simpa [proxyPowerTrace, List.map_map, Function.comp_def, Finset.sum_map_toList] using
    powerProductTrace_length ((2, clearedProxyOffset large D c a grid) ::
      large.toList.map fun i => (mag i, (D : ℤ) * a i))

/-- Uniform bit-length bound for every intermediate scalar created by `proxyPowerTrace`. -/
theorem proxyPowerTrace_intermediate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (large : Finset ι) (D : ℕ) (c : ℤ) (a grid : ι → ℤ) (mag : ι → ℚ)
    (K E B : ℕ) (hk : (clearedProxyOffset large D c a grid).natAbs ≤ K)
    (he : ∀ i ∈ large, ((D : ℤ) * a i).natAbs ≤ E)
    (hb : ∀ i ∈ large, ratBits (mag i) ≤ B) :
    ∀ z ∈ (proxyPowerTrace large D c a grid mag).2,
      ratBits z ≤ 6 + 4 * K + large.card * (3 + E * B) := by
  intro z hz
  have h := (powerProductTrace_bitBounds ((2, clearedProxyOffset large D c a grid) ::
    large.toList.map fun i => (mag i, (D : ℤ) * a i))).2 z hz
  have h₂ : ratBits 2 = 4 := rfl
  have h' : ratBits z ≤ 3 + (3 + (clearedProxyOffset large D c a grid).natAbs * 4 +
      ∑ i ∈ large, (3 + ((D : ℤ) * a i).natAbs * ratBits (mag i))) := by
    simpa [h₂, List.map_map, Function.comp_def, Finset.sum_map_toList] using h
  have hsum : ∑ i ∈ large, (3 + ((D : ℤ) * a i).natAbs * ratBits (mag i)) ≤
      large.card * (3 + E * B) := by
    simpa using Finset.sum_le_sum (s := large) (g := fun _ => 3 + E * B)
      fun i hi => Nat.add_le_add_left (Nat.mul_le_mul (he i hi) (hb i hi)) 3
  omega

end PowerTraces

section RationalMinorSizes

/-- Clear all denominators of an `n × n` rational matrix simultaneously. -/
theorem exists_scaled_integer_matrix {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ H) (hden : ∀ i j, (A i j).den ≤ H) :
    ∃ (D : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), 0 < D ∧ D ≤ H ^ (n ^ 2) ∧
      (∀ i j, (C i j : ℚ) = (D : ℚ) * A i j) ∧ ∀ i j, (C i j).natAbs ≤ H * D := by
  classical
  let D := ∏ i, ∏ j, (A i j).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (A i j).pos
  have hdvd (i j) : (A i j).den ∣ D :=
    (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))
  have hD : D ≤ H ^ (n ^ 2) := calc
    D ≤ ∏ _i : Fin n, ∏ _j : Fin n, H :=
      Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => hden i j
    _ = _ := by simp [pow_two, pow_mul]
  let C : Matrix (Fin n) (Fin n) ℤ := fun i j => (A i j).num * (D / (A i j).den : ℕ)
  have hC : ∀ i j, (C i j).natAbs ≤ H * D := fun i j => by
    simp only [C, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hnum i j) (Nat.div_le_self _ _)
  have heq : C.map (fun z : ℤ => (z : ℚ)) = (D : ℚ) • A := by
    ext i j
    change (↑((A i j).num * ((D / (A i j).den : ℕ) : ℤ)) : ℚ) = (D : ℚ) * A i j
    push_cast
    change ((A i j).num : ℚ) * (↑(D / (A i j).den) : ℚ) = D * A i j
    have hprod : (↑(D / (A i j).den) : ℚ) * ((A i j).den : ℚ) = D := by
      exact_mod_cast Nat.div_mul_cancel (hdvd i j)
    calc
      _ = ((A i j).num / ((A i j).den : ℚ)) * (↑(D / (A i j).den) * (A i j).den) := by
        field_simp [Rat.den_nz]
      _ = _ := by rw [Rat.num_div_den, hprod, mul_comm]
  exact ⟨D, C, hDpos, hD, (fun i j => congrFun (congrFun heq i) j), hC⟩

/-- Reduced numerator and denominator height bounds for the determinant of a rational matrix. -/
theorem rational_det_height {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ H) (hden : ∀ i j, (A i j).den ≤ H) :
    A.det.num.natAbs ≤ n.factorial * (H * H ^ (n ^ 2)) ^ n ∧
    A.det.den ≤ (H ^ (n ^ 2)) ^ n := by
  obtain ⟨D, C, hDpos, hD, hcast, hC⟩ := exists_scaled_integer_matrix A hnum hden
  have heq : C.map (fun z : ℤ => (z : ℚ)) = (D : ℚ) • A := Matrix.ext hcast
  have hq : A.det = ((C.det : ℤ) : ℚ) / ((D ^ n : ℕ) : ℤ) := by
    apply (eq_div_iff (by positivity)).2
    rw [Int.cast_det, heq, Matrix.det_smul, Fintype.card_fin, mul_comm]
    norm_cast
  have hred := reduced_fraction_height C.det (((D ^ n : ℕ) : ℤ)) (by positivity)
  have hred' : A.det.num.natAbs ≤ C.det.natAbs ∧ A.det.den ≤ D ^ n := by
    simpa only [← hq, Int.natAbs_natCast] using hred
  have hCdet := det_natAbs_le_factorial_mul_pow C hC
  rw [Fintype.card_fin] at hCdet
  exact ⟨hred'.1.trans (hCdet.trans (by gcongr)), hred'.2.trans (by gcongr)⟩

/-- Bit-length bound for the determinant of an `n × n` rational matrix with `B`-bit entries. -/
theorem rational_det_bits {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hbit : ∀ i j, ratBits (A i j) ≤ B) :
    ratBits A.det ≤ 3 + n ^ 2 + B * n + 2 * B * n ^ 3 := by
  have hlog {x k : ℕ} (h : x ≤ 2 ^ k) : x.log2 ≤ k := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right h).trans_eq (Nat.log_pow Nat.one_lt_two k)
  have height (i j : Fin n) : (A i j).num.natAbs ≤ 2 ^ B ∧ (A i j).den ≤ 2 ^ B := by
    have hb := hbit i j
    unfold ratBits at hb
    exact ⟨Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  obtain ⟨hnum, hden⟩ :=
    rational_det_height A (fun i j => (height i j).1) (fun i j => (height i j).2)
  have hfac : n.factorial ≤ 2 ^ (n ^ 2) := calc
    n.factorial ≤ n ^ n := n.factorial_le_pow
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left n.lt_two_pow_self.le _
    _ = 2 ^ (n ^ 2) := by rw [← pow_mul, pow_two]
  have hn : A.det.num.natAbs ≤ 2 ^ (n ^ 2 + (B + B * n ^ 2) * n) := calc
    _ ≤ n.factorial * (2 ^ B * (2 ^ B) ^ (n ^ 2)) ^ n := hnum
    _ ≤ 2 ^ (n ^ 2) * (2 ^ B * (2 ^ B) ^ (n ^ 2)) ^ n := Nat.mul_le_mul_right _ hfac
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  have hd : A.det.den ≤ 2 ^ (B * n ^ 2 * n) := by simpa only [← pow_mul] using hden
  unfold ratBits
  calc
    _ ≤ 3 + (n ^ 2 + (B + B * n ^ 2) * n) + B * n ^ 2 * n :=
      Nat.add_le_add (Nat.add_le_add_left (hlog hn) 3) (hlog hd)
    _ = _ := by ring

/-- Total bit-length of all entries of a rational matrix. -/
@[expose] def matrixEncodingLength {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) : ℕ :=
  ∑ i, ∑ j, ratBits (A i j)

/-- Every matrix entry bit-length is at most `matrixEncodingLength A`. -/
theorem matrix_entry_bits_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (i : Fin m) (j : Fin d) :
    ratBits (A i j) ≤ matrixEncodingLength A :=
  (Finset.single_le_sum (f := fun j => ratBits (A i j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans
  (Finset.single_le_sum (f := fun i => ∑ j, ratBits (A i j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))

/-- Decomposition of `totalBits (lpInput A b)` into matrix plus right-hand-side bit lengths. -/
theorem totalBits_lpInput {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    totalBits (lpInput A b) = matrixEncodingLength A + ∑ i, ratBits (b i) := by
  simp [totalBits, lpInput, matrixEncodingLength, List.map_flatten, List.map_ofFn,
    List.sum_flatten, List.sum_ofFn, Function.comp_def]

/-- Quartic encoding-length bound on any square minor of a rational matrix. -/
theorem rational_minor_bits {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin d) :
    let L := matrixEncodingLength A
    ratBits (A.submatrix rows cols).det ≤ 3 + 2 * L ^ 2 + 2 * L ^ 4 := by
  classical
  let L := matrixEncodingLength A
  have hk : k ≤ L := by
    obtain rfl | hk := eq_or_ne k 0
    · exact Nat.zero_le _
    let c := cols ⟨0, Nat.pos_of_ne_zero hk⟩
    have hrow (i : Fin m) : 1 ≤ ∑ j, ratBits (A i j) :=
      (show 1 ≤ ratBits (A i c) by unfold ratBits; omega).trans
        (Finset.single_le_sum (f := fun j => ratBits (A i j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ c))
    calc
      k ≤ m := by simpa using Fintype.card_le_of_injective rows rows.injective
      _ = ∑ _ : Fin m, 1 := by simp
      _ ≤ L := Finset.sum_le_sum fun i _ => hrow i
  calc
    _ ≤ 3 + k ^ 2 + L * k + 2 * L * k ^ 3 :=
      rational_det_bits _ fun i j => matrix_entry_bits_le A (rows i) (cols j)
    _ ≤ 3 + L ^ 2 + L * L + 2 * L * L ^ 3 := by gcongr
    _ = 3 + 2 * L ^ 2 + 2 * L ^ 4 := by ring

/-- Quartic `RAM.polyBound` on any square minor in terms of `totalBits (lpInput A b)`. -/
theorem rational_minor_bits_lpInput {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin d) :
    ratBits (A.submatrix rows cols).det ≤ polyBound 7 4 (totalBits (lpInput A b)) := by
  let L := totalBits (lpInput A b)
  have hL : matrixEncodingLength A ≤ L := by
    change _ ≤ totalBits (lpInput A b)
    rw [totalBits_lpInput]; exact Nat.le_add_right ..
  calc
    _ ≤ 3 + 2 * (matrixEncodingLength A) ^ 2 + 2 * (matrixEncodingLength A) ^ 4 :=
      rational_minor_bits A rows cols
    _ ≤ 3 + 2 * L ^ 2 + 2 * L ^ 4 := by gcongr
    _ ≤ 7 * (L + 1) ^ 4 := by ring_nf; omega

/-- `|log₂ |q|| ≤ ratBits q` for every nonzero rational `q`. -/
theorem abs_logb_rat_le_bits {q : ℚ} (hq : q ≠ 0) :
    |Real.logb 2 (|(q : ℝ)|)| ≤ (ratBits q : ℝ) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hnum : 0 < q.num.natAbs := Int.natAbs_pos.mpr (by simpa using hq)
  have hden := q.pos
  have log_bounds (z : ℕ) (hz : 0 < z) :
      0 ≤ Real.logb 2 (z : ℝ) ∧ Real.logb 2 (z : ℝ) ≤ (z.log2 : ℝ) + 1 := by
    refine ⟨Real.logb_nonneg hb (by exact_mod_cast hz), ?_⟩
    have h : (z : ℝ) ≤ (2 : ℝ) ^ (z.log2 + 1) := by exact_mod_cast Nat.lt_log2_self.le
    have hh := Real.logb_le_logb_of_le hb (by exact_mod_cast hz) h
    simpa [Real.logb_pow, Real.logb_self_eq_one hb] using hh
  have hn := log_bounds _ hnum
  have hd := log_bounds _ hden
  have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    have hdabs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_nonneg (by positivity)
    rw [Rat.cast_def, abs_div, hdabs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs, Real.logb_div (by positivity) (by positivity), abs_le]
  unfold ratBits
  constructor <;> cast_linarith [Nat.cast_nonneg (α := ℝ) q.num.natAbs.log2,
    Nat.cast_nonneg (α := ℝ) q.den.log2]

/-- Quartic bound on `|log₂ |det||` for any nonzero square minor of a rational matrix. -/
theorem rational_minor_abs_log {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin d) (hz : (A.submatrix rows cols).det ≠ 0) :
    let L := matrixEncodingLength A
    |Real.logb 2 (|((A.submatrix rows cols).det : ℝ)|)| ≤ ((3 + 2 * L ^ 2 + 2 * L ^ 4 : ℕ) : ℝ) :=
  (abs_logb_rat_le_bits hz).trans (Nat.cast_le.mpr (rational_minor_bits A rows cols))

end RationalMinorSizes

end HybridProxyAndBitBounds

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
