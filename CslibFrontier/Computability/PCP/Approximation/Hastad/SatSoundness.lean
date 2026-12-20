/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.Hastad.SatTest
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Smooth
import CslibFrontier.Computability.PCP.Approximation.Hastad
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Multi-scale soundness of Håstad's 3-bit SAT test on smooth Label Cover

This module proves the multi-edge completeness and multi-scale soundness dichotomy of Håstad's
perfect-completeness 3-bit SAT test `3S_δ` (`Cslib.PCP.Hastad.satProb`) on smooth Label Cover
instances (`Cslib.PCP.Encoded.Graph.IsSmooth`). This is an intermediate analytic step toward
Håstad's Theorem 6.5 (NP-hardness of approximating satisfiable MAX-E3SAT within `8 / 7 - ε`,
tracked in `#8364`): it proves the multi-scale acceptance dichotomy for folded Long Code tables,
without constructing the polynomial-time E3-CNF reduction or proving NP-hardness.

1. **Graph-level and multi-scale acceptance (`graphSatProb`, `multiScaleSatProb`)**: averaging
   `satProb`, `pairCorr`, and `tripleCorr` over the edges of `g : Graph (β → γ)` and across a list
   of rational noise rates `a / q` (`a ∈ scales`). Matching Long Code tables for a satisfying
   labelling pass with probability `1` (`graphSatProb_longCode_of_satisfies`,
   `multiScaleSatProb_longCode_of_satisfies`).
2. **Smooth high-degree injection bound (`expect_highDegree_smallImage_le`)**: on any `ζ`-smooth
   graph (without requiring regularity), any per-vertex sub-probability distribution `w u` on
   characters `T : Finset β` puts at most `b ^ 2 * ζ` average mass on pairs `(i, T)` with
   `b ≤ #T` and `#(T.image π_i) < b`.
3. **Per-scale correlation bounds (`abs_graphPairCorr_le`, `abs_graphTripleCorr_le`)**: combining
   `CslibFrontier.Computability.PCP.Approximation.Hastad.SatTest` with
   `expect_highDegree_smallImage_le` and spectral decoding
   (`Cslib.PCP.Hastad.expect_spectralWeight_le_one_sub_unsatVal`) bounds `|graphPairCorr g δ A|` by
   `kLow * δ + (1 - δ) ^ kHigh + kHigh ^ 2 * ζ` plus the middle-band Fourier weight in
   `(kLow, kHigh)`, and bounds `|graphTripleCorr g δ B A|` by
   `√(b * (1 - unsatVal)) + √((1 - δ) ^ b) + b ^ 2 * ζ`.
4. **Dyadic multi-scale schedule and dichotomy (`gapSmoothLabelCover_sat_dichotomy`)**: adapting
   the multi-scale averaging of [Håstad, Section 6][Hastad2001] to smooth Label Cover with an
   explicit dyadic rational noise schedule `a / q = 2 ^ (-e j)` and pairwise disjoint middle bands
   `(kLow j, kHigh j)` collapses the averaged middle-band weight by Parseval's identity, showing
   that for every `τ > 0` there exist `q, scales, ζ, η` (`0 < η < 1`) separating completeness `1`
   from soundness `7 / 8 + τ`.

## Main definitions

* `Cslib.PCP.Hastad.graphSatProb`, `Cslib.PCP.Hastad.graphPairCorr`,
  `Cslib.PCP.Hastad.graphTripleCorr`: edge-averaged acceptance probability and pair/triple
  correlations of `3S_δ` on a Label Cover instance.
* `Cslib.PCP.Hastad.multiScaleSatProb`: multi-scale average of `graphSatProb` across rational
  noise rates `a / q` (`a ∈ scales`).

## Main results

* `Cslib.PCP.Hastad.graphSatProb_longCode_of_satisfies`,
  `Cslib.PCP.Hastad.multiScaleSatProb_longCode_of_satisfies`: perfect completeness `= 1` on
  satisfiable Label Cover instances.
* `Cslib.PCP.Hastad.expect_highDegree_smallImage_le`: smooth high-degree image-collapse bound
  `≤ b ^ 2 * ζ` without regularity.
* `Cslib.PCP.Hastad.abs_graphPairCorr_le`, `Cslib.PCP.Hastad.abs_graphTripleCorr_le`: per-scale
  smooth Label Cover bounds on pair and triple correlations.
* `Cslib.PCP.Hastad.gapSmoothLabelCover_sat_dichotomy`: completeness `1` vs. soundness `7 / 8 + τ`
  dichotomy on smooth `GapLabelCover` instances via a dyadic rational scale schedule.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Section 6, Theorem 6.5 and
  Lemmas 6.6, 6.8, and 6.11 (author PDF pp. 42–48).
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.PCP.Hastad

open Cslib.BitString Cslib.Complexity Cslib.PCP.Encoded

/-! ### Graph-level and multi-scale definitions -/

section Definitions

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Average acceptance probability of Håstad's 3-bit SAT test `3S_δ` across the edges of a Label
Cover instance `g : Graph (β → γ)`. -/
@[expose] noncomputable def graphSatProb (g : Graph (β → γ)) (δ : ℝ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length,
    satProb g.edges[i].constraint δ (B g.edges[i].dst) (A g.edges[i].src)

/-- Average pair correlation of `3S_δ` across the edges of a Label Cover instance
`g : Graph (β → γ)`. -/
@[expose] noncomputable def graphPairCorr (g : Graph (β → γ)) (δ : ℝ)
    (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length, pairCorr g.edges[i].constraint δ (A g.edges[i].src)

/-- Average triple correlation of `3S_δ` across the edges of a Label Cover instance
`g : Graph (β → γ)`. -/
@[expose] noncomputable def graphTripleCorr (g : Graph (β → γ)) (δ : ℝ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length,
    tripleCorr g.edges[i].constraint δ (B g.edges[i].dst) (A g.edges[i].src)

/-- Multi-scale average acceptance probability of `3S_{a / q}` over rational noise denominator `q`
and numerator list `scales`. -/
@[expose] noncomputable def multiScaleSatProb (g : Graph (β → γ)) (q : ℕ) (scales : List ℕ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  (scales.map fun a : ℕ => graphSatProb g ((a : ℝ) / q) B A).sum / scales.length

/-- For folded (odd) tables on a nonempty Label Cover instance,
`graphSatProb g δ B A = 7 / 8 - graphPairCorr g δ A / 8 - graphTripleCorr g δ B A / 8`. -/
private theorem graphSatProb_eq_of_isOdd {g : Graph (β → γ)} (hg : g.edges ≠ []) (δ : ℝ)
    {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w))
    {A : ℕ → (β → Bool) → Bool} (hA : ∀ u, IsOdd (A u)) :
    graphSatProb g δ B A = 7 / 8 - graphPairCorr g δ A / 8 - graphTripleCorr g δ B A / 8 := by
  have hne : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
  simp only [graphSatProb, graphPairCorr, graphTripleCorr,
    satProb_eq_of_isOdd _ _ (hB _) (hA _), expect_sub_distrib, expect_const hne, expect_div]

/-- **Multi-edge perfect completeness of `3S_δ`**: if `(ℓ, r)` satisfies every edge of a nonempty
Label Cover instance `g`, the matching Long Code tables pass `3S_δ` with probability `1`. -/
theorem graphSatProb_longCode_of_satisfies {g : Graph (β → γ)} (hg : g.edges ≠ []) (δ : ℝ)
    {ℓ : ℕ → β} {r : ℕ → γ} (hℓr : ∀ d ∈ g.edges, d.constraint (ℓ d.src) = r d.dst) :
    graphSatProb g δ (fun w => longCode (r w)) (fun u => longCode (ℓ u)) = 1 := by
  have hne : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
  have hterm (i : Fin g.edges.length) :
      satProb g.edges[i].constraint δ (longCode (r g.edges[i].dst))
        (longCode (ℓ g.edges[i].src)) = 1 :=
    hℓr g.edges[i] (List.getElem_mem i.isLt) ▸ satProb_longCode _ _ _
  simp only [graphSatProb, hterm, expect_const hne]

/-- **Multi-scale perfect completeness of `3S_δ`**: if `(ℓ, r)` satisfies every edge of a nonempty
Label Cover instance `g` and `scales ≠ []`, the matching Long Code tables pass the multi-scale test
with probability `1`. -/
theorem multiScaleSatProb_longCode_of_satisfies {g : Graph (β → γ)} (hg : g.edges ≠ [])
    (q : ℕ) {scales : List ℕ} (hs : scales ≠ [])
    {ℓ : ℕ → β} {r : ℕ → γ} (hℓr : ∀ d ∈ g.edges, d.constraint (ℓ d.src) = r d.dst) :
    multiScaleSatProb g q scales (fun w => longCode (r w)) (fun u => longCode (ℓ u)) = 1 := by
  have hlen : (scales.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hs).ne'
  simp only [multiScaleSatProb, graphSatProb_longCode_of_satisfies hg _ hℓr, List.map_const',
    List.sum_replicate, nsmul_eq_mul, mul_one, div_self hlen]

end Definitions

/-! ### Smooth high-degree injection bound -/

section SmoothInjection

/-- At a fixed left vertex `u` of a `ζ`-smooth graph `g`, any character `T : Finset β` with
`b ≤ T.card` suffers image collapse `(T.image π).card < b` on at most `b ^ 2 * ζ` times the
out-degree of `u` incident edges. -/
private theorem sum_smallImage_fiber_le {β γ : Type} [DecidableEq γ]
    (g : Graph (β → γ)) {ζ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ) (u b : ℕ)
    {T : Finset β} (hTb : b ≤ T.card) :
    (∑ i ∈ univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u),
      if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0) ≤
      (b : ℝ) ^ 2 * ζ *
        ((univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u)).card : ℝ) := by
  classical
  obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq hTb
  set Eu := univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u)
  have hpt (i : Fin g.edges.length) :
      (if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0) ≤
        ∑ p ∈ T'.offDiag,
          if g.edges[i].constraint p.1 = g.edges[i].constraint p.2 then (1 : ℝ) else 0 := by
    split_ifs with hlt
    · have hnotinj : ¬ Set.InjOn g.edges[i].constraint T' := fun hinj =>
        not_lt.2 ((card_image_of_injOn hinj).symm.trans_le
          (card_le_card (image_subset_image hT'sub))) (hT'card.symm ▸ hlt)
      obtain ⟨x₁, hx₁, x₂, hx₂, heq, hne⟩ := by simpa [Set.InjOn] using hnotinj
      simpa [heq] using single_le_sum
        (f := fun p : β × β =>
          if g.edges[i].constraint p.1 = g.edges[i].constraint p.2 then (1 : ℝ) else 0)
        (fun _ _ => by positivity)
        (show (x₁, x₂) ∈ T'.offDiag from mem_offDiag.2 ⟨hx₁, hx₂, hne⟩)
    · positivity
  refine (((sum_le_sum fun i _ => hpt i).trans_eq sum_comm).trans <|
    (sum_le_sum fun p hp => by
      have h := hg u p.1 p.2 (mem_offDiag.1 hp).2.2
      simp only [List.countP_eq_card_filter_getElem, decide_eq_true_eq] at h
      simpa only [sum_boole, Eu, filter_filter] using h).trans_eq
        (by simp [Eu] : _ = (T'.offDiag.card : ℝ) * (ζ * (Eu.card : ℝ)))).trans ?_
  rw [mul_assoc]
  gcongr
  exact_mod_cast (T'.offDiag_card.trans_le (Nat.sub_le _ _)).trans_eq (by rw [hT'card, sq])

/-- **Smooth high-degree image-collapse bound** (without regularity): on any `ζ`-smooth Label Cover
instance (`0 ≤ ζ`), any nonnegative per-vertex weight distribution `w u` summing to at most `1`
assigns average mass at most `b ^ 2 * ζ` to characters `T` with `b ≤ T.card` whose projection image
has size `< b`. -/
theorem expect_highDegree_smallImage_le {β γ : Type} [Fintype β] [DecidableEq γ]
    (g : Graph (β → γ)) {ζ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ) (b : ℕ)
    {w : ℕ → Finset β → ℝ} (hw0 : ∀ u T, 0 ≤ w u T) (hw1 : ∀ u, ∑ T : Finset β, w u T ≤ 1) :
    (𝔼 i : Fin g.edges.length,
      ∑ T ∈ univ.filter (fun T : Finset β => b ≤ T.card),
        w g.edges[i].src T * (if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0)) ≤
      (b : ℝ) ^ 2 * ζ := by
  rcases eq_or_ne g.edges [] with hnil | hne
  · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [univ_eq_empty, expect_empty]
    positivity
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.2 (List.length_pos_of_ne_nil hne))]
  set U : Finset ℕ := univ.image fun i : Fin g.edges.length => g.edges[i].src
  rw [← sum_fiberwise_of_maps_to (t := U) (g := fun i : Fin g.edges.length => g.edges[i].src)
    (fun i _ => mem_image_of_mem _ (mem_univ i))]
  refine (sum_le_sum (g := fun u => (b : ℝ) ^ 2 * ζ *
      ((univ.filter fun i : Fin g.edges.length => g.edges[i].src = u).card : ℝ))
      fun u _ => ?_).trans_eq ?_
  · rw [sum_comm]
    refine (sum_le_sum fun T hT => ?_).trans <| (by rw [← sum_mul] : _ = _).trans_le <|
      mul_le_of_le_one_left (by positivity)
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => hw0 u T).trans (hw1 u))
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_smallImage_fiber_le g hζ hg u b (mem_filter.1 hT).2) (hw0 u T)
  · rw [← mul_sum]
    congr 1
    exact_mod_cast (sum_card_fiberwise_eq_card_filter (s := univ) (t := U)
      (g := fun i : Fin g.edges.length => g.edges[i].src)).trans (by
        rw [filter_true_of_mem fun i _ => mem_image_of_mem _ (mem_univ i), card_univ,
          Fintype.card_fin])

end SmoothInjection

/-! ### Per-scale correlation bounds on smooth Label Cover -/

section PerScaleBounds

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- **Per-scale pair-correlation bound on smooth Label Cover**: for `0 ≤ ζ`, `g.IsSmooth ζ`,
`0 ≤ δ ≤ 1 / 2`, folded left tables `A`, and cutoffs `kLow, kHigh`, `|graphPairCorr g δ A|` is at
most `kLow * δ + (1 - δ) ^ kHigh + kHigh ^ 2 * ζ` plus the edge-averaged Fourier weight of `A` in
the open degree band `(kLow, kHigh)`. -/
theorem abs_graphPairCorr_le (g : Graph (β → γ)) {ζ δ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (kLow kHigh : ℕ)
    {A : ℕ → (β → Bool) → Bool} (hA : ∀ u, IsOdd (A u)) :
    |graphPairCorr g δ A| ≤
      (kLow : ℝ) * δ + (1 - δ) ^ kHigh + (kHigh : ℝ) ^ 2 * ζ +
        𝔼 i : Fin g.edges.length,
          ∑ T ∈ univ.filter (fun T : Finset β => kLow < T.card ∧ T.card < kHigh),
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 := by
  have h1δ : 0 ≤ 1 - δ := by linarith
  rcases eq_or_ne g.edges [] with hnil | hne
  · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [graphPairCorr, univ_eq_empty, expect_empty, abs_zero, expect_empty, add_zero]
    positivity
  have hneU : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  have havg := (abs_expect_le univ fun i : Fin g.edges.length =>
      pairCorr g.edges[i].constraint δ (A g.edges[i].src)).trans <|
    expect_le_expect (g := fun i : Fin g.edges.length =>
      (kLow : ℝ) * δ + (1 - δ) ^ kHigh +
        (∑ T with kHigh ≤ T.card,
          fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 *
            (if (T.image g.edges[i].constraint).card < kHigh then (1 : ℝ) else 0)) +
        ∑ T with kLow < T.card ∧ T.card < kHigh,
          fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2) fun i _ => by
    set π := g.edges[i].constraint
    set F := fourierCoeff (fun f => signVal (A g.edges[i].src f))
    rw [pairCorr_eq_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun T =>
        F T ^ 2 * ((kLow : ℝ) * δ + (1 - δ) ^ kHigh +
          (if kHigh ≤ T.card then (if (T.image π).card < kHigh then (1 : ℝ) else 0) else 0) +
          (if kLow < T.card ∧ T.card < kHigh then (1 : ℝ) else 0))) fun T _ => ?_).trans_eq ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hprod1 : |∏ y ∈ T.image π, pairFactor δ (T.filter (fun x => π x = y)).card| ≤ 1 :=
        (Finset.abs_prod ..).trans_le (prod_le_one₀ (fun _ _ => abs_nonneg _)
          fun _ _ => abs_pairFactor_le_one hδ0 (by linarith) _)
      have hnn : 0 ≤ (kLow : ℝ) * δ ∧ 0 ≤ (1 - δ) ^ kHigh ∧
          0 ≤ (if kHigh ≤ T.card then (if (T.image π).card < kHigh then (1 : ℝ) else 0) else 0) ∧
          0 ≤ (if kLow < T.card ∧ T.card < kHigh then (1 : ℝ) else 0) :=
        ⟨by positivity, by positivity, by positivity, by positivity⟩
      by_cases hlow : T.card ≤ kLow
      · rcases Nat.even_or_odd T.card with heven | hodd
        · simp [(hA _).fourierCoeff_of_even heven, F]
        · gcongr
          linarith [(abs_prod_pairFactor_le_mul_of_odd π hδ0 (by linarith) hodd).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hlow) hδ0)]
      · gcongr
        by_cases hhigh : kHigh ≤ T.card
        · by_cases himg : (T.image π).card < kHigh
          · simp only [hhigh, himg, ↓reduceIte]
            linarith
          · linarith [abs_prod_pairFactor_le_pow π hδ0 hδ1 T (Nat.le_of_not_lt himg)]
        · simp only [show kLow < T.card ∧ T.card < kHigh by omega, and_self, ↓reduceIte]
          linarith
    · simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, ← sum_mul, ← sum_filter,
        F, sum_fourierCoeff_sq_signVal (A g.edges[i].src), one_mul]
  simp only [expect_add_distrib, expect_const hneU] at havg
  rw [graphPairCorr]
  linarith [expect_highDegree_smallImage_le g hζ hg kHigh
    (w := fun u T => fourierCoeff (fun f => signVal (A u f)) T ^ 2)
    (fun _ _ => sq_nonneg _) (fun u => (sum_fourierCoeff_sq_signVal (A u)).le)]

/-- **Per-scale triple-correlation bound on smooth Label Cover**: for `0 ≤ ζ`, `g.IsSmooth ζ`,
`0 ≤ δ ≤ 1 / 2`, cutoff `b`, folded right tables `B`, and arbitrary left tables `A`,
`|graphTripleCorr g δ B A| ≤ √(b * (1 - unsatVal)) + √((1 - δ) ^ b) + b ^ 2 * ζ`. -/
theorem abs_graphTripleCorr_le (g : Graph (β → γ)) {ζ δ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (b : ℕ)
    {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w)) (A : ℕ → (β → Bool) → Bool) :
    |graphTripleCorr g δ B A| ≤
      Real.sqrt ((b : ℝ) * (1 - (g.toGraph projectionEval).unsatVal)) +
        Real.sqrt ((1 - δ) ^ b) + (b : ℝ) ^ 2 * ζ := by
  rcases eq_or_ne g.edges [] with hnil | hne
  · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [graphTripleCorr, univ_eq_empty, expect_empty, abs_zero]
    positivity
  have hneU : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  let term (i : Fin g.edges.length) (T : Finset β) : ℝ :=
    fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 *
      ∑ S ∈ (T.image g.edges[i].constraint).powerset,
        fourierCoeff (fun f => signVal (B g.edges[i].dst f)) S *
          tripleWeight g.edges[i].constraint δ T S
  have hsplit (i : Fin g.edges.length) :
      tripleCorr g.edges[i].constraint δ (B g.edges[i].dst) (A g.edges[i].src) =
        (∑ T with T.card < b, term i T) +
        (∑ T with b ≤ T.card ∧ b ≤ (T.image g.edges[i].constraint).card, term i T) +
        (∑ T with b ≤ T.card ∧ (T.image g.edges[i].constraint).card < b, term i T) := by
    rw [tripleCorr_eq_sum, ← sum_filter_add_sum_filter_not univ (fun T : Finset β => T.card < b),
      ← sum_filter_add_sum_filter_not (univ.filter fun T : Finset β => ¬ T.card < b)
        (fun T : Finset β => b ≤ (T.image g.edges[i].constraint).card), ← add_assoc]
    simp only [filter_filter, not_lt, not_le]
    rfl
  rw [graphTripleCorr]
  simp only [hsplit, expect_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact Real.le_sqrt_of_sq_le <| (sq_abs _).trans_le <|
      ((sq_expect_le_expect_sq univ _).trans ((expect_le_expect fun i _ =>
        lowDegree_tripleCorr_sq_le g.edges[i].constraint hδ0 (by linarith) b (hB _) (A _)).trans_eq
        (mul_expect ..).symm)).trans <| mul_le_mul_of_nonneg_left
          (expect_spectralWeight_le_one_sub_unsatVal g b B A) (Nat.cast_nonneg b)
  · refine (abs_expect_le _ _).trans ((expect_le_expect fun i _ =>
      (abs_sum_le_sum_abs _ _).trans ?_).trans_eq (expect_const hneU _))
    refine (sum_le_sum (g := fun T : Finset β =>
        fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 * Real.sqrt ((1 - δ) ^ b))
        fun T hT => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          gcongr
          exact abs_sum_fourierCoeff_mul_tripleWeight_le _ hδ0 hδ1 _ T (mem_filter.1 hT).2.2).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans_eq
        (by rw [← sum_mul, sum_fourierCoeff_sq_signVal, one_mul]))
  · refine (abs_expect_le _ _).trans ((expect_le_expect fun i _ =>
      (abs_sum_le_sum_abs _ _).trans ?_).trans (expect_highDegree_smallImage_le g hζ hg b
        (w := fun u T => fourierCoeff (fun f => signVal (A u f)) T ^ 2)
        (fun _ _ => sq_nonneg _) (fun u => (sum_fourierCoeff_sq_signVal (A u)).le)))
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_filter]
    exact sum_le_sum fun T _ => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (abs_sum_fourierCoeff_mul_tripleWeight_le_one _ hδ0 (by linarith) _ T)

end PerScaleBounds

/-! ### Dyadic multi-scale schedule and soundness dichotomy -/

section MultiScaleDichotomy

/-- Recursive construction of a dyadic rational scale schedule on `ℕ` with monotone exponents
`e ≥ 1`, monotone cutoffs `kLow ≤ kHigh`, and `kHigh i ≤ kLow j` for `i < j`. -/
private theorem exists_dyadic_schedule {ε : ℝ} (hε : 0 < ε) :
    ∃ (kLow e kHigh : ℕ → ℕ),
      (∀ i, 1 ≤ e i) ∧
      Monotone e ∧
      Monotone kHigh ∧
      (∀ i j, i < j → kHigh i ≤ kLow j) ∧
      (∀ i, (kLow i : ℝ) * (1 / 2 : ℝ) ^ e i ≤ ε) ∧
      (∀ i, (1 - (1 / 2 : ℝ) ^ e i) ^ kHigh i ≤ ε ^ 2) := by
  have hstep (L ePrev : ℕ) : ∃ e H : ℕ, max 1 ePrev ≤ e ∧ L ≤ H ∧
      (L : ℝ) * (1 / 2 : ℝ) ^ e ≤ ε ∧ (1 - (1 / 2 : ℝ) ^ e) ^ H ≤ ε ^ 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / ((L : ℝ) + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    set e := max (max 1 ePrev) n
    have hδhalf : (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((le_max_left 1 ePrev).trans (le_max_left _ n))
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε ^ 2)
      (sub_lt_self 1 (by positivity : (0 : ℝ) < (1 / 2) ^ e))
    exact ⟨e, max L m, le_max_left _ _, le_max_left _ _,
      (mul_le_mul (by linarith : (L : ℝ) ≤ L + 1)
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)).trans hn.le)
        (by positivity) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)),
      (pow_le_pow_of_le_one (by linarith) (sub_le_self 1 (by positivity)) (le_max_right L m)).trans
        hm.le⟩
  choose eStep hStep hStepSpec using hstep
  let seq : ℕ → ℕ × ℕ × ℕ := Nat.rec (0, eStep 0 1, hStep 0 1) fun _ p =>
    (p.2.2, eStep p.2.2 p.2.1, hStep p.2.2 p.2.1)
  have hspec (i : ℕ) : max 1 (if i = 0 then 1 else (seq (i - 1)).2.1) ≤ (seq i).2.1 ∧
      (seq i).1 ≤ (seq i).2.2 ∧ ((seq i).1 : ℝ) * (1 / 2 : ℝ) ^ (seq i).2.1 ≤ ε ∧
      (1 - (1 / 2 : ℝ) ^ (seq i).2.1) ^ (seq i).2.2 ≤ ε ^ 2 := by
    cases i with
    | zero => exact hStepSpec 0 1
    | succ n => exact hStepSpec (seq n).2.2 (seq n).2.1
  exact ⟨fun i => (seq i).1, fun i => (seq i).2.1, fun i => (seq i).2.2,
    fun i => (le_max_left 1 _).trans (hspec i).1,
    monotone_nat_of_le_succ fun n => by
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using
        (le_max_right 1 _).trans (hspec (n + 1)).1,
    monotone_nat_of_le_succ fun n => (hspec (n + 1)).2.1,
    fun _ _ hij => monotone_nat_of_le_succ (fun n => (hspec n).2.1) hij,
    fun i => (hspec i).2.2.1, fun i => (hspec i).2.2.2⟩

/-- Summing a Boolean table's Fourier weight over pairwise disjoint open degree bands
`(kLow j, kHigh j)` is at most `1` by Parseval's identity. -/
private theorem sum_disjoint_bands_le_one {β : Type} [Fintype β] [DecidableEq β] {t : ℕ}
    {kLow kHigh : ℕ → ℕ} (hdisj : ∀ i j, i < j → kHigh i ≤ kLow j)
    (A : (β → Bool) → Bool) :
    (∑ j : Fin t,
      ∑ T ∈ univ.filter (fun T : Finset β => kLow j < T.card ∧ T.card < kHigh j),
        fourierCoeff (fun f => signVal (A f)) T ^ 2) ≤ 1 := by
  rw [← sum_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun T hTi hTj => by
    obtain ⟨_, hi1, hi2⟩ := mem_filter.1 hTi
    obtain ⟨_, hj1, hj2⟩ := mem_filter.1 hTj
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> have := hdisj _ _ ‹_› <;> omega]
  exact sum_fourierCoeff_sq_signVal_le_one A _

/-- **Completeness and multi-scale soundness dichotomy of `3S_δ` on smooth Label Cover**:
for every `τ > 0`, there exist a dyadic denominator `q > 0`, a nonempty scale list `scales` with
`∀ a ∈ scales, 2 * a ≤ q`, smoothness `ζ > 0`, and Label Cover soundness threshold `0 < η < 1`,
independent of the label sets `β, γ`, such that for every Label Cover instance `g`:
1. (**Completeness**) If `g.edges ≠ []` and `g ∈ (GapLabelCover β γ 1 η).yes`, there exist folded
   tables `B, A` achieving `multiScaleSatProb g q scales B A = 1`.
2. (**Soundness**) If `g.IsSmooth ζ` and `g ∈ (GapLabelCover β γ 1 η).no`, every assignment of
   folded tables `B, A` satisfies `multiScaleSatProb g q scales B A ≤ 7 / 8 + τ`.

This is an intermediate analytic step toward
[Håstad, Section 6, Theorem 6.5, author PDF p. 42][Hastad2001] (`#8364`): it does not construct a
polynomial-time E3-CNF reduction or prove NP-hardness of satisfiable MAX-E3SAT. -/
theorem gapSmoothLabelCover_sat_dichotomy {τ : ℝ} (hτ : 0 < τ) :
    ∃ (q : ℕ) (scales : List ℕ) (ζ η : ℝ),
      0 < q ∧ scales ≠ [] ∧ (∀ a ∈ scales, 2 * a ≤ q) ∧ 0 < ζ ∧ 0 < η ∧ η < 1 ∧
      ∀ {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
        {g : Graph (β → γ)},
        (g.edges ≠ [] → g ∈ (GapLabelCover β γ 1 η).yes →
          ∃ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
            (∀ w, IsOdd (B w)) ∧ (∀ u, IsOdd (A u)) ∧
              multiScaleSatProb g q scales B A = 1) ∧
        (g.IsSmooth ζ → g ∈ (GapLabelCover β γ 1 η).no →
          ∀ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
            (∀ w, IsOdd (B w)) → (∀ u, IsOdd (A u)) →
              multiScaleSatProb g q scales B A ≤ 7 / 8 + τ) := by
  set ε : ℝ := min τ 1
  have hε0 : 0 < ε := lt_min hτ zero_lt_one
  obtain ⟨t₀, ht₀⟩ := exists_nat_one_div_lt hε0
  obtain ⟨kLow, e, kHigh, he1, heMono, hHMono, hdisj, hLowB, hHighB⟩ :=
    exists_dyadic_schedule hε0
  let q : ℕ := 2 ^ e t₀
  let scales : List ℕ := (List.finRange (t₀ + 1)).map fun j : Fin (t₀ + 1) => 2 ^ (e t₀ - e j.val)
  let Bmax : ℝ := (kHigh t₀ : ℝ) + 2
  let ζ : ℝ := ε / Bmax ^ 2
  let η : ℝ := ε ^ 2 / Bmax
  have hscales_ne : scales ≠ [] := by simp [scales]
  refine ⟨q, scales, ζ, η, Nat.two_pow_pos _, hscales_ne, ?_, by positivity, by positivity,
    (div_lt_one (by positivity : 0 < Bmax)).2
      (by nlinarith [min_le_right τ 1, Nat.cast_nonneg (α := ℝ) (kHigh t₀)]),
    fun {β γ} _ _ _ _ {g} => ⟨fun hg hyes => ?_, fun hsmooth hno B A hB hA => ?_⟩⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    have hle := heMono (Nat.le_of_lt_succ j.isLt)
    have h1 := he1 j.val
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · simp only [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hyes
    obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).1
      ((g.toGraph projectionEval).unsatVal_eq_zero_iff.1
        (le_antisymm (by linarith) (g.toGraph projectionEval).unsatVal_nonneg))
    exact ⟨fun w => longCode (r w), fun u => longCode (ℓ u),
      fun w => isOdd_longCode (r w), fun u => isOdd_longCode (ℓ u),
      multiScaleSatProb_longCode_of_satisfies hg q hscales_ne hℓr⟩
  · simp only [GapLabelCover, PromiseProblem.mem_no_gapMax] at hno
    rcases eq_or_ne g.edges [] with hnil | hg
    · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
      linarith [show multiScaleSatProb g q scales B A = 0 by simp [multiScaleSatProb, graphSatProb]]
    have hmulti : multiScaleSatProb g q scales B A =
        𝔼 j : Fin (t₀ + 1), graphSatProb g ((1 / 2 : ℝ) ^ e j) B A := by
      rw [multiScaleSatProb, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      simp only [scales, List.map_map, List.length_map, List.length_finRange, Fin.sum_univ_def]
      congr 2
      refine List.map_congr_left fun j _ => congrArg (graphSatProb g · B A) ?_
      rw [one_div, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
      exact_mod_cast (pow_add 2 (e t₀ - e j.val) (e j.val)).symm.trans
        (congrArg (2 ^ ·) (Nat.sub_add_cancel (heMono (Nat.le_of_lt_succ j.isLt))))
    have hstep (j : Fin (t₀ + 1)) :
        graphSatProb g ((1 / 2 : ℝ) ^ e j) B A ≤ 7 / 8 + (6 * ε +
          𝔼 i : Fin g.edges.length, ∑ T with kLow j < T.card ∧ T.card < kHigh j,
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2) / 8 := by
      have hH_le : (kHigh j : ℝ) ≤ Bmax := by
        linarith [Nat.cast_le (α := ℝ).2 (hHMono (Nat.le_of_lt_succ j.isLt))]
      have hδ1 : (1 / 2 : ℝ) ^ e j ≤ 1 / 2 := by
        simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num) (he1 j)
      have hsm : (kHigh j : ℝ) ^ 2 * ζ ≤ ε :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 2)
          (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
      have hηj : Real.sqrt ((kHigh j : ℝ) * (1 - (g.toGraph projectionEval).unsatVal)) ≤ ε :=
        Real.sqrt_le_iff.2 ⟨hε0.le, (mul_le_mul_of_nonneg_left hno.1 (Nat.cast_nonneg _)).trans <|
          (mul_le_mul_of_nonneg_right hH_le (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity))⟩
      rw [graphSatProb_eq_of_isOdd hg _ hB hA]
      linarith [abs_graphPairCorr_le g (by positivity) hsmooth (by positivity) hδ1
          (kLow j) (kHigh j) hA,
        abs_graphTripleCorr_le g (by positivity) hsmooth (by positivity) hδ1 (kHigh j) hB A,
        hLowB j, (hHighB j).trans (by nlinarith [min_le_right τ 1] : ε ^ 2 ≤ ε),
        Real.sqrt_le_iff.2 ⟨hε0.le, hHighB j⟩,
        neg_le_abs (graphPairCorr g ((1 / 2 : ℝ) ^ e j) A),
        neg_le_abs (graphTripleCorr g ((1 / 2 : ℝ) ^ e j) B A)]
    have hband : (𝔼 j : Fin (t₀ + 1), 𝔼 i : Fin g.edges.length,
          ∑ T with kLow j < T.card ∧ T.card < kHigh j,
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2) ≤ ε := by
      rw [expect_comm]
      refine (expect_le_expect fun i _ => ?_).trans_eq
        (expect_const (univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩) _)
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      exact (div_le_div_of_nonneg_right (sum_disjoint_bands_le_one hdisj _) (by positivity)).trans
        (by simpa only [Nat.cast_add, Nat.cast_one] using ht₀.le)
    have havg := expect_le_expect (s := (univ : Finset (Fin (t₀ + 1)))) fun j _ => hstep j
    simp only [expect_add_distrib, ← expect_div, Fintype.expect_const] at havg
    linarith [min_le_left τ 1]

end MultiScaleDichotomy

/-! ### Concrete boundary and non-vacuity witnesses -/

/-- Non-vacuity of `gapSmoothLabelCover_sat_dichotomy` at `τ = 1 / 16`: exhibits a nontrivial
Label Cover gap `0 < η < 1` separating completeness `1` from soundness `15 / 16 < 1`. -/
private example :
    ∃ (q : ℕ) (scales : List ℕ) (ζ η : ℝ),
      0 < q ∧ scales ≠ [] ∧ (∀ a ∈ scales, 2 * a ≤ q) ∧ 0 < ζ ∧ 0 < η ∧ η < 1 ∧
      (7 / 8 + (1 / 16 : ℝ) < 1) := by
  obtain ⟨q, scales, ζ, η, hq, hs, hle, hζ, hη0, hη1, _⟩ :=
    gapSmoothLabelCover_sat_dichotomy (by norm_num : (0 : ℝ) < 1 / 16)
  exact ⟨q, scales, ζ, η, hq, hs, hle, hζ, hη0, hη1, by norm_num⟩

/-- Concrete completeness (`= 1`) vs. constant-false failure (`< 1`) of `multiScaleSatProb` on a
single-edge Label Cover graph. -/
private example :
    let g : Graph (Bool → Bool) := ⟨1, [⟨0, 0, id⟩]⟩
    multiScaleSatProb g 4 [1] (fun _ => longCode false) (fun _ => longCode false) = 1 ∧
      multiScaleSatProb g 4 [1] (fun _ _ => false) (fun _ _ => false) < 1 := by
  let g : Graph (Bool → Bool) := ⟨1, [⟨0, 0, id⟩]⟩
  refine ⟨multiScaleSatProb_longCode_of_satisfies (by decide) 4 (by decide)
    (ℓ := fun _ => false) (r := fun _ => false) (by simp), ?_⟩
  have h0 : multiScaleSatProb g 4 [1] (fun _ _ => false) (fun _ _ => false) = 0 := by
    simp only [multiScaleSatProb, graphSatProb, satProb, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, bernoulliAverage_const, Fintype.expect_const, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, zero_div]
  linarith

end Cslib.PCP.Hastad
