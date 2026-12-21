/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.FanInTwo
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.SmallBias
public import CslibFrontier.Probability.SmallBias.Powering
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Frontier.Witness
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Combinatorics.SetFamily.ShadowDegeneracy
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Probability.SmallBias.Moments
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing

/-!
# Low-degree polynomial witnesses for worst-case and average-case frontier bounds

Counting over *all* Boolean functions (`Cslib.Circuits.Frontier.exists_rectangleFree_family` and
`exists_rectangleBias_family`) uses `2 ^ n` bits of description. By contrast, quadratic forms over
`𝔽₂` have succinct `O(n ^ 2)`-bit descriptions (`Cslib.Circuits.Frontier.hardForm`), but on balanced
cuts a quadratic form can be constant on `2 ^ (n / 2) × 2 ^ (n / 2)` affine cosets, capping
quadratic correlation bounds at `(1 + L₃) / 2 ≈ 2.787986 n` gates rather than `L₃ ≈ 4.575972 n`.

Raising the algebraic degree from `2` to `4` (quartic polynomials over `𝔽₂`, and more generally
degree `2 p` for any `p ≥ 2`, with `O(n ^ (2 p))` bits of description) eliminates large
monochromatic and biased rectangles across *all* cuts simultaneously, reaching the full
`L₃ ≈ 4.575972 n` frontier threshold both in the worst case (including nondeterministic circuits)
and on average (`agreement ≤ 1 / 2 + (n + 1) ^ (-β) + exp (-γ n)` for every `β < (p - 1) / 2`, so
every `β < 1 / 2` already at degree `4`).

## Proof overview

1. **Binary-weight monomial footprint.** Ordering monomials `I : Finset (Fin m)` by
   `monomialWeight I = ∑_{i ∈ I} 2 ^ i`, the *footprint* `Δ(A)` of a set
   `A ⊆ Bool ^ m` consists of those monomials whose evaluation column on `A` over `ZMod 2` is not
   in the span of earlier columns. By `BitString.mem_lowDegree_self`, `Δ(A)` spans `A → ZMod 2`
   (`|A| ≤ #Δ(A)`), its columns are linearly independent, and multiplication of monomials
   (`BitString.monomial_mul`) makes `Δ(A)` a down-closed set system.
2. **Hypergraph-degeneracy shadow bound** (`Cslib.ForMathlib.Finset.card_filter_card_ge_le` in
   `Foundations/Combinatorics/SetFamily/ShadowDegeneracy`). For any down-closed family `Δ`,
   `p ≥ 1` and `d : ℕ` with `p! · #Δ_p ≤ d ^ p`, minimum-degree vertex peeling on the `p`-uniform
   layer proves `#Δ_{≥ p} ≤ (#Δ_1) ^ (p - 1) · 2 ^ d` purely in `ℕ`. Hence any `A` of size at least
   `polyThreshold p s = s + s ^ (p - 1) · 2 ^ ⌈(p! s) ^ (1 / p)⌉₊` has at least `s` linearly
   independent degree-`≤ p` monomial columns, and Gaussian pivot selection extracts `s` inputs in
   `A` whose `s × s` monomial evaluation matrix is invertible over `ZMod 2`.
3. **Kronecker surjectivity on `s × s` sub-rectangles.** Across any cut `(X, Xᶜ)` of `Fin n`,
   pairing `s` pivot inputs on `X` with `s` pivot inputs on `Xᶜ` embeds `s ^ 2` cross-monomials
   `I ∪ J` of degree at most `2 p` whose evaluation map `C ↦ M₁ C M₂ᵀ` is a bijection on `s × s`
   matrices over `ZMod 2`. A uniformly random degree-`≤ 2 p` polynomial over `ZMod 2` is therefore
   *uniformly distributed* on that `s × s` sub-rectangle!
4. **Union bound and greedy rectangle peeling.** Taking `s = n + 2` gives two-sided
   `polyThreshold p (n + 2)`-rectangle-free degree-`≤ 2 p` polynomials, and flipping `f ↦ 1 - f`
   ensures density `|S| ≥ 2 ^ (n - 1)` (`exists_lowDegree_rectangleFree`). Taking
   `s = Θ(n / b ^ 2)` with Hoeffding's inequality and greedy disjoint `s × s` peeling bounds the
   bias by `b` on all rectangles above threshold `⌈polyThreshold p s / (b / 2)⌉₊ + 1`
   (`exists_lowDegree_rectangleBias`). Since `log (polyThreshold p s) = O(s ^ (1 / p)) = o(n)`
   whenever `b_n = (n + 1) ^ (-β)` with `β < (p - 1) / 2`, instantiating `FanInTwo` and
   `Nondeterministic` gives `4.57597 n` worst-case and average-case bounds at degree `4` (`p = 2`).

Low-degree witness existence in this asymptotic regime already follows from the stronger sumset
extraction theorem of [AlrabiahGoodmanMosheiffRibeiro2025], ECCC TR24-093 revision 1, Theorem 2
(p. 8): degree `2 p` suffices at entropy `O(p (n / ε ^ 2) ^ (1 / p))`. Coordinate rectangles
are special cases of sumset sources. This module supplies a direct finite-counting proof for
coordinate rectangles, the explicit `polyThreshold` estimates, and the downstream `4.57597 n`
frontier applications (via `layoutBound_switched` from [Gaspers2026]); it does not formalize the
general sumset theorem. Its polynomial families are chosen nonconstructively from
`BitString.lowDegree (ZMod 2) (Fin n) (2 * p)`, with `O(n ^ (2 p))` bits of description; no uniform
polynomial-time construction or language in `P` is established here.

## Main definitions

* `Cslib.Circuits.Frontier.polyThreshold`: the subexponential rectangle threshold
  `s + s ^ (p - 1) * 2 ^ ⌈(p! * s) ^ (1 / p)⌉₊` for degree-`2 p` polynomial witnesses.

## Main results

* `Cslib.Circuits.Frontier.exists_lowDegree_rectangleBias_of_smallBias`,
  `Cslib.Circuits.Frontier.exists_lowDegree_rectangleBias_powering`: degree-`2 p` polynomial
  witnesses for `RectangleBias` in the support of any small-bias coefficient distribution, and
  specifically from short seeds of the AGHP powering generator at dyadic bias `2 ^ (-r)`.

* `Cslib.Circuits.Frontier.exists_lowDegree_rectangleFree`,
  `Cslib.Circuits.Frontier.exists_quartic_rectangleFree`: dense rectangle-free sets computed by
  degree-`2 p` (and degree-`4` quartic) polynomials over `ZMod 2`.
* `Cslib.Circuits.Frontier.exists_lowDegree_denseRectangleFree_family`,
  `Cslib.Circuits.Frontier.exists_quartic_denseRectangleFree_family`: families of low-degree and
  quartic polynomial witnesses satisfying `DenseRectangleFree`.
* `Cslib.Circuits.Frontier.exists_quartic_switched_lt_innerSize`,
  `Cslib.Circuits.Frontier.exists_quartic_switched_lt_innerSize_nondeterministic`: degree-`4`
  quartic polynomial families requiring `(L₃ - ε) n` (`> 4.57597 n`) deterministic and
  nondeterministic fan-in-two inner gates.
* `Cslib.Circuits.Frontier.exists_lowDegree_rectangleBias`: quantitative `RectangleBias` for
  degree-`2 p` polynomials over `ZMod 2`.
* `Cslib.Circuits.Frontier.exists_lowDegree_rectangleBias_family`,
  `Cslib.Circuits.Frontier.exists_quartic_agreement_le_switched`,
  `Cslib.Circuits.Frontier.exists_quartic_agreement_le_457597_div_100000`,
  `Cslib.Circuits.Frontier.exists_quartic_abs_correlation_le_switched`,
  `Cslib.Circuits.Frontier.exists_quartic_abs_correlation_le_457597_div_100000`: degree-`4`
  quartic polynomial families achieving `agreement ≤ 1 / 2 + (n + 1) ^ (-β) + exp (-γ n)` and
  `|correlation| ≤ 2 (n + 1) ^ (-β) + 2 exp (-γ n)` for every `0 < β < 1 / 2` all the way up to
  `L₃ ≈ 4.575972 n` (`457597 / 100000 · n`) gates.

## References

* [N. Alon, J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016]
* [O. Alrabiah, J. Goodman, J. Mosheiff, J. Ribeiro, *Low-Degree Polynomials Are Good
  Extractors*][AlrabiahGoodmanMosheiffRibeiro2025], ECCC TR24-093 revision 1, Theorem 2 (p. 8)
* [S. Gaspers, *Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster
  Exponential Algorithms*][Gaspers2026]
* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
-/

public section

namespace Cslib.Circuits.Frontier

open Finset Asymptotics Cslib.ForMathlib.Asymptotics Real
open Cslib.ForMathlib.Finset (card_filter_card_ge_le)
open Filter (atTop Tendsto eventually_ge_atTop)
open scoped BigOperators

/-- The subexponential rectangle threshold for degree-`2 p` polynomial witnesses at rank `s`:
`s + s ^ (p - 1) · 2 ^ ⌈(p! · s) ^ (1 / p)⌉₊`. For `p = 2` (quartic polynomials),
`log (polyThreshold 2 s) = O(√s)`. -/
@[expose] noncomputable def polyThreshold (p s : ℕ) : ℕ :=
  s + s ^ (p - 1) * 2 ^ ⌈((p.factorial * s : ℕ) : ℝ) ^ (1 / (p : ℝ))⌉₊

private theorem factorial_mul_le_ceil_rpow_pow {p s : ℕ} (hp : 1 ≤ p) :
    p.factorial * s ≤ (⌈((p.factorial * s : ℕ) : ℝ) ^ (1 / (p : ℝ))⌉₊) ^ p := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpow : (((p.factorial * s : ℕ) : ℝ) ^ (1 / (p : ℝ))) ^ p ≤
      (⌈((p.factorial * s : ℕ) : ℝ) ^ (1 / (p : ℝ))⌉₊ : ℝ) ^ p := by
    gcongr
    exact Nat.le_ceil _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp0,
    Real.rpow_one] at hpow
  exact_mod_cast hpow

/-! ### Binary-weight monomial footprint and pivot extraction -/

section Footprint

private def monomialWeight {m : ℕ} (I : Finset (Fin m)) : ℕ :=
  ∑ i ∈ I, 2 ^ (i : ℕ)

private theorem monomialWeight_injective {m : ℕ} :
    Function.Injective (monomialWeight (m := m)) := by
  intro I J hIJ
  by_contra hne
  have hlt (S T : Finset (Fin m)) (k : Fin m) (hkS : k ∈ S) (hkT : k ∉ T)
      (hgt : ∀ i, k < i → (i ∈ S ↔ i ∈ T)) : monomialWeight T < monomialWeight S := by
    have hsame : T.filter (k < ·) = S.filter (k < ·) := by
      ext i
      simp only [mem_filter]
      exact and_congr_left fun h => (hgt i h).symm
    have hT : ∑ i ∈ T.filter (¬ k < ·), 2 ^ (i : ℕ) < 2 ^ (k : ℕ) := by
      have hsub : (T.filter (¬ k < ·)).image Fin.val ⊆ Finset.range k := fun r hr => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hiT, hik⟩ := mem_filter.mp hi
        exact mem_range.mpr (lt_of_le_of_ne (not_lt.mp hik) fun h => hkT (Fin.ext h ▸ hiT))
      calc ∑ i ∈ T.filter (¬ k < ·), 2 ^ (i : ℕ)
          = ∑ r ∈ (T.filter (¬ k < ·)).image Fin.val, 2 ^ r :=
            (Finset.sum_image fun _ _ _ _ => Fin.ext).symm
        _ ≤ ∑ r ∈ Finset.range k, 2 ^ r := Finset.sum_le_sum_of_subset hsub
        _ = 2 ^ (k : ℕ) - 1 := by rw [Nat.geomSum_eq le_rfl, Nat.div_one]
        _ < 2 ^ (k : ℕ) := Nat.sub_lt (Nat.two_pow_pos _) one_pos
    have hS : 2 ^ (k : ℕ) ≤ ∑ i ∈ S.filter (¬ k < ·), 2 ^ (i : ℕ) :=
      Finset.single_le_sum (f := fun i : Fin m => 2 ^ (i : ℕ)) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨hkS, lt_irrefl k⟩)
    rw [monomialWeight, ← Finset.sum_filter_add_sum_filter_not T (k < ·),
      monomialWeight, ← Finset.sum_filter_add_sum_filter_not S (k < ·), hsame]
    omega
  set k := (symmDiff I J).max' (Finset.symmDiff_nonempty.mpr hne)
  have hgt : ∀ i, k < i → (i ∈ I ↔ i ∈ J) := fun i hi => by
    have : i ∉ symmDiff I J := fun hmem => hi.not_ge (Finset.le_max' (symmDiff I J) i hmem)
    simpa only [Finset.mem_symmDiff, not_or, not_and, not_not,
      ← iff_iff_implies_and_implies] using this
  rcases Finset.mem_symmDiff.mp (Finset.max'_mem (symmDiff I J) _) with ⟨hI, hJ⟩ | ⟨hJ, hI⟩
  · exact (hlt I J k hI hJ hgt).ne hIJ.symm
  · exact (hlt J I k hJ hI fun i hi => (hgt i hi).symm).ne hIJ

private theorem monomialWeight_union_lt_of_lt {m : ℕ} {K J D : Finset (Fin m)}
    (hKJ : monomialWeight K < monomialWeight J) (hJD : Disjoint J D) :
    monomialWeight (K ∪ D) < monomialWeight (J ∪ D) := by
  have hle := Finset.sum_union_inter (s₁ := K) (s₂ := D) (f := fun i : Fin m => 2 ^ (i : ℕ))
  have heq : monomialWeight (J ∪ D) = monomialWeight J + monomialWeight D := Finset.sum_union hJD
  change monomialWeight (K ∪ D) + _ = monomialWeight K + monomialWeight D at hle
  omega

private def monomialCol {m : ℕ} (A : Set (Fin m → Bool)) (I : Finset (Fin m)) : A → ZMod 2 :=
  fun a => BitString.monomial (ZMod 2) I a.val

private theorem monomialCol_mul {m : ℕ} (A : Set (Fin m → Bool)) (I J : Finset (Fin m)) :
    monomialCol A I * monomialCol A J = monomialCol A (I ∪ J) := by
  funext a
  exact (congrFun (BitString.monomial_mul (R := ZMod 2) I J) a.val)

private noncomputable def footprint {m : ℕ} (A : Set (Fin m → Bool)) :
    Finset (Finset (Fin m)) :=
  open Classical in
  Finset.univ.filter fun I =>
    monomialCol A I ∉ Submodule.span (ZMod 2)
      (monomialCol A '' {K : Finset (Fin m) | monomialWeight K < monomialWeight I})

private theorem mem_span_footprint {m : ℕ} (A : Set (Fin m → Bool)) (I : Finset (Fin m)) :
    monomialCol A I ∈ Submodule.span (ZMod 2)
      (Set.range fun J : footprint A => monomialCol A J.val) := by
  by_cases hI : I ∈ footprint A
  · exact Submodule.subset_span ⟨⟨I, hI⟩, rfl⟩
  · simp only [footprint, mem_filter, Finset.mem_univ, true_and, not_not] at hI
    refine Submodule.span_le.mpr ?_ hI
    rintro _ ⟨K, hK, rfl⟩
    exact mem_span_footprint A K
termination_by monomialWeight I

private theorem footprint_downClosed {m : ℕ} {A : Set (Fin m → Bool)} {I J : Finset (Fin m)}
    (hJI : J ⊆ I) (hI : I ∈ footprint A) : J ∈ footprint A := by
  by_contra hJ
  simp only [footprint, mem_filter, Finset.mem_univ, true_and, not_not] at hJ
  set D := I \ J
  have hJunion : J ∪ D = I := union_sdiff_of_subset hJI
  let mulD := LinearMap.mulRight (ZMod 2) (monomialCol A D)
  have hmem : monomialCol A I ∈ Submodule.span (ZMod 2)
      (mulD '' (monomialCol A '' {K : Finset (Fin m) | monomialWeight K < monomialWeight J})) := by
    rw [← Submodule.map_span, ← hJunion, ← monomialCol_mul]
    exact Submodule.mem_map_of_mem hJ
  have hle : Submodule.span (ZMod 2)
      (mulD '' (monomialCol A '' {K : Finset (Fin m) | monomialWeight K < monomialWeight J})) ≤
      Submodule.span (ZMod 2)
        (monomialCol A '' {K' : Finset (Fin m) | monomialWeight K' < monomialWeight I}) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨K ∪ D,
      hJunion ▸ monomialWeight_union_lt_of_lt hK disjoint_sdiff_self_right,
      (monomialCol_mul A K D).symm⟩
  simp only [footprint, mem_filter, Finset.mem_univ, true_and] at hI
  exact hI (hle hmem)

private theorem linearIndependent_footprint {m : ℕ} (A : Set (Fin m → Bool)) :
    LinearIndependent (ZMod 2) (fun I : footprint A => monomialCol A I.val) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hsum => ?_
  suffices g = 0 from fun I => congrFun this I
  by_contra hne
  set supp : Finset (footprint A) := Finset.univ.filter fun I => g I ≠ 0
  have hsupp_ne : supp.Nonempty :=
    let ⟨I, hI⟩ := Function.ne_iff.mp hne; ⟨I, mem_filter.mpr ⟨Finset.mem_univ I, hI⟩⟩
  obtain ⟨I₀, hI₀, hmax⟩ :=
    exists_max_image supp (fun I : footprint A => monomialWeight I.val) hsupp_ne
  have hsum_supp : ∑ I ∈ supp, g I • monomialCol A I.val = 0 := by
    rw [← hsum]
    exact Finset.sum_subset (subset_univ supp) fun I _ hIn => by
      simp only [supp, mem_filter, Finset.mem_univ, true_and, not_not] at hIn
      rw [hIn, zero_smul]
  have hgI₀ : g I₀ = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (g I₀) (mem_filter.mp hI₀).2
  have hsplit := Finset.add_sum_erase supp (fun I : footprint A => g I • monomialCol A I.val) hI₀
  rw [hsum_supp, hgI₀, one_smul] at hsplit
  have hmem_span : monomialCol A I₀.val ∈ Submodule.span (ZMod 2)
      (monomialCol A '' {K : Finset (Fin m) | monomialWeight K < monomialWeight I₀.val}) := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ ?_)
    obtain ⟨hneI, hIsupp⟩ := mem_erase.mp hI
    exact Submodule.subset_span ⟨I.val, lt_of_le_of_ne (hmax I hIsupp) fun heq =>
      hneI (Subtype.ext (monomialWeight_injective heq)), rfl⟩
  exact (mem_filter.mp I₀.property).2 hmem_span

private theorem ncard_le_card_footprint {m : ℕ} (A : Set (Fin m → Bool)) :
    A.ncard ≤ #(footprint A) := by
  classical
  let Ψ := Fintype.linearCombination (ZMod 2) (fun I : footprint A => monomialCol A I.val)
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff]
    intro g _
    let gExt : (Fin m → Bool) → ZMod 2 := fun x => if hx : x ∈ A then g ⟨x, hx⟩ else 0
    let res := LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : A → Fin m → Bool)
    have hmem : g ∈ Submodule.map res (BitString.lowDegree (ZMod 2) (Fin m)
        (Fintype.card (Fin m))) :=
      ⟨gExt, BitString.mem_lowDegree_self gExt, funext fun ⟨x, hx⟩ => by
        change (if hx' : x ∈ A then g ⟨x, hx'⟩ else 0) = g ⟨x, hx⟩
        simp only [hx, ↓reduceDIte]⟩
    rw [BitString.lowDegree, Submodule.map_span] at hmem
    refine (Submodule.span_le.mpr ?_) hmem
    rintro _ ⟨_, ⟨S, -, rfl⟩, rfl⟩
    exact mem_span_footprint A S
  have hcard := Fintype.card_le_of_surjective Ψ hΨ_surj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hcard

private theorem le_card_footprint_le_of_polyThreshold {m p s : ℕ} (hp : 1 ≤ p)
    {A : Set (Fin m → Bool)} (hA : polyThreshold p s ≤ A.ncard) :
    s ≤ #{I ∈ footprint A | #I ≤ p} := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le _
  by_contra! hlt
  have hle (P : Finset (Fin m) → Prop) [DecidablePred P] (hP : ∀ I, P I → #I ≤ p) :
      #{I ∈ footprint A | P I} ≤ #{I ∈ footprint A | #I ≤ p} :=
    card_le_card fun I hI => mem_filter.mpr ⟨(mem_filter.mp hI).1, hP I (mem_filter.mp hI).2⟩
  have hlt_p : #{I ∈ footprint A | #I < p} < s :=
    (hle (fun I => #I < p) fun _ h => h.le).trans_lt hlt
  have hle_1 : #{I ∈ footprint A | #I = 1} ≤ s :=
    (hle (fun I => #I = 1) fun _ h => h ▸ hp).trans hlt.le
  have hle_p : #{I ∈ footprint A | #I = p} ≤ s :=
    (hle (fun I => #I = p) fun _ h => h.le).trans hlt.le
  let d := ⌈((p.factorial * s : ℕ) : ℝ) ^ (1 / (p : ℝ))⌉₊
  have hcap : p.factorial * #{I ∈ footprint A | #I = p} ≤ d ^ p :=
    (Nat.mul_le_mul_left _ hle_p).trans (factorial_mul_le_ceil_rpow_pow hp)
  have hge_p : #{I ∈ footprint A | p ≤ #I} ≤ s ^ (p - 1) * 2 ^ d :=
    (card_filter_card_ge_le hp (@footprint_downClosed m A) hcap).trans (by gcongr)
  have hsplit :=
    card_filter_add_card_filter_not (s := footprint A) (fun I : Finset (Fin m) => p ≤ #I)
  simp only [not_le] at hsplit
  exact hA.not_gt <| (ncard_le_card_footprint A).trans_lt <|
    hsplit ▸ Nat.add_comm _ _ ▸ Nat.add_lt_add_of_lt_of_le hlt_p hge_p

private theorem injective_mulVec_of_row_independent {s : ℕ} (M : Matrix (Fin s) (Fin s) (ZMod 2))
    (hM : ∀ r : Fin s → ZMod 2, (fun j => ∑ i, r i * M i j) = 0 → r = 0) :
    Function.Injective (fun (w : Fin s → ZMod 2) (i : Fin s) => ∑ j, M i j * w j) := by
  have hMT : Function.Injective M.transpose.mulVec :=
    (injective_iff_map_eq_zero M.transpose.mulVecLin).mpr fun r hr => hM r (funext fun j => by
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        mul_comm] using congrFun hr j)
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.mulVec_injective_iff_isUnit.mp hMT
  exact Matrix.mulVec_injective_iff_isUnit.mpr hu

private theorem exists_pivot_rows {α : Type*} {s : ℕ} (N : α → Fin s → ZMod 2)
    (hcol : ∀ c : Fin s → ZMod 2, (fun x => ∑ j, c j * N x j) = 0 → c = 0) :
    ∃ a : Fin s → α, ∀ r : Fin s → ZMod 2, (fun j => ∑ i, r i * N (a i) j) = 0 → r = 0 := by
  classical
  have htop : Submodule.span (ZMod 2) (Set.range N) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span (ZMod 2) (Set.range N))
        (lt_top_iff_ne_top.mpr hne)
    have hexp (v : Fin s → ZMod 2) : v = ∑ j : Fin s, v j • Pi.single j (1 : ZMod 2) := by
      ext j
      simp [Pi.single_apply]
    have h0 := hcol (fun j => φ (Pi.single j 1)) (funext fun x => by
      have hmem : φ (N x) = 0 := hφ_ker (Submodule.subset_span ⟨x, rfl⟩)
      rw [hexp (N x), map_sum] at hmem
      simpa only [map_smul, smul_eq_mul, mul_comm, Pi.zero_apply] using hmem)
    exact hφ_ne (LinearMap.ext fun v => by
      rw [hexp v, map_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [map_smul, smul_eq_mul, congrFun h0 j, Pi.zero_apply, mul_zero])
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent (ZMod 2) (Set.range N)
  rw [htop] at hb_span
  have hcard : Fintype.card b = s := by
    have := Module.finrank_eq_card_basis
      (Module.Basis.mk hb_li (by rw [Subtype.range_coe_subtype]; exact hb_span.ge))
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin s ≃ b := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  choose a ha using fun i : Fin s => hb_sub (e i).property
  refine ⟨a, fun r hr => funext (Fintype.linearIndependent_iff.mp (hb_li.comp e e.injective) r
    (funext fun j => ?_))⟩
  simpa only [Function.comp_apply, ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] using congrFun hr j

private theorem exists_pivots_of_polyThreshold {α : Type*} [Finite α]
    {p s : ℕ} (hp : 1 ≤ p) {A : Set (α → Bool)} (hA : polyThreshold p s ≤ A.ncard) :
    ∃ (a : Fin s → (α → Bool)) (J : Fin s ↪ {I : Finset α // #I ≤ p}),
      Function.Injective a ∧ (∀ i, a i ∈ A) ∧
      ∀ r : Fin s → ZMod 2,
        (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J j).val (a i)) = 0 → r = 0 := by
  cases nonempty_fintype α
  classical
  set m := Fintype.card α
  let e : α ≃ Fin m := Fintype.equivFin α
  let tr : (α → Bool) ≃ (Fin m → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  set A' : Set (Fin m → Bool) := tr '' A
  have hA' : polyThreshold p s ≤ A'.ncard := by
    rwa [Set.ncard_image_of_injective A tr.injective]
  obtain ⟨Sub, hSub_sub, hSub_card⟩ :=
    exists_subset_card_eq (le_card_footprint_le_of_polyThreshold hp hA')
  let eSub : Fin s ≃ Sub := Fintype.equivOfCardEq (by simp [hSub_card])
  let J' (j : Fin s) : Finset (Fin m) := (eSub j).val
  have hJ'_mem (j : Fin s) : J' j ∈ footprint A' ∧ #(J' j) ≤ p :=
    mem_filter.mp (hSub_sub (eSub j).property)
  have hJ'_inj : Function.Injective J' := fun _ _ h => eSub.injective (Subtype.ext h)
  let embJ : Fin s ↪ footprint A' :=
    ⟨fun j => ⟨J' j, (hJ'_mem j).1⟩, fun _ _ h => hJ'_inj (Subtype.mk.inj h)⟩
  have hcol : ∀ c : Fin s → ZMod 2,
      (fun a' : A' => ∑ j : Fin s, c j * monomialCol A' (J' j) a') = 0 → c = 0 := fun c hc =>
    funext (Fintype.linearIndependent_iff.mp
      ((linearIndependent_footprint A').comp embJ embJ.injective) c (funext fun a' => by
        simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact congrFun hc a'))
  obtain ⟨a'_sub, ha'_rows⟩ := exists_pivot_rows (fun (a' : A') j => monomialCol A' (J' j) a') hcol
  let a (i : Fin s) : α → Bool := tr.symm (a'_sub i).val
  have ha_mem (i : Fin s) : a i ∈ A := by
    obtain ⟨x, hx, hxeq⟩ := (a'_sub i).property
    simpa only [a, ← hxeq, Equiv.symm_apply_apply] using hx
  let J : Fin s ↪ {I : Finset α // #I ≤ p} :=
    ⟨fun j => ⟨(J' j).map e.symm.toEmbedding, by simp only [card_map]; exact (hJ'_mem j).2⟩,
      fun _ _ h => hJ'_inj (Finset.map_injective e.symm.toEmbedding (Subtype.mk.inj h))⟩
  have hmon (i j : Fin s) :
      BitString.monomial (ZMod 2) (J j).val (a i) = monomialCol A' (J' j) (a'_sub i) := by
    change (∏ x ∈ (J' j).map e.symm.toEmbedding, BitString.bitVal (ZMod 2) (a i x)) =
      ∏ k ∈ J' j, BitString.bitVal (ZMod 2) ((a'_sub i).val k)
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Equiv.coe_toEmbedding]
    exact congrArg (BitString.bitVal (ZMod 2)) (congrFun (tr.apply_symm_apply (a'_sub i).val) k)
  have hrows : ∀ r : Fin s → ZMod 2,
      (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J j).val (a i)) = 0 → r = 0 :=
    fun r hr => ha'_rows r (funext fun j => by simpa only [hmon] using congrFun hr j)
  have ha_inj : Function.Injective a := fun i₁ i₂ heq =>
    (Fintype.linearIndependent_iff (v := fun i j => BitString.monomial (ZMod 2) (J j).val (a i)).mpr
      fun r hr => congrFun (hrows r (funext fun j => by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hr j))).injective
      (funext fun j => by rw [heq])
  exact ⟨a, J, ha_inj, ha_mem, hrows⟩

end Footprint

/-! ### Kronecker surjectivity and exact uniformity on `s × s` sub-rectangles -/

section Kronecker

private abbrev PolyIdx (n D : ℕ) := {S : Finset (Fin n) // #S ≤ D}

private def evalPoly {n D : ℕ} (c : PolyIdx n D → ZMod 2) (x : Fin n → Bool) : ZMod 2 :=
  ∑ S : PolyIdx n D, c S * BitString.monomial (ZMod 2) S.val x

private theorem evalPoly_mem_lowDegree {n D : ℕ} (c : PolyIdx n D → ZMod 2) :
    evalPoly c ∈ BitString.lowDegree (ZMod 2) (Fin n) D := by
  have h : evalPoly c = ∑ S : PolyIdx n D, c S • BitString.monomial (ZMod 2) S.val := by
    funext x
    simp only [evalPoly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun S _ =>
    Submodule.smul_mem _ _ (BitString.monomial_mem_lowDegree S.property)

private theorem bijective_kronecker_bilinear {s : ℕ} (M₁ M₂ : Fin s → Fin s → ZMod 2)
    (hM₁ : ∀ r : Fin s → ZMod 2, (fun j => ∑ i, r i * M₁ i j) = 0 → r = 0)
    (hM₂ : ∀ r : Fin s → ZMod 2, (fun j => ∑ i, r i * M₂ i j) = 0 → r = 0) :
    Function.Bijective (fun (C : Fin s × Fin s → ZMod 2) (q : Fin s × Fin s) =>
      ∑ j₁ : Fin s, ∑ j₂ : Fin s, M₁ q.1 j₁ * C (j₁, j₂) * M₂ q.2 j₂) := by
  have mulVec_inj : ∀ (M : Fin s → Fin s → ZMod 2),
      (∀ r : Fin s → ZMod 2, (fun j => ∑ i, r i * M i j) = 0 → r = 0) →
      ∀ w : Fin s → ZMod 2, (∀ i, ∑ j, M i j * w j = 0) → w = 0 :=
    fun M hM w hw => @injective_mulVec_of_row_independent s M hM w 0 <|
      funext fun i => by simp [hw i]
  have h1 := mulVec_inj M₁ hM₁
  have h2 := mulVec_inj M₂ hM₂
  let L (C : Fin s × Fin s → ZMod 2) (q : Fin s × Fin s) : ZMod 2 :=
    ∑ j₁ : Fin s, ∑ j₂ : Fin s, M₁ q.1 j₁ * C (j₁, j₂) * M₂ q.2 j₂
  have hL_inj : Function.Injective L := by
    intro C₁ C₂ heq
    set D := C₁ - C₂
    have hD (i k : Fin s) : ∑ j₂, M₂ k j₂ * ∑ j₁, M₁ i j₁ * D (j₁, j₂) = 0 := by
      calc ∑ j₂, M₂ k j₂ * ∑ j₁, M₁ i j₁ * D (j₁, j₂)
          = L C₁ (i, k) - L C₂ (i, k) := by sum_ring [L, D, Pi.sub_apply]
        _ = 0 := sub_eq_zero.mpr (congrFun heq (i, k))
    exact sub_eq_zero.mp (funext fun ⟨j₁, j₂⟩ =>
      congrFun (h1 (fun j₁' => D (j₁', j₂)) fun i =>
        congrFun (h2 (fun j₂' => ∑ j₁', M₁ i j₁' * D (j₁', j₂')) (hD i)) j₂) j₁)
  exact ⟨hL_inj, Finite.injective_iff_surjective.mp hL_inj⟩

private theorem card_filter_evalPoly_mul_two_pow {n p s : ℕ} (X : Set (Fin n))
    [DecidablePred (· ∈ X)]
    (a : Fin s → (X → Bool)) (J₁ : Fin s ↪ {I : Finset X // #I ≤ p})
    (b : Fin s → (↥Xᶜ → Bool)) (J₂ : Fin s ↪ {I : Finset ↥Xᶜ // #I ≤ p})
    (ha_rows : ∀ r : Fin s → ZMod 2,
      (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₁ j).val (a i)) = 0 → r = 0)
    (hb_rows : ∀ r : Fin s → ZMod 2,
      (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₂ j).val (b i)) = 0 → r = 0)
    (P : (Fin s × Fin s → ZMod 2) → Prop) [DecidablePred P] :
    (#{c : PolyIdx n (2 * p) → ZMod 2 | P (fun q => evalPoly c
      ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a q.1, b q.2)))} *
        2 ^ (s * s)) =
      2 ^ Fintype.card (PolyIdx n (2 * p)) * #{T : Fin s × Fin s → ZMod 2 | P T} := by
  classical
  let eCut := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let z (q : Fin s × Fin s) : Fin n → Bool := eCut.symm (a q.1, b q.2)
  let emb₁ : X ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let emb₂ : ↥Xᶜ ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let μFun (q : Fin s × Fin s) : PolyIdx n (2 * p) :=
    ⟨(J₁ q.1).val.map emb₁ ∪ (J₂ q.2).val.map emb₂, (card_union_le _ _).trans <| by
      rw [card_map, card_map, two_mul]; exact Nat.add_le_add (J₁ q.1).property (J₂ q.2).property⟩
  have hμ_inj : Function.Injective μFun := fun q₁ q₂ h => by
    have hval := congrArg Subtype.val h
    have hdisj₁ (x : X) (S : Finset ↥Xᶜ) : ¬ ∃ a ∈ S, a.val = x.val :=
      fun ⟨a, _, ha⟩ => a.property (ha ▸ x.property)
    have hdisj₂ (x : ↥Xᶜ) (S : Finset X) : ¬ ∃ a ∈ S, a.val = x.val :=
      fun ⟨a, _, ha⟩ => x.property (ha ▸ a.property)
    have h1 : (J₁ q₁.1).val = (J₁ q₂.1).val := Finset.ext fun x => by
      have hx := iff_of_eq (congrArg (x.val ∈ ·) hval)
      simpa only [μFun, Finset.mem_union, Finset.mem_map, emb₁, emb₂,
        Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right, hdisj₁, or_false] using hx
    have h2 : (J₂ q₁.2).val = (J₂ q₂.2).val := Finset.ext fun x => by
      have hx := iff_of_eq (congrArg (x.val ∈ ·) hval)
      simpa only [μFun, Finset.mem_union, Finset.mem_map, emb₁, emb₂,
        Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right, hdisj₂, false_or] using hx
    exact Prod.ext (J₁.injective (Subtype.ext h1)) (J₂.injective (Subtype.ext h2))
  let μ : Fin s × Fin s ↪ PolyIdx n (2 * p) := ⟨μFun, hμ_inj⟩
  let M₁ (i j : Fin s) : ZMod 2 := BitString.monomial (ZMod 2) (J₁ j).val (a i)
  let M₂ (k j : Fin s) : ZMod 2 := BitString.monomial (ZMod 2) (J₂ j).val (b k)
  have hmon_μ (j₁ j₂ i k : Fin s) :
      BitString.monomial (ZMod 2) (μ (j₁, j₂)).val (z (i, k)) = M₁ i j₁ * M₂ k j₂ := by
    change BitString.monomial (ZMod 2)
      ((J₁ j₁).val.map emb₁ ∪ (J₂ j₂).val.map emb₂) (z (i, k)) = _
    rw [← BitString.monomial_mul, Pi.mul_apply]
    have hzX (x : X) : z (i, k) x.val = a i x :=
      congrFun (congrArg Prod.fst (eCut.apply_symm_apply (a i, b k))) x
    have hzXc (x : ↥Xᶜ) : z (i, k) x.val = b k x :=
      congrFun (congrArg Prod.snd (eCut.apply_symm_apply (a i, b k))) x
    simp only [BitString.monomial, Finset.prod_map, emb₁, emb₂, Function.Embedding.coeFn_mk,
      hzX, hzXc, M₁, M₂]
  set Rest := {S : PolyIdx n (2 * p) // S ∉ Set.range μ}
  let eRange : Fin s × Fin s ≃ {S : PolyIdx n (2 * p) // S ∈ Set.range μ} :=
    Equiv.ofInjective μ μ.injective
  let eIdx : (Fin s × Fin s) ⊕ Rest ≃ PolyIdx n (2 * p) :=
    (Equiv.sumCongr eRange (Equiv.refl Rest)).trans (Equiv.sumCompl (· ∈ Set.range μ))
  let eCoeff : ((Fin s × Fin s → ZMod 2) × (Rest → ZMod 2)) ≃ (PolyIdx n (2 * p) → ZMod 2) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (eIdx.arrowCongr (Equiv.refl _))
  have heval_split (C : Fin s × Fin s → ZMod 2) (cr : Rest → ZMod 2) (q : Fin s × Fin s) :
      evalPoly (eCoeff (C, cr)) (z q) =
        (∑ S : Rest, cr S * BitString.monomial (ZMod 2) S.val.val (z q)) +
          ∑ j₁ : Fin s, ∑ j₂ : Fin s, M₁ q.1 j₁ * C (j₁, j₂) * M₂ q.2 j₂ := by
    simp only [evalPoly]
    rw [← eIdx.sum_comp (fun S => eCoeff (C, cr) S * BitString.monomial (ZMod 2) S.val (z q)),
      Fintype.sum_sum_type, add_comm, Fintype.sum_prod_type]
    simp only [eCoeff, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Equiv.refl_apply, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j₁ _ => sum_congr rfl fun j₂ _ => ?_)
    rw [show eIdx (Sum.inl (j₁, j₂)) = μ (j₁, j₂) from rfl, hmon_μ]
    ring
  have hL_bij := bijective_kronecker_bilinear M₁ M₂ ha_rows hb_rows
  have hfiber (cr : Rest → ZMod 2) :
      ∑ C : Fin s × Fin s → ZMod 2, ite (P fun q => evalPoly (eCoeff (C, cr)) (z q)) 1 0 =
        #{T : Fin s × Fin s → ZMod 2 | P T} := by
    let R₀ (q : Fin s × Fin s) : ZMod 2 :=
      ∑ S : Rest, cr S * BitString.monomial (ZMod 2) S.val.val (z q)
    let Φ (C : Fin s × Fin s → ZMod 2) : Fin s × Fin s → ZMod 2 :=
      R₀ + fun q => ∑ j₁ : Fin s, ∑ j₂ : Fin s, M₁ q.1 j₁ * C (j₁, j₂) * M₂ q.2 j₂
    let eΦ := Equiv.ofBijective Φ ((Equiv.addLeft R₀).bijective.comp hL_bij)
    rw [card_filter, ← eΦ.sum_comp fun T => ite (P T) 1 0]
    exact sum_congr rfl fun C _ =>
      congrArg (fun T => ite (P T) 1 0) (funext (heval_split C cr))
  have hcount_pair : #{c : PolyIdx n (2 * p) → ZMod 2 | P (fun q => evalPoly c (z q))} =
      2 ^ Fintype.card Rest * #{T : Fin s × Fin s → ZMod 2 | P T} := by
    rw [card_filter, ← eCoeff.sum_comp, Fintype.sum_prod_type_right,
      Finset.sum_congr rfl fun cr _ => hfiber cr, sum_const, card_univ, Fintype.card_fun,
      ZMod.card, smul_eq_mul]
  have hcard_idx : Fintype.card (PolyIdx n (2 * p)) = s * s + Fintype.card Rest := by
    have := Fintype.card_congr eIdx
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this.symm
  rw [hcount_pair, hcard_idx, pow_add, mul_right_comm, mul_comm (2 ^ Fintype.card Rest)]

/-- Union bound over `s × s` pivot grids. Some set `bad` of coefficient vectors contains every `c`
whose table of values on a pivot grid `(X, a, b)` (independent pivot rows on both sides of the cut)
satisfies `P`, and `#bad * 2 ^ (s * s) ≤ 2 ^ (n + n s) * 2 ^ #PolyIdx * #{T | P T}`. -/
private theorem exists_pivotGrid_bad {n p s : ℕ} (P : (Fin s × Fin s → ZMod 2) → Prop)
    [DecidablePred P] :
    ∃ bad : Finset (PolyIdx n (2 * p) → ZMod 2),
      #bad * 2 ^ (s * s) ≤
        2 ^ (n + n * s) * (2 ^ Fintype.card (PolyIdx n (2 * p)) * #{T | P T}) ∧
      ∀ (c : PolyIdx n (2 * p) → ZMod 2) (X : Set (Fin n)) [DecidablePred (· ∈ X)]
        (a : Fin s → (X → Bool))
        (J₁ : Fin s ↪ {I : Finset X // #I ≤ p}) (b : Fin s → (↥Xᶜ → Bool))
        (J₂ : Fin s ↪ {I : Finset ↥Xᶜ // #I ≤ p}),
        (∀ r : Fin s → ZMod 2,
          (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₁ j).val (a i)) = 0 → r = 0) →
        (∀ r : Fin s → ZMod 2,
          (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₂ j).val (b i)) = 0 → r = 0) →
        P (fun q => evalPoly c
          ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a q.1, b q.2))) →
        c ∈ bad := by
  classical
  let Good (X : Set (Fin n)) (w : Fin s → Fin n → Bool) : Prop :=
    (∃ J₁ : Fin s ↪ {I : Finset X // #I ≤ p}, ∀ r : Fin s → ZMod 2,
      (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₁ j).val (X.domRestrict (w i))) = 0 →
        r = 0) ∧
    (∃ J₂ : Fin s ↪ {I : Finset ↥Xᶜ // #I ≤ p}, ∀ r : Fin s → ZMod 2,
      (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₂ j).val (Xᶜ.domRestrict (w i))) = 0 →
        r = 0)
  let E (u : Set (Fin n) × (Fin s → Fin n → Bool)) : Finset (PolyIdx n (2 * p) → ZMod 2) :=
    {c | Good u.1 u.2 ∧ P fun q => evalPoly c
      ((Equiv.piEquivPiSubtypeProd (· ∈ u.1) fun _ => Bool).symm
        (u.1.domRestrict (u.2 q.1), u.1ᶜ.domRestrict (u.2 q.2)))}
  refine ⟨Finset.univ.biUnion E, ?_, fun c X inst a J₁ b J₂ ha hb hP => ?_⟩
  · have hE (u : Set (Fin n) × (Fin s → Fin n → Bool)) :
        #(E u) * 2 ^ (s * s) ≤ 2 ^ Fintype.card (PolyIdx n (2 * p)) * #{T | P T} := by
      by_cases hu : Good u.1 u.2
      · obtain ⟨⟨J₁, hJ₁⟩, ⟨J₂, hJ₂⟩⟩ := hu
        exact (Nat.mul_le_mul_right _ (card_le_card fun c hc =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩)).trans_eq
          (card_filter_evalPoly_mul_two_pow u.1 _ J₁ _ J₂ hJ₁ hJ₂ P)
      · simp [E, hu]
    calc #(Finset.univ.biUnion E) * 2 ^ (s * s)
        ≤ ∑ u, #(E u) * 2 ^ (s * s) :=
          (Nat.mul_le_mul_right _ card_biUnion_le).trans_eq (sum_mul ..)
      _ ≤ ∑ _u : Set (Fin n) × (Fin s → Fin n → Bool),
            2 ^ Fintype.card (PolyIdx n (2 * p)) * #{T | P T} := sum_le_sum fun u _ => hE u
      _ = _ := by
          rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_set,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_fin, ← pow_mul, ← pow_add]
  · obtain rfl : inst = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
    let eCut := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    let w (i : Fin s) : Fin n → Bool := eCut.symm (a i, b i)
    have hwX (i : Fin s) : X.domRestrict (w i) = a i :=
      congrArg Prod.fst (eCut.apply_symm_apply (a i, b i))
    have hwXc (i : Fin s) : Xᶜ.domRestrict (w i) = b i :=
      congrArg Prod.snd (eCut.apply_symm_apply (a i, b i))
    exact mem_biUnion.mpr ⟨(X, w), mem_univ _, mem_filter.mpr ⟨mem_univ _,
      ⟨⟨J₁, fun r hr => ha r (by simpa only [hwX] using hr)⟩,
        ⟨J₂, fun r hr => hb r (by simpa only [hwXc] using hr)⟩⟩,
        by simpa only [hwX, hwXc] using hP⟩⟩

end Kronecker

/-! ### Worst-case dense rectangle-free low-degree polynomials -/

/-- **Low-degree rectangle-free witnesses.** For every `p ≥ 1` and `n : ℕ`, there is a polynomial
`f ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p)` of degree at most `2 p` over `ZMod 2` such that
both `{x | f x = 0}` and `{x | f x = 1}` are `polyThreshold p (n + 2)`-rectangle-free and
`2 ^ (n - 1) ≤ {x | f x = 1}.ncard`. -/
theorem exists_lowDegree_rectangleFree {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∃ f ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p),
      (∀ v : ZMod 2, RectangleFree {x | f x = v} (polyThreshold p (n + 2))) ∧
      2 ^ (n - 1) ≤ {x | f x = 1}.ncard := by
  classical
  set s := n + 2
  set K := polyThreshold p s
  set M := Fintype.card (PolyIdx n (2 * p))
  let isConst (T : Fin s × Fin s → ZMod 2) : Prop := ∃ v : ZMod 2, ∀ q, T q = v
  have hcard_const : #{T : Fin s × Fin s → ZMod 2 | isConst T} ≤ 2 := by
    refine (Finset.card_le_card (t := Finset.univ.image fun (v : ZMod 2) (_ : Fin s × Fin s) => v)
      fun T hT => ?_).trans (card_image_le.trans_eq (by simp))
    obtain ⟨v, hv⟩ := (mem_filter.mp hT).2
    exact mem_image.mpr ⟨v, mem_univ v, funext fun q => (hv q).symm⟩
  obtain ⟨bad, hbad_card, hbad_mem⟩ := exists_pivotGrid_bad (n := n) (p := p) isConst
  have hcount : #bad < 2 ^ M := by
    have hsum := hbad_card.trans (by gcongr : _ ≤ 2 ^ (n + n * s) * (2 ^ M * 2))
    rw [show s * s = n + n * s + (n + 4) by simp only [s]; ring, pow_add] at hsum
    have h2 : #bad * 2 ^ (n + 4) ≤ 2 ^ M * 2 :=
      Nat.le_of_mul_le_mul_left (by linarith only [hsum]) (by positivity : 0 < 2 ^ (n + n * s))
    have h16 := Nat.mul_le_mul_left #bad
      (show 16 ≤ 2 ^ (n + 4) from pow_add 2 n 4 ▸ Nat.le_mul_of_pos_left _ (by positivity))
    have : 0 < 2 ^ M := by positivity
    omega
  obtain ⟨c, -, hc_bad⟩ := exists_mem_notMem_of_card_lt_card
    (show #bad < #(Finset.univ : Finset (PolyIdx n (2 * p) → ZMod 2)) by
      simpa only [card_univ, Fintype.card_fun, ZMod.card] using hcount)
  have hc_good : ∀ v : ZMod 2, RectangleFree {x | evalPoly c x = v} K := by
    by_contra hnc
    push Not at hnc
    obtain ⟨v, hv⟩ := hnc
    rw [rectangleFree_iff] at hv
    push Not at hv
    obtain ⟨X, A, B, hAB, hA, hB⟩ := hv
    obtain ⟨a, J₁, -, ha_mem, ha_rows⟩ := exists_pivots_of_polyThreshold hp hA
    obtain ⟨b, J₂, -, hb_mem, hb_rows⟩ := exists_pivots_of_polyThreshold hp hB
    let eCut := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    refine hc_bad (hbad_mem c X a J₁ b J₂ ha_rows hb_rows ⟨v, fun q => hAB ?_⟩)
    rw [mem_rectangle, show X.domRestrict (eCut.symm (a q.1, b q.2)) = a q.1 from
        congrArg Prod.fst (eCut.apply_symm_apply _),
      show Xᶜ.domRestrict (eCut.symm (a q.1, b q.2)) = b q.2 from
        congrArg Prod.snd (eCut.apply_symm_apply _)]
    exact ⟨ha_mem q.1, hb_mem q.2⟩
  set f₀ := evalPoly c
  have hf₀_mem : f₀ ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p) := evalPoly_mem_lowDegree c
  by_cases hdense : 2 ^ (n - 1) ≤ {x | f₀ x = 1}.ncard
  · exact ⟨f₀, hf₀_mem, hc_good, hdense⟩
  · refine ⟨1 - f₀, BitString.one_sub_mem_lowDegree hf₀_mem, fun v => ?_, ?_⟩
    · have hset : {x : Fin n → Bool | (1 - f₀) x = v} = {x | f₀ x = 1 - v} := Set.ext fun x => by
        simp only [Pi.sub_apply, Pi.one_apply, Set.mem_ofPred_eq]
        rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm]
      exact hset ▸ hc_good (1 - v)
    · have hset : {x : Fin n → Bool | (1 - f₀) x = 1} = {x | f₀ x = 1}ᶜ := Set.ext fun x =>
        (by decide : ∀ z : ZMod 2, 1 - z = 1 ↔ z ≠ 1) (f₀ x)
      rw [hset]
      have htot := Set.ncard_add_ncard_compl {x : Fin n → Bool | f₀ x = 1}
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
      rcases n with _ | n'
      · simp at htot; omega
      · rw [Nat.add_sub_cancel] at hdense ⊢
        rw [pow_succ] at htot
        omega

/-- **Quartic rectangle-free witnesses (`deg ≤ 4`).** For every `n : ℕ`, there is a quartic
polynomial `f ∈ BitString.lowDegree (ZMod 2) (Fin n) 4` over `ZMod 2` such that both
`{x | f x = 0}` and `{x | f x = 1}` are `polyThreshold 2 (n + 2)`-rectangle-free and
`2 ^ (n - 1) ≤ {x | f x = 1}.ncard`. -/
theorem exists_quartic_rectangleFree (n : ℕ) :
    ∃ f ∈ BitString.lowDegree (ZMod 2) (Fin n) 4,
      (∀ v : ZMod 2, RectangleFree {x | f x = v} (polyThreshold 2 (n + 2))) ∧
      2 ^ (n - 1) ≤ {x | f x = 1}.ncard := by
  simpa using exists_lowDegree_rectangleFree (p := 2) (by decide) n

/-! ### Quantitative `RectangleBias` for low-degree polynomials -/

private theorem abs_inter_sub_half_le {α : Type*} [Finite α] (R S : Set α) :
    |((R ∩ S).ncard : ℝ) - R.ncard / 2| ≤ R.ncard / 2 := by
  rw [abs_le]
  constructor <;>
    cast_linarith [Set.ncard_le_ncard (Set.inter_subset_left (t := S)) (Set.toFinite R)]

/-- The bias of `S` on a disjoint union is at most the sum of the biases on the two parts. -/
private theorem abs_inter_union_sub_half_le {α : Type*} [Finite α] {R₁ R₂ : Set α}
    (h : Disjoint R₁ R₂) (S : Set α) :
    |(((R₁ ∪ R₂) ∩ S).ncard : ℝ) - (R₁ ∪ R₂).ncard / 2| ≤
      |((R₁ ∩ S).ncard : ℝ) - R₁.ncard / 2| + |((R₂ ∩ S).ncard : ℝ) - R₂.ncard / 2| := by
  rw [Set.union_inter_distrib_right,
    Set.ncard_union_eq (h.mono Set.inter_subset_left Set.inter_subset_left), Set.ncard_union_eq h]
  push_cast
  convert abs_add_le (((R₁ ∩ S).ncard : ℝ) - R₁.ncard / 2) (((R₂ ∩ S).ncard : ℝ) - R₂.ncard / 2)
    using 2
  ring

/-- 1D greedy peeling for rectangle bias: peeling `s`-element chunks of bias at most `c * s`
leaves a remainder of size `< K₀`, bounding bias on any `U` by `c * |U| + K₀ * m / 2`. -/
private theorem abs_inter_sub_half_le_of_peeling {α β : Type*} [Finite α] [Finite β]
    {R : Set α → Set β} {S : Set β} {s K₀ m : ℕ} {c : ℝ} (hs1 : 1 ≤ s) (hc : 0 ≤ c)
    (hdisj : ∀ {U V : Set α}, Disjoint U V → Disjoint (R U) (R V))
    (hunion : ∀ {U₀ U : Set α}, U₀ ⊆ U → R U = R U₀ ∪ R (U \ U₀))
    (hcard : ∀ U : Set α, (R U).ncard = U.ncard * m)
    (hstep : ∀ U : Set α, K₀ ≤ U.ncard → ∃ U₀ ⊆ U, U₀.ncard = s ∧
      |((R U₀ ∩ S).ncard : ℝ) - (R U₀).ncard / 2| ≤ c * s)
    (U : Set α) :
    |((R U ∩ S).ncard : ℝ) - (R U).ncard / 2| ≤ c * U.ncard + (K₀ * m : ℕ) / 2 := by
  induction U using (_root_.measure Set.ncard).wf.induction with
  | h U ih =>
    by_cases hU : K₀ ≤ U.ncard
    · obtain ⟨U₀, hU₀_sub, hU₀_card, hblk⟩ := hstep U hU
      have hcard_sdiff : (U \ U₀).ncard + s = U.ncard :=
        hU₀_card ▸ Set.ncard_sdiff_add_ncard_of_subset hU₀_sub
      have hrest := ih (U \ U₀) ((Nat.lt_add_of_pos_right hs1).trans_eq hcard_sdiff)
      rw [hunion hU₀_sub]
      refine (abs_inter_union_sub_half_le (hdisj disjoint_sdiff_self_right) S).trans ?_
      have hlin : c * s + c * (U \ U₀).ncard = c * U.ncard := by
        rw [← hcard_sdiff]
        push_cast
        ring
      linarith
    · have hle : ((R U).ncard : ℝ) ≤ (K₀ * m : ℕ) := by
        rw [hcard]
        exact_mod_cast Nat.mul_le_mul_right m (by omega)
      linarith [abs_inter_sub_half_le (R U) S, mul_nonneg hc (Nat.cast_nonneg (α := ℝ) U.ncard)]

/-- Abstract 2D greedy `s × s` rectangle peeling: if every `s × s` pivot sub-rectangle has bias at
most `b₀`, and sides of size at least `K₀` contain `s`-element pivot subsets, then every rectangle
with both sides of size at least `K` (where `K₀ ≤ b₀ * K`) has bias at most `2 b₀`. Parameterizing
over abstract `s, K₀, K` avoids unfolding `Nat.ceil` or `polyThreshold` during elaboration. -/
private theorem rectangleBias_of_pivot_blocks {n p s K₀ K : ℕ} {b₀ : ℝ}
    (hs1 : 1 ≤ s) (hb₀ : 0 < b₀) (hK₀_le : (K₀ : ℝ) ≤ b₀ * K)
    {S : Set (Fin n → Bool)}
    (hpiv_X : ∀ (X : Set (Fin n)) {A : Set (X → Bool)}, K₀ ≤ A.ncard →
      ∃ (a : Fin s → (X → Bool)) (J₁ : Fin s ↪ {I : Finset X // #I ≤ p}),
        Function.Injective a ∧ (∀ i, a i ∈ A) ∧
        ∀ r : Fin s → ZMod 2,
          (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₁ j).val (a i)) = 0 → r = 0)
    (hpiv_Xc : ∀ (X : Set (Fin n)) {B : Set (↥Xᶜ → Bool)}, K₀ ≤ B.ncard →
      ∃ (b' : Fin s → (↥Xᶜ → Bool)) (J₂ : Fin s ↪ {I : Finset ↥Xᶜ // #I ≤ p}),
        Function.Injective b' ∧ (∀ i, b' i ∈ B) ∧
        ∀ r : Fin s → ZMod 2,
          (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₂ j).val (b' i)) = 0 → r = 0)
    (hblock : ∀ (X : Set (Fin n)) (a : Fin s → (X → Bool))
        (J₁ : Fin s ↪ {I : Finset X // #I ≤ p})
        (b' : Fin s → (↥Xᶜ → Bool)) (J₂ : Fin s ↪ {I : Finset ↥Xᶜ // #I ≤ p}),
      Function.Injective a → Function.Injective b' →
      (∀ r : Fin s → ZMod 2,
        (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₁ j).val (a i)) = 0 → r = 0) →
      (∀ r : Fin s → ZMod 2,
        (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₂ j).val (b' i)) = 0 → r = 0) →
      |((rectangle X (Set.range a) (Set.range b') ∩ S).ncard : ℝ) - (s * s : ℕ) / 2| ≤
        b₀ * (s * s : ℕ)) :
    RectangleBias S K (2 * b₀) := by
  intro X A B hA hB
  have hmain := abs_inter_sub_half_le_of_peeling (R := fun A' => rectangle X A' B) (S := S)
    (s := s) (K₀ := K₀) (m := B.ncard) (c := b₀ * B.ncard + K₀ / 2) hs1 (by positivity)
    (fun h => Set.disjoint_left.mpr fun x hx₁ hx₂ => Set.disjoint_left.mp h hx₁.1 hx₂.1)
    (fun {U₀ U} hsub => Set.ext fun x => by
      simp only [mem_rectangle, Set.mem_union, Set.mem_sdiff]
      have h := @hsub (X.domRestrict x)
      tauto)
    (fun A' => ncard_rectangle X A' B)
    (fun A' hA' => by
      obtain ⟨a, J₁, ha_inj, ha_mem, ha_rows⟩ := hpiv_X X hA'
      have hA₀_card : (Set.range a).ncard = s := by
        rw [Set.ncard_range_of_injective ha_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
      refine ⟨Set.range a, Set.range_subset_iff.mpr ha_mem, hA₀_card, ?_⟩
      have hstrip := abs_inter_sub_half_le_of_peeling (R := fun B' => rectangle X (Set.range a) B')
        (S := S) (s := s) (K₀ := K₀) (m := s) (c := b₀ * s) hs1 (by positivity)
        (fun h => Set.disjoint_left.mpr fun x hx₁ hx₂ => Set.disjoint_left.mp h hx₁.2 hx₂.2)
        (fun {U₀ U} hsub => Set.ext fun x => by
          simp only [mem_rectangle, Set.mem_union, Set.mem_sdiff]
          have h := @hsub (Xᶜ.domRestrict x)
          tauto)
        (fun B' => by rw [ncard_rectangle, hA₀_card, mul_comm])
        (fun B' hB' => by
          obtain ⟨b', J₂, hb_inj, hb_mem, hb_rows⟩ := hpiv_Xc X hB'
          have hB₀_card : (Set.range b').ncard = s := by
            rw [Set.ncard_range_of_injective hb_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
          refine ⟨Set.range b', Set.range_subset_iff.mpr hb_mem, hB₀_card, ?_⟩
          rw [ncard_rectangle, hA₀_card, hB₀_card]
          simpa only [Nat.cast_mul, mul_assoc] using
            hblock X a J₁ b' J₂ ha_inj hb_inj ha_rows hb_rows)
        B
      exact hstrip.trans_eq (by push_cast; ring))
    A
  have hK₀A : (K₀ : ℝ) ≤ b₀ * A.ncard := hK₀_le.trans (by gcongr)
  have hK₀B : (K₀ : ℝ) ≤ b₀ * B.ncard := hK₀_le.trans (by gcongr)
  rw [ncard_rectangle] at hmain ⊢
  cast_nlinarith

open scoped Classical in
private theorem rectangleBias_of_evalPoly_blocks {n p s K : ℕ} (hp : 1 ≤ p)
    (hs1 : 1 ≤ s) {b₀ : ℝ} (hb₀ : 0 < b₀) (hK₀_le : (polyThreshold p s : ℝ) ≤ b₀ * K)
    (c : PolyIdx n (2 * p) → ZMod 2)
    (hblock : ∀ (X : Set (Fin n)) (a : Fin s → (X → Bool))
        (J₁ : Fin s ↪ {I : Finset X // #I ≤ p})
        (b' : Fin s → (↥Xᶜ → Bool)) (J₂ : Fin s ↪ {I : Finset ↥Xᶜ // #I ≤ p}),
      (∀ r : Fin s → ZMod 2,
        (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₁ j).val (a i)) = 0 → r = 0) →
      (∀ r : Fin s → ZMod 2,
        (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₂ j).val (b' i)) = 0 → r = 0) →
      |(#{q : Fin s × Fin s | evalPoly c
        ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a q.1, b' q.2)) = 1} : ℝ) -
        (s * s : ℕ) / 2| ≤ b₀ * (s * s : ℕ)) :
    RectangleBias {x | evalPoly c x = 1} K (2 * b₀) := by
  refine rectangleBias_of_pivot_blocks hs1 hb₀ hK₀_le
    (fun X _ hA => exists_pivots_of_polyThreshold hp hA)
    (fun X _ hB => exists_pivots_of_polyThreshold hp hB) ?_
  intro X a J₁ b' J₂ ha_inj hb_inj ha_rows hb_rows
  let eCut := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let zMap (q : Fin s × Fin s) : Fin n → Bool := eCut.symm (a q.1, b' q.2)
  have hz_inj : Function.Injective zMap := fun q₁ q₂ h => by
    have hp := eCut.symm.injective h
    exact Prod.ext (ha_inj (Prod.mk.inj hp).1) (hb_inj (Prod.mk.inj hp).2)
  have hrect_eq : rectangle X (Set.range a) (Set.range b') ∩ {x | evalPoly c x = 1} =
      zMap '' (↑({q : Fin s × Fin s | evalPoly c (zMap q) = 1} : Finset _) : Set _) := by
    ext x
    simp only [Set.mem_inter_iff, mem_rectangle, Set.mem_range, Set.mem_ofPred_eq,
      Set.mem_image, coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨i, hi⟩, ⟨k, hk⟩⟩, hx1⟩
      have hzx : zMap (i, k) = x := by
        apply eCut.injective
        rw [show eCut (zMap (i, k)) = (a i, b' k) from eCut.apply_symm_apply _]
        exact Prod.ext hi hk
      exact ⟨(i, k), hzx.symm ▸ hx1, hzx⟩
    · rintro ⟨⟨i, k⟩, h1, rfl⟩
      refine ⟨⟨⟨i, ?_⟩, ⟨k, ?_⟩⟩, h1⟩
      · change a i = (eCut (zMap (i, k))).1; simp only [zMap, Equiv.apply_symm_apply]
      · change b' k = (eCut (zMap (i, k))).2; simp only [zMap, Equiv.apply_symm_apply]
  rw [hrect_eq, Set.ncard_image_of_injective _ hz_inj, Set.ncard_coe_finset]
  exact hblock X a J₁ b' J₂ ha_rows hb_rows

/-- **Quantitative `RectangleBias` for low-degree polynomials.** For every `p ≥ 1`, `n : ℕ`, and
`b > 0`, let `s = ⌈(n + 2) / (b ^ 2 / 2)⌉₊ + 2` and
`K = ⌈polyThreshold p s / (b / 2)⌉₊ + 1`. Then some polynomial
`f ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p)` satisfies `RectangleBias {x | f x = 1} K b`. -/
theorem exists_lowDegree_rectangleBias {p : ℕ} (hp : 1 ≤ p) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    let s := ⌈((n : ℝ) + 2) / (b ^ 2 / 2)⌉₊ + 2
    let K := ⌈(polyThreshold p s : ℝ) / (b / 2)⌉₊ + 1
    ∃ f ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p),
      RectangleBias {x | f x = 1} K b := by
  classical
  intro s K
  rcases le_or_gt (1 / 2) b with hb_half | hb_half
  · refine ⟨0, Submodule.zero_mem _, fun X A B hA hB => ?_⟩
    exact (rectangleBias_one_half _ K X A B hA hB).trans
      (mul_le_mul_of_nonneg_right hb_half (Nat.cast_nonneg _))
  set b₀ := b / 2
  have hb₀ : 0 < b₀ := by positivity
  have hs1 : 1 ≤ s := by simp only [s]; omega
  have hsb₀ : ((n : ℝ) + 2) ≤ 2 * b₀ ^ 2 * s := by
    rw [show 2 * b₀ ^ 2 = b ^ 2 / 2 by simp only [b₀]; ring, mul_comm,
      ← div_le_iff₀ (by positivity)]
    dsimp only [s]
    cast_linarith [Nat.le_ceil (((n : ℝ) + 2) / (b ^ 2 / 2))]
  have hs_gt_n : n + 2 ≤ s := by
    have hceil : (n : ℝ) + 2 ≤ (⌈((n : ℝ) + 2) / (b ^ 2 / 2)⌉₊ : ℝ) :=
      (le_div_self (by positivity) (by positivity) (by nlinarith)).trans (Nat.le_ceil _)
    exact_mod_cast (by dsimp only [s]; cast_linarith : ((n + 2 : ℕ) : ℝ) ≤ s)
  set M := Fintype.card (PolyIdx n (2 * p))
  let isBiased (T : Fin s × Fin s → ZMod 2) : Prop :=
    b₀ * (s * s : ℕ) < |(#{q : Fin s × Fin s | T q = 1} : ℝ) - (s * s : ℕ) / 2|
  have hcard_biased : (#{T : Fin s × Fin s → ZMod 2 | isBiased T} : ℝ) ≤
      2 * 2 ^ (s * s) * exp (-(2 * b₀ ^ 2 * (s * s : ℕ))) := by
    let eTab : (Fin s × Fin s → ZMod 2) ≃ (Fin s × Fin s → Bool) :=
      Equiv.arrowCongr (Equiv.refl _) BitString.bitEquiv.toEquiv
    have hbij : #{T : Fin s × Fin s → ZMod 2 | isBiased T} ≤
        #{g : Fin s × Fin s → Bool |
          b₀ * #(Finset.univ : Finset (Fin s × Fin s)) ≤
            |(#{q ∈ (Finset.univ : Finset (Fin s × Fin s)) | g q = true} : ℝ) -
              #(Finset.univ : Finset (Fin s × Fin s)) / 2|} := by
      rw [← Finset.card_map eTab.toEmbedding]
      refine Finset.card_le_card fun g hg => ?_
      obtain ⟨T, hT, rfl⟩ := Finset.mem_map.mp hg
      refine mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Equiv.coe_toEmbedding]
      have hcnt : #{q : Fin s × Fin s | eTab T q = true} = #{q : Fin s × Fin s | T q = 1} :=
        congrArg Finset.card (Finset.ext fun q => by simp [eTab, BitString.bitEquiv])
      exact hcnt ▸ (mem_filter.mp hT).2.le
    calc (#{T : Fin s × Fin s → ZMod 2 | isBiased T} : ℝ)
        ≤ _ := Nat.cast_le.mpr hbij
      _ ≤ 2 * 2 ^ Fintype.card (Fin s × Fin s) *
            exp (-(2 * (b₀ * #(Finset.univ : Finset (Fin s × Fin s))) ^ 2 /
              #(Finset.univ : Finset (Fin s × Fin s)))) :=
          BitString.card_filter_le_abs_card_filter_sub_half_le Finset.univ
            ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩ (by positivity)
      _ = 2 * 2 ^ (s * s) * exp (-(2 * b₀ ^ 2 * (s * s : ℕ))) := by
          simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
          have : ((s * s : ℕ) : ℝ) ≠ 0 := by positivity
          congr 2
          push_cast
          field_simp
  obtain ⟨bad, hbad_card, hbad_mem⟩ := exists_pivotGrid_bad (n := n) (p := p) isBiased
  have hbad_lt : (#bad : ℝ) < 2 ^ M := by
    have hcast : (#bad : ℝ) * 2 ^ (s * s) ≤
        2 ^ (n + n * s) * (2 ^ M * #{T : Fin s × Fin s → ZMod 2 | isBiased T}) := by
      exact_mod_cast hbad_card
    calc (#bad : ℝ)
        ≤ (2 : ℝ) ^ (n + n * s + 1) * exp (-(2 * b₀ ^ 2 * (s * s : ℕ))) * 2 ^ M := by
          rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 ^ (s * s))]
          refine hcast.trans ((show _ ≤ 2 ^ (n + n * s) *
            (2 ^ M * (2 * 2 ^ (s * s) * exp (-(2 * b₀ ^ 2 * (s * s : ℕ))))) by gcongr).trans_eq ?_)
          rw [pow_succ]
          ring
      _ < 2 ^ M := by
          refine mul_lt_of_lt_one_left (by positivity) ?_
          refine (mul_le_mul_of_nonneg_right (Real.two_pow_le_exp _) (exp_pos _).le).trans_lt ?_
          rw [← exp_add, exp_lt_one_iff]
          have hmul_s : ((n : ℝ) + 2) * s ≤ 2 * b₀ ^ 2 * (s * s : ℕ) := by
            have := mul_le_mul_of_nonneg_right hsb₀ (Nat.cast_nonneg (α := ℝ) s)
            cast_nlinarith
          cast_nlinarith
  obtain ⟨c, -, hc_good⟩ := exists_mem_notMem_of_card_lt_card
    (show #bad < #(Finset.univ : Finset (PolyIdx n (2 * p) → ZMod 2)) by
      rw [card_univ, Fintype.card_fun, ZMod.card]
      exact_mod_cast hbad_lt)
  have hK₀_le : (polyThreshold p s : ℝ) ≤ b₀ * K := by
    rw [mul_comm, ← div_le_iff₀ hb₀]
    dsimp only [K, b₀]
    cast_linarith [Nat.le_ceil ((polyThreshold p s : ℝ) / (b / 2))]
  refine ⟨evalPoly c, evalPoly_mem_lowDegree c, ?_⟩
  rw [show b = 2 * b₀ by simp only [b₀]; ring]
  exact rectangleBias_of_evalPoly_blocks hp hs1 hb₀ hK₀_le c fun X a J₁ b' J₂ ha hb =>
    le_of_not_gt fun hb' => hc_good (hbad_mem c X a J₁ b' J₂ ha hb hb')

/-! ### Short seeds for the coefficient vector -/

private def polyRow {n D : ℕ} (x : Fin n → Bool) : PolyIdx n D → Bool :=
  fun I => BitString.bitEquiv (BitString.monomial (ZMod 2) I.val x)

private theorem polyRow_dot {n D : ℕ} (x : Fin n → Bool) (v : PolyIdx n D → Bool) :
    polyRow x ⬝ᵥ v = BitString.bitEquiv (evalPoly (fun I => BitString.bitEquiv.symm (v I)) x) := by
  rw [dotProduct, evalPoly, map_sum]
  refine sum_congr rfl fun I _ => ?_
  simp only [map_mul, RingEquiv.apply_symm_apply, polyRow, mul_comm]

private theorem surjective_polyRow_grid {n p s : ℕ} (X : Set (Fin n)) [DecidablePred (· ∈ X)]
    (a : Fin s → (X → Bool)) (J₁ : Fin s ↪ {I : Finset X // #I ≤ p})
    (b : Fin s → (↥Xᶜ → Bool)) (J₂ : Fin s ↪ {I : Finset ↥Xᶜ // #I ≤ p})
    (ha_rows : ∀ r : Fin s → ZMod 2,
      (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₁ j).val (a i)) = 0 → r = 0)
    (hb_rows : ∀ r : Fin s → ZMod 2,
      (fun j => ∑ i, r i * BitString.monomial (ZMod 2) (J₂ j).val (b i)) = 0 → r = 0) :
    Function.Surjective fun (v : PolyIdx n (2 * p) → Bool) (q : Fin s × Fin s) =>
      polyRow ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a q.1, b q.2)) ⬝ᵥ v := by
  classical
  intro t
  let z (q : Fin s × Fin s) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a q.1, b q.2)
  let y (q : Fin s × Fin s) := BitString.bitEquiv.symm (t q)
  have hpos : 0 < #{d : PolyIdx n (2 * p) → ZMod 2 | (fun q => evalPoly d (z q)) = y} :=
    Nat.pos_of_mul_pos_right (b := 2 ^ (s * s))
      (card_filter_evalPoly_mul_two_pow X a J₁ b J₂ ha_rows hb_rows (· = y) ▸
        Nat.mul_pos (by positivity) (card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩))
  obtain ⟨d, hd⟩ := card_pos.mp hpos
  refine ⟨fun I => BitString.bitEquiv (d I), funext fun q => ?_⟩
  dsimp only
  rw [polyRow_dot]
  simp only [RingEquiv.symm_apply_apply]
  exact (congrArg BitString.bitEquiv (congrFun (mem_filter.mp hd).2 q)).trans
    (BitString.bitEquiv.apply_symm_apply _)

private theorem seedMoment_budget {n s : ℕ} {b δ : ℝ} (hs : 1 ≤ s) (hb : 0 < b)
    (hsize : 8 * ((n : ℝ) + 1) ≤ b ^ 2 * s)
    (hδ : δ ≤ (b / 2) ^ (2 * ((n + 1) * s))) :
    let k := (n + 1) * s
    let M : ℝ := ↑(s * s)
    (2 : ℝ) ^ (n + n * s) * ((2 * (k : ℝ) * M) ^ k + δ * M ^ (2 * k)) <
      (b * M) ^ (2 * k) := by
  intro k M
  let R := b / 2 * M
  have hM : 0 < M := by dsimp only [M]; positivity
  have hfirst : (2 * (k : ℝ) * M) ^ k ≤ R ^ (2 * k) := by
    rw [pow_mul R 2 k]
    gcongr
    have h := mul_le_mul_of_nonneg_right hsize (show (0 : ℝ) ≤ (s : ℝ) ^ 3 by positivity)
    dsimp only [k, R, M]
    cast_linarith only [h]
  have hsecond : δ * M ^ (2 * k) ≤ R ^ (2 * k) := by
    dsimp only [R]
    rw [mul_pow]
    gcongr
  have hpow : n + n * s + 1 < 2 * k := by dsimp only [k]; nlinarith
  have hR : 0 < R := by dsimp only [R, M]; positivity
  calc
    _ ≤ (2 : ℝ) ^ (n + n * s) * (R ^ (2 * k) + R ^ (2 * k)) := by gcongr
    _ = (2 : ℝ) ^ (n + n * s + 1) * R ^ (2 * k) := by rw [pow_succ]; ring
    _ < (2 : ℝ) ^ (2 * k) * R ^ (2 * k) := by gcongr; norm_num
    _ = _ := by rw [← mul_pow, show 2 * R = b * M by dsimp only [R]; ring]

/-- **Low-degree `RectangleBias` from any small-bias coefficient distribution.**
If `X` is a `δ`-biased distribution on the degree-`≤ 2 p` monomial coefficients in `n` bits and the
parameters `(s, K, b, δ)` satisfy `polyThreshold p s ≤ (b / 2) * K`, `8 (n + 1) ≤ b ^ 2 * s`, and
`δ ≤ (b / 2) ^ (2 (n + 1) s)`, then some coefficient vector `v ∈ X.support` defines a degree-`≤ 2 p`
polynomial `f` over `ZMod 2` with `RectangleBias {x | f x = 1} K b`. This is a nonuniform existence
statement within `X.support`, without a seed-search algorithm. -/
theorem exists_lowDegree_rectangleBias_of_smallBias {n p s K : ℕ} (hp : 1 ≤ p)
    {X : PMF ({I : Finset (Fin n) // #I ≤ 2 * p} → Bool)} {δ b : ℝ}
    (hX : BitString.IsSmallBias δ X)
    (hK : (polyThreshold p s : ℝ) ≤ b / 2 * K)
    (hsize : 8 * ((n : ℝ) + 1) ≤ b ^ 2 * s)
    (hbias : δ ≤ (b / 2) ^ (2 * ((n + 1) * s))) :
    ∃ v ∈ X.support, ∃ f ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p),
      (∀ x, f x = ∑ I : {I : Finset (Fin n) // #I ≤ 2 * p},
        BitString.bitEquiv.symm (v I) * BitString.monomial (ZMod 2) I.val x) ∧
      RectangleBias {x | f x = 1} K b := by
  classical
  have hδ : 0 ≤ δ :=
    (abs_nonneg _).trans (hX {⟨∅, Nat.zero_le _⟩} (singleton_nonempty _))
  have hs : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    simp only [Nat.cast_zero, mul_zero] at hsize
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : 0 < b := lt_of_not_ge fun hb0 => by
    have hpt : (1 : ℝ) ≤ polyThreshold p s := by
      rw [polyThreshold]
      exact_mod_cast hs.trans (Nat.le_add_right _ _)
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  let k := (n + 1) * s
  let U := Set (Fin n) × (Fin s → Fin n → Bool)
  let row (u : U) (q : Fin s × Fin s) : PolyIdx n (2 * p) → Bool :=
    polyRow ((Equiv.piEquivPiSubtypeProd (· ∈ u.1) fun _ => Bool).symm
      (u.1.domRestrict (u.2 q.1), u.1ᶜ.domRestrict (u.2 q.2)))
  let J := {u : U // Function.Surjective fun v => fun q => row u q ⬝ᵥ v}
  have hc : (Fintype.card J : ℝ) ≤ 2 ^ (n + n * s) := by
    exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by
      simp only [U, Fintype.card_prod, Fintype.card_set, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← pow_mul, ← pow_add])
  obtain ⟨v, hv, hv_good⟩ := hX.exists_mem_support_forall_abs_sum_signVal_lt hδ
    (fun j : J => row j.val) k
    (fun j T hT _ => BitString.sum_ne_zero_of_surjective_dotProduct (row j.val) j.property T hT)
    (a := b * (s * s : ℕ)) (by positivity) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_lt
        (seedMoment_budget hs hb hsize hbias))
  let c (I : PolyIdx n (2 * p)) := BitString.bitEquiv.symm (v I)
  refine ⟨v, hv, evalPoly c, evalPoly_mem_lowDegree c, fun _ => rfl, ?_⟩
  rw [show b = 2 * (b / 2) by ring]
  refine rectangleBias_of_evalPoly_blocks hp hs (by positivity) hK c ?_
  intro X' a J₁ a' J₂ ha ha'
  let E := Equiv.piEquivPiSubtypeProd (· ∈ X') fun _ => Bool
  let w (i : Fin s) := E.symm (a i, a' i)
  let z (q : Fin s × Fin s) := E.symm (a q.1, a' q.2)
  have he (q : Fin s × Fin s) : row (X', w) q = polyRow (z q) := by
    simp only [row, show X'.domRestrict (w q.1) = a q.1 from
        congrArg Prod.fst (E.apply_symm_apply _),
      show X'ᶜ.domRestrict (w q.2) = a' q.2 from
        congrArg Prod.snd (E.apply_symm_apply _), z, E]
  have hm := hv_good ⟨(X', w), by
    simp only [he]
    exact surjective_polyRow_grid X' a J₁ a' J₂ ha ha'⟩
  simp only [he, polyRow_dot, BitString.sum_signVal_eq_card_sub_two_mul_weight,
    Fintype.card_prod, Fintype.card_fin] at hm
  have hw : BitString.weight (fun q => BitString.bitEquiv (evalPoly c (z q))) =
      #{q | evalPoly c (z q) = 1} :=
    congrArg Finset.card (Finset.ext fun q => by simp [BitString.bitEquiv])
  rw [hw, abs_lt] at hm
  exact abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩

/-- **Short powering seeds for low-degree `RectangleBias` at dyadic bias.**
For degree `2 p` (`p ≥ 1`), dyadic bias `b = 2 ^ (-r)`, pivot rank `s = 8 (n + 1) 4 ^ r`, any
enumeration `e` of the `N` degree-`≤ 2 p` monomials, and any finite field `F` with additive bit
encoding `bits : F ≃+ BitString m` of dimension
`m ≥ ⌈log₂ N⌉ + 2 (r + 1) (n + 1) s = ⌈log₂ N⌉ + 16 (r + 1) (n + 1) ^ 2 * 4 ^ r`,
the AGHP powering generator `BitString.powering bits N` (`2 m` seed bits) admits a seed
`seed : F × F` whose degree-`≤ 2 p` polynomial has `RectangleBias` at most `2 ^ (-r)` above
threshold `2 ^ (r + 1) * polyThreshold p s`.

For quartics (`p = 2`) at constant dyadic bias `2 ^ (-r)`, the seed length `2 m = O(n ^ 2)` is
strictly smaller than the `N = Θ(n ^ 4)` polynomial coefficients while the rectangle threshold
remains `exp(O(√n)) ≪ 2 ^ (n / 2)`. Existence of a field `F` with `bits : F ≃+ BitString m` for
every `m ≠ 0` follows from `exists_field_card_eq_two_pow` and `nonempty_addEquiv_bitString`. This
is a nonuniform existence statement without a seed-search algorithm. -/
theorem exists_lowDegree_rectangleBias_powering {n p N m : ℕ} (hp : 1 ≤ p)
    (e : {I : Finset (Fin n) // #I ≤ 2 * p} ≃ Fin N) (r : ℕ)
    {F : Type*} [Field F] (bits : F ≃+ BitString m)
    (hm : Nat.clog 2 N + (r + 1) * (2 * ((n + 1) * (8 * (n + 1) * (2 ^ r) ^ 2))) ≤ m) :
    let b := ((2 : ℝ) ^ r)⁻¹
    let s := 8 * (n + 1) * (2 ^ r) ^ 2
    ∃ seed : F × F, ∃ f ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p),
      (∀ x, f x = ∑ I : {I : Finset (Fin n) // #I ≤ 2 * p},
        BitString.bitEquiv.symm (BitString.powering bits N seed (e I)) *
          BitString.monomial (ZMod 2) I.val x) ∧
      RectangleBias {x | f x = 1} (2 ^ (r + 1) * polyThreshold p s) b := by
  intro b s
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  have hcard : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_congr bits.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : BitString.IsSmallBias (((N - 1 : ℕ) : ℝ) / 2 ^ m)
      ((Probability.PMF.uniformOfFintype (F × F)).map (BitString.powering bits N)) := by
    simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using
      BitString.isSmallBias_powering bits (n := N)
  have hXe : BitString.IsSmallBias (((N - 1 : ℕ) : ℝ) / 2 ^ m)
      (((Probability.PMF.uniformOfFintype (F × F)).map (BitString.powering bits N)).map
        fun v I => v (e I)) := fun S hS => by
    have hbias : BitString.bias (((Probability.PMF.uniformOfFintype (F × F)).map
        (BitString.powering bits N)).map fun v I => v (e I)) S =
        BitString.bias ((Probability.PMF.uniformOfFintype (F × F)).map (BitString.powering bits N))
          (S.map e.toEmbedding) := by
      rw [BitString.bias_map, BitString.bias]
      exact sum_congr rfl fun v _ => congrArg _ (by simp [BitString.chi, prod_map])
    rw [hbias]
    exact hpow _ hS.map
  have hdelta : (((N - 1 : ℕ) : ℝ) / 2 ^ m) ≤ (b / 2) ^ (2 * ((n + 1) * s)) := by
    have hc : ((N - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 N := by
      exact_mod_cast (Nat.sub_le N 1).trans (Nat.le_pow_clog one_lt_two N)
    rw [show b / 2 = ((2 : ℝ) ^ (r + 1))⁻¹ by simp only [b, pow_succ, mul_inv, div_eq_mul_inv],
      inv_pow, ← pow_mul, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [← pow_add]
    exact_mod_cast Nat.pow_le_pow_right two_pos hm
  obtain ⟨v, hv, f, hf_deg, hf_eq, hrb⟩ :=
    exists_lowDegree_rectangleBias_of_smallBias hp hXe (s := s)
      (K := 2 ^ (r + 1) * polyThreshold p s)
      (by dsimp only [b]; push_cast; rw [pow_succ]; field_simp; rfl)
      (by dsimp only [b, s]; push_cast; exact le_of_eq (by field_simp))
      hdelta
  rw [PMF.map_comp, PMF.mem_support_map_iff] at hv
  obtain ⟨seed, -, rfl⟩ := hv
  exact ⟨seed, f, hf_deg, hf_eq, hrb⟩

-- Non-vacuity regime witness for `exists_lowDegree_rectangleBias_powering` at `n = 2048, p = 2,
-- r = 2`: bias `1 / 4 < 1 / 2`, seed length `2 * m < N` (shorter than the quartic coefficients),
-- and threshold `2 ^ 3 * polyThreshold 2 s < 2 ^ (2048 / 2)` (fits inside balanced cuts).
private example :
    let n := 2048
    let r := 2
    let N := Fintype.card {I : Finset (Fin n) // #I ≤ 4}
    let s := 8 * (n + 1) * (2 ^ r) ^ 2
    let m := Nat.clog 2 N + (r + 1) * (2 * ((n + 1) * s))
    ((2 : ℝ) ^ r)⁻¹ < 1 / 2 ∧
    2 * m < N ∧
    2 ^ (r + 1) * polyThreshold 2 s < 2 ^ (n / 2) := by
  intro n r N s m
  have hN_lo : Nat.choose 2048 4 ≤ N :=
    calc Nat.choose 2048 4 = #(powersetCard 4 (univ : Finset (Fin n))) := by simp [n]
      _ ≤ N := (card_le_card fun I hI => mem_filter.mpr
          ⟨mem_univ _, (mem_powersetCard.mp hI).2.le⟩).trans_eq (Fintype.card_subtype _).symm
  have hN_hi : N ≤ 2 ^ 47 := by
    calc N = #{I : Finset (Fin n) | #I ≤ 4} := Fintype.card_subtype _
      _ ≤ (Fintype.card (Fin n) + 1) ^ 4 := BitString.card_filter_card_le_le_pow 4
      _ ≤ 2 ^ 47 := by norm_num [n]
  have hclog : Nat.clog 2 N ≤ 47 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hN_hi
  have hchoose : 730000000000 ≤ Nat.choose 2048 4 := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose 2048 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hdesc
    omega
  have hceil : ⌈((Nat.factorial 2 * s : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ))⌉₊ ≤ 725 := by
    rw [Nat.ceil_le]
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((Nat.factorial 2 * s : ℕ) : ℝ) = 524544 from
        by exact_mod_cast (by decide : Nat.factorial 2 * s = 524544)]
    norm_num
  refine ⟨by norm_num [r], by dsimp only [m, s, n, r] at *; omega, ?_⟩
  have hs_le : s ≤ 2 ^ 19 := by norm_num [s, n, r]
  have hpt : polyThreshold 2 s ≤
      2 ^ 19 + 2 ^ 19 * 2 ^ ⌈((Nat.factorial 2 * s : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ))⌉₊ := by
    rw [polyThreshold, show s ^ (2 - 1) = s from pow_one s]
    gcongr
  have hbound (d : ℕ) (hd : d ≤ 725) : 2 ^ (r + 1) * (2 ^ 19 + 2 ^ 19 * 2 ^ d) < 2 ^ (n / 2) := by
    calc 2 ^ (r + 1) * (2 ^ 19 + 2 ^ 19 * 2 ^ d)
        ≤ 2 ^ 3 * (2 ^ 19 * 2 ^ d + 2 ^ 19 * 2 ^ d) := by
          gcongr
          exact Nat.le_mul_of_pos_right _ (by positivity)
      _ = 2 ^ (23 + d) := by
          rw [← two_mul, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add, ← pow_add]
      _ < 2 ^ (n / 2) := Nat.pow_lt_pow_right one_lt_two (by omega)
  exact (Nat.mul_le_mul_left _ hpt).trans_lt (hbound _ hceil)

/-! ### Asymptotics of `polyThreshold` and `4.57597 n` circuit lower bounds -/

private theorem log_polyThreshold_le {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    Real.log (polyThreshold p k) ≤
      ((p : ℝ) ^ 2 + (p.factorial : ℝ) ^ (1 / (p : ℝ)) * Real.log 2) *
        (k : ℝ) ^ (1 / (p : ℝ)) + 3 * Real.log 2 := by
  let d := ⌈((p.factorial * k : ℕ) : ℝ) ^ (1 / (p : ℝ))⌉₊
  have hpt_le : polyThreshold p k ≤ 2 * k ^ p * 2 ^ d := by
    have h1 : k ≤ k ^ p * 2 ^ d :=
      (Nat.le_self_pow (by omega) k).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have h2 : k ^ (p - 1) * 2 ^ d ≤ k ^ p * 2 ^ d := by gcongr; omega
    have h3 : 2 * k ^ p * 2 ^ d = k ^ p * 2 ^ d + k ^ p * 2 ^ d := by ring
    change k + k ^ (p - 1) * 2 ^ d ≤ _
    omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog_le : Real.log (polyThreshold p k) ≤
      Real.log 2 + p * Real.log k + d * Real.log 2 := by
    have hpt_posR : (0 : ℝ) < polyThreshold p k := by
      rw [polyThreshold]
      exact_mod_cast (by omega : 0 < k + k ^ (p - 1) * 2 ^ d)
    have hpt_leR : (polyThreshold p k : ℝ) ≤ 2 * (k : ℝ) ^ p * (2 : ℝ) ^ d := by
      exact_mod_cast hpt_le
    real_log [hpt_leR]
  have hlog_k : Real.log k ≤ (p : ℝ) * (k : ℝ) ^ (1 / (p : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / (p : ℝ)))
    rw [Real.log_rpow hk_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ hp_pos] at h
    linarith
  have hd_le : (d : ℝ) ≤ (p.factorial : ℝ) ^ (1 / (p : ℝ)) * (k : ℝ) ^ (1 / (p : ℝ)) + 1 := by
    have hlt := (Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ ((p.factorial * k : ℕ) : ℝ) ^ (1 / (p : ℝ)))).le
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hlt
    dsimp only [d]
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith [mul_le_mul_of_nonneg_left hlog_k hp_pos.le,
    mul_le_mul_of_nonneg_right hd_le hlog2_pos.le]

private theorem isLittleO_natCast_rpow_id {θ : ℝ} (hθ : θ < 1) :
    (fun n : ℕ => (n : ℝ) ^ θ) =o[atTop] fun n : ℕ => (n : ℝ) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (by positivity)
  · have hlim : Tendsto (fun x : ℝ => x ^ (θ - 1)) atTop (nhds 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)
    refine (hlim.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [Real.rpow_sub hn_pos, Real.rpow_one]

private theorem isLittleO_log_polyThreshold {p : ℕ} (hp : 2 ≤ p) {s : ℕ → ℕ}
    (hs1 : ∀ᶠ n in atTop, 1 ≤ s n) {α : ℝ} (hαp : α < p)
    (hsO : (fun n : ℕ => (s n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ α) :
    (fun n : ℕ => Real.log (polyThreshold p (s n))) =o[atTop] fun n : ℕ => (n : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  set C := (p : ℝ) ^ 2 + (p.factorial : ℝ) ^ (1 / (p : ℝ)) * Real.log 2
  have hsrpow : (fun n : ℕ => (s n : ℝ) ^ (1 / (p : ℝ))) =o[atTop] fun n : ℕ => (n : ℝ) := by
    have hO : (fun n : ℕ => (s n : ℝ) ^ (1 / (p : ℝ))) =O[atTop]
        fun n : ℕ => ((n : ℝ) ^ α) ^ (1 / (p : ℝ)) :=
      hsO.rpow (by positivity) (Filter.Eventually.of_forall fun n => by positivity)
    have heq : (fun n : ℕ => ((n : ℝ) ^ α) ^ (1 / (p : ℝ))) =ᶠ[atTop]
        fun n : ℕ => (n : ℝ) ^ (α / p) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div]
    exact (hO.trans_eventuallyEq heq).trans_isLittleO
      (isLittleO_natCast_rpow_id ((div_lt_one hp_pos).mpr hαp))
  have hdom : (fun n : ℕ => C * (s n : ℝ) ^ (1 / (p : ℝ)) + 3 * Real.log 2) =o[atTop]
      fun n : ℕ => (n : ℝ) :=
    (hsrpow.const_mul_left C).add (isLittleO_const_id_atTop (3 * Real.log 2)).natCast_atTop
  exact IsLittleO.of_eventually_le hdom
    (hs1.mono fun n hn => Real.log_nonneg (by
      rw [polyThreshold]; exact_mod_cast hn.trans (Nat.le_add_right _ _)))
    (hs1.mono fun n hn => log_polyThreshold_le hp1 hn)

/-- **Low-degree polynomial families satisfy `DenseRectangleFree`.** For every `p ≥ 2`, there is a
family of degree-`≤ 2 p` polynomials `f n ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p)` over
`ZMod 2` such that `S n = {x | f n x = 1}` satisfies
`DenseRectangleFree S (polyThreshold p (· + 2))` and `2 ^ (n - 1) ≤ (S n).ncard`. -/
theorem exists_lowDegree_denseRectangleFree_family {p : ℕ} (hp : 2 ≤ p) :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p)) ∧
      DenseRectangleFree (fun n => {x | f n x = 1}) (fun n => polyThreshold p (n + 2)) ∧
      ∀ n, 2 ^ (n - 1) ≤ {x | f n x = 1}.ncard := by
  choose f hf_deg hfree hdense using fun n =>
    exists_lowDegree_rectangleFree (by omega : 1 ≤ p) n
  refine ⟨f, hf_deg, ⟨Filter.Eventually.of_forall fun n => hfree n 1, ?_,
    isLittleO_deficit_of_two_pow_le_ncard hdense⟩, hdense⟩
  refine isLittleO_log_polyThreshold hp (Filter.Eventually.of_forall fun n => by omega)
    (by cast_linarith : (1 : ℝ) < p) ?_
  refine IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  cast_linarith

/-- **Quartic polynomial families (`deg ≤ 4`) satisfy `DenseRectangleFree`.** -/
theorem exists_quartic_denseRectangleFree_family :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      DenseRectangleFree (fun n => {x | f n x = 1}) (fun n => polyThreshold 2 (n + 2)) ∧
      ∀ n, 2 ^ (n - 1) ≤ {x | f n x = 1}.ncard := by
  simpa using exists_lowDegree_denseRectangleFree_family (p := 2) le_rfl

universe v in
/-- **Worst-case `4.57597 n` circuit lower bound for quartic (`deg ≤ 4`) polynomials.** There is a
family of quartic polynomials `f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4` (`O(n ^ 4)` bits of
description) such that for every `ε > 0` and all large `n`, every fan-in-two circuit deciding
`{x | f n x = 1}` over any basis has more than `(1 + 2π / (3 arccos (5 / 6)) - ε) n` inner gates
(in particular more than `(457597 / 100000 - ε) n` inner gates). -/
theorem exists_quartic_switched_lt_innerSize :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop,
        ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
          (c : Circuit σ n 1), c.FanInAtMost 2 → c.Decides I Acc {x | f n x = 1} →
            (1 + 2 * π / (3 * arccos (5 / 6)) - ε) * n < c.innerSize := by
  obtain ⟨f, hf_deg, hSK, -⟩ := exists_quartic_denseRectangleFree_family
  exact ⟨f, hf_deg, fun hε => eventually_switched_sub_mul_lt_innerSize.{0, v} hSK hε⟩

universe v in
/-- **Nondeterministic `4.57597 n` circuit lower bound for quartic (`deg ≤ 4`) polynomials.** The
quartic family of `exists_quartic_denseRectangleFree_family` also requires more than
`(1 + 2π / (3 arccos (5 / 6)) - ε) n` inner gates for every nondeterministic fan-in-two circuit
with *any* number `k` of witness inputs. -/
theorem exists_quartic_switched_lt_innerSize_nondeterministic :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop,
        ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
          (c : Circuit σ (n + k) 1),
          c.FanInAtMost 2 → c.NondeterministicDecides I Acc {x | f n x = 1} →
            (1 + 2 * π / (3 * arccos (5 / 6)) - ε) * n < c.innerSize := by
  obtain ⟨f, hf_deg, hSK, -⟩ := exists_quartic_denseRectangleFree_family
  exact ⟨f, hf_deg, fun hε =>
    eventually_switched_sub_mul_lt_innerSize_of_nondeterministicDecides.{0, v} hSK hε⟩

/-- **Low-degree polynomial families with polynomially decaying `RectangleBias` and
`log K = o(n)`.** For every `p ≥ 2` and `0 < β < (p - 1) / 2`, there exist a family of
degree-`≤ 2 p` polynomials `f n ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p)` and thresholds
`K : ℕ → ℕ` with `Real.log (K n) = o(n)` such that `{x | f n x = 1}` has `RectangleBias` at most
`(n + 1) ^ (-β)` above `K n` for every `n`. -/
theorem exists_lowDegree_rectangleBias_family {p : ℕ} (hp : 2 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    (hβp : β < ((p : ℝ) - 1) / 2) :
    ∃ (f : ∀ n, (Fin n → Bool) → ZMod 2) (K : ℕ → ℕ),
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) (2 * p)) ∧
      (∀ n, RectangleBias {x | f n x = 1} (K n) (((n : ℝ) + 1) ^ (-β))) ∧
      (fun n : ℕ => Real.log (K n)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  let b (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-β)
  have hb_pos (n : ℕ) : 0 < b n := Real.rpow_pos_of_pos (by positivity) _
  let s (n : ℕ) : ℕ := ⌈((n : ℝ) + 2) / (b n ^ 2 / 2)⌉₊ + 2
  let K (n : ℕ) : ℕ := ⌈(polyThreshold p (s n) : ℝ) / (b n / 2)⌉₊ + 1
  choose f hf_deg hbias using fun n =>
    exists_lowDegree_rectangleBias (by omega : 1 ≤ p) n (hb_pos n)
  refine ⟨f, K, hf_deg, hbias, ?_⟩
  have hsO : (fun n : ℕ => (s n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 + 2 * β) := by
    refine IsBigO.of_bound ((12 : ℝ) * (2 : ℝ) ^ (2 * β)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1_le : (n : ℝ) + 1 ≤ 2 * n := by linarith
    have hdiv_eq : ((n : ℝ) + 2) / (b n ^ 2 / 2) =
        2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) ^ (2 * β) := by real_log [b]
    have hceil_lt : (s n : ℝ) ≤ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) ^ (2 * β) + 3 := by
      dsimp only [s]
      cast_linarith [(Nat.ceil_lt_add_one (by positivity :
        (0 : ℝ) ≤ ((n : ℝ) + 2) / (b n ^ 2 / 2))).le, hdiv_eq]
    have h1_le_rpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * β) * (n : ℝ) ^ (1 + 2 * β) := by real_log [hn1]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hn2_le : 2 * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) := by linarith
    have hprod_le : 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) ^ (2 * β) ≤
        6 * (2 : ℝ) ^ (2 * β) * (n : ℝ) ^ (1 + 2 * β) := by real_log [hn1_le, hn2_le]
    linarith
  have hlog_pt : (fun n : ℕ => Real.log (polyThreshold p (s n))) =o[atTop] fun n : ℕ => (n : ℝ) :=
    isLittleO_log_polyThreshold hp (Filter.Eventually.of_forall fun n => by simp only [s]; omega)
      (by linarith) hsO
  have hdom : (fun n : ℕ => Real.log (polyThreshold p (s n)) +
      β * Real.log ((n : ℝ) + 1) + Real.log 8) =o[atTop] fun n : ℕ => (n : ℝ) :=
    (hlog_pt.add ((isLittleO_log_add 1).const_mul_left β)).add
      (isLittleO_const_id_atTop (Real.log 8)).natCast_atTop
  refine IsLittleO.of_eventually_le hdom
    (Filter.Eventually.of_forall fun n => Real.log_nonneg (by dsimp only [K]; cast_linarith)) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hpt1 : (1 : ℝ) ≤ polyThreshold p (s n) := by
    rw [polyThreshold]
    exact_mod_cast (show 1 ≤ s n by simp only [s]; omega).trans (Nat.le_add_right _ _)
  have hK_le : (K n : ℝ) ≤ 8 * (polyThreshold p (s n) : ℝ) * ((n : ℝ) + 1) ^ β := by
    have hc := (Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ (polyThreshold p (s n) : ℝ) / (b n / 2))).le
    have hdiv : (polyThreshold p (s n) : ℝ) / (b n / 2) =
        2 * (polyThreshold p (s n) : ℝ) * ((n : ℝ) + 1) ^ β := by real_log [b]
    have hr1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ β :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hβ0.le
    dsimp only [K]
    cast_nlinarith
  real_log [hK_le]

universe v in
/-- **Average-case `4.57597 n` lower bound for quartic (`deg ≤ 4`) polynomials.** For every
`0 < β < 1 / 2`, there is a family of quartic polynomials
`f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4` (`O(n ^ 4)` bits of description) such that for every
`ε > 0` there is a `γ > 0` with the following property: for all large `n`, every fan-in-two circuit
with at most `(1 + 2π / (3 arccos (5 / 6)) - ε) n` inner gates agrees with `{x | f n x = 1}` on at
most a `1 / 2 + (n + 1) ^ (-β) + exp (-γ n)` fraction of `Bool ^ n`. -/
theorem exists_quartic_agreement_le_switched {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ γ > 0, ∀ᶠ n in atTop,
        ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
          (c : Circuit σ n 1), c.FanInAtMost 2 →
          (c.innerSize : ℝ) ≤ (1 + 2 * π / (3 * arccos (5 / 6)) - ε) * n →
            agreement {x | f n x = 1} {x | c.eval I x 0 ∈ Acc} ≤
              1 / 2 + ((n : ℝ) + 1) ^ (-β) + Real.exp (-(γ * n)) := by
  have hβ2 : β < (((2 : ℕ) : ℝ) - 1) / 2 := by cast_linarith
  obtain ⟨f, K, hf_deg, hbias, hlogK⟩ :=
    exists_lowDegree_rectangleBias_family (p := 2) le_rfl hβ0 hβ2
  refine ⟨f, by simpa using hf_deg, fun {ε} hε => ?_⟩
  obtain ⟨γ, hγ, H⟩ := averageCaseBound_switched.{0, v} ε hε
  exact ⟨γ, hγ, H Bool (fun n => {x | f n x = 1}) K (fun n => ((n : ℝ) + 1) ^ (-β))
    (Filter.Eventually.of_forall hbias) hlogK⟩

universe v in
/-- **Rational `4.57597 n` average-case lower bound for quartic (`deg ≤ 4`) polynomials.** Under
the hypotheses of `exists_quartic_agreement_le_switched`, every fan-in-two circuit with at most
`(457597 / 100000 - ε) n` inner gates agrees with `{x | f n x = 1}` on at most a
`1 / 2 + (n + 1) ^ (-β) + exp (-γ n)` fraction of `Bool ^ n`. -/
theorem exists_quartic_agreement_le_457597_div_100000 {β : ℝ} (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ γ > 0, ∀ᶠ n in atTop,
        ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
          (c : Circuit σ n 1), c.FanInAtMost 2 →
          (c.innerSize : ℝ) ≤ (457597 / 100000 - ε) * n →
            agreement {x | f n x = 1} {x | c.eval I x 0 ∈ Acc} ≤
              1 / 2 + ((n : ℝ) + 1) ^ (-β) + Real.exp (-(γ * n)) := by
  obtain ⟨f, hf_deg, H⟩ := exists_quartic_agreement_le_switched.{v} hβ0 hβ_half
  refine ⟨f, hf_deg, fun {ε} hε => ?_⟩
  obtain ⟨γ, hγ, hEv⟩ := H hε
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hEv] with n hn σ I Acc c hfan hsize
  exact hn σ I Acc c hfan
    (hsize.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right Switched.circuitCoefficient_ge_457597 ε) (Nat.cast_nonneg n)))

universe v in
/-- **Two-sided correlation `4.57597 n` lower bound for quartic (`deg ≤ 4`) polynomials.** For every
`0 < β < 1 / 2`, there is a family of quartic polynomials
`f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4` such that for every `ε > 0` there is a `γ > 0` with
`|correlation {x | f n x = 1} {x | c.eval I x 0 ∈ Acc}| ≤ 2 (n + 1) ^ (-β) + 2 exp (-γ n)` for all
large `n` and every fan-in-two circuit with at most `(1 + 2π / (3 arccos (5 / 6)) - ε) n` inner
gates. -/
theorem exists_quartic_abs_correlation_le_switched {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ γ > 0, ∀ᶠ n in atTop,
        ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
          (c : Circuit σ n 1), c.FanInAtMost 2 →
          (c.innerSize : ℝ) ≤ (1 + 2 * π / (3 * arccos (5 / 6)) - ε) * n →
            |correlation {x | f n x = 1} {x | c.eval I x 0 ∈ Acc}| ≤
              2 * ((n : ℝ) + 1) ^ (-β) + 2 * Real.exp (-(γ * n)) := by
  obtain ⟨f, hf_deg, H⟩ := exists_quartic_agreement_le_switched.{v} hβ0 hβ_half
  refine ⟨f, hf_deg, fun {ε} hε => ?_⟩
  obtain ⟨γ, hγ, hEv⟩ := H hε
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hEv] with n hn σ I Acc c hfan hsize
  have h1 := hn σ I Acc c hfan hsize
  have h2 := hn σ I Accᶜ c hfan hsize
  have hcompl : {x : Fin n → Bool | c.eval I x 0 ∈ Accᶜ} = {x | c.eval I x 0 ∈ Acc}ᶜ := rfl
  rw [hcompl] at h2
  have hc1 := correlation_eq_two_mul_agreement_sub_one {x | f n x = 1} {x | c.eval I x 0 ∈ Acc}
  have hc2 := correlation_eq_two_mul_agreement_sub_one {x | f n x = 1} {x | c.eval I x 0 ∈ Acc}ᶜ
  rw [correlation_compl_right] at hc2
  rw [abs_le]
  constructor <;> linarith

universe v in
/-- **Rational `4.57597 n` two-sided correlation bound for quartic (`deg ≤ 4`) polynomials.** Under
the hypotheses of `exists_quartic_abs_correlation_le_switched`, every fan-in-two circuit with at
most `(457597 / 100000 - ε) n` inner gates has correlation at most
`2 (n + 1) ^ (-β) + 2 exp (-γ n)` in absolute value with `{x | f n x = 1}`. -/
theorem exists_quartic_abs_correlation_le_457597_div_100000 {β : ℝ} (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ γ > 0, ∀ᶠ n in atTop,
        ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
          (c : Circuit σ n 1), c.FanInAtMost 2 →
          (c.innerSize : ℝ) ≤ (457597 / 100000 - ε) * n →
            |correlation {x | f n x = 1} {x | c.eval I x 0 ∈ Acc}| ≤
              2 * ((n : ℝ) + 1) ^ (-β) + 2 * Real.exp (-(γ * n)) := by
  obtain ⟨f, hf_deg, H⟩ := exists_quartic_abs_correlation_le_switched.{v} hβ0 hβ_half
  refine ⟨f, hf_deg, fun {ε} hε => ?_⟩
  obtain ⟨γ, hγ, hEv⟩ := H hε
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hEv] with n hn σ I Acc c hfan hsize
  exact hn σ I Acc c hfan
    (hsize.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right Switched.circuitCoefficient_ge_457597 ε) (Nat.cast_nonneg n)))

end Cslib.Circuits.Frontier
