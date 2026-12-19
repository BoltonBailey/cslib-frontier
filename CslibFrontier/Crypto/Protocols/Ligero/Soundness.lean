/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.Data.Hamming
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Code.ProximityGap.Curve.UniqueAffine
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conjecture-Free Ligero Soundness Building Blocks (UDR + Combinatorial Johnson)

Formalizes abstract single-repetition and `r_rep`-parallel-repetition event and column-survival
building blocks for conjecture-free Ligero soundness (`UDR(U) + combinatorial Johnson(u_dot,
u_quad)`), without invoking capacity proximity-gap conjectures (step toward #643 and #5968; no
compiled IOP verifier or extractor is defined here).

**Relation to existing library modules:** `CslibFrontier/Crypto/Protocols/PolynomialCommitment/`
(`LigeroProximity.lean`, `LigeroBatchIOP.lean`, `LigeroEvalIOP.lean`) and
`CslibFrontier/Foundations/Data/Code/Interleaved.lean` treat linear-combination matrix proximity
for `LigeroMatrixIOP`. This module complements them for affine combinations (`affineComb u₀ U c` via
`Cslib.Code.exists_uniqueMaximal_correlatedAgreement_affine_unique`), combinatorial Johnson mask
lists (`johnsonMaskList` via `Cslib.Code.card_filter_hammingDist_le_mul_le`), joint LDT +
relation bad events (`nearBadEvent`) with uninterpreted residual/target functionals `(evalTarget,
Δ)`, and parallel-repetition / hypergeometric column-query bounds.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.affineComb`: affine combination `u₀ + ∑ j : Fin m, c j • U j`.
* `Cslib.Crypto.Protocols.Ligero.HasInterleavedAgreement`: shared correlated agreement of `(u₀, U)`
  with `reedSolomon α k` on at least `|ι| - e` coordinates.
* `Cslib.Crypto.Protocols.Ligero.farBadEvent`: pre-response exceptional challenge set in the far
  case (`∃ v ∈ reedSolomon α k, hammingDist (affineComb u₀ U c) v ≤ e`).
* `Cslib.Crypto.Protocols.Ligero.johnsonThreshold`: exact integer `ceil(sqrt((2 * k - 1) * n))`
  threshold for the combinatorial Johnson mask-list bound.
* `Cslib.Crypto.Protocols.Ligero.johnsonMaskList`: finite list of degree-`<(2*k - 1)` Reed-Solomon
  codewords on a fixed agreement domain `S ⊆ ι` agreeing with committed mask row `uMask` on at
  least `johnsonThreshold S.card k` coordinates.
* `Cslib.Crypto.Protocols.Ligero.nearBadEvent`: pre-response exceptional challenge set in the near
  case with independent witness-row dimension `m` and constraint count `nConstr`.

## Main results

* `Cslib.Crypto.Protocols.Ligero.farBadEvent_prob_le`,
  `Cslib.Crypto.Protocols.Ligero.card_passingCols_far_le`: far-case probabilistic affine UDR
  exception bound (`≤ |ι| / |F|`) and deterministic passing-column bound (`≤ |ι| - e - 1`).
* `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_le_iff`,
  `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_sq_ge`,
  `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_le_of_le`,
  `Cslib.Crypto.Protocols.Ligero.johnsonThreshold_mono_left`: Galois characterization, lower
  square bound, upper bound under `2 * k - 1 ≤ n`, and monotonicity of `johnsonThreshold`.
* `Cslib.Crypto.Protocols.Ligero.card_johnsonMaskList_le`,
  `Cslib.Crypto.Protocols.Ligero.card_johnsonMaskList_le_card`,
  `Cslib.Crypto.Protocols.Ligero.card_agree_le_of_notMem_johnsonMaskList`: Cauchy-Schwarz
  combinatorial Johnson mask-list size bound `M ≤ a - (2*k - 2) ≤ |S|` and agreement bound
  `≤ johnsonThreshold S.card k - 1` outside the mask list.
* `Cslib.Crypto.Protocols.Ligero.nearBadEvent_prob_le`,
  `Cslib.Crypto.Protocols.Ligero.card_passingCols_ldt_nonmatch_le`,
  `Cslib.Crypto.Protocols.Ligero.card_passingCols_near_le`: near-case exception probability
  `≤ |ι| / |F|` and deterministic passing-column upper bounds.
* `Cslib.Crypto.Protocols.Ligero.toOuterMeasure_forall_bad_le_pow`: `r_rep`-fold independent
  parallel repetition exponentiation `ε ^ r_rep`.
* `Cslib.Crypto.Protocols.Ligero.toOuterMeasure_colQuery_withRep_le`,
  `Cslib.Crypto.Protocols.Ligero.toOuterMeasure_colQuery_distinct_le`,
  `Cslib.Crypto.Protocols.Ligero.choose_div_choose_le_pow`: with-replacement `(g / |ι|) ^ t` and
  without-replacement `C(g, t) / C(|ι|, t)` column-query bounds plus `ℝ≥0∞` hypergeometric
  monotonicity `C(g, t) / C(n, t) ≤ (g / n) ^ t`.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017 (locator not
  verified).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020], JACM 2023 (Theorem 1.6 / Section 6.3 via
  `UniqueAffine.lean`).
* [S. M. Johnson, *A New Upper Bound for Error-Correcting Codes*][Johnson1962],
  IRE Trans. Inf. Theory, 1962 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib.Code Cslib.Probability.PMF
open scoped ENNReal

section AffineUDRBridge

variable {F ι : Type*} [Field F]

/-- The affine combination `u₀ + ∑ j : Fin m, c j • U j` of an offset word `u₀` and `m` rows `U`. -/
@[expose] def affineComb {m : ℕ} (u₀ : ι → F) (U : Fin m → ι → F) (c : Fin m → F) : ι → F :=
  u₀ + ∑ j : Fin m, c j • U j

/-- Shared correlated agreement of `(u₀, U)` with `reedSolomon α k` on a coordinate subset `D'`
of size at least `|ι| - e`. -/
@[expose] def HasInterleavedAgreement [Fintype ι] {m : ℕ} (α : ι → F) (k e : ℕ) (u₀ : ι → F)
    (U : Fin m → ι → F) : Prop :=
  ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
    ∃ v₀ ∈ reedSolomon α k, ∃ V : Fin m → ι → F, (∀ j, V j ∈ reedSolomon α k) ∧
      ∀ i ∈ D', u₀ i = v₀ i ∧ ∀ j, U j i = V j i

/-- Pre-response exceptional challenge set in the **far case**: challenges `cLdt` for which the
affine combination `u₀ + ∑ cLdt j • U j` lands within distance `e` of `reedSolomon α k`. -/
@[expose] def farBadEvent [Fintype ι] [DecidableEq F] {m : ℕ} (α : ι → F) (k e : ℕ)
    (u₀ : ι → F) (U : Fin m → ι → F) : Set (Fin m → F) :=
  {c | ∃ v ∈ reedSolomon α k, hammingDist (affineComb u₀ U c) v ≤ e}

/-- **Far-case single-repetition affine UDR exception bound**: if `(u₀, U)` has no shared agreement
of size `≥ |ι| - e` with `reedSolomon α k`, then for uniform `c : Fin m → F`,
`Pr[c ∈ farBadEvent α k e u₀ U] ≤ |ι| / |F|`. -/
theorem farBadEvent_prob_le [Fintype ι] [DecidableEq F] [Fintype F]
    {m e k : ℕ} {α : ι → F} (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u₀ : ι → F) (U : Fin m → ι → F) (hfar : ¬ HasInterleavedAgreement α k e u₀ U) :
    (uniformOfFintype (Fin m → F)).toOuterMeasure (farBadEvent α k e u₀ U) ≤
      (Fintype.card ι : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  let T : Finset (Fin m → F) :=
    Finset.univ.filter fun c => ∃ v ∈ reedSolomon α k, hammingDist (affineComb u₀ U c) v ≤ e
  have hTle : Fintype.card F * T.card ≤ Fintype.card ι * Fintype.card F ^ m := by
    by_contra hgt
    push Not at hgt
    obtain ⟨D', hD', v₀, hv₀, V, hV, hag, _⟩ :=
      exists_uniqueMaximal_correlatedAgreement_affine_unique hα he u₀ U T hgt
        fun c hc => (Finset.mem_filter.mp hc).2
    exact hfar ⟨D', hD', v₀, hv₀, V, hV, hag⟩
  have hNat : Fintype.card F * T.card ≤ Fintype.card ι * Fintype.card (Fin m → F) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hTle
  exact toOuterMeasure_uniformOfFintype_le_div Fintype.card_pos hNat

/-- **Deterministic column-survival bound in the far case**: whenever `cLdt ∉ farBadEvent`, every
codeword `pLdt ∈ reedSolomon α k` agrees with `affineComb u₀ U cLdt` on at most `|ι| - e - 1`
columns. -/
theorem card_passingCols_far_le [Fintype ι] [DecidableEq F] {m e k : ℕ} {α : ι → F}
    (u₀ : ι → F) (U : Fin m → ι → F) (cLdt : Fin m → F) (hgood : cLdt ∉ farBadEvent α k e u₀ U)
    (pLdt : ι → F) (hpLdt : pLdt ∈ reedSolomon α k) :
    (Finset.univ.filter fun i : ι => pLdt i = affineComb u₀ U cLdt i).card ≤
      Fintype.card ι - e - 1 := by
  classical
  have hgt : e < hammingDist (affineComb u₀ U cLdt) pLdt := by
    by_contra hle
    exact hgood ⟨pLdt, hpLdt, Nat.le_of_not_lt hle⟩
  have hsum := card_filter_eq_add_hammingDist pLdt (affineComb u₀ U cLdt)
  rw [hammingDist_comm] at hgt
  omega

end AffineUDRBridge

/-- Exact integer `ceil(sqrt((2 * k - 1) * n))` for the combinatorial Johnson mask-list bound. -/
def johnsonThreshold (n k : ℕ) : ℕ :=
  let m := (2 * k - 1) * n
  let s := Nat.sqrt m
  if s * s = m then s else s + 1

/-- Galois equivalence characterizing `johnsonThreshold n k`: `johnsonThreshold n k ≤ a` iff
`(2 * k - 1) * n ≤ a ^ 2`. -/
theorem johnsonThreshold_le_iff {n k a : ℕ} :
    johnsonThreshold n k ≤ a ↔ (2 * k - 1) * n ≤ a ^ 2 := by
  dsimp only [johnsonThreshold]
  set m := (2 * k - 1) * n
  set s := Nat.sqrt m
  rw [sq]
  split_ifs with heq
  · rw [← heq]
    constructor
    · intro h
      exact Nat.mul_le_mul h h
    · intro h
      nlinarith
  · have hlt : s * s < m := lt_of_le_of_ne (Nat.sqrt_le m) heq
    have hlt' : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
    constructor
    · intro h
      exact le_trans hlt'.le (Nat.mul_le_mul h h)
    · intro h
      nlinarith

/-- The threshold `a = johnsonThreshold n k` satisfies `(2 * k - 1) * n ≤ a ^ 2`. -/
theorem johnsonThreshold_sq_ge (n k : ℕ) :
    (2 * k - 1) * n ≤ (johnsonThreshold n k) ^ 2 :=
  johnsonThreshold_le_iff.mp le_rfl

/-- Whenever `2 * k - 1 ≤ n`, `johnsonThreshold n k ≤ n`. -/
theorem johnsonThreshold_le_of_le {n k : ℕ} (h : 2 * k - 1 ≤ n) :
    johnsonThreshold n k ≤ n :=
  johnsonThreshold_le_iff.mpr (by
    rw [sq]
    exact Nat.mul_le_mul_right n h)

/-- Monotonicity of `johnsonThreshold n k` in domain size `n`. -/
theorem johnsonThreshold_mono_left {n₁ n₂ k : ℕ} (h : n₁ ≤ n₂) :
    johnsonThreshold n₁ k ≤ johnsonThreshold n₂ k :=
  johnsonThreshold_le_iff.mpr
    ((Nat.mul_le_mul_left (2 * k - 1) h).trans (johnsonThreshold_sq_ge n₂ k))

section CombinatorialJohnsonMaskList

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype F]

/-- The finite list of `RS[S, 2*k - 1]` codewords agreeing with `uMask` on at least
`johnsonThreshold S.card k` positions of `S` (i.e., `johnsonThreshold S.card k + hammingDist q
uMask|_S ≤ S.card`). -/
noncomputable def johnsonMaskList (α : ι → F) (k : ℕ) (S : Finset ι)
    (uMask : ι → F) : Finset (S → F) :=
  letI : DecidableEq S := Classical.decEq S
  letI : DecidablePred fun q : S → F =>
      q ∈ reedSolomon (fun i : S => α i.val) (2 * k - 1) :=
    fun _ => Classical.propDecidable _
  (Finset.univ.filter fun q : S → F =>
    q ∈ reedSolomon (fun i : S => α i.val) (2 * k - 1)).filter fun q =>
      johnsonThreshold S.card k + hammingDist q (fun i : S => uMask i.val) ≤ S.card

/-- Membership characterization for `johnsonMaskList`. -/
@[simp] theorem mem_johnsonMaskList {α : ι → F} {k : ℕ} {S : Finset ι} {uMask : ι → F}
    {q : S → F} :
    q ∈ johnsonMaskList α k S uMask ↔
      q ∈ reedSolomon (fun i : S => α i.val) (2 * k - 1) ∧
        johnsonThreshold S.card k + hammingDist q (fun i : S => uMask i.val) ≤ S.card := by
  classical
  simp only [johnsonMaskList, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Combinatorial Johnson mask-list size bound**: for injective `α`, `1 ≤ k`, and
`2 * k - 1 ≤ S.card`, the mask list `johnsonMaskList α k S uMask` has size at most
`johnsonThreshold S.card k - (2 * k - 2)`. -/
theorem card_johnsonMaskList_le {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk : 1 ≤ k)
    (S : Finset ι) (hS : 2 * k - 1 ≤ S.card) (uMask : ι → F) :
    (johnsonMaskList α k S uMask).card ≤ johnsonThreshold S.card k - (2 * k - 2) := by
  classical
  set s := S.card
  set a := johnsonThreshold s k
  have ha_le : a ≤ s := johnsonThreshold_le_of_le hS
  have ha_sq : (2 * k - 1) * s ≤ a ^ 2 := johnsonThreshold_sq_ge s k
  have hαS : Function.Injective (fun i : S => α i.val) :=
    fun _ _ hxy => Subtype.ext (hα hxy)
  let rsS : Finset (S → F) :=
    Finset.univ.filter fun q => q ∈ reedSolomon (fun i : S => α i.val) (2 * k - 1)
  have hmin : ((s - (2 * k - 1) + 1 : ℕ) : ℕ∞) ≤ minDist (rsS : Set (S → F)) := by
    have hrs : (rsS : Set (S → F)) = (reedSolomon (fun i : S => α i.val) (2 * k - 1) : Set _) := by
      ext q
      simp only [rsS, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe]
    rw [hrs]
    simpa only [Fintype.card_coe] using le_minDist_reedSolomon hαS (2 * k - 1)
  have hj := card_filter_hammingDist_le_mul_le hmin (fun i : S => uMask i.val) (s - a)
  rw [Fintype.card_coe, Nat.sub_sub_self ha_le,
    show s - (s - (2 * k - 1) + 1) = 2 * k - 2 by omega,
    show s - (2 * k - 1) + 1 - (s - a) = a - (2 * k - 2) by omega] at hj
  have hden : s ≤ a ^ 2 - s * (2 * k - 2) := by
    have hmul : s * (2 * k - 2) + s = (2 * k - 1) * s := by
      rw [← Nat.mul_add_one, show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.mul_comm]
    omega
  have hml : johnsonMaskList α k S uMask =
      rsS.filter fun q => hammingDist q (fun i : S => uMask i.val) ≤ s - a := by
    ext q
    simp only [mem_johnsonMaskList, rsS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => by
      change a + hammingDist q (fun i : S => uMask i.val) ≤ s ↔
        hammingDist q (fun i : S => uMask i.val) ≤ s - a
      omega
  have hLmul : (johnsonMaskList α k S uMask).card * s ≤ (a - (2 * k - 2)) * s := by
    calc (johnsonMaskList α k S uMask).card * s
        ≤ (johnsonMaskList α k S uMask).card * (a ^ 2 - s * (2 * k - 2)) :=
            Nat.mul_le_mul_left _ hden
      _ ≤ s * (a - (2 * k - 2)) := by rwa [hml]
      _ = (a - (2 * k - 2)) * s := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hLmul (by omega : 0 < s)

/-- Corollary: the combinatorial Johnson mask list has size at most `S.card`. -/
theorem card_johnsonMaskList_le_card {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk : 1 ≤ k)
    (S : Finset ι) (hS : 2 * k - 1 ≤ S.card) (uMask : ι → F) :
    (johnsonMaskList α k S uMask).card ≤ S.card := by
  have h1 := card_johnsonMaskList_le hα hk S hS uMask
  have h2 := johnsonThreshold_le_of_le hS
  omega

/-- Any `RS[S, 2*k - 1]` codeword outside `johnsonMaskList α k S uMask` agrees with `uMask` on at
most `johnsonThreshold S.card k - 1` coordinates of `S`. -/
theorem card_agree_le_of_notMem_johnsonMaskList {α : ι → F} {k : ℕ} (S : Finset ι)
    (uMask : ι → F) {q : S → F}
    (hqRS : q ∈ reedSolomon (fun i : S => α i.val) (2 * k - 1))
    (hqNot : q ∉ johnsonMaskList α k S uMask) :
    (Finset.univ.filter fun i : S => q i = uMask i.val).card ≤
      johnsonThreshold S.card k - 1 := by
  classical
  have hgt : S.card < johnsonThreshold S.card k + hammingDist q (fun i : S => uMask i.val) := by
    by_contra hle
    exact hqNot (mem_johnsonMaskList.mpr ⟨hqRS, Nat.le_of_not_lt hle⟩)
  have hsum := card_filter_eq_add_hammingDist q (fun i : S => uMask i.val)
  rw [Fintype.card_coe] at hsum
  omega

end CombinatorialJohnsonMaskList

section NearSingleRep

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [DecidableEq F] [Fintype F]

/-- Pre-response exceptional challenge set in the **near case**: `(cLdt, cRel)` (with independent
witness-row dimension `m` and constraint count `nConstr`) is bad if either the LDT affine
combination vanishes on some bad column `i ∈ B = univ \ S`, OR the relation challenge `cRel`
collides with some fixed mask codeword `q ∈ johnsonMaskList α k S uMask` on the violated equation
functional `evalTarget q + ∑ c, cRel c * Δ c = 0`. -/
@[expose] def nearBadEvent {m nConstr : ℕ} (α : ι → F) (k : ℕ) (S : Finset ι)
    (u₀ v₀ : ι → F) (U V : Fin m → ι → F) (uMask : ι → F)
    (evalTarget : (S → F) → F) (Δ : Fin nConstr → F) :
    Set ((Fin m → F) × (Fin nConstr → F)) :=
  {p | (∃ i ∈ Finset.univ \ S, (u₀ i - v₀ i) + ∑ j : Fin m, p.1 j * (U j i - V j i) = 0) ∨
       (∃ q ∈ johnsonMaskList α k S uMask, evalTarget q + ∑ c : Fin nConstr, p.2 c * Δ c = 0)}

private theorem card_filter_affine_eval_eq_zero_le {m : ℕ}
    (d₀ : F) (d : Fin m → F) (hne : d₀ ≠ 0 ∨ ∃ j : Fin m, d j ≠ 0) :
    (Finset.univ.filter fun c : Fin m → F => d₀ + ∑ j : Fin m, c j * d j = 0).card *
        Fintype.card F ≤ Fintype.card (Fin m → F) := by
  by_cases hd : d = 0
  · have hd₀ : d₀ ≠ 0 := hne.resolve_right fun ⟨j, hj⟩ => by
      simp only [hd, Pi.zero_apply, ne_eq, not_true_eq_false] at hj
    have hemp : (Finset.univ.filter fun c : Fin m → F =>
        d₀ + ∑ j : Fin m, c j * d j = 0) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun c hc => hd₀ <| by
        simpa only [hd, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using
          (Finset.mem_filter.1 hc).2
    simp only [hemp, Finset.card_empty, zero_mul, Nat.zero_le]
  · have heq : (Finset.univ.filter fun c : Fin m → F => d₀ + ∑ j : Fin m, c j * d j = 0) =
        Finset.univ.filter fun c : Fin m → F => dotProduct c d = -d₀ :=
      Finset.filter_congr fun c _ => add_eq_zero_iff_neg_eq.trans eq_comm
    rw [heq, Finset.card_filter_dotProduct_eq_mul_card hd (-d₀), Fintype.card_fun]

private lemma card_filter_exists_affine_zero_le {κ : Type*} {m : ℕ} (I : Finset κ)
    (d₀ : κ → F) (d : κ → Fin m → F)
    (hne : ∀ a ∈ I, d₀ a ≠ 0 ∨ ∃ j : Fin m, d a j ≠ 0) :
    (Finset.univ.filter fun c : Fin m → F =>
        ∃ a ∈ I, d₀ a + ∑ j : Fin m, c j * d a j = 0).card * Fintype.card F ≤
      I.card * Fintype.card (Fin m → F) := by
  classical
  have hsub : (Finset.univ.filter fun c : Fin m → F =>
        ∃ a ∈ I, d₀ a + ∑ j : Fin m, c j * d a j = 0) ⊆
      I.biUnion fun a => Finset.univ.filter fun c : Fin m → F =>
        d₀ a + ∑ j : Fin m, c j * d a j = 0 := by
    intro c hc
    obtain ⟨a, haI, hz⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_biUnion.mpr ⟨a, haI, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hz⟩⟩
  calc (Finset.univ.filter fun c : Fin m → F =>
          ∃ a ∈ I, d₀ a + ∑ j : Fin m, c j * d a j = 0).card * Fintype.card F
      ≤ (I.biUnion fun a => Finset.univ.filter fun c : Fin m → F =>
          d₀ a + ∑ j : Fin m, c j * d a j = 0).card * Fintype.card F :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ a ∈ I, (Finset.univ.filter fun c : Fin m → F =>
          d₀ a + ∑ j : Fin m, c j * d a j = 0).card) * Fintype.card F :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ a ∈ I, (Finset.univ.filter fun c : Fin m → F =>
          d₀ a + ∑ j : Fin m, c j * d a j = 0).card * Fintype.card F :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ _a ∈ I, Fintype.card (Fin m → F) :=
          Finset.sum_le_sum fun a ha => card_filter_affine_eval_eq_zero_le (d₀ a) (d a) (hne a ha)
    _ = I.card * Fintype.card (Fin m → F) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Near-case single-repetition exception bound**: when `(S, v₀, V)` is the maximal agreement
set of `(u₀, U)` (so every `i ∉ S` has a discrepancy in `u₀` or `U`) and the decoded witness
violates at least one of the `nConstr` equations (`∃ c, Δ c ≠ 0`), independent uniform challenges
`(cLdt, cRel)` land in `nearBadEvent` with probability at most `|ι| / |F|`. -/
theorem nearBadEvent_prob_le {m nConstr k : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hk : 1 ≤ k) (S : Finset ι) (hS : 2 * k - 1 ≤ S.card)
    (u₀ v₀ : ι → F) (U V : Fin m → ι → F)
    (hB_diff : ∀ i ∈ Finset.univ \ S, u₀ i ≠ v₀ i ∨ ∃ j : Fin m, U j i ≠ V j i)
    (uMask : ι → F) (evalTarget : (S → F) → F) (Δ : Fin nConstr → F)
    (hΔ : ∃ c : Fin nConstr, Δ c ≠ 0) :
    (uniformOfFintype ((Fin m → F) × (Fin nConstr → F))).toOuterMeasure
        (nearBadEvent α k S u₀ v₀ U V uMask evalTarget Δ) ≤
      (Fintype.card ι : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  set B := Finset.univ \ S
  set L := johnsonMaskList α k S uMask
  let Bad1 := Finset.univ.filter fun c : Fin m → F =>
    ∃ i ∈ B, (u₀ i - v₀ i) + ∑ j : Fin m, c j * (U j i - V j i) = 0
  let Bad2 := Finset.univ.filter fun c : Fin nConstr → F =>
    ∃ q ∈ L, evalTarget q + ∑ idx : Fin nConstr, c idx * Δ idx = 0
  have hBad1 : Bad1.card * Fintype.card F ≤ B.card * Fintype.card (Fin m → F) :=
    card_filter_exists_affine_zero_le B (fun i => u₀ i - v₀ i) (fun i j => U j i - V j i)
      fun i hi => by
        rcases hB_diff i hi with h0 | ⟨j, hj⟩
        · exact Or.inl (sub_ne_zero.mpr h0)
        · exact Or.inr ⟨j, sub_ne_zero.mpr hj⟩
  have hBad2 : Bad2.card * Fintype.card F ≤ L.card * Fintype.card (Fin nConstr → F) :=
    card_filter_exists_affine_zero_le L evalTarget (fun _ => Δ) fun _ _ => Or.inr hΔ
  let Ev := Finset.univ.filter fun p : (Fin m → F) × (Fin nConstr → F) =>
    p ∈ nearBadEvent α k S u₀ v₀ U V uMask evalTarget Δ
  have hEv_sub : Ev ⊆ (Bad1 ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Bad2) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, h1⟩, Finset.mem_univ p.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_univ p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, h2⟩⟩)
  set M₁ := Fintype.card (Fin m → F)
  set M₂ := Fintype.card (Fin nConstr → F)
  have hEv_card : Ev.card ≤ Bad1.card * M₂ + M₁ * Bad2.card := by
    calc Ev.card ≤ ((Bad1 ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Bad2)).card :=
            Finset.card_le_card hEv_sub
      _ ≤ (Bad1 ×ˢ Finset.univ).card + (Finset.univ ×ˢ Bad2).card := Finset.card_union_le _ _
      _ = Bad1.card * M₂ + M₁ * Bad2.card := by
            rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ]
  have hBL : B.card + L.card ≤ Fintype.card ι := by
    have hLle : L.card ≤ S.card := card_johnsonMaskList_le_card hα hk S hS uMask
    have hBcard : B.card = Fintype.card ι - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hSle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    omega
  have hNat : Fintype.card F * Ev.card ≤
      Fintype.card ι * Fintype.card ((Fin m → F) × (Fin nConstr → F)) := by
    rw [Fintype.card_prod]
    calc Fintype.card F * Ev.card
        = Ev.card * Fintype.card F := Nat.mul_comm _ _
      _ ≤ (Bad1.card * M₂ + M₁ * Bad2.card) * Fintype.card F := Nat.mul_le_mul_right _ hEv_card
      _ = (Bad1.card * Fintype.card F) * M₂ + M₁ * (Bad2.card * Fintype.card F) := by ring
      _ ≤ (B.card * M₁) * M₂ + M₁ * (L.card * M₂) :=
            Nat.add_le_add (Nat.mul_le_mul_right M₂ hBad1) (Nat.mul_le_mul_left M₁ hBad2)
      _ = (B.card + L.card) * (M₁ * M₂) := by ring
      _ ≤ Fintype.card ι * (M₁ * M₂) := Nat.mul_le_mul_right (M₁ * M₂) hBL
  exact toOuterMeasure_uniformOfFintype_le_div
    (P := fun p => p ∈ nearBadEvent α k S u₀ v₀ U V uMask evalTarget Δ)
    Fintype.card_pos hNat

omit [Fintype F] [DecidableEq ι] in
/-- **Non-matching LDT column bound**: whenever `(u₀, U)` agrees with `(v₀, V)` on `S`
(`|ι| - e ≤ S.card`) and a claimed LDT codeword `pLdt ∈ RS[α, k]` differs from
`affineComb v₀ V cLdt`, at most `e + k - 1` columns pass the LDT check. -/
theorem card_passingCols_ldt_nonmatch_le {m e k : ℕ} {α : ι → F} (hα : Function.Injective α)
    (S : Finset ι) (hS_e : Fintype.card ι - e ≤ S.card)
    (u₀ v₀ : ι → F) (U V : Fin m → ι → F)
    (hv₀ : v₀ ∈ reedSolomon α k) (hV : ∀ j, V j ∈ reedSolomon α k)
    (hagree : ∀ i ∈ S, u₀ i = v₀ i ∧ ∀ j, U j i = V j i)
    (cLdt : Fin m → F) (pLdt : ι → F) (hpLdt : pLdt ∈ reedSolomon α k)
    (hpNe : pLdt ≠ affineComb v₀ V cLdt) :
    (Finset.univ.filter fun i : ι => pLdt i = affineComb u₀ U cLdt i).card ≤ e + k - 1 := by
  classical
  set vLdt := affineComb v₀ V cLdt
  have hvLdt : vLdt ∈ reedSolomon α k :=
    Submodule.add_mem _ hv₀ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (cLdt j) (hV j))
  have hEq_lt : (Finset.univ.filter fun i : ι => pLdt i = vLdt i).card < k := by
    by_contra! h
    exact hpNe (eq_of_eqOn_reedSolomon hα.injOn h hpLdt hvLdt fun i hi => (mem_filter.mp hi).2)
  have hsplit : (Finset.univ.filter fun i : ι => pLdt i = affineComb u₀ U cLdt i) ⊆
      (Finset.univ.filter fun i : ι => pLdt i = vLdt i) ∪ (Finset.univ \ S) := by
    intro i hi
    by_cases hiS : i ∈ S
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rw [(Finset.mem_filter.mp hi).2]
      obtain ⟨hu0, hUj⟩ := hagree i hiS
      simp only [vLdt, affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hu0]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hUj j]
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩)
  finset_card

/-- **Deterministic column-survival bound in the near case**: whenever `(cLdt, cRel)` avoids
`nearBadEvent`, for every prover response `(pLdt ∈ RS[n, k], pRel ∈ RS[n, 2*k - 1])` passing the
relation target equation, the set of columns passing both LDT and the relation check has size at
most `max (e + k - 1) (johnsonThreshold |ι| k - 1)`. -/
theorem card_passingCols_near_le {m nConstr e k : ℕ} {α : ι → F} (hα : Function.Injective α)
    (S : Finset ι) (hS_e : Fintype.card ι - e ≤ S.card)
    (u₀ v₀ : ι → F) (U V : Fin m → ι → F)
    (hv₀ : v₀ ∈ reedSolomon α k) (hV : ∀ j, V j ∈ reedSolomon α k)
    (hagree : ∀ i ∈ S, u₀ i = v₀ i ∧ ∀ j, U j i = V j i)
    (uMask : ι → F) (evalTarget : (S → F) → F) (Δ : Fin nConstr → F)
    (cLdt : Fin m → F) (cRel : Fin nConstr → F)
    (hgood : (cLdt, cRel) ∉ nearBadEvent α k S u₀ v₀ U V uMask evalTarget Δ)
    (pLdt : ι → F) (hpLdt : pLdt ∈ reedSolomon α k)
    (pRel vRel : ι → F) (hpRel : pRel ∈ reedSolomon α (2 * k - 1))
    (hvRel : vRel ∈ reedSolomon α (2 * k - 1))
    (htarget : evalTarget (fun i : S => pRel i.val - vRel i.val) +
        ∑ c : Fin nConstr, cRel c * Δ c = 0) :
    (Finset.univ.filter fun i : ι =>
        pLdt i = affineComb u₀ U cLdt i ∧ pRel i = uMask i + vRel i).card ≤
      max (e + k - 1) (johnsonThreshold (Fintype.card ι) k - 1) := by
  classical
  set Pass := Finset.univ.filter fun i : ι =>
    pLdt i = affineComb u₀ U cLdt i ∧ pRel i = uMask i + vRel i
  by_cases hpEq : pLdt = affineComb v₀ V cLdt
  · have hPass_sub : Pass ⊆ S := by
      intro i hi
      by_contra hiNotS
      have hiB : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiNotS⟩
      obtain ⟨_, ⟨hldt, _⟩⟩ := Finset.mem_filter.mp hi
      rw [hpEq] at hldt
      apply hgood
      left
      refine ⟨i, hiB, ?_⟩
      simp only [affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hldt
      have hsub : (u₀ i + ∑ j : Fin m, cLdt j * U j i) -
          (v₀ i + ∑ j : Fin m, cLdt j * V j i) = 0 := by rw [← hldt, sub_self]
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib] at hsub
      simpa only [← mul_sub] using hsub
    let q : S → F := fun i => pRel i.val - vRel i.val
    have hqRS : q ∈ reedSolomon (fun i : S => α i.val) (2 * k - 1) := by
      obtain ⟨poly, hdeg, hpoly⟩ := mem_reedSolomon.mp (Submodule.sub_mem _ hpRel hvRel)
      refine mem_reedSolomon.mpr ⟨poly, hdeg, funext fun i => ?_⟩
      simpa only [q, Pi.sub_apply] using congrFun hpoly i.val
    have hcard_agree : (Finset.univ.filter fun i : S => q i = uMask i.val).card ≤
        johnsonThreshold (Fintype.card ι) k - 1 := by
      have h1 := card_agree_le_of_notMem_johnsonMaskList S uMask hqRS
        fun hqMem => hgood (Or.inr ⟨q, hqMem, htarget⟩)
      have h2 := johnsonThreshold_mono_left (k := k) (Finset.card_le_univ S)
      omega
    have hPass_le : Pass.card ≤ (Finset.univ.filter fun i : S => q i = uMask i.val).card := by
      let φ : Pass → {i : S // q i = uMask i.val} := fun ⟨i, hi⟩ =>
        ⟨⟨i, hPass_sub hi⟩, by
          obtain ⟨_, ⟨_, hrel⟩⟩ := Finset.mem_filter.mp hi
          dsimp only [q]
          rw [hrel, add_sub_cancel_right]⟩
      have hle := Fintype.card_le_of_injective φ fun _ _ hxy =>
        Subtype.ext (congrArg (fun z => z.val.val) hxy)
      rw [Fintype.card_coe, Fintype.card_subtype] at hle
      exact hle
    exact (hPass_le.trans hcard_agree).trans (le_max_right _ _)
  · have hsub : Pass ⊆ Finset.univ.filter fun i : ι => pLdt i = affineComb u₀ U cLdt i := by
      intro i hi
      obtain ⟨_, ⟨hldt, _⟩⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hldt⟩
    have hldtLe := card_passingCols_ldt_nonmatch_le hα S hS_e u₀ v₀ U V hv₀ hV hagree
      cLdt pLdt hpLdt hpEq
    exact ((Finset.card_le_card hsub).trans hldtLe).trans (le_max_left _ _)

end NearSingleRep

section ParallelRepetitionAndQueries

/-- **Parallel repetition of independent pre-response bad events**: if each repetition
`r : Fin rRep` has an independent challenge over `Chal` and a pre-response bad event `Bad r` of
probability at most `ε`, then all `rRep` repetitions are simultaneously bad with probability at
most `ε ^ rRep`. -/
theorem toOuterMeasure_forall_bad_le_pow {Chal : Type*} [Fintype Chal] [Nonempty Chal]
    {rRep : ℕ} (Bad : Fin rRep → Set Chal) {ε : ℝ≥0∞}
    (hBad : ∀ r, (uniformOfFintype Chal).toOuterMeasure (Bad r) ≤ ε) :
    (uniformOfFintype (Fin rRep → Chal)).toOuterMeasure {c | ∀ r, c r ∈ Bad r} ≤ ε ^ rRep := by
  classical
  let B : Fin rRep → Finset Chal := fun r => Finset.univ.filter fun x => x ∈ Bad r
  have hfilt : (Finset.univ.filter fun c : Fin rRep → Chal =>
      c ∈ ({c | ∀ r, c r ∈ Bad r} : Set (Fin rRep → Chal))) = Fintype.piFinset B := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Fintype.mem_piFinset, B]
  have hpow : ((Fintype.card Chal : ℝ≥0∞)⁻¹) ^ rRep =
      ∏ _r : Fin rRep, (Fintype.card Chal : ℝ≥0∞)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [toOuterMeasure_uniformOfFintype, hfilt, Fintype.card_piFinset, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_prod, Nat.cast_pow, ENNReal.inv_pow, hpow,
    ← Finset.prod_mul_distrib]
  calc ∏ r : Fin rRep, ((B r).card : ℝ≥0∞) * (Fintype.card Chal : ℝ≥0∞)⁻¹
      ≤ ∏ _r : Fin rRep, ε := by
          refine Finset.prod_le_prod fun r _ => ?_
          simpa only [B, toOuterMeasure_uniformOfFintype] using hBad r
    _ = ε ^ rRep := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Shared column-query bound (with replacement)**: for `t` i.i.d. uniform queries `Q : Fin t → ι`
and any passing column set `Pass` with `#Pass ≤ g`, all `t` queries pass with probability at most
`(g / |ι|) ^ t`. -/
theorem toOuterMeasure_colQuery_withRep_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (Pass : Finset ι) {g : ℕ} (hg : Pass.card ≤ g) (t : ℕ) :
    (uniformOfFintype (Fin t → ι)).toOuterMeasure {Q | ∀ j, Q j ∈ Pass} ≤
      ((g : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)) ^ t := by
  classical
  have hsingle : ∀ _j : Fin t,
      (uniformOfFintype ι).toOuterMeasure (Pass : Set ι) ≤
        (g : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) := by
    intro _
    rw [toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
    have hfilt : (Finset.univ.filter fun i : ι => i ∈ (Pass : Set ι)) = Pass := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
    rw [hfilt]
    gcongr
  exact toOuterMeasure_forall_bad_le_pow (fun _ : Fin t => (Pass : Set ι)) hsingle

/-- **Hypergeometric vs. with-replacement monotonicity (`ℝ≥0∞`)**: for `g ≤ n` and `t ≤ n`,
`C(g, t) / C(n, t) ≤ (g / n) ^ t` in `ℝ≥0∞` (including the `n = g = t = 0` boundary where
`(0 / 0) ^ 0 = 1`), lifting `Nat.choose_div_choose_le_pow` from `ℝ` to `ℝ≥0∞`. -/
theorem choose_div_choose_le_pow {g n t : ℕ} (hgn : g ≤ n) (htn : t ≤ n) :
    (Nat.choose g t : ℝ≥0∞) / (Nat.choose n t : ℝ≥0∞) ≤
      ((g : ℝ≥0∞) / (n : ℝ≥0∞)) ^ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : g = 0 := Nat.eq_zero_of_le_zero hgn
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htn
    simp only [Nat.choose_self, Nat.cast_one, div_one, pow_zero, le_rfl]
  · have hreal := Nat.choose_div_choose_le_pow hgn hn t htn
    have hcn : (0 : ℝ) < (Nat.choose n t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmono := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos hcn, ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg g) hnR.le),
      ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hmono
    exact hmono

/-- **Shared column-query bound (distinct without replacement)**: for a uniform `t`-subset `Q` of
`ι` and any passing set `Pass` with `#Pass ≤ g`, `Pr[Q ⊆ Pass] ≤ C(g, t) / C(|ι|, t)` (which
composes with `choose_div_choose_le_pow` for `(g / |ι|) ^ t` when `g ≤ |ι|`). -/
theorem toOuterMeasure_colQuery_distinct_le {ι : Type*} [Fintype ι]
    (Pass : Finset ι) {g t : ℕ} (hg : Pass.card ≤ g) (htn : t ≤ Fintype.card ι) :
    (uniformOfFinset (Finset.powersetCard t (Finset.univ : Finset ι))
        (Finset.powersetCard_nonempty.mpr ((Finset.card_univ (α := ι)).symm ▸ htn))).toOuterMeasure
        {Q | Q ⊆ Pass} ≤
      (Nat.choose g t : ℝ≥0∞) / (Nat.choose (Fintype.card ι) t : ℝ≥0∞) := by
  classical
  let Dom := Finset.powersetCard t (Finset.univ : Finset ι)
  have hDom_ne : Dom.Nonempty :=
    Finset.powersetCard_nonempty.mpr ((Finset.card_univ (α := ι)).symm ▸ htn)
  rw [toOuterMeasure_uniformOfFinset Dom hDom_ne, div_eq_mul_inv]
  have hDom_card : Dom.card = Nat.choose (Fintype.card ι) t := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hFilt_eq : (Dom.filter fun Q => Q ∈ ({Q | Q ⊆ Pass} : Set (Finset ι))) =
      Finset.powersetCard t Pass := by
    ext Q
    simp only [Dom, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_ofPred_eq, and_comm]
  rw [hDom_card, hFilt_eq, Finset.card_powersetCard]
  have hch : Nat.choose Pass.card t ≤ Nat.choose g t := Nat.choose_le_choose t hg
  gcongr

-- Concrete hypergeometric monotonicity witness: `C(3, 2) / C(5, 2) = 3/10 ≤ 9/25 = (3/5)^2`.
private example :
    (Nat.choose 3 2 : ℝ≥0∞) / (Nat.choose 5 2 : ℝ≥0∞) ≤ ((3 : ℝ≥0∞) / (5 : ℝ≥0∞)) ^ 2 :=
  choose_div_choose_le_pow (by decide) (by decide)

-- Non-vacuous far-case witness over any finite field `F` (`ι = Fin 2`, `k = 1`, `e = 0`) with
-- strictly positive bad-event probability (`![1] ∈ farBadEvent`) bounded above by `2 / |F|`.
private example {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    let α : Fin 2 → F := ![0, 1]
    let u₀ : Fin 2 → F := ![0, 1]
    let U : Fin 1 → Fin 2 → F := fun _ => ![1, 0]
    0 < (uniformOfFintype (Fin 1 → F)).toOuterMeasure (farBadEvent α 1 0 u₀ U) ∧
      (uniformOfFintype (Fin 1 → F)).toOuterMeasure (farBadEvent α 1 0 u₀ U) ≤
        (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  let α : Fin 2 → F := ![0, 1]
  let u₀ : Fin 2 → F := ![0, 1]
  let U : Fin 1 → Fin 2 → F := fun _ => ![1, 0]
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij zero_ne_one
    · exact absurd hij.symm zero_ne_one
    · rfl
  have hmem : (![1] : Fin 1 → F) ∈ farBadEvent α 1 0 u₀ U := by
    refine ⟨fun _ => (1 : F), ?_, ?_⟩
    · refine mem_reedSolomon.mpr ⟨Polynomial.C 1, ?_, funext fun _ => Polynomial.eval_C⟩
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · have heq : affineComb u₀ U ![1] = fun _ => (1 : F) := by
        funext i
        fin_cases i <;> simp [affineComb, u₀, U]
      rw [heq, hammingDist_self]
  have hpos : 0 < (uniformOfFintype (Fin 1 → F)).toOuterMeasure (farBadEvent α 1 0 u₀ U) := by
    classical
    rw [toOuterMeasure_uniformOfFintype]
    have hcard : 0 < (Finset.univ.filter fun c : Fin 1 → F => c ∈ farBadEvent α 1 0 u₀ U).card :=
      Finset.card_pos.mpr ⟨![1], Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
    exact ENNReal.mul_pos (Nat.cast_pos.mpr hcard).ne'
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hfar : ¬ HasInterleavedAgreement α 1 0 u₀ U := by
    rintro ⟨D', hD', v₀, hv₀, _, _, hag⟩
    have hD'univ : D' = Finset.univ := Finset.eq_univ_of_card D' (by
      have hle := Finset.card_le_univ D'
      simp only [Fintype.card_fin] at hD' hle ⊢
      omega)
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hv₀
    have hp_const : p.natDegree = 0 := by
      by_cases hp0 : p = 0
      · simp only [hp0, Polynomial.natDegree_zero]
      · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
        omega
    have h0 := (hag 0 (hD'univ ▸ Finset.mem_univ 0)).1
    have h1 := (hag 1 (hD'univ ▸ Finset.mem_univ 1)).1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp_const] at h0 h1
    simp only [Polynomial.eval_C, u₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  exact ⟨hpos, by
    simpa only [Fintype.card_fin, show ((Nat.succ 1 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) from rfl] using
      farBadEvent_prob_le hα (by decide : 2 * 0 + 1 ≤ Fintype.card (Fin 2)) u₀ U hfar⟩

end ParallelRepetitionAndQueries

end Cslib.Crypto.Protocols.Ligero
