/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.DeepALI
public import CslibFrontier.Crypto.Protocols.WHIR.ConstrainedRS

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.IntervalCases

/-!
# Out-of-Domain Sampling, Shift Queries, and Constraint Combination for WHIR

This module formalizes the three verifier-randomness stages of a WHIR iteration after sumcheck
folding ([ArnonChiesaFenziYogev2025], locator not verified):

1. **Out-of-domain (OOD) list collapse (`oodCollisionSet`, `card_oodCollisionSet_le`,
   `toOuterMeasure_oodCollision_le`)**: over `s` independent uniform samples `z : Fin s → F`, two
   distinct polynomials in a degree-`< k` candidate list `L` collide on all `s` points with
   probability at most `C(|L|, 2) * ((k - 1) / |F|) ^ s`, specializing to `0` in the unique-decoding
   regime and plugging directly into `Cslib.Crypto.Protocols.FRI.card_agreePolyList_le_of_johnson`
   in the Johnson regime.
2. **Shift-query soundness (`shiftQueryPassSet`, `card_shiftQueryPassSet_le`,
   `toOuterMeasure_shiftQueryPass_le`)**: a candidate polynomial agreeing with a folded word `u` on
   at most `B` points of `ι` passes `t` independent uniform shift queries with probability at most
   `(B / |ι|) ^ t`.
3. **Power-batched constraint combination (`combineBadSet`, `card_combineBadSet_le`,
   `toOuterMeasure_combineBad_le`)**: if every polynomial in a finite degree-`< 2 ^ m` list `L`
   fails either `(w₀, σ₀)` or some evaluation claim among `c` points, at most `|L| * c` combining
   scalars `γ` allow any `p ∈ L` to satisfy `(combineWeights, combineTargets)`.
4. **Joint shift-query and combination step (`toOuterMeasure_shiftCombine_escape_le`)**: combines
   OOD uniqueness, shift-query elimination, and `γ`-combination via
   `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le` into the exact round escape
   bound `(B / |ι|) ^ t + (ℓ * (s + t)) / |F|`.

## Main definitions

* `Cslib.Crypto.Protocols.WHIR.oodCollisionSet`: set of `s`-tuples on which two distinct
  polynomials in `L` collide everywhere.
* `Cslib.Crypto.Protocols.WHIR.shiftQueryPassSet`: set of `t`-tuples of shift queries all matching
  a candidate polynomial `p`.
* `Cslib.Crypto.Protocols.WHIR.combineBadSet`: set of combining scalars `γ` annihilating the
  batched constraint residual of some polynomial in `L`.

## Main results

* `Cslib.Crypto.Protocols.WHIR.card_oodCollisionSet_le`,
  `Cslib.Crypto.Protocols.WHIR.toOuterMeasure_oodCollision_le`,
  `Cslib.Crypto.Protocols.WHIR.toOuterMeasure_oodCollision_eq_zero_of_unique`,
  `Cslib.Crypto.Protocols.WHIR.toOuterMeasure_oodCollision_le_of_johnson`: `s`-sample out-of-domain
  list-collapse cardinality and probability bounds.
* `Cslib.Crypto.Protocols.WHIR.card_shiftQueryPassSet_le`,
  `Cslib.Crypto.Protocols.WHIR.toOuterMeasure_shiftQueryPass_le`: `t`-query shift soundness bounds.
* `Cslib.Crypto.Protocols.WHIR.card_combineBadSet_le`,
  `Cslib.Crypto.Protocols.WHIR.toOuterMeasure_combineBad_le`: constraint-batching soundness bounds.
* `Cslib.Crypto.Protocols.WHIR.toOuterMeasure_shiftCombine_escape_le`: joint conditional escape
  bound `(B / |ι|) ^ t + (ℓ * (s + t)) / |F|` eliminating all CRS-violating list candidates.

## References

* [G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, *WHIR: Reed–Solomon Proximity Testing with Super-Fast
  Verification*][ArnonChiesaFenziYogev2025] (EUROCRYPT 2025 / ePrint 2024/1586, locator not
  verified).
* [E. Ben-Sasson, L. Goldberg, S. Kopparty, S. Saraf, *DEEP-FRI: Sampling Outside the Box Improves
  Soundness*][BenSassonGoldbergKoppartySaraf2020], ITCS 2020, LIPIcs vol. 151, Art. 5, Section 1.2
  (pp. 5:3–5:4 / PDF pp. 3–4), Section 3.1 (Theorem 3, pp. 5:9–5:10 / PDF pp. 9–10), Appendix A.1
  (Theorem 20, p. 5:24 / PDF p. 24), and Appendix C.1 (Theorem 25, pp. 5:26–5:27 / PDF pp. 26–27).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.WHIR

open Finset Polynomial Cslib.Code Cslib.Crypto.Protocols.FRI Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Out-of-Domain Sampling List Collapse -/

section OODSampling

variable {F : Type*} [Field F] [DecidableEq F]

/-- Set of `s`-tuples `z : Fin s → F` in `U ^ s` on which two distinct polynomials in `L` agree on
every coordinate. -/
def oodCollisionSet (L : Finset F[X]) (U : Finset F) (s : ℕ) : Finset (Fin s → F) :=
  (Fintype.piFinset fun _ : Fin s => U).filter fun z =>
    ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r)

private theorem card_eval_eq_on_finset_le {k : ℕ} {p q : F[X]} (hp : p.degree < k)
    (hq : q.degree < k) (hne : p ≠ q) (U : Finset F) :
    (U.filter fun ζ => p.eval ζ = q.eval ζ).card ≤ k - 1 := by
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (p - q).natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr
      ((Polynomial.degree_sub_le p q).trans_lt (max_lt hp hq))
  have hle : (U.filter fun ζ => p.eval ζ = q.eval ζ).card ≤ (p - q).natDegree :=
    Polynomial.card_le_natDegree_of_forall_eval_eq_zero hsub_ne fun ζ hζ => by
      rw [Polynomial.eval_sub, sub_eq_zero]
      exact (Finset.mem_filter.mp hζ).2
  omega

/-- **Out-of-domain `s`-sample collision cardinality bound:** for any finite list `L` of polynomials
of degree `< k` and sampling set `U ⊆ F`, at most `L.card.choose 2 * (k - 1) ^ s` tuples in `U ^ s`
fail to separate all distinct pairs in `L`. -/
theorem card_oodCollisionSet_le {k s : ℕ} (L : Finset F[X]) (hL : ∀ p ∈ L, p.degree < k)
    (U : Finset F) :
    (oodCollisionSet L U s).card ≤ L.card.choose 2 * (k - 1) ^ s := by
  classical
  let pairSet : Finset F[X] → Finset (Fin s → F) := fun pair =>
    (Fintype.piFinset fun _ : Fin s => U).filter fun z =>
      ∃ p ∈ pair, ∃ q ∈ pair, p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r)
  have hsub : oodCollisionSet L U s ⊆ (L.powersetCard 2).biUnion pairSet := by
    intro z hz
    obtain ⟨hzU, p, hp, q, hq, hne, hev⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_biUnion.mpr ⟨{p, q},
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq),
        Finset.card_pair hne⟩,
      Finset.mem_filter.mpr ⟨hzU, p, Finset.mem_insert_self _ _, q,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hev⟩⟩
  calc (oodCollisionSet L U s).card
      ≤ ∑ pair ∈ L.powersetCard 2, (pairSet pair).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _pair ∈ L.powersetCard 2, (k - 1) ^ s := by
        refine Finset.sum_le_sum fun pair hpair => ?_
        obtain ⟨hpairL, hcard2⟩ := Finset.mem_powersetCard.mp hpair
        obtain ⟨p, q, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
        have hpair_sub : pairSet {p, q} ⊆
            Fintype.piFinset fun _ : Fin s => U.filter fun ζ => p.eval ζ = q.eval ζ := by
          intro z hz
          obtain ⟨hzU, a, ha, b, hb, hab, hev⟩ := Finset.mem_filter.mp hz
          rw [Fintype.mem_piFinset] at hzU ⊢
          intro r
          refine Finset.mem_filter.mpr ⟨hzU r, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hev r
          · exact (hev r).symm
          · exact absurd rfl hab
        have hpi : (Fintype.piFinset fun _ : Fin s => U.filter fun ζ => p.eval ζ = q.eval ζ).card =
            (U.filter fun ζ => p.eval ζ = q.eval ζ).card ^ s := by
          rw [Fintype.card_piFinset]
          simp
        exact (Finset.card_le_card hpair_sub).trans <| hpi.le.trans <|
          Nat.pow_le_pow_left
            (card_eval_eq_on_finset_le (hL p (hpairL (Finset.mem_insert_self _ _)))
              (hL q (hpairL (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hne U) s
    _ = L.card.choose 2 * (k - 1) ^ s := by simp [Finset.card_powersetCard]

omit [DecidableEq F] in
/-- **Uniform OOD `s`-sample collision probability bound:** under uniform `z : Fin s → F`, the
probability that two distinct polynomials in `L` agree on all `s` points is at most
`L.card.choose 2 * ((k - 1) / |F|) ^ s`. -/
theorem toOuterMeasure_oodCollision_le [Fintype F] {k s : ℕ} (L : Finset F[X])
    (hL : ∀ p ∈ L, p.degree < k) :
    (PMF.uniformOfFintype (Fin s → F)).toOuterMeasure
        {z | ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r)} ≤
      (L.card.choose 2 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ s := by
  classical
  have hpi_univ : (Fintype.piFinset fun _ : Fin s => (Finset.univ : Finset F)) = Finset.univ := by
    ext z; simp
  have hcard : (Finset.univ.filter fun z : Fin s → F =>
      ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r)).card ≤
      L.card.choose 2 * (k - 1) ^ s := by
    have hc := card_oodCollisionSet_le (s := s) L hL Finset.univ
    unfold oodCollisionSet at hc
    rwa [hpi_univ] at hc
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, ← mul_assoc]
  gcongr
  simpa only [Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ≥0∞)).mpr hcard

omit [DecidableEq F] in
/-- If `z` avoids OOD collisions on `L`, then at most one polynomial `p ∈ L` agrees with any
prover answer vector `y : Fin s → F` at `z`. -/
theorem unique_of_not_oodCollision {s : ℕ} {L : Finset F[X]} {z y : Fin s → F}
    (hsep : ¬∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r))
    {p q : F[X]} (hp : p ∈ L) (hq : q ∈ L)
    (hpy : ∀ r, p.eval (z r) = y r) (hqy : ∀ r, q.eval (z r) = y r) :
    p = q := by
  by_contra hne
  exact hsep ⟨p, hp, q, hq, hne, fun r => (hpy r).trans (hqy r).symm⟩

/-- **Unique-decoding OOD collision vanishing:** when `|ι| + k ≤ 2 * a`, `agreePolyList α k w a`
has size `≤ 1`, so its OOD collision probability is identically `0`. -/
theorem toOuterMeasure_oodCollision_eq_zero_of_unique [Fintype F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k a s : ℕ} (huniq : Fintype.card ι + k ≤ 2 * a)
    (w : ι → F) :
    (PMF.uniformOfFintype (Fin s → F)).toOuterMeasure
        {z | ∃ p ∈ agreePolyList α k w a, ∃ q ∈ agreePolyList α k w a,
          p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r)} = 0 := by
  refine le_antisymm ?_ zero_le
  have hle := toOuterMeasure_oodCollision_le (s := s) (agreePolyList α k w a)
    fun p hp => (mem_agreePolyList.mp hp).1
  have hcard : (agreePolyList α k w a).card ≤ 1 := card_agreePolyList_le_one_of_unique hα huniq w
  have hchoose : (agreePolyList α k w a).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simpa only [hchoose, Nat.cast_zero, zero_mul] using hle

/-- **Johnson-regime OOD collision bound:** plugging `FRI.card_agreePolyList_le_of_johnson` into
`toOuterMeasure_oodCollision_le` bounds OOD collisions by `C(ℓ_J, 2) * ((k - 1) / |F|) ^ s`. -/
theorem toOuterMeasure_oodCollision_le_of_johnson [Fintype F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k a s : ℕ}
    (hjohnson : Fintype.card ι * (k - 1) < a ^ 2) (w : ι → F) :
    let ℓ := (Fintype.card ι * (a - (k - 1))) / (a ^ 2 - Fintype.card ι * (k - 1))
    (PMF.uniformOfFintype (Fin s → F)).toOuterMeasure
        {z | ∃ p ∈ agreePolyList α k w a, ∃ q ∈ agreePolyList α k w a,
          p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r)} ≤
      (ℓ.choose 2 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ s := by
  intro ℓ
  have hle := toOuterMeasure_oodCollision_le (s := s) (agreePolyList α k w a)
    fun p hp => (mem_agreePolyList.mp hp).1
  cases k with
  | zero =>
    have hcard : (agreePolyList α 0 w a).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p hp q hq => ?_
      have hp0 : p = 0 := by
        by_contra hne
        have := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (mem_agreePolyList.mp hp).1
        omega
      have hq0 : q = 0 := by
        by_contra hne
        have := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (mem_agreePolyList.mp hq).1
        omega
      exact hp0.trans hq0.symm
    have hchoose : (agreePolyList α 0 w a).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose, Nat.cast_zero, zero_mul] at hle
    exact hle.trans zero_le
  | succ k' =>
    have hcard : (agreePolyList α (k' + 1) w a).card ≤ ℓ :=
      card_agreePolyList_le_of_johnson hα (Nat.succ_pos k') hjohnson w
    exact hle.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hcard))
      zero_le)

end OODSampling

/-! ### Section 2: Shift-Query Soundness and Constraint Combination Soundness -/

section ShiftAndCombine

variable {F : Type*} [Field F] [DecidableEq F]

/-- Set of `t`-tuples of shift query indices `q : Fin t → ι` on which polynomial `p` agrees with
word `u` at every queried point. -/
def shiftQueryPassSet {ι : Type*} [Fintype ι] (α : ι → F) (u : ι → F) (p : F[X]) (t : ℕ) :
    Finset (Fin t → ι) :=
  Finset.univ.filter fun q => ∀ j : Fin t, p.eval (α (q j)) = u (q j)

/-- Exact cardinality of `shiftQueryPassSet`: `(#{i | p(α i) = u i}) ^ t`. -/
theorem card_shiftQueryPassSet {ι : Type*} [Fintype ι] (α : ι → F) (u : ι → F) (p : F[X])
    (t : ℕ) :
    (shiftQueryPassSet α u p t).card =
      (Finset.univ.filter fun i : ι => p.eval (α i) = u i).card ^ t := by
  have heq : shiftQueryPassSet α u p t =
      Fintype.piFinset fun _ : Fin t => Finset.univ.filter fun i : ι => p.eval (α i) = u i := by
    ext q
    simp [shiftQueryPassSet, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  simp

/-- **Shift-query cardinality upper bound:** if `p` agrees with `u` on at most `B` indices, then
at most `B ^ t` query tuples pass all `t` shift checks. -/
theorem card_shiftQueryPassSet_le {ι : Type*} [Fintype ι] (α : ι → F) (u : ι → F) (p : F[X])
    {B t : ℕ} (hfar : (Finset.univ.filter fun i : ι => p.eval (α i) = u i).card ≤ B) :
    (shiftQueryPassSet α u p t).card ≤ B ^ t := by
  rw [card_shiftQueryPassSet]
  exact Nat.pow_le_pow_left hfar t

/-- **Shift-query probability bound:** under `t` independent uniform shift queries `q : Fin t → ι`,
a candidate polynomial agreeing with `u` on at most `B` points passes all `t` queries with
probability at most `(B / |ι|) ^ t`. -/
theorem toOuterMeasure_shiftQueryPass_le {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → F)
    (u : ι → F) (p : F[X]) {B t : ℕ}
    (hfar : (Finset.univ.filter fun i : ι => p.eval (α i) = u i).card ≤ B) :
    (PMF.uniformOfFintype (Fin t → ι)).toOuterMeasure
        {q | ∀ j : Fin t, p.eval (α (q j)) = u (q j)} ≤
      ((B : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)) ^ t := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  gcongr
  simpa only [shiftQueryPassSet, Set.mem_ofPred_eq, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ≥0∞)).mpr (card_shiftQueryPassSet_le α u p hfar)

/-- Set of combining scalars `γ ∈ U` for which some polynomial `p ∈ L` satisfies the power-batched
constraint `(combineWeights m w₀ pts γ, combineTargets σ₀ vals γ)`. -/
def combineBadSet (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F) {c : ℕ} (pts vals : Fin c → F)
    (L : Finset F[X]) (U : Finset F) : Finset F :=
  U.filter fun γ => ∃ p ∈ L,
    hypercubeWeightSum m (combineWeights m w₀ pts γ) p = combineTargets σ₀ vals γ

/-- **Constraint-combination cardinality bound:** if every `p ∈ L` has degree `< 2 ^ m` and fails
either `(w₀, σ₀)` or some evaluation claim `(pts j, vals j)`, then at most `L.card * c` combining
scalars `γ ∈ U` allow any `p ∈ L` to satisfy the batched constraint. -/
theorem card_combineBadSet_le (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F) {c : ℕ}
    (pts vals : Fin c → F) (L : Finset F[X]) (U : Finset F)
    (hdeg : ∀ p ∈ L, p.degree < (2 ^ m : ℕ))
    (hfail : ∀ p ∈ L, hypercubeWeightSum m w₀ p ≠ σ₀ ∨ ∃ j : Fin c, p.eval (pts j) ≠ vals j) :
    (combineBadSet m w₀ σ₀ pts vals L U).card ≤ L.card * c := by
  classical
  let badOf : F[X] → Finset F := fun p =>
    U.filter fun γ => hypercubeWeightSum m (combineWeights m w₀ pts γ) p = combineTargets σ₀ vals γ
  have hsub : combineBadSet m w₀ σ₀ pts vals L U ⊆ L.biUnion badOf := fun γ hγ => by
    obtain ⟨hγU, p, hpL, hsat⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_biUnion.mpr ⟨p, hpL, Finset.mem_filter.mpr ⟨hγU, hsat⟩⟩
  have hle : ∀ p ∈ L, (badOf p).card ≤ c := fun p hp => by
    let Q := constraintMismatchPoly m w₀ σ₀ pts vals p
    have hQne : Q ≠ 0 := constraintMismatchPoly_ne_zero m w₀ σ₀ pts vals p (hfail p hp)
    have hQdeg : Q.natDegree ≤ c :=
      (Polynomial.natDegree_le_iff_degree_le).mpr
        (degree_constraintMismatchPoly_le m w₀ σ₀ pts vals p)
    exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hQne fun γ hγ => by
      rw [← hypercubeWeightSum_combineWeights_sub m w₀ σ₀ pts vals (hdeg p hp) γ, sub_eq_zero]
      exact (Finset.mem_filter.mp hγ).2).trans hQdeg
  calc (combineBadSet m w₀ σ₀ pts vals L U).card
      ≤ (L.biUnion badOf).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ L, (badOf p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ L, c := Finset.sum_le_sum hle
    _ = L.card * c := by simp

omit [DecidableEq F] in
/-- **Constraint-combination probability bound:** under uniform `γ ← F`, if every `p ∈ L` fails at
least one constraint, some `p ∈ L` survives power-batching with probability at most
`(L.card * c) / |F|`. -/
theorem toOuterMeasure_combineBad_le [Fintype F] (m : ℕ) (w₀ : (Fin m → Bool) → F) (σ₀ : F)
    {c : ℕ} (pts vals : Fin c → F) (L : Finset F[X])
    (hdeg : ∀ p ∈ L, p.degree < (2 ^ m : ℕ))
    (hfail : ∀ p ∈ L, hypercubeWeightSum m w₀ p ≠ σ₀ ∨ ∃ j : Fin c, p.eval (pts j) ≠ vals j) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {γ | ∃ p ∈ L,
          hypercubeWeightSum m (combineWeights m w₀ pts γ) p = combineTargets σ₀ vals γ} ≤
      ((L.card * c : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  gcongr
  exact_mod_cast card_combineBadSet_le m w₀ σ₀ pts vals L Finset.univ hdeg hfail

/-- **Joint WHIR Shift-Query and Constraint-Combination Soundness Step:**
suppose `L` is a finite candidate list of degree-`< 2 ^ m` polynomials of size `≤ ℓ`, out-of-domain
samples `(z, y)` separate `L` (at most one `p* ∈ L` matches `y` on `z`), and the folded word
`u_fold` on `α_fold : ι → F` is `B`-agreement-far from `CRS[α_fold, m, w₀, σ₀]`. Then over
independent uniform `(q, γ) : (Fin t → ι) × F`, the probability that any `p ∈ L` satisfies the
combined OOD-plus-shift constraint is at most `(B / |ι|) ^ t + (ℓ * (s + t)) / |F|`. -/
theorem toOuterMeasure_shiftCombine_escape_le [Fintype F] {ι : Type*} [Fintype ι] [Nonempty ι]
    (m s t ℓ B : ℕ) (α_fold : ι → F) (u_fold : ι → F) (w₀ : (Fin m → Bool) → F) (σ₀ : F)
    (z y : Fin s → F) (L : Finset F[X])
    (hLdeg : ∀ p ∈ L, p.degree < (2 ^ m : ℕ)) (hLcard : L.card ≤ ℓ)
    (hsep : ¬∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ ∀ r : Fin s, p.eval (z r) = q.eval (z r))
    (hfar : ∀ p : F[X], p.degree < (2 ^ m : ℕ) → hypercubeWeightSum m w₀ p = σ₀ →
      (Finset.univ.filter fun i : ι => p.eval (α_fold i) = u_fold i).card ≤ B) :
    (PMF.uniformOfFintype ((Fin t → ι) × F)).toOuterMeasure
        {qg | ∃ p ∈ L,
          hypercubeWeightSum m
              (combineWeights m w₀ (Fin.append z (fun j => α_fold (qg.1 j))) qg.2) p =
            combineTargets σ₀ (Fin.append y (fun j => u_fold (qg.1 j))) qg.2} ≤
      ((B : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)) ^ t +
        ((ℓ * (s + t) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  let G : (Fin t → ι) → Prop := fun q =>
    ∀ p ∈ L, hypercubeWeightSum m w₀ p ≠ σ₀ ∨
      ∃ j : Fin (s + t),
        p.eval (Fin.append z (fun r => α_fold (q r)) j) ≠ Fin.append y (fun r => u_fold (q r)) j
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
    (Equiv.refl ((Fin t → ι) × F)) G _ ?_ ?_
  · by_cases hex : ∃ p ∈ L, hypercubeWeightSum m w₀ p = σ₀ ∧ ∀ r : Fin s, p.eval (z r) = y r
    · obtain ⟨pStar, hpStarL, hpStarW, hpStarOOD⟩ := hex
      have hsub : {q : Fin t → ι | ¬ G q} ⊆
          {q : Fin t → ι | ∀ j : Fin t, pStar.eval (α_fold (q j)) = u_fold (q j)} := by
        intro q hnotG
        simp only [Set.mem_ofPred_eq, G, not_forall, not_or, not_exists, not_not] at hnotG
        obtain ⟨p, hpL, hpW, hpAll⟩ := hnotG
        have hpOOD : ∀ r : Fin s, p.eval (z r) = y r := fun r => by
          simpa only [Fin.append_left] using hpAll (Fin.castAdd t r)
        have hpeq : p = pStar := unique_of_not_oodCollision hsep hpL hpStarL hpOOD hpStarOOD
        subst hpeq
        intro j
        simpa only [Fin.append_right] using hpAll (Fin.natAdd s j)
      exact (MeasureTheory.measure_mono hsub).trans
        (toOuterMeasure_shiftQueryPass_le α_fold u_fold pStar
          (hfar pStar (hLdeg pStar hpStarL) hpStarW))
    · have hempty : {q : Fin t → ι | ¬ G q} = ∅ := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro p hpL
        by_cases hw : hypercubeWeightSum m w₀ p = σ₀
        · right
          have hnoOOD : ¬∀ r : Fin s, p.eval (z r) = y r := fun hall => hex ⟨p, hpL, hw, hall⟩
          push Not at hnoOOD
          obtain ⟨r, hr⟩ := hnoOOD
          exact ⟨Fin.castAdd t r, by simpa only [Fin.append_left] using hr⟩
        · exact Or.inl hw
      rw [hempty]
      exact (MeasureTheory.OuterMeasure.empty _).trans_le zero_le
  · intro q hGq
    exact (toOuterMeasure_combineBad_le m w₀ σ₀
        (Fin.append z (fun j => α_fold (q j))) (Fin.append y (fun j => u_fold (q j))) L hLdeg
        hGq).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_right (s + t) hLcard)) _)

end ShiftAndCombine

/-! ### Concrete Non-Vacuity Witness over `ZMod 17` -/

private example :
    ∃ _ : Fact (Nat.Prime 17),
      ∀ u : Fin 4 → ZMod 17,
        let α4 : Fin 4 → ZMod 17 := cosetPoint (1 : ZMod 17) (4 : ZMod 17) 4
        (PMF.uniformOfFintype (Fin 2 → ZMod 17)).toOuterMeasure
          {z | ∃ p ∈ agreePolyList α4 2 u 3, ∃ q ∈ agreePolyList α4 2 u 3,
            p ≠ q ∧ ∀ r : Fin 2, p.eval (z r) = q.eval (z r)} = 0 := by
  have hprim4 : IsPrimitiveRoot (4 : ZMod 17) 4 :=
    IsPrimitiveRoot.mk_of_lt (4 : ZMod 17) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h1_ne : (1 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨this, fun u => ?_⟩
  exact toOuterMeasure_oodCollision_eq_zero_of_unique
    (cosetPoint_injective h1_ne hprim4) (k := 2) (a := 3) (by decide) u

end Cslib.Crypto.Protocols.WHIR
