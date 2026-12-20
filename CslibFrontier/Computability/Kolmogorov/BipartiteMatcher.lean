/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.UniversalHash
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Unique-Neighbor Bipartite Expanders, Collision Avoidance, and Online Layered Bipartite Matchers

This module formalizes logarithmic-seed bipartite vertex-expansion, hash-family collision avoidance,
and online layered bipartite matching tools used to prove Muchnik's conditional Kolmogorov
compression theorem [Muchnik][Muchnik2002] (in the combinatorial online-matching formulation of
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011]):

1. **Collision-avoidance hash families and unique-neighbor bipartite expanders:** Given a hash
   family `h : Seed → U → W`, a seed `s` isolates `x` within a target set `T` (`IsIsolatedIn`) when
   no other element of `T` shares `h s x`. Small-set lossless vertex expansion in the seed-tagged
   bipartite graph (`IsUniqueNeighborExpander`) implies collision avoidance (`IsCollisionAvoiding`)
   by double counting (`two_mul_card_hashNeighborhood_le`), guaranteeing an isolated element in
   every nonempty `T` with `|T| ≤ K` (unlike statistical-distance `(K, ε)`-extractors such as
   `Cslib.Probability.IsExtractor` or
   [Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011],
   which instead bound output distance to uniform for sets of size at least `K`). We prove by the
   probabilistic method that unique-neighbor bipartite expanders on `BitString n` with `2 * (n + 4)`
   seeds and output space `Fin (8 * 2 ^ k)` exist for all `n, k` (`exists_isUniqueNeighborExpander`,
   `exists_isCollisionAvoiding`), and bridge two-universal hash families to per-element target-set
   isolation (`IsTwoUniversal.exists_isolatedIn`).
2. **Halving bipartite expanders and online layered bipartite matchers:** A `(K, L)`-halving
   expander (`IsHalvingExpander`) ensures that at most `L` left vertices can have all `D` of their
   neighbors trapped in any right-side set of size at most `K`. Indexing `n`-bit inputs by
   `Fin (2 ^ n)` for computable finite-table manipulation, we establish by elementary finite
   counting that `(2 ^ j, 2 ^ (j - 1))`-halving expanders of left degree `n + 5` and right size
   `4 * 2 ^ j` exist for all `n` and `j ≥ 1` (`exists_isHalvingExpander_fin`), sharpening the
   polynomial-degree layers of [Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011] to
   degree `n + 5` and constant blowup `4`. Stacking `k` layers yields a `LayeredMatcher n k` whose
   deterministic greedy online algorithm `onlineLayeredMatch` assigns every element of any
   duplicate-free online stream of length at most `2 ^ k` a unique `(k + 3)`-bit label
   (`encodeMatchedLabel`) and an `O(log n)`-bit edge hint, with online prefix monotonicity
   (`onlineLayeredMatch_mem_of_prefix`, `onlineLayeredMatch_spec`).

## Main definitions

* `Cslib.Kolmogorov.IsIsolatedIn`, `Cslib.Kolmogorov.HasUniqueWitness`,
  `Cslib.Kolmogorov.IsCollisionAvoiding`: target-set isolation and collision avoidance.
* `Cslib.Kolmogorov.hashNeighborhood`, `Cslib.Kolmogorov.IsUniqueNeighborExpander`: seed-tagged
  small-set unique-neighbor bipartite vertex expansion.
* `Cslib.Kolmogorov.IsHalvingExpander`, `Cslib.Kolmogorov.LayeredMatcher`: halving bipartite
  expanders and layered online bipartite matchers.
* `Cslib.Kolmogorov.greedyLayerMatch`, `Cslib.Kolmogorov.MatchedLabel`,
  `Cslib.Kolmogorov.MatchedLabel.castSucc`, `Cslib.Kolmogorov.encodeMatchedLabel`,
  `Cslib.Kolmogorov.onlineLayeredMatch`: deterministic online layered bipartite matching and its
  injective `(k + 3)`-bit label encoding.

## Main results

* `Cslib.Kolmogorov.two_mul_card_hashNeighborhood_le`,
  `Cslib.Kolmogorov.IsUniqueNeighborExpander.isCollisionAvoiding`: lossless expansion implies every
  small target set has a uniquely hashed witness.
* `Cslib.Kolmogorov.exists_isUniqueNeighborExpander`,
  `Cslib.Kolmogorov.exists_isCollisionAvoiding`: probabilistic existence of logarithmic-seed
  unique-neighbor bipartite expanders and collision-avoidance hash families.
* `Cslib.Kolmogorov.IsTwoUniversal.exists_isolatedIn`: target-set isolation for two-universal hash
  families.
* `Cslib.Kolmogorov.exists_isHalvingExpander_fin`, `Cslib.Kolmogorov.exists_layeredMatcher`:
  existence of halving bipartite expanders and layered online bipartite matchers.
* `Cslib.Kolmogorov.greedyLayerMatch_prefix`,
  `Cslib.Kolmogorov.greedyLayerMatch_overflow_length_le`,
  `Cslib.Kolmogorov.encodeMatchedLabel_lt`, `Cslib.Kolmogorov.encodeMatchedLabel_injective`,
  `Cslib.Kolmogorov.MatchedLabel.castSucc_injective`,
  `Cslib.Kolmogorov.onlineLayeredMatch_mem_of_prefix`, `Cslib.Kolmogorov.onlineLayeredMatch_spec`:
  soundness, completeness, label injectivity, and online prefix consistency.

## References

* [A. A. Muchnik, *Conditional complexity and codes*][Muchnik2002]
* [D. Musatov, A. Romashchenko, and A. Shen, *Variations on Muchnik's Conditional Complexity
  Theorem*][MusatovRomashchenkoShen2011]
-/

@[expose] public section

namespace Cslib.Kolmogorov

/-! ### Collision-avoidance hash families and unique-neighbor bipartite expanders -/

/-- Seed `s` uniquely hashes (isolates) `x` within target set `T`: no other element of `T` shares
the hash value `h s x`. -/
def IsIsolatedIn {Seed U W : Type*} (h : Seed → U → W) (T : Finset U) (x : U) (s : Seed) :
    Prop :=
  ∀ z ∈ T, h s z = h s x → z = x

/-- Target set `T` contains at least one element `x` that is uniquely hashed by some seed `s`. -/
def HasUniqueWitness {Seed U W : Type*} (h : Seed → U → W) (T : Finset U) : Prop :=
  ∃ x ∈ T, ∃ s : Seed, IsIsolatedIn h T x s

/-- A hash family `h : Seed → U → W` is **collision-avoiding** for sets of size at most `K` when
every nonempty target set `T` with `|T| ≤ K` has a uniquely hashed witness. -/
def IsCollisionAvoiding {Seed U W : Type*} (h : Seed → U → W) (K : ℕ) : Prop :=
  ∀ T : Finset U, T.Nonempty → T.card ≤ K → HasUniqueWitness h T

/-- The seed-tagged bipartite neighborhood `{(s, h s x) | x ∈ T, s : Seed}` of a target set `T`
under a hash family `h : Seed → U → W`. -/
def hashNeighborhood {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed] [DecidableEq W]
    (h : Seed → U → W) (T : Finset U) : Finset (Seed × W) :=
  (T ×ˢ (Finset.univ : Finset Seed)).image fun p => (p.2, h p.2 p.1)

/-- A hash family `h : Seed → U → W` is a **unique-neighbor bipartite expander** up to size `K`
when every nonempty target set `T` of size at most `K` expands strictly beyond half of its
incident edges in the seed-tagged bipartite graph: `|Seed| * |T| < 2 * |N(T)|`. -/
def IsUniqueNeighborExpander {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed] [DecidableEq W]
    (h : Seed → U → W) (K : ℕ) : Prop :=
  ∀ T : Finset U, T.Nonempty → T.card ≤ K →
    Fintype.card Seed * T.card < 2 * (hashNeighborhood h T).card

open scoped Classical in
/-- **Double-counting bound for unique neighbors:** in the seed-tagged bipartite graph of `h` on
`T`, twice the neighborhood size is at most the total number of incident edges `|Seed| * |T|` plus
the number of isolated `(x, s)` pairs. -/
theorem two_mul_card_hashNeighborhood_le {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed]
    [DecidableEq W] (h : Seed → U → W) (T : Finset U) :
    2 * (hashNeighborhood h T).card ≤
      Fintype.card Seed * T.card +
        ((T ×ˢ (Finset.univ : Finset Seed)).filter
          fun p : U × Seed => IsIsolatedIn h T p.1 p.2).card := by
  classical
  let E : Finset (U × Seed) := T ×ˢ (Finset.univ : Finset Seed)
  let f : U × Seed → Seed × W := fun p => (p.2, h p.2 p.1)
  let uniq : Finset (U × Seed) := E.filter fun p => IsIsolatedIn h T p.1 p.2
  have hpoint : ∀ v ∈ E.image f,
      2 ≤ (E.filter fun p => f p = v).card + if v ∈ uniq.image f then 1 else 0 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 1 ≤ (E.filter fun q => f q = f p).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    by_cases h1 : (E.filter fun q => f q = f p).card = 1
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      obtain ⟨hqE, hfq⟩ := Finset.mem_filter.mp (hq ▸ Finset.mem_singleton_self q)
      have hiso : IsIsolatedIn h T q.1 q.2 := fun z hz hhz =>
        congrArg Prod.fst <| Finset.mem_singleton.mp <| hq ▸
          show (z, q.2) ∈ E.filter fun r => f r = f p from
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, by
              simpa [f, hhz] using hfq⟩
      have hmem : f p ∈ uniq.image f :=
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqE, hiso⟩, hfq⟩
      simp [h1, hmem]
    · omega
  calc 2 * (hashNeighborhood h T).card
      = ∑ _v ∈ E.image f, 2 := by rw [hashNeighborhood, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ E.image f, ((E.filter fun p => f p = v).card + if v ∈ uniq.image f then 1 else 0) :=
        Finset.sum_le_sum hpoint
    _ = E.card + (E.image f ∩ uniq.image f).card := by
        rw [Finset.sum_add_distrib,
          ← Finset.card_eq_sum_card_fiberwise (fun _ hp => Finset.mem_image_of_mem f hp),
          Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ Fintype.card Seed * T.card + uniq.card := by
        have hE : E.card = Fintype.card Seed * T.card := by simp [E, Finset.card_product, mul_comm]
        have hU : (E.image f ∩ uniq.image f).card ≤ uniq.card :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
        omega

/-- Every unique-neighbor bipartite expander is a collision-avoiding hash family: every nonempty
target set of size at most `K` has a uniquely hashed witness. -/
theorem IsUniqueNeighborExpander.isCollisionAvoiding {Seed U W : Type*} [Fintype Seed]
    [DecidableEq Seed] [DecidableEq W] {h : Seed → U → W} {K : ℕ}
    (hexp : IsUniqueNeighborExpander h K) : IsCollisionAvoiding h K := by
  classical
  intro T hTne hTcard
  have hpos : 0 < ((T ×ˢ (Finset.univ : Finset Seed)).filter
      fun p : U × Seed => IsIsolatedIn h T p.1 p.2).card := by
    have := hexp T hTne hTcard
    have := two_mul_card_hashNeighborhood_le h T
    omega
  obtain ⟨⟨x, s⟩, hxs⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hxs
  exact ⟨x, hxs.1, s, hxs.2⟩

/-- **Two-universal hashing isolates every member of a small target set:** for any two-universal
hash family with `|T| ≤ |Output|`, every element `x ∈ T` admits a seed isolating it inside `T`. -/
theorem IsTwoUniversal.exists_isolatedIn {Seed Input Output : Type*} [Finite Seed]
    [Fintype Output] {seed : PMF Seed} {hash : Seed → Input → Output}
    (hhash : Cslib.Probability.IsTwoUniversal seed hash) {T : Finset Input} {x : Input}
    (hx : x ∈ T) (hcard : T.card ≤ Fintype.card Output) :
    ∃ s : Seed, IsIsolatedIn hash T x s := by
  classical
  have := Fintype.ofFinite Seed
  by_contra hno
  simp only [IsIsolatedIn, not_exists, not_forall] at hno
  have hall : ∀ s : Seed, ∃ z ∈ T, z ≠ x ∧ hash s z = hash s x := fun s =>
    let ⟨z, hz, heq, hne⟩ := hno s
    ⟨z, hz, hne, heq⟩
  have hbound := hhash.collision_with_set_le T x
  simp only [hall, ↓reduceIte, Cslib.Probability.PMF.sum_toReal] at hbound
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
  have herase : (T.erase x).card < Fintype.card Output := by
    rw [Finset.card_erase_of_mem hx]
    omega
  have : ((T.erase x).card : ℝ) / Fintype.card Output < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr herase)
  linarith

/-! ### Probabilistic existence of logarithmic-seed unique-neighbor bipartite expanders -/

private theorem card_filter_maps_into_box {U : Type*} [Fintype U] [DecidableEq U]
    {D M : ℕ} (T : Finset U) (B : Finset (Fin D × Fin M)) :
    (Finset.univ.filter fun h : Fin D → U → Fin M =>
      ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card =
      (∏ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card) ^ T.card *
        M ^ (D * (Fintype.card U - T.card)) := by
  classical
  let slice : Fin D → Finset (Fin M) := fun s => Finset.univ.filter fun w => (s, w) ∈ B
  have heq : (Finset.univ.filter fun h : Fin D → U → Fin M =>
      ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B) =
      Fintype.piFinset fun s =>
        Fintype.piFinset fun x => if x ∈ T then slice s else Finset.univ := by
    ext h
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun hh s x => by split_ifs with hx <;> simp [hx, hh],
      fun hh x hx s => by simpa [hx] using hh s x⟩
  rw [heq, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, apply_ite Finset.card, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_mul_distrib, Finset.prod_pow, ← pow_mul]
  rw [show (Finset.univ.filter fun x : U => x ∉ T).card = Fintype.card U - T.card by
    simp [← Finset.sdiff_eq_filter, Finset.card_sdiff], mul_comm D]

/-- Real upper bound on the number of hash families `Fin (2 * d) → BitString n → Fin M` sending
every `(s, h s x)` for `x ∈ T` (with `|T| = a ≤ 2 ^ n`) into a prescribed box `B` of size `d * a`,
via slice counting and AM–GM. -/
private theorem card_filter_maps_into_box_le_real {n d M a : ℕ} (hd : 0 < d) (hM : 0 < M)
    (han : a ≤ 2 ^ n) {T : Finset (BitString n)} (hT : T.card = a)
    {B : Finset (Fin (2 * d) × Fin M)} (hB : B.card = d * a) :
    ((Finset.univ.filter fun h : Fin (2 * d) → BitString n → Fin M =>
      ∀ x ∈ T, ∀ s : Fin (2 * d), (s, h s x) ∈ B).card : ℝ) ≤
      (Fintype.card (Fin (2 * d) → BitString n → Fin M) : ℝ) *
        ((a : ℝ) / (2 * M)) ^ (2 * d * a) := by
  classical
  let D := 2 * d
  let b : Fin D → ℕ := fun s => (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card
  have hsum : ∑ s : Fin D, b s = d * a := by
    simp only [b, Finset.card_filter]
    rw [← Fintype.sum_prod_type (f := fun p : Fin D × Fin M => if p ∈ B then 1 else 0)]
    simp [hB]
  have hprod_le : (∏ s : Fin D, (b s : ℝ)) ≤ ((a : ℝ) / 2) ^ D := by
    have ham := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin D))
      (fun _ => 1) (fun s => (b s : ℝ)) (fun _ _ => zero_le_one)
      (by simp [D, hd]) (fun _ _ => by positivity)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Nat.cast_sum, hsum] at ham
    have hpow := pow_le_pow_left₀ (by positivity) ham D
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity),
      Real.rpow_one] at hpow
    refine hpow.trans_eq (congrArg (· ^ D) ?_)
    push_cast [D]
    field_simp
  have hcard : Fintype.card (BitString n) = 2 ^ n := by simp
  have hrhs : (Fintype.card (Fin D → BitString n → Fin M) : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a) =
      (((a : ℝ) / 2) ^ D) ^ a * (M : ℝ) ^ (D * (2 ^ n - a)) := by
    have hH : Fintype.card (Fin D → BitString n → Fin M) = M ^ (D * 2 ^ n) := by
      simp [← pow_mul, mul_comm]
    rw [show (Fintype.card (Fin D → BitString n → Fin M) : ℝ) = (M : ℝ) ^ (D * 2 ^ n) from by
        exact_mod_cast hH,
      show D * 2 ^ n = D * a + D * (2 ^ n - a) by rw [← mul_add, Nat.add_sub_of_le han],
      pow_add, mul_right_comm, ← mul_pow, ← pow_mul]
    congr 2
    field_simp
  rw [card_filter_maps_into_box T B, hT, hcard, hrhs]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  gcongr

/-- Binomial coefficient times collision-probability factor at target size `a ≤ 2 ^ k` is at most
`(1 / 2) ^ a` for `d = n + 4`, `D = 2 * d`, and `M = 8 * 2 ^ k`. -/
private theorem choose_mul_prob_le_half_pow {n k a : ℕ} (hak : a ≤ 2 ^ k) :
    let d := n + 4
    let D := 2 * d
    let M := 8 * 2 ^ k
    ((2 ^ n).choose a : ℝ) * ((D * M).choose (d * a) : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a) ≤
      ((1 : ℝ) / 2) ^ a := by
  intro d D M
  let r : ℕ := d * a
  have hbase : (2 : ℝ) ^ n * (3 * (a : ℝ) / (2 * M)) ^ d ≤ (1 : ℝ) / 2 := by
    have hfrac : 3 * (a : ℝ) / (2 * M) ≤ (1 : ℝ) / 4 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast [M]
      linarith [show (a : ℝ) ≤ (2 : ℝ) ^ k by exact_mod_cast hak]
    calc (2 : ℝ) ^ n * (3 * (a : ℝ) / (2 * M)) ^ d
        ≤ (2 : ℝ) ^ n * ((1 : ℝ) / 4) ^ d := by gcongr
      _ ≤ (1 : ℝ) / 2 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
            show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ, one_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hDM : ((D * M : ℕ) : ℝ) * ((a : ℝ) / (2 * M)) = (r : ℝ) := by
    have hMne : (M : ℝ) ≠ 0 := by positivity
    push_cast [D, r]
    field_simp [hMne]
  calc ((2 ^ n).choose a : ℝ) * ((D * M).choose r : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a)
      ≤ ((2 : ℝ) ^ n) ^ a * (((D * M : ℕ) : ℝ) ^ r / r.factorial) *
          ((a : ℝ) / (2 * M)) ^ (D * a) := by
          gcongr
          · exact_mod_cast Nat.choose_le_pow (2 ^ n) a
          · exact Nat.choose_le_pow_div r (D * M)
    _ = ((2 : ℝ) ^ n) ^ a * (((r : ℝ) ^ r / r.factorial) * ((a : ℝ) / (2 * M)) ^ r) := by
          have hDa : D * a = r + r := by
            dsimp only [D, r]
            ring
          rw [hDa, pow_add, ← hDM, mul_pow]
          ring
    _ ≤ ((2 : ℝ) ^ n) ^ a * ((3 : ℝ) ^ r * ((a : ℝ) / (2 * M)) ^ r) := by
          gcongr
          refine (Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r).trans ?_
          rw [← Real.exp_one_pow]
          gcongr
          linarith [Real.exp_one_lt_d9]
    _ = ((2 : ℝ) ^ n * (3 * (a : ℝ) / (2 * M)) ^ d) ^ a := by
          rw [← mul_pow, mul_div_assoc', show r = d * a from rfl, pow_mul, ← mul_pow]
    _ ≤ ((1 : ℝ) / 2) ^ a := by gcongr

/-- **Existence of logarithmic-seed unique-neighbor bipartite expanders:** for every `n` and `k`,
there exists a hash family `h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k)` (seed count
`2 * (n + 4)` of length `O(log n)`, output length `k + 3`) satisfying
`IsUniqueNeighborExpander h (2 ^ k)`, and hence `IsCollisionAvoiding h (2 ^ k)`. Proved by a
first-moment counting and AM–GM bound over all `D`-regular bipartite families with `D = 2 * (n + 4)`
and `M = 8 * 2 ^ k` (this establishes small-set unique-neighbor vertex expansion for `|T| ≤ 2 ^ k`,
not a statistical-distance `(K, ε)`-extractor as in
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011]). -/
theorem exists_isUniqueNeighborExpander (n k : ℕ) :
    ∃ h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k),
      IsUniqueNeighborExpander h (2 ^ k) := by
  classical
  let d : ℕ := n + 4
  let M : ℕ := 8 * 2 ^ k
  let H := Fin (2 * d) → BitString n → Fin M
  let I := Finset.Ico 1 (min (2 ^ k) (2 ^ n) + 1)
  let Bad : Finset H := Finset.univ.filter fun h => ¬ IsUniqueNeighborExpander h (2 ^ k)
  let BadAt : ℕ → Finset H := fun a =>
    ((Finset.univ : Finset (BitString n)).powersetCard a).biUnion fun T =>
      ((Finset.univ : Finset (Fin (2 * d) × Fin M)).powersetCard (d * a)).biUnion fun B =>
        Finset.univ.filter fun h : H => ∀ x ∈ T, ∀ s : Fin (2 * d), (s, h s x) ∈ B
  have hBad_sub : Bad ⊆ I.biUnion BadAt := fun h hh => by
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, IsUniqueNeighborExpander,
      not_forall, not_lt, Fintype.card_fin] at hh
    obtain ⟨T, hTne, hTle, hexp⟩ := hh
    obtain ⟨B, hsubB, hBcard⟩ := Finset.exists_superset_card_eq
      (show (hashNeighborhood h T).card ≤ d * T.card by nlinarith)
      (show d * T.card ≤ Fintype.card (Fin (2 * d) × Fin M) by
        simpa using Nat.mul_le_mul (by omega) (hTle.trans (by omega)))
    simp only [BadAt, I, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_powersetCard,
      Finset.mem_filter, Finset.mem_univ, Finset.subset_univ, true_and]
    exact ⟨T.card, ⟨Finset.card_pos.mpr hTne,
      Nat.lt_succ_of_le (le_min hTle (by simpa using T.card_le_univ))⟩, T, rfl, B, hBcard,
      fun x hx s => hsubB
        (Finset.mem_image.mpr ⟨(x, s), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)⟩
  have hBadAt_le : ∀ a ∈ I, ((BadAt a).card : ℝ) ≤ (Fintype.card H : ℝ) * ((1 : ℝ) / 2) ^ a :=
    fun a ha => by
    have hamax : a ≤ min (2 ^ k) (2 ^ n) := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ha).2
    have hstep : ((BadAt a).card : ℝ) ≤
        ∑ _T ∈ (Finset.univ : Finset (BitString n)).powersetCard a,
          ∑ _B ∈ (Finset.univ : Finset (Fin (2 * d) × Fin M)).powersetCard (d * a),
            ((Fintype.card H : ℝ) * ((a : ℝ) / (2 * M)) ^ (2 * d * a)) :=
      (Nat.cast_le.mpr (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))).trans <| by
        push_cast
        exact Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun B hB =>
          card_filter_maps_into_box_le_real (by omega) (by positivity)
            (hamax.trans (min_le_right _ _)) (Finset.mem_powersetCard.mp hT).2
            (Finset.mem_powersetCard.mp hB).2
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hstep
    exact (hstep.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (choose_mul_prob_le_half_pow (hamax.trans (min_le_left _ _)))
        (Nat.cast_nonneg _))
  have : Nonempty H := ⟨fun _ _ => ⟨0, by positivity⟩⟩
  have hgeom : ∑ a ∈ I, ((1 : ℝ) / 2) ^ a < 1 := by
    rw [geom_sum_Ico (by norm_num) (Nat.succ_pos _), pow_one, div_lt_iff_of_neg (by norm_num)]
    have : (0 : ℝ) < ((1 : ℝ) / 2) ^ (min (2 ^ k) (2 ^ n)).succ := by positivity
    linarith
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card H : ℝ) :=
    calc (Bad.card : ℝ)
        ≤ ∑ a ∈ I, ((BadAt a).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
      _ ≤ (Fintype.card H : ℝ) * ∑ a ∈ I, ((1 : ℝ) / 2) ^ a := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hBadAt_le
      _ < (Fintype.card H : ℝ) :=
          mul_lt_of_lt_one_right (Nat.cast_pos.mpr Fintype.card_pos) hgeom
  obtain ⟨h, _, hhnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show Bad.card < (Finset.univ : Finset H).card by
      exact_mod_cast (Finset.card_univ (α := H) ▸ hBad_lt))
  exact ⟨h, by simpa [Bad] using hhnot⟩

/-- For every `n` and `k`, there exists a collision-avoiding hash family with `2 * (n + 4)` seeds
and `8 * 2 ^ k` outputs: every nonempty target set of size at most `2 ^ k` has a uniquely hashed
witness. -/
theorem exists_isCollisionAvoiding (n k : ℕ) :
    ∃ h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k),
      IsCollisionAvoiding h (2 ^ k) :=
  let ⟨h, hh⟩ := exists_isUniqueNeighborExpander n k
  ⟨h, hh.isCollisionAvoiding⟩

/-! ### Halving bipartite expanders and online layered bipartite matchers -/

open scoped Classical in
/-- A `D`-regular bipartite graph `h : Fin D → U → W` is a **`(K, L)`-halving expander** if
whenever at most `K` right vertices are occupied (`B.card ≤ K`), at most `L` left vertices have
all `D` of their neighbors trapped inside `B`. -/
def IsHalvingExpander {U W : Type*} [Fintype U] {D : ℕ}
    (h : Fin D → U → W) (K L : ℕ) : Prop :=
  ∀ B : Finset W, B.card ≤ K →
    (Finset.univ.filter fun x : U => ∀ s : Fin D, h s x ∈ B).card ≤ L

/-- Exact count of `D`-regular maps `Fin D → Fin N → Fin M` trapping a subset `A` of size `a`
inside a subset `B` of size `K`. -/
private theorem card_filter_maps_trapped_eq {D N M a K : ℕ}
    {A : Finset (Fin N)} (hA : A.card = a) {B : Finset (Fin M)} (hB : B.card = K) :
    (Finset.univ.filter fun h : Fin D → Fin N → Fin M => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B).card =
      K ^ (D * a) * M ^ (D * (N - a)) := by
  classical
  have h := card_filter_maps_into_box A ((Finset.univ : Finset (Fin D)) ×ˢ B)
  simpa [hA, hB, Finset.filter_mem_eq_inter, Finset.univ_inter, ← pow_mul] using h

/-- **Elementary counting existence of halving bipartite expanders:** for all `n` and `j ≥ 1`, there
exists a `(2 ^ j, 2 ^ (j - 1))`-halving expander from `Fin (2 ^ n)` to `Fin (4 * 2 ^ j)` of left
degree `n + 5` (sharpening the single-layer online-matching graph of [Muchnik][Muchnik2002] and
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011] to logarithmic-seed degree `n + 5`
and constant blowup `4` per layer). -/
theorem exists_isHalvingExpander_fin (n j : ℕ) (hj : 1 ≤ j) :
    ∃ h : Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ j),
      IsHalvingExpander h (2 ^ j) (2 ^ (j - 1)) := by
  classical
  let D : ℕ := n + 5
  let K : ℕ := 2 ^ j
  let L : ℕ := 2 ^ (j - 1)
  let M : ℕ := 4 * K
  let N : ℕ := 2 ^ n
  by_cases hLN : N ≤ L
  · exact ⟨fun _ _ => ⟨0, by positivity⟩, fun _ _ =>
      (Finset.card_le_univ _).trans (by simpa [N] using hLN)⟩
  · have hL1_le_N : L + 1 ≤ N := by omega
    let H := Fin D → Fin N → Fin M
    let Bad : Finset H := Finset.univ.filter fun h => ¬ IsHalvingExpander h K L
    have hBad_sub : Bad ⊆
        ((Finset.univ : Finset (Fin N)).powersetCard (L + 1)).biUnion fun A =>
          ((Finset.univ : Finset (Fin M)).powersetCard K).biUnion fun B =>
            Finset.univ.filter fun h : H => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B := fun h hh => by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, IsHalvingExpander,
        not_forall, not_le] at hh
      obtain ⟨B₀, hB₀card, hAgt⟩ := hh
      obtain ⟨B, hB₀sub, hBcard⟩ := Finset.exists_superset_card_eq hB₀card
        (show K ≤ Fintype.card (Fin M) by
          simpa [M] using Nat.le_mul_of_pos_left K (by norm_num : 0 < 4))
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hAgt)
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_univ, Finset.subset_univ, true_and]
      exact ⟨A, hAcard, B, hBcard, fun x hx s =>
        hB₀sub ((by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hAsub hx :
          ∀ s : Fin D, h s x ∈ B₀) s)⟩
    have hBad_card : Bad.card ≤
        N.choose (L + 1) * M.choose K * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) :=
      ((Finset.card_le_card hBad_sub).trans
        (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))).trans_eq
        (by
          rw [Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB =>
            card_filter_maps_trapped_eq (Finset.mem_powersetCard.mp hA).2
              (Finset.mem_powersetCard.mp hB).2]
          simp [Finset.sum_const, Finset.card_powersetCard, mul_assoc])
    have hcoeff_lt : N.choose (L + 1) * M.choose K < 2 ^ (2 * D * (L + 1)) := by
      have h1 : N.choose (L + 1) ≤ 2 ^ (n * (L + 1)) := by
        simpa [N, pow_mul] using Nat.choose_le_pow N (L + 1)
      have hM_eq : M = 8 * L := by
        have : K = 2 * L := by rw [show K = 2 ^ j from rfl, show L = 2 ^ (j - 1) from rfl,
          ← pow_succ', Nat.sub_add_cancel hj]
        omega
      have hLpos : 1 ≤ L := Nat.one_le_two_pow
      have hsum_lt : n * (L + 1) + 8 * L < 2 * D * (L + 1) := by
        dsimp only [D]
        nlinarith
      exact ((Nat.mul_le_mul h1 (hM_eq ▸ Nat.choose_le_two_pow M K)).trans_eq
        (pow_add 2 _ _).symm).trans_lt (Nat.pow_lt_pow_right (by omega) hsum_lt)
    have hHcard : (Finset.univ : Finset H).card =
        2 ^ (2 * D * (L + 1)) * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) := by
      rw [Finset.card_univ, show Fintype.card H = M ^ (D * (L + 1) + D * (N - (L + 1))) by
        rw [← mul_add, Nat.add_sub_of_le hL1_le_N]
        simp [H, ← pow_mul, mul_comm], pow_add]
      dsimp only [M]
      rw [mul_pow, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← mul_assoc, mul_assoc]
    obtain ⟨h, _, hhnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (hBad_card.trans_lt (hHcard ▸ Nat.mul_lt_mul_of_pos_right hcoeff_lt (by positivity)))
    exact ⟨h, by simpa [Bad] using hhnot⟩

/-- Single-step accumulator update for `greedyLayerMatch`: match `x` to its first unoccupied
neighbor `g s x` in `Fin D`, or append `x` to the overflow list if all `D` neighbors are occupied.
-/
def greedyLayerMatchStep {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (state : List (U × Fin D × W) × List U × List W) (x : U) :
    List (U × Fin D × W) × List U × List W :=
  let (matched, ovf, used) := state
  match (List.finRange D).find? (fun s => decide (g s x ∉ used)) with
  | some s => (matched ++ [(x, s, g s x)], ovf, used ++ [g s x])
  | none => (matched, ovf ++ [x], used)

/-- **Greedy online single-layer matching:** processes an online stream `xs` from left to right,
returning `(matched, overflow)`. -/
def greedyLayerMatch {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (xs : List U) : List (U × Fin D × W) × List U :=
  let (matched, ovf, _) := xs.foldl (greedyLayerMatchStep g) ([], [], [])
  (matched, ovf)

/-- **Online prefix consistency of `greedyLayerMatch`:** extending the input stream extends both
the matched list and the overflow stream by appending at the right. -/
theorem greedyLayerMatch_prefix {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) {xs ys : List U} (hpre : xs <+: ys) :
    (greedyLayerMatch g xs).1 <+: (greedyLayerMatch g ys).1 ∧
      (greedyLayerMatch g xs).2 <+: (greedyLayerMatch g ys).2 := by
  obtain ⟨zs, rfl⟩ := hpre
  simp only [greedyLayerMatch, List.foldl_append]
  generalize xs.foldl (greedyLayerMatchStep g) ([], [], []) = st
  induction zs using List.reverseRecOn with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | append_singleton zs z ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, greedyLayerMatchStep]
    cases (List.finRange D).find?
        (fun s => decide (g s z ∉ (zs.foldl (greedyLayerMatchStep g) st).2.2)) with
    | none => exact ⟨ih.1, ih.2.trans (List.prefix_append _ _)⟩
    | some s => exact ⟨ih.1.trans (List.prefix_append _ _), ih.2⟩

private structure GreedyStateInv {U W : Type*} {D : ℕ} (g : Fin D → U → W) (xs : List U)
    (st : List (U × Fin D × W) × List U × List W) : Prop where
  used_eq : st.2.2 = st.1.map fun t => t.2.2
  nodup_right : (st.1.map fun t => t.2.2).Nodup
  edges : ∀ t ∈ st.1, g t.2.1 t.1 = t.2.2
  cover : ∀ x ∈ xs, (∃ s w, (x, s, w) ∈ st.1) ∨ x ∈ st.2.1
  sound_left : ∀ t ∈ st.1, t.1 ∈ xs
  sound_ovf : ∀ x ∈ st.2.1, x ∈ xs
  trapped : ∀ x ∈ st.2.1, ∀ s : Fin D, g s x ∈ st.2.2
  len_sum : st.1.length + st.2.1.length = xs.length
  nodup_ovf : xs.Nodup → st.2.1.Nodup

private theorem greedyLayerMatch_inv {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (xs : List U) :
    GreedyStateInv g xs (xs.foldl (greedyLayerMatchStep g) ([], [], [])) := by
  induction xs using List.reverseRecOn with
  | nil =>
    exact ⟨rfl, .nil, by simp, by simp, by simp, by simp, by simp, rfl, fun _ => .nil⟩
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := xs.foldl (greedyLayerMatchStep g) ([], [], [])
    dsimp only [greedyLayerMatchStep]
    cases hfind : (List.finRange D).find? (fun s => decide (g s x ∉ st.2.2)) with
    | some s =>
      have hnotmem : g s x ∉ st.2.2 := by simpa using List.find?_some hfind
      exact ⟨by simp [ih.used_eq],
        by simpa [← List.concat_eq_append, List.map_concat, List.nodup_concat, ← ih.used_eq] using
            And.intro hnotmem ih.nodup_right,
        fun t ht => (List.mem_append.mp ht).elim (ih.edges t) fun h =>
          List.mem_singleton.mp h ▸ rfl,
        fun u hu => (List.mem_append.mp hu).elim
          (fun h => (ih.cover u h).imp (fun ⟨s', w', hw⟩ => ⟨s', w', List.mem_append_left _ hw⟩) id)
          fun h => .inl ⟨s, g s u, List.mem_append_right _
            (List.mem_singleton.mp h ▸ List.mem_singleton_self _)⟩,
        fun t ht => List.mem_append.mpr ((List.mem_append.mp ht).imp (ih.sound_left t)
          fun h => List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp h))),
        fun u hu => List.mem_append_left _ (ih.sound_ovf u hu),
        fun u hu s' => List.mem_append_left _ (ih.trapped u hu s'),
        by simp [← ih.len_sum, Nat.add_right_comm],
        fun hnd => ih.nodup_ovf (List.nodup_append.mp hnd).1⟩
    | none =>
      have hall : ∀ s : Fin D, g s x ∈ st.2.2 := fun s => by
        simpa using List.find?_eq_none.mp hfind s (List.mem_finRange s)
      exact ⟨ih.used_eq, ih.nodup_right, ih.edges,
        fun u hu => (List.mem_append.mp hu).elim
          (fun h => (ih.cover u h).imp id (List.mem_append_left _))
          fun h => .inr (List.mem_append_right _ h),
        fun t ht => List.mem_append_left _ (ih.sound_left t ht),
        fun u hu => List.mem_append.mpr ((List.mem_append.mp hu).imp (ih.sound_ovf u) id),
        fun u hu s' => (List.mem_append.mp hu).elim (fun h => ih.trapped u h s')
          fun h => List.mem_singleton.mp h ▸ hall s',
        by simp [← ih.len_sum, Nat.add_assoc],
        fun hnd => by
          rw [← List.concat_eq_append, List.nodup_concat] at hnd ⊢
          exact ⟨fun hx => hnd.1 (ih.sound_ovf x hx), ih.nodup_ovf hnd.2⟩⟩

/-- **Halving bound on greedy online matching overflow:** if `g` is a `(K, L)`-halving expander
and `xs` is a duplicate-free stream of length at most `K`, then the overflow of `greedyLayerMatch`
is duplicate-free and has length at most `L`. -/
theorem greedyLayerMatch_overflow_length_le {U W : Type*} [Fintype U] [DecidableEq W]
    {D K L : ℕ} {g : Fin D → U → W}
    (hexp : IsHalvingExpander g K L) {xs : List U} (hnd : xs.Nodup) (hlen : xs.length ≤ K) :
    (greedyLayerMatch g xs).2.Nodup ∧ (greedyLayerMatch g xs).2.length ≤ L := by
  classical
  have hinv := greedyLayerMatch_inv g xs
  set st := xs.foldl (greedyLayerMatchStep g) ([], [], [])
  refine ⟨hinv.nodup_ovf hnd, ?_⟩
  have hBcard : st.2.2.toFinset.card ≤ K := by
    have := List.toFinset_card_le st.2.2
    have := hinv.len_sum
    have := congrArg List.length hinv.used_eq
    simp only [List.length_map] at this
    omega
  calc st.2.1.length
      = st.2.1.toFinset.card := (List.toFinset_card_of_nodup (hinv.nodup_ovf hnd)).symm
    _ ≤ (Finset.univ.filter fun u : U => ∀ s : Fin D, g s u ∈ st.2.2.toFinset).card :=
      Finset.card_le_card fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hu ⊢
        exact hinv.trapped u hu
    _ ≤ L := by convert hexp st.2.2.toFinset hBcard

/-- A matched label in a `k`-layer online bipartite matcher: either the single final overflow slot
(`overflow`), or a right vertex `v : Fin (4 * 2 ^ (j.val + 1))` at layer `j : Fin k`. -/
inductive MatchedLabel (k : ℕ) where
  | overflow : MatchedLabel k
  | atLayer (j : Fin k) (v : Fin (4 * 2 ^ (j.val + 1))) : MatchedLabel k
  deriving DecidableEq

/-- Explicit injective encoding of `MatchedLabel k` into `[0, 2 ^ (k + 3))`:
`overflow ↦ 0` and `atLayer j v ↦ 8 * 2 ^ j - 7 + v`. -/
def encodeMatchedLabel {k : ℕ} : MatchedLabel k → ℕ
  | .overflow => 0
  | .atLayer j v => 8 * 2 ^ j.val - 7 + v.val

/-- Every encoded `MatchedLabel k` is strictly less than `2 ^ (k + 3)`, hence fits in `k + 3`
bits. -/
theorem encodeMatchedLabel_lt {k : ℕ} (lbl : MatchedLabel k) :
    encodeMatchedLabel lbl < 2 ^ (k + 3) := by
  cases lbl with
  | overflow => simp [encodeMatchedLabel]
  | atLayer j v =>
    have : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
    have : 2 ^ (j.val + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) j.isLt
    have := v.isLt
    simp only [encodeMatchedLabel, pow_succ] at *
    omega

/-- `encodeMatchedLabel` is injective on `MatchedLabel k`. -/
theorem encodeMatchedLabel_injective {k : ℕ} :
    Function.Injective (encodeMatchedLabel (k := k)) := by
  have hlt : ∀ {ja jb : Fin k} (va : Fin (4 * 2 ^ (ja.val + 1))) (vb : Fin (4 * 2 ^ (jb.val + 1))),
      ja.val < jb.val → 8 * 2 ^ ja.val - 7 + va.val < 8 * 2 ^ jb.val - 7 + vb.val := by
    intro ja jb va vb h
    have : 1 ≤ 2 ^ ja.val := Nat.one_le_two_pow
    have : 2 ^ (ja.val + 1) ≤ 2 ^ jb.val := Nat.pow_le_pow_right (by omega) h
    have := va.isLt
    simp only [pow_succ] at *
    omega
  rintro (_ | ⟨j₁, v₁⟩) (_ | ⟨j₂, v₂⟩) hab <;> simp only [encodeMatchedLabel] at hab
  · rfl
  · have : 1 ≤ 2 ^ j₂.val := Nat.one_le_two_pow
    omega
  · have : 1 ≤ 2 ^ j₁.val := Nat.one_le_two_pow
    omega
  · rcases lt_trichotomy j₁.val j₂.val with h | h | h
    · exact absurd hab (hlt v₁ v₂ h).ne
    · obtain rfl : j₁ = j₂ := Fin.ext h
      exact congrArg _ (Fin.ext (by omega))
    · exact absurd hab.symm (hlt v₂ v₁ h).ne

/-- A `k`-layer online bipartite matcher on `Fin (2 ^ n)` with degree `n + 5` per layer, handling
any duplicate-free online stream of up to `2 ^ k` elements. -/
structure LayeredMatcher (n k : ℕ) where
  /-- Layer `j : Fin k` handles streams of size up to `2 ^ (j + 1)` with right space
  `Fin (4 * 2 ^ (j + 1))`. -/
  layer : (j : Fin k) → Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ (j.val + 1))
  /-- Each layer `j` satisfies the `(2 ^ (j + 1), 2 ^ j)`-halving expansion property. -/
  isHalving : ∀ j : Fin k, IsHalvingExpander (layer j) (2 ^ (j.val + 1)) (2 ^ j.val)

/-- Existence of a `k`-layer online bipartite matcher on `Fin (2 ^ n)` for all `n, k`. -/
theorem exists_layeredMatcher (n k : ℕ) : Nonempty (LayeredMatcher n k) :=
  let ⟨layer, hlayer⟩ := Classical.axiomOfChoice fun j : Fin k =>
    exists_isHalvingExpander_fin n (j.val + 1) (Nat.succ_pos _)
  ⟨⟨layer, hlayer⟩⟩

/-- Drop the top layer of a `(k + 1)`-layer matcher to obtain a `k`-layer matcher. -/
def LayeredMatcher.tail {n k : ℕ} (G : LayeredMatcher n (k + 1)) : LayeredMatcher n k where
  layer j := G.layer j.castSucc
  isHalving j := G.isHalving j.castSucc

/-- Embed a `MatchedLabel k` into `MatchedLabel (k + 1)` via `Fin.castSucc`. -/
def MatchedLabel.castSucc {k : ℕ} : MatchedLabel k → MatchedLabel (k + 1)
  | .overflow => .overflow
  | .atLayer j v => .atLayer j.castSucc v

/-- Embedding `MatchedLabel k` into `MatchedLabel (k + 1)` via `MatchedLabel.castSucc` is
injective. -/
theorem MatchedLabel.castSucc_injective {k : ℕ} :
    Function.Injective (MatchedLabel.castSucc (k := k)) := by
  rintro (_ | ⟨j₁, v₁⟩) (_ | ⟨j₂, v₂⟩) h
  · rfl
  · simp [MatchedLabel.castSucc] at h
  · simp [MatchedLabel.castSucc] at h
  · simp only [MatchedLabel.castSucc, MatchedLabel.atLayer.injEq] at h
    cases Fin.castSucc_inj.mp h.1
    exact congrArg _ (eq_of_heq h.2)

/-- **Deterministic online greedy layered matching:** given a `LayeredMatcher n k` and an online
stream `xs : List (Fin (2 ^ n))`, returns triples `(x, hint, lbl)` assigning each `x` a matched
label and its `O(log n)`-bit edge hint `(layer, seed)`. -/
def onlineLayeredMatch {n : ℕ} :
    {k : ℕ} → LayeredMatcher n k → List (Fin (2 ^ n)) →
      List (Fin (2 ^ n) × Option (Fin k × Fin (n + 5)) × MatchedLabel k)
  | 0, _, xs =>
    match xs with
    | [] => []
    | x :: _ => [(x, none, .overflow)]
  | k + 1, G, xs =>
    let res := greedyLayerMatch (G.layer (Fin.last k)) xs
    let top := res.1.map fun (x, s, w) =>
      (x, some (Fin.last k, s), MatchedLabel.atLayer (Fin.last k) w)
    let lower := (onlineLayeredMatch G.tail res.2).map fun (x, hint, lbl) =>
      (x, hint.map fun (j, s) => (j.castSucc, s), lbl.castSucc)
    top ++ lower

/-- **Online monotonicity of `onlineLayeredMatch`:** every assignment made on a prefix `xs`
persists unchanged on any extension `ys`. -/
theorem onlineLayeredMatch_mem_of_prefix {n : ℕ} :
    ∀ {k : ℕ} (G : LayeredMatcher n k) {xs ys : List (Fin (2 ^ n))},
      xs <+: ys →
        ∀ entry ∈ onlineLayeredMatch G xs, entry ∈ onlineLayeredMatch G ys
  | 0, _, [], _, _, _, hentry => by simp [onlineLayeredMatch] at hentry
  | 0, _, _ :: _, _, ⟨_, rfl⟩, _, hentry => by simpa [onlineLayeredMatch] using hentry
  | k + 1, G, xs, ys, hpre, entry, hentry => by
    simp only [onlineLayeredMatch, List.mem_append, List.mem_map] at hentry ⊢
    have hgp := greedyLayerMatch_prefix (G.layer (Fin.last k)) hpre
    rcases hentry with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact .inl ⟨t, hgp.1.subset ht, rfl⟩
    · exact .inr ⟨t, onlineLayeredMatch_mem_of_prefix G.tail hgp.2 t ht, rfl⟩

/-- **Complete specification of `onlineLayeredMatch`:** on any duplicate-free online stream `xs`
of length at most `2 ^ k`:
1. Every `x ∈ xs` receives an assignment `(x, hint, lbl)`.
2. Every output triple `(x, hint, lbl)` satisfies `x ∈ xs` and has `lbl` realized by `hint` on `x`
   (either `overflow` with `hint = none`, or `atLayer j (G.layer j s x)` with `hint = some (j, s)`).
3. All assigned labels are pairwise distinct (`Nodup`), hence have distinct `(k + 3)`-bit
   encodings under `encodeMatchedLabel`. -/
theorem onlineLayeredMatch_spec {n : ℕ} :
    ∀ {k : ℕ} (G : LayeredMatcher n k) {xs : List (Fin (2 ^ n))},
      xs.Nodup → xs.length ≤ 2 ^ k →
        (∀ x ∈ xs, ∃ hint lbl, (x, hint, lbl) ∈ onlineLayeredMatch G xs) ∧
        (∀ x hint lbl, (x, hint, lbl) ∈ onlineLayeredMatch G xs →
          x ∈ xs ∧ ((hint = none ∧ lbl = .overflow) ∨
            ∃ j s, hint = some (j, s) ∧ lbl = .atLayer j (G.layer j s x))) ∧
        ((onlineLayeredMatch G xs).map fun (_, _, lbl) => lbl).Nodup
  | 0, _, [], _, _ => by simp [onlineLayeredMatch]
  | 0, _, x :: xs', _, hlen => by
    obtain rfl : xs' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [onlineLayeredMatch]
  | k + 1, G, xs, hnd, hlen => by
    have hinv := greedyLayerMatch_inv (G.layer (Fin.last k)) xs
    have hovf := greedyLayerMatch_overflow_length_le (G.isHalving (Fin.last k)) hnd hlen
    have ih := onlineLayeredMatch_spec G.tail hovf.1 hovf.2
    refine ⟨fun x hx => ?_, fun x hint lbl hmem => ?_, ?_⟩
    · simp only [onlineLayeredMatch, List.mem_append, List.mem_map]
      rcases hinv.cover x hx with ⟨s, w, hsw⟩ | hxovf
      · exact ⟨some (Fin.last k, s), .atLayer (Fin.last k) w, .inl ⟨(x, s, w), hsw, rfl⟩⟩
      · obtain ⟨hint, lbl, hmem⟩ := ih.1 x hxovf
        exact ⟨hint.map fun (j, s) => (j.castSucc, s), lbl.castSucc,
          .inr ⟨(x, hint, lbl), hmem, rfl⟩⟩
    · simp only [onlineLayeredMatch, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨⟨u, s, w⟩, ht, heq⟩ | ⟨⟨u, hnt, l⟩, ht, heq⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hinv.sound_left _ ht, .inr ⟨Fin.last k, s, rfl, by rw [hinv.edges _ ht]⟩⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨htovf, hreal⟩ := ih.2.1 u hnt l ht
        refine ⟨hinv.sound_ovf u htovf, ?_⟩
        rcases hreal with ⟨rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨j.castSucc, s, rfl, rfl⟩
    · simp only [onlineLayeredMatch, List.map_append, List.map_map]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · simpa only [greedyLayerMatch, List.map_map, Function.comp_def] using hinv.nodup_right.map
          (f := MatchedLabel.atLayer (Fin.last k)) fun _ _ h => by simpa using h
      · simpa only [List.map_map, Function.comp_def] using
          ih.2.2.map MatchedLabel.castSucc_injective
      · rintro _ hl₁ _ hl₂
        simp only [List.mem_map, Function.comp_apply] at hl₁ hl₂
        obtain ⟨_, _, rfl⟩ := hl₁
        obtain ⟨⟨_, _, _ | ⟨j, _⟩⟩, _, rfl⟩ := hl₂
        · simp [MatchedLabel.castSucc]
        · simp [MatchedLabel.castSucc, Fin.ext_iff, Nat.ne_of_gt j.isLt]

end Cslib.Kolmogorov
