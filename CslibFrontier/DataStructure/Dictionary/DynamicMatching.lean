/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Multi-Round Unit-Circle Dynamic Matching

This file formalizes the multi-round consistent-hashing dynamic matching scheme of Tianxiao Li,
Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per
Key* ([LiLiangYuZhou2024, Section 3.1, Problem 3.1, Algorithm 1, Lemma 3.2, and Claims 3.3–3.4];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 6–9 / printed pp. 5–8), building
on consistent hashing on the unit circle ([KargerLehmanLeightonPanigrahyLevineLewin1997]) and
memoryless worker-task assignment ([BergerKuszmaulPolakTidorWein2022]).

Given a key-ID (ball) universe `Fin U'` and a slot (bin) universe `Fin n'` (`n' ≤ U'`), a matching
scheme `h : Scheme U' n'` consists of `U'` permutations on `Fin (U' + n')` (matching the
independent Fisher–Yates permutations sampled at initialization on the Word RAM). In round `i`, all
remaining balls `A_i ⊆ Fin U'` and bins `B_i ⊆ Fin n'` are placed on the discrete circle
`Fin (U' + n')` via `h i`; each ball `a ∈ A_i` whose clockwise-next occupied circle position belongs
to a bin `b ∈ B_i` is matched to `b`, and both `a` and `b` are removed before round `i + 1`.

Because `h` is fixed in advance, the resulting assignment `matching h A` (for `B = Finset.univ` of
all `n'` slots, or more generally `matchOptOn h A B` for any `B` with `A.card ≤ B.card`) depends
solely on `h` and the current active set `A`. For any fixed `h` with `T := rounds h A`, when active
cardinality stays `≤ n'`, a single insertion or deletion changes at most `2 * (T + 1)` ball
assignments ([LiLiangYuZhou2024, Claim 3.4]), and an atomic replacement `insert y (A.erase x)`
changes at most `4 * T + 6` assignments ([LiLiangYuZhou2024, Section 5.2 via Claim 3.4]). Under
uniform independent permutations (`schemePMF`), the expected round count is at most
`⌈log₂ |A|⌉ + 2 = O(log (max |A| 2))` ([LiLiangYuZhou2024, Claim 3.3]), giving expected
`O(log (max |A| 2))` single-update relocation cost ([LiLiangYuZhou2024, Lemma 3.2]).

## Scope note

This module supplies the pure mathematical dynamic-matching primitive for the
large-parameter-regime dynamic dictionary of [LiLiangYuZhou2024, Section 5]. Word-RAM Fisher–Yates
permutation sampling, precomputed lookup-table evaluation, variable-length `B`-way word/bit
adapters (Section 3.3), adapter trees (Section 4), strong history independence, dynamic resizing,
and super-polynomial key universes are not formalized here.

## Main definitions

* `Cslib.DataStructure.Dictionary.DynamicMatching.RoundPerm`, `Scheme`, `schemePMF`: single-round
  permutation on `Fin (U' + n')`, `U'`-round matching scheme, and uniform distribution on schemes.
* `Cslib.DataStructure.Dictionary.DynamicMatching.roundMatchOpt`, `roundStep`, `stateAt`,
  `roundsOn`, `rounds`, `matchOptOn`, `matchOpt`, `matching`, `relocDist`: Algorithm 1 round
  transition, round count `T`, partial assignment `Fin U' → Option (Fin n')`, canonical injection
  `A ↪ Fin n'`, and ball-relocation distance `Δ`.

## Main results

* `roundMatchOpt_eq_some_iff`, `card_balls_roundStep_lt`, `stateAt_balls_eq_empty`,
  `roundsOn_le_card`, `rounds_le_card`,
  `matchOptOn_isSome_iff`, `matchOptOn_injective`, `matchOpt_isSome_iff`, `matchOpt_injective`,
  `matching_apply`: termination within `A.card` rounds and canonical injection properties.
* `expect_roundsOn_le`, `expect_rounds_le`: expected round bound
  `𝔼[T] ≤ ⌈log₂ |A|⌉ + 2 ≤ 3 * ⌈log₂ (max |A| 2)⌉` ([LiLiangYuZhou2024, Claim 3.3]).
* `expect_le_of_le_add_mul_rounds`: a cost bounded by `a + b * T` has expectation at most
  `(a + 3 b) * ⌈log₂ (max |A| 2)⌉`.
* `relocDist_insert_le`, `relocDist_delete_le`, `relocDist_replace_le`,
  `expect_relocDist_insert_le`, `expect_relocDist_delete_le`, `expect_relocDist_replace_le`:
  deterministic `O(T)` and expected `O(log (max |A| 2))` relocation bounds
  ([LiLiangYuZhou2024, Claim 3.4 and Lemma 3.2]).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [D. R. Karger, E. Lehman, F. T. Leighton, R. Panigrahy, M. S. Levine, and D. Lewin,
  *Consistent Hashing and Random Trees: Distributed Caching Protocols for Relieving Hot Spots on
  the World Wide Web*][KargerLehmanLeightonPanigrahyLevineLewin1997]
* [A. Berger, W. Kuszmaul, A. Polak, J. Tidor, and N. Wein,
  *Memoryless Worker-Task Assignment with Polylogarithmic Switching
  Cost*][BergerKuszmaulPolakTidorWein2022]
-/

public section

namespace Cslib.DataStructure.Dictionary.DynamicMatching

open Finset
open scoped symmDiff BigOperators ENNReal

/-- Single-round permutation on the combined universe `Fin (U' + n')` of `U'` balls and `n'`
bins. -/
abbrev RoundPerm (U' n' : ℕ) := Equiv.Perm (Fin (U' + n'))

/-- Predetermined `U'`-round dynamic matching scheme (`Algorithm 1`, line 1). -/
abbrev Scheme (U' n' : ℕ) := Fin U' → RoundPerm U' n'

/-- Uniform distribution over `U'` independent permutations on `Fin (U' + n')`. -/
@[expose]
noncomputable def schemePMF (U' n' : ℕ) : PMF (Scheme U' n') :=
  Cslib.Probability.PMF.uniformOfFintype (Scheme U' n')

theorem schemePMF_eq_uniformOfFintype (U' n' : ℕ) :
    schemePMF U' n' = Cslib.Probability.PMF.uniformOfFintype (Scheme U' n') :=
  rfl

/-- Embed ball `a : Fin U'` into the combined item space `Fin (U' + n')`. -/
private def ballItem {U' : ℕ} (n' : ℕ) (a : Fin U') : Fin (U' + n') :=
  Fin.castAdd n' a

/-- Embed bin `b : Fin n'` into the combined item space `Fin (U' + n')`. -/
private def binItem (U' : ℕ) {n' : ℕ} (b : Fin n') : Fin (U' + n') :=
  Fin.natAdd U' b

private theorem ballItem_injective (U' n' : ℕ) : Function.Injective (ballItem (U' := U') n') :=
  Fin.castAdd_injective U' n'

private theorem binItem_injective (U' n' : ℕ) : Function.Injective (binItem U' (n' := n')) :=
  Fin.natAdd_injective n' U'

@[simp]
private theorem ballItem_ne_binItem {U' n' : ℕ} (a : Fin U') (b : Fin n') :
    ballItem n' a ≠ binItem U' b := by
  fin_index [ballItem, binItem]

/-- Test whether a combined item `z : Fin (U' + n')` is a bin `binItem U' b`. -/
private def asBin? {U' n' : ℕ} (z : Fin (U' + n')) : Option (Fin n') :=
  if h : U' ≤ z.val then some ⟨z.val - U', by omega⟩ else none

@[simp]
private theorem asBin?_ballItem {U' n' : ℕ} (a : Fin U') : asBin? (ballItem n' a) = none := by
  simp [asBin?, ballItem, Nat.not_le_of_gt a.isLt]

@[simp]
private theorem asBin?_binItem {U' n' : ℕ} (b : Fin n') : asBin? (binItem U' b) = some b := by
  ext; simp [asBin?, binItem]

private theorem asBin?_eq_some_iff {U' n' : ℕ} {z : Fin (U' + n')} {b : Fin n'} :
    asBin? z = some b ↔ z = binItem U' b := by
  induction z using Fin.addCases <;> simp [asBin?, binItem, Fin.ext_iff]
  omega

/-- Combined active item set `A ⊕ B` inside `Fin (U' + n')`. -/
private def activeItems {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n')) :
    Finset (Fin (U' + n')) :=
  A.map ⟨ballItem n', ballItem_injective U' n'⟩ ∪ B.map ⟨binItem U', binItem_injective U' n'⟩

private theorem mem_activeItems_iff {U' n' : ℕ} {A : Finset (Fin U')} {B : Finset (Fin n')}
    {z : Fin (U' + n')} :
    z ∈ activeItems A B ↔
      (∃ a ∈ A, z = ballItem n' a) ∨ (∃ b ∈ B, z = binItem U' b) := by
  simp only [activeItems, mem_union, mem_map, Function.Embedding.coeFn_mk, eq_comm]

@[simp]
private theorem ballItem_mem_activeItems {U' n' : ℕ} {A : Finset (Fin U')} {B : Finset (Fin n')}
    {a : Fin U'} : ballItem n' a ∈ activeItems A B ↔ a ∈ A := by
  simp [mem_activeItems_iff, (ballItem_injective U' n').eq_iff]

@[simp]
private theorem binItem_mem_activeItems {U' n' : ℕ} {A : Finset (Fin U')} {B : Finset (Fin n')}
    {b : Fin n'} : binItem U' b ∈ activeItems A B ↔ b ∈ B := by
  simp [activeItems]

private theorem card_activeItems {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n')) :
    (activeItems A B).card = A.card + B.card := by
  rw [activeItems, card_union_of_disjoint, card_map, card_map]
  simp [disjoint_left, eq_comm]

/-- With no active item there are no balls and no bins. -/
private theorem eq_empty_of_not_nonempty_activeItems {U' n' : ℕ} {A : Finset (Fin U')}
    {B : Finset (Fin n')} (h : ¬(activeItems A B).Nonempty) : A = ∅ ∧ B = ∅ := by
  simpa [activeItems, not_nonempty_iff_eq_empty] using h

/-! ### Clockwise successor on a finite circle subset -/

/-- Clockwise successor of `p` inside `P : Finset (Fin M)`: the smallest element of `P` strictly
greater than `p`, wrapping around to `P.min'` when `p` is at or above all elements of `P`. -/
private def clockwiseNextPos {M : ℕ} (P : Finset (Fin M)) (p : Fin M) : Fin M :=
  let gt := P.filter (p < ·)
  if hgt : gt.Nonempty then gt.min' hgt
  else if hP : P.Nonempty then P.min' hP
  else p

private theorem clockwiseNextPos_mem {M : ℕ} {P : Finset (Fin M)} (hP : P.Nonempty) (p : Fin M) :
    clockwiseNextPos P p ∈ P := by
  dsimp only [clockwiseNextPos]
  split_ifs with hgt
  · exact (mem_filter.mp (min'_mem _ hgt)).1
  · exact min'_mem P hP

private theorem clockwiseNextPos_eq_iff {M : ℕ} {P : Finset (Fin M)} (hP : P.Nonempty)
    {p₀ q : Fin M} :
    clockwiseNextPos P p₀ = q ↔
      q ∈ P ∧
        ((p₀ < q ∧ ∀ y ∈ P, p₀ < y → q ≤ y) ∨
          (∀ y ∈ P, y ≤ p₀) ∧ ∀ y ∈ P, q ≤ y) := by
  constructor
  · rintro rfl
    refine ⟨clockwiseNextPos_mem hP p₀, ?_⟩
    dsimp only [clockwiseNextPos]
    split_ifs with hgt
    · exact .inl ⟨(mem_filter.mp (min'_mem _ hgt)).2,
        fun y hy hlt => min'_le _ y (mem_filter.mpr ⟨hy, hlt⟩)⟩
    · exact .inr ⟨fun y hy => le_of_not_gt fun hlt => hgt ⟨y, mem_filter.mpr ⟨hy, hlt⟩⟩,
        fun y hy => min'_le P y hy⟩
  · rintro ⟨hq, ⟨hlt, hmin⟩ | ⟨hmax, hmin⟩⟩
    · have hgt : (P.filter (p₀ < ·)).Nonempty := ⟨q, mem_filter.mpr ⟨hq, hlt⟩⟩
      simp only [clockwiseNextPos, hgt, ↓reduceDIte]
      exact le_antisymm (min'_le _ q (mem_filter.mpr ⟨hq, hlt⟩))
        (hmin _ (mem_filter.mp (min'_mem _ hgt)).1 (mem_filter.mp (min'_mem _ hgt)).2)
    · have hgt : ¬(P.filter (p₀ < ·)).Nonempty := fun ⟨y, hy⟩ =>
        (mem_filter.mp hy).2.not_ge (hmax y (mem_filter.mp hy).1)
      simp only [clockwiseNextPos, hgt, hP, ↓reduceDIte]
      exact le_antisymm (min'_le P q hq) (hmin _ (min'_mem P hP))

private theorem clockwiseNextPos_injective {M : ℕ} (P : Finset (Fin M)) :
    Set.InjOn (clockwiseNextPos P) (P : Set (Fin M)) := fun p₁ hp₁ p₂ hp₂ heq => by
  have h₁ := (clockwiseNextPos_eq_iff ⟨p₁, hp₁⟩ (p₀ := p₁)).mp rfl
  have h₂ := (clockwiseNextPos_eq_iff ⟨p₂, hp₂⟩ (p₀ := p₂)).mp heq.symm
  grind

private theorem clockwiseNextPos_ne_self {M : ℕ} {P : Finset (Fin M)} (hcard : 2 ≤ P.card)
    {p : Fin M} (hp : p ∈ P) : clockwiseNextPos P p ≠ p := fun heq => by
  have h := (clockwiseNextPos_eq_iff ⟨p, hp⟩).mp heq
  obtain ⟨q, hq, hqp⟩ := exists_mem_ne hcard p
  grind

private theorem exists_clockwiseNextPos_notMem {M : ℕ} {P Q : Finset (Fin M)}
    (hQ : Q.Nonempty) (hdiff : (P \ Q).Nonempty) :
    ∃ q ∈ Q, clockwiseNextPos P q ∉ Q := by
  set b := (P \ Q).min' hdiff
  obtain ⟨hbP, hbQ⟩ := mem_sdiff.mp (min'_mem _ hdiff)
  have hbmin : ∀ y ∈ P, y ∉ Q → b ≤ y := fun y hy hyQ => min'_le _ y (mem_sdiff.mpr ⟨hy, hyQ⟩)
  by_cases hlt : (Q.filter (· < b)).Nonempty
  · set q := (Q.filter (· < b)).max' hlt
    obtain ⟨hqQ, hqb⟩ := mem_filter.mp (max'_mem _ hlt)
    have hqmax : ∀ y ∈ Q, y < b → y ≤ q := fun y hy hyb => le_max' _ y (mem_filter.mpr ⟨hy, hyb⟩)
    have hnext : clockwiseNextPos P q = b :=
      (clockwiseNextPos_eq_iff ⟨b, hbP⟩).mpr ⟨hbP, .inl ⟨hqb, fun y hy hqy => by grind⟩⟩
    exact ⟨q, hqQ, hnext ▸ hbQ⟩
  · have hqge : ∀ y ∈ Q, b ≤ y := fun y hy =>
      le_of_not_gt fun hyb => hlt ⟨y, mem_filter.mpr ⟨hy, hyb⟩⟩
    set q := Q.max' hQ
    have hspec := (clockwiseNextPos_eq_iff ⟨b, hbP⟩ (p₀ := q)).mp rfl
    have hle : ∀ y ∈ Q, y ≤ q := fun y hy => le_max' Q y hy
    exact ⟨q, max'_mem Q hQ, fun hm => by grind⟩

/-- Inserting one new point `pStar ∉ P` into a nonempty circle subset `P` splices `pStar`
immediately after a unique predecessor `x₀ ∈ P`, leaving `clockwiseNextPos` unchanged on every
`x ∈ P \ {x₀}`. -/
private theorem exists_insert_clockwiseNextPos {M : ℕ} {P : Finset (Fin M)} (hP : P.Nonempty)
    {pStar : Fin M} (hp : pStar ∉ P) :
    ∃ x₀ ∈ P,
      clockwiseNextPos (insert pStar P) x₀ = pStar ∧
      clockwiseNextPos (insert pStar P) pStar = clockwiseNextPos P x₀ ∧
      ∀ x ∈ P, x ≠ x₀ → clockwiseNextPos (insert pStar P) x = clockwiseNextPos P x := by
  have hpred : ∃ x₀ ∈ P,
      (x₀ < pStar ∧ ∀ y ∈ P, y < pStar → y ≤ x₀) ∨
      ((∀ y ∈ P, y ≤ x₀) ∧ ∀ y ∈ P, pStar < y) := by
    by_cases hlt : (P.filter (· < pStar)).Nonempty
    · obtain ⟨hx₀, hx₀_lt⟩ := mem_filter.mp (max'_mem _ hlt)
      exact ⟨_, hx₀, .inl ⟨hx₀_lt, fun y hy hyp => le_max' _ y (mem_filter.mpr ⟨hy, hyp⟩)⟩⟩
    · exact ⟨P.max' hP, max'_mem P hP, .inr ⟨fun y hy => le_max' P y hy, fun y hy =>
        lt_of_le_of_ne (le_of_not_gt fun hyp => hlt ⟨y, mem_filter.mpr ⟨hy, hyp⟩⟩)
          fun h => hp (h ▸ hy)⟩⟩
  obtain ⟨x₀, hx₀, hpred⟩ := hpred
  have hP' : (insert pStar P).Nonempty := insert_nonempty pStar P
  have hspec₀ := (clockwiseNextPos_eq_iff hP (p₀ := x₀)).mp rfl
  refine ⟨x₀, hx₀,
    (clockwiseNextPos_eq_iff hP').mpr (by grind),
    (clockwiseNextPos_eq_iff hP').mpr (by grind),
    fun x hx hxne => ?_⟩
  have hspecx := (clockwiseNextPos_eq_iff hP (p₀ := x)).mp rfl
  exact (clockwiseNextPos_eq_iff hP').mpr (by grind)

/-! ### Permuted item circle and single-round matching -/

/-- Clockwise next active item in `S : Finset (Fin (U' + n'))` after `z`, ordered along the circle
by permutation `π`. -/
private def nextItem {M : ℕ} (π : Equiv.Perm (Fin M)) (S : Finset (Fin M)) (z : Fin M) : Fin M :=
  π.symm (clockwiseNextPos (S.map π.toEmbedding) (π z))

private theorem nextItem_mem {M : ℕ} (π : Equiv.Perm (Fin M)) {S : Finset (Fin M)} (hS : S.Nonempty)
    (z : Fin M) : nextItem π S z ∈ S := by
  obtain ⟨w, hw, heq⟩ := mem_map.mp (clockwiseNextPos_mem (hS.map (f := π.toEmbedding)) (π z))
  simpa [nextItem, ← heq] using hw

private theorem nextItem_injective {M : ℕ} (π : Equiv.Perm (Fin M)) (S : Finset (Fin M)) :
    Set.InjOn (nextItem π S) (S : Set (Fin M)) := fun _ hz₁ _ hz₂ heq =>
  π.injective <| clockwiseNextPos_injective _ (mem_map.mpr ⟨_, hz₁, rfl⟩)
    (mem_map.mpr ⟨_, hz₂, rfl⟩) (π.symm.injective heq)

private theorem exists_nextItem_notMem {M : ℕ} (π : Equiv.Perm (Fin M)) {S Q : Finset (Fin M)}
    (hQ : Q.Nonempty) (hdiff : (S \ Q).Nonempty) :
    ∃ q ∈ Q, nextItem π S q ∉ Q := by
  obtain ⟨_, hpQ, hpnot⟩ := exists_clockwiseNextPos_notMem (hQ.map (f := π.toEmbedding))
    (by rw [← map_sdiff]; exact hdiff.map (f := π.toEmbedding))
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hpQ
  exact ⟨q, hq, fun h => hpnot (mem_map.mpr ⟨_, h, by simp [nextItem]⟩)⟩

private theorem exists_insert_nextItem {M : ℕ} (π : Equiv.Perm (Fin M)) {S : Finset (Fin M)}
    (hS : S.Nonempty) {zStar : Fin M} (hz : zStar ∉ S) :
    ∃ x₀ ∈ S,
      nextItem π (insert zStar S) x₀ = zStar ∧
      nextItem π (insert zStar S) zStar = nextItem π S x₀ ∧
      ∀ w ∈ S, w ≠ x₀ → nextItem π (insert zStar S) w = nextItem π S w := by
  obtain ⟨_, hp₀, h1, h2, h3⟩ := exists_insert_clockwiseNextPos
    (hS.map (f := π.toEmbedding)) (pStar := π zStar) (by simpa using hz)
  obtain ⟨x₀, hx₀, rfl⟩ := mem_map.mp hp₀
  have hm := map_insert π.toEmbedding zStar S
  simp only [Equiv.coe_toEmbedding] at h1 h2 h3
  exact ⟨x₀, hx₀, by simp [nextItem, hm, h1], by simp [nextItem, hm, h2], fun w hw hne => by
    simp [nextItem, hm, h3 (π w) (mem_map.mpr ⟨w, hw, rfl⟩) (π.injective.ne hne)]⟩

/-- Swapping two active items `y₁, y₂ ∈ S \ {x}` on the right of `π` permutes `nextItem π S x` by
`Equiv.swap y₁ y₂` without changing the occupied circle set `S.map π`. -/
private theorem nextItem_mul_swap {M : ℕ} (π : Equiv.Perm (Fin M))
    {S : Finset (Fin M)} {x y₁ y₂ : Fin M}
    (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hx₁ : x ≠ y₁) (hx₂ : x ≠ y₂) :
    nextItem (π * Equiv.swap y₁ y₂) S x = (Equiv.swap y₁ y₂) (nextItem π S x) := by
  have hswap : ∀ {z}, z ∈ S → Equiv.swap y₁ y₂ z ∈ S := fun {z} hz => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hmap : S.map (π * Equiv.swap y₁ y₂).toEmbedding = S.map π.toEmbedding := by
    ext p
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨_, hswap hz, h⟩, fun ⟨z, hz, h⟩ => ⟨_, hswap hz, by simpa using h⟩⟩
  dsimp only [nextItem]
  rw [hmap, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx₁ hx₂,
    Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]

/-- Single-round match attempt (`Algorithm 1`, lines 7–9): ball `a` matches to bin `b` iff `a ∈ A`
and the clockwise-next active item in `activeItems A B` under `π` is `binItem U' b`. -/
def roundMatchOpt {U' n' : ℕ} (π : RoundPerm U' n') (A : Finset (Fin U')) (B : Finset (Fin n'))
    (a : Fin U') : Option (Fin n') :=
  if a ∈ A then asBin? (nextItem π (activeItems A B) (ballItem n' a)) else none

/-- If ball `a` is not in the active ball set `A`, `roundMatchOpt` returns `none`. -/
theorem roundMatchOpt_eq_none_of_not_mem {U' n' : ℕ} (π : RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) {a : Fin U'} (ha : a ∉ A) :
    roundMatchOpt π A B a = none := by
  simp [roundMatchOpt, ha]

/-- Single-round state update (`Algorithm 1`, lines 5–10): remove matched balls from `A` and
matched bins from `B`. -/
def roundStep {U' n' : ℕ} (π : RoundPerm U' n') (AB : Finset (Fin U') × Finset (Fin n')) :
    Finset (Fin U') × Finset (Fin n') :=
  let A := AB.1
  let B := AB.2
  let matchedBalls := A.filter fun a => (roundMatchOpt π A B a).isSome
  let matchedBins := B.filter fun b => ∃ a ∈ A, roundMatchOpt π A B a = some b
  (A \ matchedBalls, B \ matchedBins)

/-- Remaining unmatched balls after `roundStep π (A, B)`. -/
theorem roundStep_fst {U' n' : ℕ} (π : RoundPerm U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) :
    (roundStep π (A, B)).1 = A.filter fun a => (roundMatchOpt π A B a).isNone := by
  ext a
  simp only [roundStep, mem_sdiff, mem_filter, Option.isSome_iff_ne_none,
    Option.isNone_iff_eq_none]
  tauto

/-- Remaining unmatched bins after `roundStep π (A, B)`. -/
theorem roundStep_snd {U' n' : ℕ} (π : RoundPerm U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) :
    (roundStep π (A, B)).2 = B.filter fun b => ∀ a ∈ A, roundMatchOpt π A B a ≠ some b := by
  ext b
  simp only [roundStep, mem_sdiff, mem_filter]
  grind

private theorem roundMatchOpt_mem_bins {U' n' : ℕ} {π : RoundPerm U' n'} {A : Finset (Fin U')}
    {B : Finset (Fin n')} {a : Fin U'} {b : Fin n'} (hm : roundMatchOpt π A B a = some b) :
    a ∈ A ∧ b ∈ B := by
  dsimp only [roundMatchOpt] at hm
  split_ifs at hm with ha
  exact ⟨ha, binItem_mem_activeItems.mp <| asBin?_eq_some_iff.mp hm ▸
    nextItem_mem π ⟨ballItem n' a, ballItem_mem_activeItems.mpr ha⟩ _⟩

private theorem roundMatchOpt_injective {U' n' : ℕ} (π : RoundPerm U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) {a₁ a₂ : Fin U'} {b : Fin n'}
    (h₁ : roundMatchOpt π A B a₁ = some b) (h₂ : roundMatchOpt π A B a₂ = some b) :
    a₁ = a₂ := by
  have ha₁ := (roundMatchOpt_mem_bins h₁).1
  have ha₂ := (roundMatchOpt_mem_bins h₂).1
  simp only [roundMatchOpt, ha₁, ha₂, ↓reduceIte] at h₁ h₂
  exact ballItem_injective U' n' <| nextItem_injective π (activeItems A B)
    (ballItem_mem_activeItems.mpr ha₁) (ballItem_mem_activeItems.mpr ha₂)
    ((asBin?_eq_some_iff.mp h₁).trans (asBin?_eq_some_iff.mp h₂).symm)

private theorem card_balls_le_card_bins_roundStep {U' n' : ℕ} (π : RoundPerm U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card) :
    (roundStep π (A, B)).1.card ≤ (roundStep π (A, B)).2.card := by
  have hcard : (A.filter fun a => (roundMatchOpt π A B a).isSome).card =
      (B.filter fun b => ∃ a ∈ A, roundMatchOpt π A B a = some b).card := by
    refine card_bij (fun a ha => (roundMatchOpt π A B a).get (mem_filter.mp ha).2)
      (fun a ha => mem_filter.mpr ⟨(roundMatchOpt_mem_bins (Option.some_get _).symm).2,
        a, (mem_filter.mp ha).1, (Option.some_get _).symm⟩)
      (fun a₁ ha₁ a₂ ha₂ heq => roundMatchOpt_injective π A B
        ((Option.some_get _).symm.trans (congrArg some heq)) (Option.some_get _).symm)
      fun b hb => let ⟨a, ha, hab⟩ := (mem_filter.mp hb).2
        ⟨a, mem_filter.mpr ⟨ha, by simp [hab]⟩, by simp [hab]⟩
  dsimp only [roundStep]
  rw [card_sdiff_of_subset (filter_subset _ A), card_sdiff_of_subset (filter_subset _ B), hcard]
  exact Nat.sub_le_sub_right hle _

/-- Every round with `A.Nonempty` and `B.Nonempty` matches at least one ball (`Algorithm 1`
termination property, [LiLiangYuZhou2024, Section 3.1]). -/
theorem card_balls_roundStep_lt {U' n' : ℕ} (π : RoundPerm U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hA : A.Nonempty) (hB : B.Nonempty) :
    (roundStep π (A, B)).1.card < A.card := by
  set Q := A.map ⟨ballItem n', ballItem_injective U' n'⟩
  obtain ⟨b₀, hb₀⟩ := hB
  have hdiff : (activeItems A B \ Q).Nonempty :=
    ⟨binItem U' b₀, mem_sdiff.mpr ⟨binItem_mem_activeItems.mpr hb₀, by simp [Q]⟩⟩
  obtain ⟨_, hqQ, hnot⟩ := exists_nextItem_notMem π (Finset.map_nonempty.mpr hA) hdiff
  obtain ⟨a, haA, rfl⟩ := mem_map.mp hqQ
  rcases mem_activeItems_iff.mp (nextItem_mem π ⟨_, ballItem_mem_activeItems.mpr haA⟩
      (ballItem n' a)) with ⟨a', ha', heq⟩ | ⟨b, _, heq⟩
  · exact absurd (heq ▸ mem_map.mpr ⟨a', ha', rfl⟩) hnot
  · exact card_lt_card <| sdiff_ssubset (filter_subset _ A)
      ⟨a, mem_filter.mpr ⟨haA, by simp [roundMatchOpt, haA, heq]⟩⟩

/-- Exact operational characterization of `roundMatchOpt π A B a = some b`: `a ∈ A`, `b ∈ B`,
and under `π`, `Fin.natAdd U' b` is the clockwise-next active item in `A ⊕ B` after
`Fin.castAdd n' a`. -/
theorem roundMatchOpt_eq_some_iff {U' n' : ℕ} (π : RoundPerm U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) (a : Fin U') (b : Fin n') :
    roundMatchOpt π A B a = some b ↔
      a ∈ A ∧ b ∈ B ∧
      ((π (Fin.castAdd n' a) < π (Fin.natAdd U' b) ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π (Fin.castAdd n' a) < π z → π (Fin.natAdd U' b) ≤ π z) ∨
        ((∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π z ≤ π (Fin.castAdd n' a)) ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π (Fin.natAdd U' b) ≤ π z)) := by
  by_cases ha : a ∈ A
  · have hrm : roundMatchOpt π A B a = some b ↔
        clockwiseNextPos ((activeItems A B).map π.toEmbedding) (π (ballItem n' a)) =
          π (binItem U' b) := by
      simp only [roundMatchOpt, ha, ↓reduceIte, asBin?_eq_some_iff, nextItem, Equiv.symm_apply_eq]
    rw [hrm, clockwiseNextPos_eq_iff ⟨_, mem_map.mpr ⟨_, ballItem_mem_activeItems.mpr ha, rfl⟩⟩]
    simp only [ha, true_and, mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, binItem_mem_activeItems, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    simp only [mem_activeItems_iff, ballItem, binItem]
  · simp [roundMatchOpt, ha]

/-! ### Multi-round execution, canonical injection, and round count -/

/-- Remaining `(A_i, B_i)` state just before round `i` (0-indexed) when running `Algorithm 1` on
`(A, B)` under scheme `h`. -/
def stateAt {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) (B : Finset (Fin n')) :
    ℕ → Finset (Fin U') × Finset (Fin n')
  | 0 => (A, B)
  | i + 1 =>
    if hi : i < U' then roundStep (h ⟨i, hi⟩) (stateAt h A B i) else stateAt h A B i

/-- Initial state `(A, B)` before round `0` of `Algorithm 1`. -/
theorem stateAt_zero {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) (B : Finset (Fin n')) :
    stateAt h A B 0 = (A, B) := by
  unfold stateAt
  rfl

/-- Advancing `stateAt` across round `i < U'` applies `roundStep (h ⟨i, hi⟩)`. -/
theorem stateAt_succ_of_lt {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) {i : ℕ} (hi : i < U') :
    stateAt h A B (i + 1) = roundStep (h ⟨i, hi⟩) (stateAt h A B i) := by
  conv_lhs => dsimp only [stateAt]
  exact dite_eq_left hi

/-- Advancing `stateAt` at round `i ≥ U'` leaves the state unchanged. -/
theorem stateAt_succ_of_le {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) {i : ℕ} (hi : U' ≤ i) :
    stateAt h A B (i + 1) = stateAt h A B i := by
  conv_lhs => dsimp only [stateAt]
  exact dite_eq_right (Nat.not_lt.mpr hi)

/-- Partial matching accumulated during the first `k` rounds of `Algorithm 1`. -/
private def matchAux {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) (B : Finset (Fin n')) :
    ℕ → Fin U' → Option (Fin n')
  | 0, _ => none
  | i + 1, a =>
    match matchAux h A B i a with
    | some b => some b
    | none =>
      if hi : i < U' then roundMatchOpt (h ⟨i, hi⟩) (stateAt h A B i).1 (stateAt h A B i).2 a
      else none

/-- Partial matching `σ_{A, B} : Fin U' → Option (Fin n')` after all `U'` rounds of `Algorithm 1`
on `(A, B)`. -/
def matchOptOn {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) (B : Finset (Fin n')) :
    Fin U' → Option (Fin n') :=
  matchAux h A B U'

/-- Partial matching `σ_A : Fin U' → Option (Fin n')` against all `n'` slots (`B = Finset.univ`). -/
def matchOpt {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) : Fin U' → Option (Fin n') :=
  matchOptOn h A Finset.univ

/-- `matchOpt h A` specializes `matchOptOn h A B` to `B = Finset.univ`. -/
theorem matchOpt_eq_matchOptOn {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) :
    matchOpt h A = matchOptOn h A Finset.univ := by
  unfold matchOpt
  rfl

/-- Number of active rounds `T` executed by `Algorithm 1` on `(A, B)`. -/
@[expose]
def roundsOn {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) (B : Finset (Fin n')) : ℕ :=
  ((Finset.range U').filter fun i => (stateAt h A B i).1.Nonempty).card

/-- `roundsOn h A B` equals the number of rounds `i < U'` whose remaining ball set
`(stateAt h A B i).1` is nonempty. -/
theorem roundsOn_eq_card_filter {U' n' : ℕ} (h : Scheme U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) :
    roundsOn h A B = ((Finset.range U').filter fun i => (stateAt h A B i).1.Nonempty).card :=
  rfl

/-- Number of active rounds `T` executed by `Algorithm 1` on `(A, Finset.univ)`. -/
@[expose]
def rounds {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) : ℕ :=
  roundsOn h A Finset.univ

/-- `rounds h A` specializes `roundsOn h A B` to `B = Finset.univ`. -/
theorem rounds_eq_roundsOn {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U')) :
    rounds h A = roundsOn h A Finset.univ :=
  rfl

/-- Ball-relocation distance `Δ(σ, σ') = #{a : Fin U' | σ a ≠ σ' a}` (`Problem 3.1`,
[LiLiangYuZhou2024, Section 3.1]). -/
@[expose]
def relocDist {U' n' : ℕ} (σ σ' : Fin U' → Option (Fin n')) : ℕ :=
  (Finset.univ.filter fun a => σ a ≠ σ' a).card

theorem relocDist_self {U' n' : ℕ} (σ : Fin U' → Option (Fin n')) : relocDist σ σ = 0 := by
  simp [relocDist]

theorem relocDist_comm {U' n' : ℕ} (σ σ' : Fin U' → Option (Fin n')) :
    relocDist σ σ' = relocDist σ' σ := by
  simp [relocDist, ne_comm]

theorem relocDist_triangle {U' n' : ℕ} (σ₁ σ₂ σ₃ : Fin U' → Option (Fin n')) :
    relocDist σ₁ σ₃ ≤ relocDist σ₁ σ₂ + relocDist σ₂ σ₃ :=
  (card_le_card fun a ha => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at ha ⊢
    grind).trans (card_union_le _ _)

private theorem stateAt_balls_subset {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) (i : ℕ) : (stateAt h A B i).1 ⊆ A := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih =>
    dsimp only [stateAt]
    split_ifs <;> [exact sdiff_subset.trans ih; exact ih]

private theorem stateAt_bins_subset {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) (i : ℕ) : (stateAt h A B i).2 ⊆ B := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih =>
    dsimp only [stateAt]
    split_ifs <;> [exact sdiff_subset.trans ih; exact ih]

private theorem stateAt_balls_mono {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) {i j : ℕ} (hij : i ≤ j) :
    (stateAt h A B j).1 ⊆ (stateAt h A B i).1 := by
  induction hij with
  | refl => exact Subset.rfl
  | @step j _ ih =>
    refine Subset.trans ?_ ih
    dsimp only [stateAt]
    split_ifs <;> [exact sdiff_subset; exact Subset.rfl]

private theorem card_balls_le_card_bins_stateAt {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card) (i : ℕ) :
    (stateAt h A B i).1.card ≤ (stateAt h A B i).2.card := by
  induction i with
  | zero => exact hle
  | succ i ih =>
    dsimp only [stateAt]
    split_ifs with hi
    · exact card_balls_le_card_bins_roundStep (h ⟨i, hi⟩) ih
    · exact ih

private theorem roundStep_empty_balls {U' n' : ℕ} (π : RoundPerm U' n')
    (B : Finset (Fin n')) : roundStep π (∅, B) = (∅, B) := by ext <;> simp [roundStep]

private theorem card_stateAt_balls_succ_le_pred {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card)
    {i : ℕ} (hi : i < U') :
    (stateAt h A B (i + 1)).1.card ≤ (stateAt h A B i).1.card - 1 := by
  simp only [stateAt, hi, ↓reduceDIte]
  by_cases hne : (stateAt h A B i).1.Nonempty
  · have hlt := card_balls_roundStep_lt (h ⟨i, hi⟩) hne
      (card_pos.mp <| (card_pos.mpr hne).trans_le (card_balls_le_card_bins_stateAt h hle i))
    rw [Prod.mk.eta] at hlt
    omega
  · simp [roundStep, not_nonempty_iff_eq_empty.mp hne]

private theorem card_stateAt_balls_le_sub {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card) {i : ℕ} (hi : i ≤ U') :
    (stateAt h A B i).1.card ≤ A.card - i := by
  induction i with
  | zero => simp [stateAt]
  | succ i ih =>
    have := ih (Nat.le_of_succ_le hi)
    have := card_stateAt_balls_succ_le_pred h hle (Nat.lt_of_succ_le hi)
    omega

/-- `Algorithm 1` matches all balls within `A.card` rounds whenever `A.card ≤ B.card`. -/
theorem stateAt_balls_eq_empty {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card)
    {i : ℕ} (hi : A.card ≤ i) : (stateAt h A B i).1 = ∅ := by
  have h0 : (stateAt h A B A.card).1 = ∅ := card_eq_zero.mp <| Nat.le_zero.mp <|
    Nat.sub_self A.card ▸ card_stateAt_balls_le_sub h hle (by simpa using A.card_le_univ)
  exact subset_empty.mp (h0 ▸ stateAt_balls_mono h A B hi)

/-- If all balls are cleared by round `k`, then `roundsOn h A B ≤ k`. -/
theorem roundsOn_le_of_stateAt_balls_eq_empty {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} {k : ℕ}
    (hk : (stateAt h A B k).1 = ∅) : roundsOn h A B ≤ k :=
  (card_le_card fun i hi => mem_range.mpr <| by_contra fun hge =>
    (mem_filter.mp hi).2.ne_empty <| subset_empty.mp <|
      hk ▸ stateAt_balls_mono h A B (Nat.le_of_not_lt hge)).trans (by simp)

theorem roundsOn_le_card {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card) :
    roundsOn h A B ≤ A.card :=
  roundsOn_le_of_stateAt_balls_eq_empty h (stateAt_balls_eq_empty h hle le_rfl)

private theorem matchAux_spec {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) (k : ℕ) :
    (∀ a, (matchAux h A B k a).isSome ↔ a ∈ A \ (stateAt h A B k).1) ∧
    (∀ a b, matchAux h A B k a = some b → b ∈ B \ (stateAt h A B k).2) ∧
    (∀ a₁ a₂ b, matchAux h A B k a₁ = some b → matchAux h A B k a₂ = some b → a₁ = a₂) := by
  induction k with
  | zero => simp [matchAux, stateAt]
  | succ k ih =>
    by_cases hk : k < U'
    · obtain ⟨hdom, hran, hinj⟩ := ih
      refine ⟨fun a => ?_, fun a b hab => ?_, fun a₁ a₂ b h₁ h₂ => ?_⟩
      · simp only [matchAux, stateAt, hk, ↓reduceDIte]
        cases hmk : matchAux h A B k a with
        | some _ =>
          have ha := mem_sdiff.mp ((hdom a).mp (by simp [hmk]))
          exact ⟨fun _ => mem_sdiff.mpr ⟨ha.1, fun hm => ha.2 (sdiff_subset hm)⟩, fun _ => rfl⟩
        | none =>
          have hnot : a ∉ A \ (stateAt h A B k).1 := by simp [← hdom a, hmk]
          by_cases haA : a ∈ A
          · have ha_rem : a ∈ (stateAt h A B k).1 := by grind
            cases hrm : roundMatchOpt (h ⟨k, hk⟩) (stateAt h A B k).1 (stateAt h A B k).2 a <;>
              simp [roundStep, hrm, haA, ha_rem]
          · simp [roundMatchOpt, haA,
              show a ∉ (stateAt h A B k).1 from fun hm => haA (stateAt_balls_subset h A B k hm)]
      · simp only [matchAux, stateAt, hk, ↓reduceDIte] at hab ⊢
        cases hmk : matchAux h A B k a with
        | some b' =>
          rw [hmk] at hab
          obtain rfl := Option.some.inj hab
          have hb := mem_sdiff.mp (hran a b' hmk)
          exact mem_sdiff.mpr ⟨hb.1, fun hm => hb.2 (sdiff_subset hm)⟩
        | none =>
          rw [hmk] at hab
          have hm := roundMatchOpt_mem_bins hab
          exact mem_sdiff.mpr ⟨stateAt_bins_subset h A B k hm.2,
            fun h' => (mem_sdiff.mp h').2 (mem_filter.mpr ⟨hm.2, a, hm.1, hab⟩)⟩
      · simp only [matchAux, hk, ↓reduceDIte] at h₁ h₂
        cases h₁' : matchAux h A B k a₁ <;> cases h₂' : matchAux h A B k a₂ <;>
          simp only [h₁', h₂'] at h₁ h₂
        · exact roundMatchOpt_injective (h ⟨k, hk⟩) _ _ h₁ h₂
        · obtain rfl := Option.some.inj h₂.symm
          exact absurd (roundMatchOpt_mem_bins h₁).2 (mem_sdiff.mp (hran a₂ b h₂')).2
        · obtain rfl := Option.some.inj h₁.symm
          exact absurd (roundMatchOpt_mem_bins h₂).2 (mem_sdiff.mp (hran a₁ b h₁')).2
        · exact hinj a₁ a₂ b (h₁'.trans h₁) (h₂'.trans h₂)
    · have hst : stateAt h A B (k + 1) = stateAt h A B k := by simp [stateAt, hk]
      have hma (a) : matchAux h A B (k + 1) a = matchAux h A B k a := by
        dsimp only [matchAux]
        cases matchAux h A B k a <;> simp [hk]
      simpa only [hst, hma] using ih

/-- Unconditional domain characterization of `matchOptOn`: `a` is matched iff `a` starts in
`A` and does not remain unmatched in `(stateAt h A B U').1`. -/
theorem matchOptOn_isSome_iff_mem_sdiff {U' n' : ℕ} (h : Scheme U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') :
    (matchOptOn h A B a).isSome ↔ a ∈ A \ (stateAt h A B U').1 :=
  (matchAux_spec h A B U').1 a

/-- Unconditional range characterization of `matchOptOn`: if `matchOptOn h A B a = some b`,
then `b` starts in `B` and has been removed from `(stateAt h A B U').2`. -/
theorem matchOptOn_eq_some_mem_sdiff {U' n' : ℕ} (h : Scheme U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) {a : Fin U'} {b : Fin n'}
    (hab : matchOptOn h A B a = some b) :
    b ∈ B \ (stateAt h A B U').2 :=
  (matchAux_spec h A B U').2.1 a b hab

/-- If `matchOptOn h A B a = some b`, then `a ∈ A` and `b ∈ B`, with no cardinality precondition
on `A` and `B`. -/
theorem matchOptOn_mem_bins {U' n' : ℕ} (h : Scheme U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) {a : Fin U'} {b : Fin n'}
    (hab : matchOptOn h A B a = some b) :
    a ∈ A ∧ b ∈ B :=
  ⟨(mem_sdiff.mp ((matchOptOn_isSome_iff_mem_sdiff h A B a).mp
      (by simp [hab]))).1,
   (mem_sdiff.mp (matchOptOn_eq_some_mem_sdiff h A B hab)).1⟩

theorem matchOptOn_isSome_iff {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card)
    (a : Fin U') : (matchOptOn h A B a).isSome ↔ a ∈ A := by
  have hAU : A.card ≤ U' := by simpa using A.card_le_univ
  rw [matchOptOn, (matchAux_spec h A B U').1 a,
    stateAt_balls_eq_empty h hle hAU, sdiff_empty]

theorem matchOptOn_injective {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) {a₁ a₂ : Fin U'} {b : Fin n'}
    (h₁ : matchOptOn h A B a₁ = some b) (h₂ : matchOptOn h A B a₂ = some b) : a₁ = a₂ :=
  (matchAux_spec h A B U').2.2 a₁ a₂ b h₁ h₂

theorem matchOpt_isSome_iff {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} (hA : A.card ≤ n') (a : Fin U') :
    (matchOpt h A a).isSome ↔ a ∈ A :=
  matchOptOn_isSome_iff h (by simpa using hA) a

theorem matchOpt_injective {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    {a₁ a₂ : Fin U'} {b : Fin n'}
    (h₁ : matchOpt h A a₁ = some b) (h₂ : matchOpt h A a₂ = some b) : a₁ = a₂ :=
  matchOptOn_injective h A Finset.univ h₁ h₂

theorem rounds_le_card {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} (hA : A.card ≤ n') : rounds h A ≤ A.card :=
  roundsOn_le_card h (by simpa using hA)

/-- Canonical history-independent dynamic matching `σ_A : A ↪ Fin n'` (`Problem 3.1`,
`Algorithm 1`) for any active ball set `A ⊆ Fin U'` of size `A.card ≤ n'`. -/
def matching {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (hA : A.card ≤ n') : A ↪ Fin n' where
  toFun a := (matchOpt h A a.val).get <|
    (matchOptOn_isSome_iff h (by simpa using hA) a.val).mpr a.property
  inj' a₁ a₂ heq := Subtype.ext <|
    matchOptOn_injective h A Finset.univ
      ((Option.some_get _).symm.trans (congrArg some heq))
      (Option.some_get _).symm

@[simp]
theorem matching_apply {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (hA : A.card ≤ n') (a : A) :
    matchOpt h A a.val = some (matching h A hA a) :=
  (Option.some_get _).symm

private theorem matchAux_add_eq_some {U' n' : ℕ} (h : Scheme U' n') (A : Finset (Fin U'))
    (B : Finset (Fin n')) {i : ℕ} {a : Fin U'} {b : Fin n'}
    (hmatch : matchAux h A B i a = some b) :
    ∀ d, matchAux h A B (i + d) a = some b := fun d => by
  induction d with
  | zero => exact hmatch
  | succ d ih => simp [matchAux, ih]

/-- If `a` matches to bin `b` in round `i < U'`, then the final multi-round matching `matchOptOn`
assigns `b` to `a`. -/
theorem matchOptOn_eq_some_of_roundMatchOpt {U' n' : ℕ} (h : Scheme U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) {i : ℕ} (hi : i < U')
    {a : Fin U'} {b : Fin n'}
    (hrm : roundMatchOpt (h ⟨i, hi⟩) (stateAt h A B i).1 (stateAt h A B i).2 a = some b) :
    matchOptOn h A B a = some b := by
  have hnone : matchAux h A B i a = none := Option.not_isSome_iff_eq_none.mp fun his =>
    (mem_sdiff.mp ((matchAux_spec h A B i).1 a |>.mp his)).2 (roundMatchOpt_mem_bins hrm).1
  have hsucc : matchAux h A B (i + 1) a = some b := by simp [matchAux, hnone, hi, hrm]
  simpa [matchOptOn, show i + 1 + (U' - (i + 1)) = U' by omega] using
    matchAux_add_eq_some h A B hsucc (U' - (i + 1))

/-! ### Expected round bound (`Claim 3.3`) -/

private theorem nextItem_mem_erase {M : ℕ} (π : Equiv.Perm (Fin M)) {S : Finset (Fin M)}
    (hcard : 2 ≤ S.card) {z : Fin M} (hz : z ∈ S) : nextItem π S z ∈ S.erase z :=
  mem_erase.mpr ⟨fun heq =>
    clockwiseNextPos_ne_self (P := S.map π.toEmbedding) (by simpa using hcard)
      (mem_map.mpr ⟨z, hz, rfl⟩) (by simpa [nextItem] using congrArg π heq),
    nextItem_mem π ⟨z, hz⟩ z⟩

/-- Single-round symmetry bound (`Claim 3.3` core): over a uniform permutation `π`, the expected
number of balls remaining unmatched after one round is at most `A.card / 2`. Stated in exact `ℕ`
counting form without division. -/
private theorem two_mul_sum_card_balls_roundStep_le {U' n' : ℕ} {A : Finset (Fin U')}
    {B : Finset (Fin n')} (hle : A.card ≤ B.card) :
    2 * ∑ π : RoundPerm U' n', (roundStep π (A, B)).1.card ≤
      A.card * Fintype.card (RoundPerm U' n') := by
  have hpoint (π : RoundPerm U' n') : (roundStep π (A, B)).1 =
      A.bipartiteAbove (fun π a => roundMatchOpt π A B a = none) π := by
    ext a
    simp +contextual [roundStep, bipartiteAbove]
  simp only [hpoint]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum, ← sum_const_nat
    (f := fun _ => Fintype.card (RoundPerm U' n')) fun _ _ => rfl]
  refine sum_le_sum fun a ha => ?_
  set S := activeItems A B
  obtain ⟨b₀, hb₀⟩ := card_pos.mp ((card_pos.mpr ⟨a, ha⟩).trans_le hle)
  have hScard : 2 ≤ S.card := by
    have := card_pos.mpr ⟨a, ha⟩
    linarith [card_activeItems A B]
  set x := ballItem n' a
  have hxS : x ∈ S := ballItem_mem_activeItems.mpr ha
  set y₀ := binItem U' b₀
  have hy₀ : y₀ ∈ S.erase x :=
    mem_erase.mpr ⟨(ballItem_ne_binItem a b₀).symm, binItem_mem_activeItems.mpr hb₀⟩
  let fiber (y : Fin (U' + n')) := Finset.univ.filter fun π : RoundPerm U' n' => nextItem π S x = y
  have hfiber : ∀ y ∈ S.erase x, (fiber y).card = (fiber y₀).card := fun y hy => by
    refine card_equiv (Equiv.mulRight (Equiv.swap y y₀)) fun π => ?_
    simp only [fiber, mem_filter, mem_univ, true_and, Equiv.coe_mulRight]
    rw [nextItem_mul_swap π (mem_of_mem_erase hy) (mem_of_mem_erase hy₀)
      (mem_erase.mp hy).1.symm (mem_erase.mp hy₀).1.symm, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_right]
  have hsum_fiber (T : Finset (Fin (U' + n'))) (hT : T ⊆ S.erase x) :
      ∑ y ∈ T, (fiber y).card = T.card * (fiber y₀).card := by
    rw [sum_congr rfl fun y hy => hfiber y (hT hy), sum_const, smul_eq_mul]
  have htot : Fintype.card (RoundPerm U' n') = (A.card + B.card - 1) * (fiber y₀).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (t := S.erase x) (f := fun π => nextItem π S x)
      fun π _ => nextItem_mem_erase π hScard hxS, hsum_fiber _ Subset.rfl,
      card_erase_of_mem hxS, card_activeItems]
  set badY := (A.erase a).map ⟨ballItem n', ballItem_injective U' n'⟩
  have hbadY_sub : badY ⊆ S.erase x := fun y hy => by
    obtain ⟨a', ha', rfl⟩ := mem_map.mp hy
    exact mem_erase.mpr ⟨(ballItem_injective U' n').ne (mem_erase.mp ha').1,
      ballItem_mem_activeItems.mpr (mem_of_mem_erase ha')⟩
  set badP := Finset.univ.filter fun π : RoundPerm U' n' => roundMatchOpt π A B a = none
  have hbad_maps : ∀ π ∈ badP, nextItem π S x ∈ badY := fun π hπ => by
    have hmem := nextItem_mem_erase π hScard hxS
    rcases mem_activeItems_iff.mp (mem_of_mem_erase hmem) with ⟨a', ha', heq⟩ | ⟨b, _, heq⟩
    · exact heq ▸ mem_map.mpr ⟨a', mem_erase.mpr ⟨fun h => (mem_erase.mp hmem).1
        (by simp [heq, x, h]), ha'⟩, rfl⟩
    · exact absurd (mem_filter.mp hπ).2 (by simp [roundMatchOpt, ha, S, x, heq])
  have hbad_le : badP.card ≤ (A.card - 1) * (fiber y₀).card := by
    rw [card_eq_sum_card_fiberwise hbad_maps]
    refine (sum_le_sum fun y _ => card_le_card (monotone_filter_left _ (subset_univ _))).trans_eq ?_
    rw [hsum_fiber _ hbadY_sub, card_map, card_erase_of_mem ha]
  rw [bipartiteBelow, htot]
  have hle' : 2 * (A.card - 1) ≤ A.card + B.card - 1 := by finset_card
  nlinarith

private theorem stateAt_congr {U' n' : ℕ} {h₁ h₂ : Scheme U' n'} (A : Finset (Fin U'))
    (B : Finset (Fin n')) {k : ℕ} (heq : ∀ (i : Fin U'), i.val < k → h₁ i = h₂ i) :
    stateAt h₁ A B k = stateAt h₂ A B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := ih fun i hi => heq i (Nat.lt_succ_of_lt hi)
    dsimp only [stateAt]
    split_ifs with hk
    · rw [hp, heq ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · exact hp

/-- Multi-round geometric contraction in `ℕ`: after `k ≤ U'` rounds, the sum of `(stateAt h A B k)`
ball counts across all `h : Scheme U' n'`, multiplied by `2 ^ k`, is at most `A.card * |Scheme|`. -/
private theorem two_pow_mul_sum_card_stateAt_le {U' n' : ℕ} {A : Finset (Fin U')}
    {B : Finset (Fin n')} (hle : A.card ≤ B.card) {k : ℕ} (hk : k ≤ U') :
    2 ^ k * ∑ h : Scheme U' n', (stateAt h A B k).1.card ≤
      A.card * Fintype.card (Scheme U' n') := by
  induction k with
  | zero => simp [stateAt, Nat.mul_comm]
  | succ k ih =>
    have hk' : k < U' := Nat.lt_of_succ_le hk
    let e := Equiv.piSplitAt ⟨k, hk'⟩ (fun _ : Fin U' => RoundPerm U' n')
    have hconst (π : RoundPerm U' n') (rest : _) :
        stateAt (e.symm (π, rest)) A B k = stateAt (e.symm (1, rest)) A B k :=
      stateAt_congr A B fun i hik => by
        simp [e, Equiv.piSplitAt_symm_apply, show i ≠ ⟨k, hk'⟩ from fun h => by
          subst h; exact Nat.lt_irrefl k hik]
    have hsum_le : 2 * ∑ h : Scheme U' n', (stateAt h A B (k + 1)).1.card ≤
        ∑ h : Scheme U' n', (stateAt h A B k).1.card := by
      rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
        Fintype.sum_prod_type_right, mul_sum]
      refine sum_le_sum fun rest _ => ?_
      have hst : (∑ π, (stateAt (e.symm (π, rest)) A B (k + 1)).1.card) =
          ∑ π, (roundStep π (stateAt (e.symm (1, rest)) A B k)).1.card :=
        sum_congr rfl fun π _ => by simp [stateAt, hk', e, hconst π rest]
      rw [hst]
      have hs := two_mul_sum_card_balls_roundStep_le
        (card_balls_le_card_bins_stateAt (e.symm (1, rest)) hle k)
      rw [Prod.mk.eta] at hs
      exact hs.trans_eq (by simp [hconst _ rest, Nat.mul_comm])
    calc 2 ^ (k + 1) * ∑ h : Scheme U' n', (stateAt h A B (k + 1)).1.card
        = 2 ^ k * (2 * ∑ h : Scheme U' n', (stateAt h A B (k + 1)).1.card) := by ring
      _ ≤ 2 ^ k * ∑ h : Scheme U' n', (stateAt h A B k).1.card := Nat.mul_le_mul_left _ hsum_le
      _ ≤ A.card * Fintype.card (Scheme U' n') := ih hk'.le

/-- Real-valued expectation of remaining balls after `k ≤ U'` rounds under `schemePMF`:
`𝔼_h[|A_k|] ≤ |A| / 2 ^ k`. -/
private theorem expect_card_balls_stateAt_le {U' n' : ℕ} {A : Finset (Fin U')}
    {B : Finset (Fin n')} (hle : A.card ≤ B.card) {k : ℕ} (hk : k ≤ U') :
    (∑ h : Scheme U' n', ((schemePMF U' n' h).toReal * ((stateAt h A B k).1.card : ℝ))) ≤
      (A.card : ℝ) / (2 : ℝ) ^ k := by
  simp_rw [schemePMF, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← mul_sum]
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  cast_linarith [two_pow_mul_sum_card_stateAt_le (U' := U') hle hk]

/-- **Claim 3.3** ([LiLiangYuZhou2024, Section 3.1]): for any `A ⊆ Fin U'`
and `B ⊆ Fin n'` with `A.card ≤ B.card`, the expected number of rounds `T = roundsOn h A B` under
uniform independent permutations is at most `⌈log₂ |A|⌉ + 2`. -/
theorem expect_roundsOn_le {U' n' : ℕ} {A : Finset (Fin U')} {B : Finset (Fin n')}
    (hle : A.card ≤ B.card) :
    (∑ h : Scheme U' n', (schemePMF U' n' h).toReal * (roundsOn h A B : ℝ)) ≤
      (Nat.clog 2 A.card : ℝ) + 2 := by
  rcases A.eq_empty_or_nonempty with rfl | _
  · have hz (h : Scheme U' n') : roundsOn h ∅ B = 0 :=
      Nat.le_zero.mp (roundsOn_le_of_stateAt_balls_eq_empty h rfl)
    simp [hz]
  set L := Nat.clog 2 A.card
  have hrounds_eq (h : Scheme U' n') : (roundsOn h A B : ℝ) =
      ∑ i ∈ Finset.range U', if (stateAt h A B i).1.Nonempty then (1 : ℝ) else 0 := by
    simp only [roundsOn, ← sum_boole]
  simp_rw [hrounds_eq, mul_sum]
  rw [sum_comm]
  let bound (i : ℕ) : ℝ := if i < L then 1 else (1 / 2 : ℝ) ^ (i - L)
  have hterm : ∀ i ∈ Finset.range U',
      ∑ h : Scheme U' n', (schemePMF U' n' h).toReal *
        (if (stateAt h A B i).1.Nonempty then (1 : ℝ) else 0) ≤ bound i := fun i hi => by
    dsimp only [bound]
    split_ifs with hiL
    · exact Cslib.Probability.PMF.sum_mul_le _ _ 1 fun _ => by split_ifs <;> norm_num
    · refine (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by
          split_ifs with hne <;> [exact_mod_cast card_pos.mpr hne; positivity])
          ENNReal.toReal_nonneg).trans
        ((expect_card_balls_stateAt_le hle (mem_range.mp hi).le).trans ?_)
      have hAL : (A.card : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two _
      refine (div_le_div_of_nonneg_right hAL (by positivity)).trans_eq ?_
      rw [one_div_pow, div_eq_div_iff (by positivity) (by positivity), one_mul,
        ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hiL)]
  refine (sum_le_sum hterm).trans ?_
  calc ∑ i ∈ Finset.range U', bound i ≤ ∑ i ∈ Finset.range (L + U'), bound i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => by
          dsimp only [bound]
          split_ifs <;> positivity
    _ = (L : ℝ) + ∑ j ∈ Finset.range U', (1 / 2 : ℝ) ^ j := by
        rw [sum_range_add, sum_congr rfl fun i hi =>
          show bound i = 1 by simp [bound, mem_range.mp hi]]
        simp [bound]
    _ ≤ L + 2 := add_le_add le_rfl (sum_geometric_two_le U')

/-- Specialization of **Claim 3.3** to all `n'` slots (`B = Finset.univ`): for `A.card ≤ n'`,
`𝔼[rounds h A] ≤ ⌈log₂ |A|⌉ + 2 ≤ 3 * ⌈log₂ (max |A| 2)⌉`. -/
theorem expect_rounds_le {U' n' : ℕ} {A : Finset (Fin U')} (hA : A.card ≤ n') :
    (∑ h : Scheme U' n', (schemePMF U' n' h).toReal * (rounds h A : ℝ)) ≤
      3 * (Nat.clog 2 (max A.card 2) : ℝ) := by
  have h1 := expect_roundsOn_le (U' := U') (B := (Finset.univ : Finset (Fin n')))
    (by simpa using hA)
  dsimp only [rounds]
  cast_linarith [Nat.clog_pos Nat.one_lt_two (by omega : 1 < max A.card 2),
    Nat.clog_mono_right 2 (le_max_left A.card 2)]

/-! ### Single-operation relocation bounds (`Claim 3.4` and `Lemma 3.2`) -/

/-- Total symmetric-difference size `|A ∆ A'| + |B ∆ B'|` between two `(balls, bins)` states. -/
private def pairDiff {U' n' : ℕ} (AB AB' : Finset (Fin U') × Finset (Fin n')) : ℕ :=
  (AB.1 ∆ AB'.1).card + (AB.2 ∆ AB'.2).card

private theorem pairDiff_comm {U' n' : ℕ} (AB AB' : Finset (Fin U') × Finset (Fin n')) :
    pairDiff AB AB' = pairDiff AB' AB := by
  simp [pairDiff, symmDiff_comm]

private theorem card_symmDiff_le_one_of_forall {α : Type*} [DecidableEq α] {s t : Finset α}
    (x : α) (h : ∀ y, y ≠ x → (y ∈ s ↔ y ∈ t)) : (s ∆ t).card ≤ 1 :=
  (card_le_card fun y hy => by
    simp only [mem_symmDiff, mem_singleton] at hy ⊢
    grind).trans (card_singleton x).le

private theorem pairDiff_le_one_left {U' n' : ℕ} {AB AB' : Finset (Fin U') × Finset (Fin n')}
    (a₀ : Fin U') (h1 : ∀ a, a ≠ a₀ → (a ∈ AB.1 ↔ a ∈ AB'.1))
    (h2 : ∀ b, b ∈ AB.2 ↔ b ∈ AB'.2) : pairDiff AB AB' ≤ 1 := by
  simpa [pairDiff, ext h2] using card_symmDiff_le_one_of_forall a₀ h1

private theorem pairDiff_le_one_right {U' n' : ℕ} {AB AB' : Finset (Fin U') × Finset (Fin n')}
    (b₀ : Fin n') (h1 : ∀ a, a ∈ AB.1 ↔ a ∈ AB'.1)
    (h2 : ∀ b, b ≠ b₀ → (b ∈ AB.2 ↔ b ∈ AB'.2)) : pairDiff AB AB' ≤ 1 := by
  simpa [pairDiff, ext h1] using card_symmDiff_le_one_of_forall b₀ h2

private theorem roundMatchOpt_eq_none_of_bins_empty {U' n' : ℕ} (π : RoundPerm U' n')
    (A : Finset (Fin U')) (a : Fin U') :
    roundMatchOpt π A ∅ a = none := by
  cases h : roundMatchOpt π A ∅ a with
  | none => rfl
  | some b => exact absurd (roundMatchOpt_mem_bins h).2 (notMem_empty b)

private theorem roundStep_empty_bins {U' n' : ℕ} (π : RoundPerm U' n')
    (A : Finset (Fin U')) : roundStep π (A, ∅) = (A, ∅) := by
  ext <;> simp [roundStep, roundMatchOpt_eq_none_of_bins_empty]

@[simp]
private theorem mem_roundStep_fst {U' n' : ℕ} (π : RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') :
    a ∈ (roundStep π (A, B)).1 ↔ a ∈ A ∧ roundMatchOpt π A B a = none := by
  simp only [roundStep, mem_sdiff, mem_filter]
  cases roundMatchOpt π A B a <;> simp

private theorem mem_roundStep_snd {U' n' : ℕ} (π : RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (b : Fin n') :
    b ∈ (roundStep π (A, B)).2 ↔ b ∈ B ∧ ∀ a, roundMatchOpt π A B a ≠ some b := by
  simp only [roundStep, mem_sdiff, mem_filter]
  exact ⟨fun ⟨hb, h⟩ => ⟨hb, fun a hab => h ⟨hb, a, (roundMatchOpt_mem_bins hab).1, hab⟩⟩,
    fun ⟨hb, h⟩ => ⟨hb, fun ⟨_, a, _, hab⟩ => h a hab⟩⟩

private theorem card_filter_ne_le {α β : Type*} [Fintype α] [DecidableEq β]
    {f g : α → β} (s : Finset α) (h : ∀ a, a ∉ s → g a = f a) :
    (Finset.univ.filter fun a => f a ≠ g a).card ≤ s.card :=
  card_le_card fun a ha => by_contra fun hns => (mem_filter.mp ha).2 (h a hns).symm

/-- Inserting a single bin `bStar ∉ B` preserves `pairDiff ≤ 1` across `roundStep` and changes
at most `1` ball's single-round match (`Claim 3.4` bin-insertion case,
[LiLiangYuZhou2024, Section 3.1]). -/
private theorem roundStep_insert_bin {U' n' : ℕ} (π : RoundPerm U' n') (A : Finset (Fin U'))
    {B : Finset (Fin n')} {bStar : Fin n'} (hbStar : bStar ∉ B) :
    pairDiff (roundStep π (A, B)) (roundStep π (A, insert bStar B)) ≤ 1 ∧
      (Finset.univ.filter fun a =>
        roundMatchOpt π A B a ≠ roundMatchOpt π A (insert bStar B) a).card ≤ 1 := by
  set S := activeItems A B
  have hS_ins : activeItems A (insert bStar B) = insert (binItem U' bStar) S := by
    simp [S, activeItems, union_insert]
  by_cases hSne : S.Nonempty
  · have hzStar : binItem U' bStar ∉ S := by simpa [S] using hbStar
    obtain ⟨x₀, hx₀S, hnx₀, _, hnw⟩ := exists_insert_nextItem π hSne hzStar
    have hsame (a : Fin U') (hne : ballItem n' a ≠ x₀) :
        roundMatchOpt π A (insert bStar B) a = roundMatchOpt π A B a := by
      by_cases ha : a ∈ A
      · simp [roundMatchOpt, ha, hS_ins, S, hnw _ (ballItem_mem_activeItems.mpr ha) hne]
      · simp [roundMatchOpt, ha]
    rcases mem_activeItems_iff.mp hx₀S with ⟨a₀, ha₀A, rfl⟩ | ⟨b₀, _, rfl⟩
    · have hsame' (a : Fin U') (h : a ≠ a₀) := hsame a fun e => h (ballItem_injective U' n' e)
      have ha₀_new : roundMatchOpt π A (insert bStar B) a₀ = some bStar := by
        simp [roundMatchOpt, ha₀A, hS_ins, hnx₀]
      refine ⟨?_, (card_filter_ne_le {a₀} fun a ha =>
        hsame' a (mem_singleton.not.mp ha)).trans_eq (card_singleton a₀)⟩
      cases hold : roundMatchOpt π A B a₀ with
      | none =>
        exact pairDiff_le_one_left a₀
          (fun a h => by grind [mem_roundStep_fst]) (fun b => by grind [mem_roundStep_snd])
      | some b₁ =>
        exact pairDiff_le_one_right b₁
          (fun a => by grind [mem_roundStep_fst]) (fun b h => by grind [mem_roundStep_snd])
    · have hall (a : Fin U') := hsame a (ballItem_ne_binItem a b₀)
      exact ⟨pairDiff_le_one_right bStar (fun a => by simp [hall])
        (fun b h => by grind [mem_roundStep_snd]), by simp [hall]⟩
  · obtain ⟨rfl, rfl⟩ := eq_empty_of_not_nonempty_activeItems hSne
    exact ⟨pairDiff_le_one_right bStar (by simp [roundStep_empty_balls])
      (fun b h => by simp [roundStep_empty_balls, h]), by simp [roundMatchOpt]⟩

/-- Inserting a single ball `aStar ∉ A` preserves `pairDiff ≤ 1` across `roundStep` and changes
at most `2` balls' single-round matches (`Claim 3.4` ball-insertion case). -/
private theorem roundStep_insert_ball {U' n' : ℕ} (π : RoundPerm U' n') {A : Finset (Fin U')}
    {aStar : Fin U'} (haStar : aStar ∉ A) (B : Finset (Fin n')) :
    pairDiff (roundStep π (A, B)) (roundStep π (insert aStar A, B)) ≤ 1 ∧
      (Finset.univ.filter fun a =>
        roundMatchOpt π A B a ≠ roundMatchOpt π (insert aStar A) B a).card ≤ 2 := by
  set S := activeItems A B
  have hS_ins : activeItems (insert aStar A) B = insert (ballItem n' aStar) S := by
    simp [S, activeItems, insert_union]
  by_cases hSne : S.Nonempty
  · have hzStar : ballItem n' aStar ∉ S := by simpa [S] using haStar
    obtain ⟨x₀, hx₀S, hnx₀, hnz, hnw⟩ := exists_insert_nextItem π hSne hzStar
    have hsame (a : Fin U') (h₁ : a ≠ aStar) (h₂ : ballItem n' a ≠ x₀) :
        roundMatchOpt π (insert aStar A) B a = roundMatchOpt π A B a := by
      by_cases ha : a ∈ A
      · simp [roundMatchOpt, ha, mem_insert_of_mem ha, hS_ins, S,
          hnw _ (ballItem_mem_activeItems.mpr ha) h₂]
      · simp [roundMatchOpt, ha, h₁]
    have haStar_old : roundMatchOpt π A B aStar = none :=
      roundMatchOpt_eq_none_of_not_mem π A B haStar
    rcases mem_activeItems_iff.mp hx₀S with ⟨a₀, ha₀A, rfl⟩ | ⟨b₀, _, rfl⟩
    · have ha₀_new : roundMatchOpt π (insert aStar A) B a₀ = none := by
        simp [roundMatchOpt, mem_insert_of_mem ha₀A, hS_ins, hnx₀]
      have haStar_new : roundMatchOpt π (insert aStar A) B aStar = roundMatchOpt π A B a₀ := by
        simp [roundMatchOpt, ha₀A, hS_ins, S, hnz]
      have hsame' (a : Fin U') (h₁ : a ≠ aStar) (h₂ : a ≠ a₀) :=
        hsame a h₁ fun e => h₂ (ballItem_injective U' n' e)
      refine ⟨?_, (card_filter_ne_le {aStar, a₀} fun a ha =>
        hsame' a (by grind) (by grind)).trans Finset.card_le_two⟩
      cases hold : roundMatchOpt π A B a₀ with
      | none =>
        exact pairDiff_le_one_left aStar
          (fun a h => by grind [mem_roundStep_fst]) (fun b => by grind [mem_roundStep_snd])
      | some b₁ =>
        exact pairDiff_le_one_left a₀
          (fun a h => by grind [mem_roundStep_fst]) (fun b => by grind [mem_roundStep_snd])
    · have hsame_A (a : Fin U') (h : a ≠ aStar) := hsame a h (ballItem_ne_binItem a b₀)
      have haStar_new : roundMatchOpt π (insert aStar A) B aStar =
          asBin? (nextItem π S (binItem U' b₀)) := by simp [roundMatchOpt, hS_ins, hnz]
      refine ⟨?_, ((card_filter_ne_le {aStar} fun a ha =>
        hsame_A a (mem_singleton.not.mp ha)).trans_eq (card_singleton aStar)).trans (by omega)⟩
      cases hbin : asBin? (nextItem π S (binItem U' b₀)) with
      | none =>
        exact pairDiff_le_one_left aStar
          (fun a h => by grind [mem_roundStep_fst]) (fun b => by grind [mem_roundStep_snd])
      | some b₁ =>
        exact pairDiff_le_one_right b₁
          (fun a => by grind [mem_roundStep_fst]) (fun b h => by grind [mem_roundStep_snd])
  · obtain ⟨rfl, rfl⟩ := eq_empty_of_not_nonempty_activeItems hSne
    exact ⟨pairDiff_le_one_left aStar (fun a h => by simp [roundStep_empty_bins, h])
      (by simp [roundStep_empty_bins]), by simp [roundMatchOpt_eq_none_of_bins_empty]⟩

private theorem symmDiff_card_eq_one_cases {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : (s ∆ t).card = 1) :
    (∃ x ∉ s, t = insert x s) ∨ (∃ x ∉ t, s = insert x t) := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h
  have hmem (z : α) : (z ∈ s ∧ z ∉ t) ∨ (z ∈ t ∧ z ∉ s) ↔ z = x := by
    simpa [mem_symmDiff] using congrArg (z ∈ ·) hx
  by_cases hxs : x ∈ s
  · exact .inr ⟨x, by grind, Finset.ext fun z => by grind⟩
  · exact .inl ⟨x, hxs, Finset.ext fun z => by grind⟩

/-- Single-round invariant of **Claim 3.4**: whenever `pairDiff AB AB' ≤ 1`, `roundStep π`
preserves `pairDiff ≤ 1` and alters at most `2` balls' single-round match assignments. -/
private theorem pairDiff_roundStep_le_one {U' n' : ℕ} (π : RoundPerm U' n')
    {AB AB' : Finset (Fin U') × Finset (Fin n')} (hp : pairDiff AB AB' ≤ 1) :
    pairDiff (roundStep π AB) (roundStep π AB') ≤ 1 ∧
      (Finset.univ.filter fun a =>
        roundMatchOpt π AB.1 AB.2 a ≠ roundMatchOpt π AB'.1 AB'.2 a).card ≤ 2 := by
  rcases AB with ⟨A, B⟩
  rcases AB' with ⟨A', B'⟩
  dsimp only [pairDiff] at hp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h1
  · obtain rfl : A = A' := symmDiff_eq_bot.mp (card_eq_zero.mp (by omega))
    obtain rfl : B = B' := symmDiff_eq_bot.mp (card_eq_zero.mp (by omega))
    simp [pairDiff]
  · rcases (by omega : ((A ∆ A').card = 1 ∧ (B ∆ B').card = 0) ∨
        ((A ∆ A').card = 0 ∧ (B ∆ B').card = 1)) with ⟨hA1, hB0⟩ | ⟨hA0, hB1⟩
    · obtain rfl : B = B' := symmDiff_eq_bot.mp (card_eq_zero.mp hB0)
      rcases symmDiff_card_eq_one_cases hA1 with ⟨_, ha, rfl⟩ | ⟨_, ha, rfl⟩
      exacts [roundStep_insert_ball π ha B,
        by simpa only [pairDiff_comm, ne_comm] using roundStep_insert_ball π ha B]
    · obtain rfl : A = A' := symmDiff_eq_bot.mp (card_eq_zero.mp hA0)
      rcases symmDiff_card_eq_one_cases hB1 with ⟨_, hb, rfl⟩ | ⟨_, hb, rfl⟩
      · have h := roundStep_insert_bin π A hb
        exact ⟨h.1, h.2.trans (by decide)⟩
      · have h := roundStep_insert_bin π A hb
        simpa only [pairDiff_comm, ne_comm] using And.intro h.1 (h.2.trans (by decide))

private theorem pairDiff_stateAt_le_one {U' n' : ℕ} (h : Scheme U' n')
    {A A' : Finset (Fin U')} {B B' : Finset (Fin n')}
    (hp : pairDiff (A, B) (A', B') ≤ 1) (i : ℕ) :
    pairDiff (stateAt h A B i) (stateAt h A' B' i) ≤ 1 := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    dsimp only [stateAt]
    split_ifs with hi
    exacts [(pairDiff_roundStep_le_one (h ⟨i, hi⟩) ih).1, ih]

/-- If `roundsOn h A B ≤ i` and `A.card ≤ B.card`, all balls have been matched by round `i`. -/
theorem stateAt_balls_eq_empty_of_roundsOn_le {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card)
    {i : ℕ} (hi : roundsOn h A B ≤ i) : (stateAt h A B i).1 = ∅ := by
  by_cases hiU : i < U'
  · by_contra hne
    have hcard := card_le_card (s := Finset.range (i + 1))
      (t := (Finset.range U').filter fun j => (stateAt h A B j).1.Nonempty) fun j hj =>
      have hjle := Nat.lt_succ_iff.mp (mem_range.mp hj)
      mem_filter.mpr ⟨mem_range.mpr (hjle.trans_lt hiU),
        (ne_empty_iff_nonempty.mp hne).mono (stateAt_balls_mono h A B hjle)⟩
    rw [card_range] at hcard
    dsimp only [roundsOn] at hi
    omega
  · exact stateAt_balls_eq_empty h hle
      ((show A.card ≤ U' by simpa using A.card_le_univ).trans (Nat.le_of_not_lt hiU))

/-- **Claim 3.4** round-count stability ([LiLiangYuZhou2024, Section 3.1]): under a single-element
change `pairDiff (A, B) (A', B') ≤ 1`, `roundsOn h A' B' ≤ roundsOn h A B + 1`. -/
private theorem roundsOn_le_succ_of_pairDiff_le_one {U' n' : ℕ} (h : Scheme U' n')
    {A A' : Finset (Fin U')} {B B' : Finset (Fin n')}
    (hle : A.card ≤ B.card) (hle' : A'.card ≤ B'.card) (hp : pairDiff (A, B) (A', B') ≤ 1) :
    roundsOn h A' B' ≤ roundsOn h A B + 1 := by
  set T := roundsOn h A B
  have hpd := pairDiff_stateAt_le_one h hp T
  rw [pairDiff, stateAt_balls_eq_empty_of_roundsOn_le h hle le_rfl,
    show (∅ : Finset _) ∆ (stateAt h A' B' T).1 = (stateAt h A' B' T).1 from bot_symmDiff _] at hpd
  by_cases hTU : T < U'
  · have := card_stateAt_balls_succ_le_pred h hle' hTU
    exact roundsOn_le_of_stateAt_balls_eq_empty h (card_eq_zero.mp (by omega))
  · have : roundsOn h A' B' ≤ U' := (card_le_card (filter_subset _ _)).trans (by simp)
    omega

private theorem matchAux_eq_of_roundsOn_le {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} {B : Finset (Fin n')} (hle : A.card ≤ B.card)
    {M k : ℕ} (hRM : roundsOn h A B ≤ M) (hMk : M ≤ k) (hkU : k ≤ U') :
    matchAux h A B k = matchAux h A B M := by
  induction hMk with
  | refl => rfl
  | @step k hMk ih =>
    have hkU' : k < U' := Nat.lt_of_succ_le hkU
    funext a
    dsimp only [matchAux]
    rw [ih hkU'.le]
    cases matchAux h A B M a with
    | some _ => rfl
    | none =>
      simp [hkU', roundMatchOpt, stateAt_balls_eq_empty_of_roundsOn_le h hle (hRM.trans hMk)]

/-- **Claim 3.4** relocation bound ([LiLiangYuZhou2024, Section 3.1]): under
`pairDiff (A, B) (A', B') ≤ 1`, at most `2 * (roundsOn h A B + 1)` balls change their assigned bin
(including any inserted or deleted ball). -/
private theorem relocDist_le_of_pairDiff_le_one {U' n' : ℕ} (h : Scheme U' n')
    {A A' : Finset (Fin U')} {B B' : Finset (Fin n')}
    (hle : A.card ≤ B.card) (hle' : A'.card ≤ B'.card)
    (hp : pairDiff (A, B) (A', B') ≤ 1) :
    relocDist (matchOptOn h A B) (matchOptOn h A' B') ≤ 2 * (roundsOn h A B + 1) := by
  set M := min U' (max (roundsOn h A B) (roundsOn h A' B'))
  have haux_diff : ∀ k ≤ M, relocDist (matchAux h A B k) (matchAux h A' B' k) ≤ 2 * k := by
    intro k hkM
    induction k with
    | zero => simp [relocDist, matchAux]
    | succ k ih =>
      have hkU : k < U' := Nat.lt_of_succ_le (hkM.trans (min_le_left _ _))
      have hsub : (univ.filter fun a => matchAux h A B (k + 1) a ≠ matchAux h A' B' (k + 1) a) ⊆
          (univ.filter fun a => matchAux h A B k a ≠ matchAux h A' B' k a) ∪
          (univ.filter fun a =>
            roundMatchOpt (h ⟨k, hkU⟩) (stateAt h A B k).1 (stateAt h A B k).2 a ≠
              roundMatchOpt (h ⟨k, hkU⟩) (stateAt h A' B' k).1 (stateAt h A' B' k).2 a) := by
        intro a ha
        simp only [mem_filter, mem_univ, true_and, mem_union, matchAux, hkU, ↓reduceDIte] at ha ⊢
        cases h₁ : matchAux h A B k a <;> cases h₂ : matchAux h A' B' k a <;> simp_all
      have hRk := (pairDiff_roundStep_le_one (h ⟨k, hkU⟩) (pairDiff_stateAt_le_one h hp k)).2
      have hih := ih (Nat.le_of_succ_le hkM)
      finset_card [relocDist]
  have hf : matchAux h A B U' = matchAux h A B M ∧ matchAux h A' B' U' = matchAux h A' B' M := by
    by_cases hMU : M = U'
    · simp [hMU]
    · have hmax : max (roundsOn h A B) (roundsOn h A' B') = M := (min_eq_right (by grind)).symm
      exact ⟨matchAux_eq_of_roundsOn_le h hle ((le_max_left _ _).trans_eq hmax)
          (min_le_left _ _) le_rfl,
        matchAux_eq_of_roundsOn_le h hle' ((le_max_right _ _).trans_eq hmax)
          (min_le_left _ _) le_rfl⟩
  rw [matchOptOn, matchOptOn, hf.1, hf.2]
  exact (haux_diff M le_rfl).trans (Nat.mul_le_mul_left 2 <| (min_le_right _ _).trans <|
    max_le (Nat.le_succ _) (roundsOn_le_succ_of_pairDiff_le_one h hle hle' hp))

/-- Single-key insertion relocation bound (`Claim 3.4`, `B = Finset.univ`). -/
theorem relocDist_insert_le {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} (x : Fin U') (hins : (insert x A).card ≤ n') :
    relocDist (matchOpt h A) (matchOpt h (insert x A)) ≤ 2 * (rounds h A + 1) :=
  relocDist_le_of_pairDiff_le_one h
    (by simpa using (card_le_card (subset_insert x A)).trans hins)
    (by simpa using hins)
    (pairDiff_le_one_left x (fun _ h => by simp [h]) fun _ => Iff.rfl)

/-- Single-key deletion relocation bound (`Claim 3.4`, `B = Finset.univ`). -/
theorem relocDist_delete_le {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} (x : Fin U') (hA : A.card ≤ n') :
    relocDist (matchOpt h A) (matchOpt h (A.erase x)) ≤ 2 * (rounds h A + 1) :=
  relocDist_le_of_pairDiff_le_one h (by simpa using hA)
    (by simpa using card_erase_le.trans hA)
    (pairDiff_le_one_left x (fun _ h => by simp [h]) fun _ => Iff.rfl)

/-- Atomic key-replacement relocation bound (`Section 5.2` leaf minimap replacement
`(A \ {x}) ∪ {y}` at fixed capacity `A.card ≤ n'`): decomposes through `A.erase x` without ever
exceeding `n'` active balls. -/
theorem relocDist_replace_le {U' n' : ℕ} (h : Scheme U' n')
    {A : Finset (Fin U')} (x y : Fin U') (hA : A.card ≤ n')
    (hrep : (insert y (A.erase x)).card ≤ n') :
    relocDist (matchOpt h A) (matchOpt h (insert y (A.erase x))) ≤ 4 * rounds h A + 6 := by
  have h1 := relocDist_delete_le h x hA
  have h2 := relocDist_insert_le h (A := A.erase x) y hrep
  have hT : rounds h (A.erase x) ≤ rounds h A + 1 :=
    roundsOn_le_succ_of_pairDiff_le_one h (by simpa using hA)
      (by simpa using card_erase_le.trans hA)
      (pairDiff_le_one_left x (fun _ h => by simp [h]) fun _ => Iff.rfl)
  have htri := relocDist_triangle (matchOpt h A) (matchOpt h (A.erase x))
    (matchOpt h (insert y (A.erase x)))
  omega

/-- A scheme-indexed cost bounded by `a + b * rounds h A` for every scheme `h` has expectation at
most `(a + 3 b) * ⌈log₂ (max |A| 2)⌉`: average the pointwise bound and apply `expect_rounds_le`. -/
theorem expect_le_of_le_add_mul_rounds {U' n' : ℕ} {A : Finset (Fin U')}
    (hA : A.card ≤ n') (cost : Scheme U' n' → ℕ) (a b : ℕ)
    (hcost : ∀ h, cost h ≤ a + b * rounds h A) :
    (∑ h : Scheme U' n', (schemePMF U' n' h).toReal * (cost h : ℝ)) ≤
      ((a + 3 * b : ℕ) : ℝ) * (Nat.clog 2 (max A.card 2) : ℝ) := by
  have h1 := Cslib.Probability.PMF.sum_le_affine (schemePMF U' n')
    fun h => (by exact_mod_cast hcost h : (cost h : ℝ) ≤ (a : ℝ) + (b : ℝ) * (rounds h A : ℝ))
  have hb := mul_le_mul_of_nonneg_left (expect_rounds_le (U' := U') hA) (Nat.cast_nonneg (α := ℝ) b)
  cast_nlinarith [Nat.clog_pos Nat.one_lt_two (by omega : 1 < max A.card 2)]

/-- **Lemma 3.2** ([LiLiangYuZhou2024, Section 3.1]) for ball insertion:
expected relocation cost is `O(log (max |A| 2))`. -/
theorem expect_relocDist_insert_le {U' n' : ℕ} {A : Finset (Fin U')} (x : Fin U')
    (hins : (insert x A).card ≤ n') :
    (∑ h : Scheme U' n',
      (schemePMF U' n' h).toReal * (relocDist (matchOpt h A) (matchOpt h (insert x A)) : ℝ)) ≤
      8 * (Nat.clog 2 (max A.card 2) : ℝ) :=
  (expect_le_of_le_add_mul_rounds ((card_le_card (subset_insert x A)).trans hins) _ 2 2
    fun h => by linarith [relocDist_insert_le h x hins]).trans_eq (by norm_num)

/-- **Lemma 3.2** for ball deletion: expected relocation cost is `O(log (max |A| 2))`. -/
theorem expect_relocDist_delete_le {U' n' : ℕ} {A : Finset (Fin U')} (x : Fin U')
    (hA : A.card ≤ n') :
    (∑ h : Scheme U' n',
      (schemePMF U' n' h).toReal * (relocDist (matchOpt h A) (matchOpt h (A.erase x)) : ℝ)) ≤
      8 * (Nat.clog 2 (max A.card 2) : ℝ) :=
  (expect_le_of_le_add_mul_rounds hA _ 2 2
    fun h => by linarith [relocDist_delete_le h x hA]).trans_eq (by norm_num)

/-- **Lemma 3.2** for atomic ball replacement `(A.erase x) ∪ {y}`: expected relocation cost is
`O(log (max |A| 2))`. -/
theorem expect_relocDist_replace_le {U' n' : ℕ} {A : Finset (Fin U')}
    (x y : Fin U') (hA : A.card ≤ n') (hrep : (insert y (A.erase x)).card ≤ n') :
    (∑ h : Scheme U' n',
      (schemePMF U' n' h).toReal *
        (relocDist (matchOpt h A) (matchOpt h (insert y (A.erase x))) : ℝ)) ≤
      18 * (Nat.clog 2 (max A.card 2) : ℝ) :=
  (expect_le_of_le_add_mul_rounds hA _ 6 4
    fun h => by linarith [relocDist_replace_le h x y hA hrep]).trans_eq (by norm_num)

end Cslib.DataStructure.Dictionary.DynamicMatching
