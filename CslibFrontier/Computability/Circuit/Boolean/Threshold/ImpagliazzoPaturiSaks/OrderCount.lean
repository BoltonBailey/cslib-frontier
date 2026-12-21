/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Subcube
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Counting bad cuts: the combinatorial core of Lemma 5.2 of Impagliazzo, Paturi and Saks

This module proves the combinatorial core of Lemma 5.2 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997]. A set `K` of variables is ordered by a
permutation `π`; a cut `b` splits off the first `b` elements `firstIn K π b`, which are set to `β`,
while the rest of `K` is set to `¬β` and the variables outside `K` keep the default `ρ0`
(`setBy`). For a fixed set `U ⊆ K` of variables that stay free, the pair `(π, b)` is *bad*
(`Bad`) if `f` is not constant on the resulting subcube with free variables `U`.

The ordering lemma (`exists_cut_of_monotone`) shows that for every ordering at most `i = |U|`
cuts are bad when `U` is the block of `K` in positions `[b, b + i)`. Averaging over all orderings
by a reordering of positions (`reorder`) turns this into the counting bound `sum_bad_le`:
over all cuts `b ≤ |K| - i`, all `U ⊆ K` with `|U| = i` and all orderings, there are at most
`i · C(|K|, i) · n!` bad cases.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.firstIn`: the first `c` elements of a set in a
  given ordering.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.setBy`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.Bad`: setting a block and bad cuts.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.sum_bad_le`: the counting core of Lemma 5.2.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 5, Lemma 5.2][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString

variable {n : ℕ}


open Finset
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_card_fiber_eq)


/-! ### Rank in a subset -/

/-- The rank of `p` in `S`: the number of smaller elements of `S`. -/
@[expose] def rankIn (S : Finset (Fin n)) (p : Fin n) : ℕ := (S.filter (· < p)).card

private theorem rankIn_lt_rankIn {S : Finset (Fin n)} {p q : Fin n} (hp : p ∈ S) (hpq : p < q) :
    rankIn S p < rankIn S q :=
  card_lt_card ⟨fun _ hx => mem_filter.2 ⟨(mem_filter.1 hx).1, lt_trans (mem_filter.1 hx).2 hpq⟩,
    not_subset.2 ⟨p, mem_filter.2 ⟨hp, hpq⟩, by simp⟩⟩

private theorem rankIn_lt_card {S : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ S) : rankIn S p < S.card :=
  card_lt_card ⟨filter_subset _ _, not_subset.2 ⟨p, hp, by simp⟩⟩

private theorem rankIn_injOn (S : Finset (Fin n)) : Set.InjOn (rankIn S) S :=
  StrictMonoOn.injOn fun _ hp _ _ h => rankIn_lt_rankIn hp h

private theorem image_rankIn (S : Finset (Fin n)) : S.image (rankIn S) = range S.card :=
  eq_of_subset_of_card_le
    (fun _ hr => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
      exact mem_range.2 (rankIn_lt_card hp))
    (by rw [card_range, card_image_of_injOn (rankIn_injOn S)])

/-- The first `c` elements of `S`. -/
@[expose] def initSeg (S : Finset (Fin n))
    (c : ℕ) : Finset (Fin n) := S.filter (fun p => rankIn S p < c)

/-- `p` is among the first `c` elements of `S` exactly when it lies in `S` with rank below `c`. -/
theorem mem_initSeg {S : Finset (Fin n)} {c : ℕ} {p : Fin n} :
    p ∈ initSeg S c ↔ p ∈ S ∧ rankIn S p < c :=
  mem_filter

private theorem initSeg_subset (S : Finset (Fin n)) (c : ℕ) : initSeg S c ⊆ S := filter_subset _ _

private theorem card_initSeg (S : Finset (Fin n)) (c : ℕ) : (initSeg S c).card = min c S.card := by
  have h1 : (initSeg S c).image (rankIn S) = range (min c S.card) := by
    have hr : range (min c S.card) = (range S.card).filter (· < c) := by
      ext r
      simp only [mem_filter, mem_range]
      omega
    rw [hr, ← image_rankIn S]
    ext r
    simp only [initSeg, mem_image, mem_filter]
    exact ⟨fun ⟨p, ⟨hp, hc⟩, he⟩ => ⟨⟨p, hp, he⟩, he ▸ hc⟩,
      fun ⟨⟨p, hp, he⟩, hc⟩ => ⟨p, ⟨hp, he.symm ▸ hc⟩, he⟩⟩
  rw [← card_image_of_injOn ((rankIn_injOn S).mono (initSeg_subset S c)), h1, card_range]

private theorem initSeg_mono (S : Finset (Fin n)) {c c' : ℕ}
    (h : c ≤ c') : initSeg S c ⊆ initSeg S c' := fun _ hx =>
  mem_filter.2 ⟨(mem_filter.1 hx).1, lt_of_lt_of_le (mem_filter.1 hx).2 h⟩

/-! ### Orderings, cuts and bad cases -/

/-- The first `c` elements of `C` in the ordering `π`. -/
@[expose] def firstIn (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (c : ℕ) : Finset (Fin n) :=
  C.filter (fun x => rankIn (C.map π.toEmbedding) (π x) < c)

/-- The first elements of `C` lie in `C`. -/
theorem firstIn_subset (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (c : ℕ) : firstIn C π c ⊆ C :=
  filter_subset _ _

private theorem firstIn_mono (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) {c c' : ℕ} (h : c ≤ c') :
    firstIn C π c ⊆ firstIn C π c' := fun _ hx =>
  mem_filter.2 ⟨(mem_filter.1 hx).1, lt_of_lt_of_le (mem_filter.1 hx).2 h⟩

/-- `x` is among the first `c` elements of `C` in the ordering `π` exactly when `π x` is among
the first `c` elements of the image `π(C)`. -/
theorem mem_firstIn {C : Finset (Fin n)} {π : Equiv.Perm (Fin n)} {c : ℕ} {x : Fin n} :
    x ∈ firstIn C π c ↔ π x ∈ initSeg (C.map π.toEmbedding) c := by
  simp [firstIn, initSeg]

/-- The elements of `K` with rank in `[b, b + i)`. -/
private def middleBlock (K : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (b i : ℕ) : Finset (Fin n) :=
  firstIn K π (b + i) \ firstIn K π b

private theorem middleBlock_subset (K : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (b i : ℕ) :
    middleBlock K π b i ⊆ K := fun _ hx => firstIn_subset K π _ (mem_sdiff.1 hx).1

section Core

variable (f : BitString n → Bool) (β ρ0 : BitString n) (K : Finset (Fin n))

/-- Set `B` to `β`, the rest of `K` to `¬β`, and the variables outside `K` to `ρ0`. -/
@[expose] def setBy (B : Finset (Fin n)) : BitString n :=
  fun x => if x ∈ B then β x else if x ∈ K then !β x else ρ0 x

/-- After setting `B`, the function `f` is not constant on the free variables `U`. -/
@[expose] def Bad (U B : Finset (Fin n)) : Prop := ¬ ConstOn f (setBy β ρ0 K B) U

open scoped Classical in
/-- For every ordering, at most `i` cuts are bad when the middle block is free. -/
private theorem card_bad_cuts_le (hf : Monotone fun x => f (x + β))
    (π : Equiv.Perm (Fin n)) (i : ℕ) :
    ((range (K.card - i + 1)).filter
      (fun b => Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b))).card ≤ i := by
  have hlift : ∀ b α, AgreesOff (middleBlock K π b i)
      (setBy β ρ0 K (firstIn K π b)) α → lift ρ0 K (proj K α) = α := fun b α hα =>
    lift_proj ρ0 K fun x hx => by
      have hxv : x ∉ firstIn K π b := fun h => hx (firstIn_subset K π b h)
      rw [hα x fun h => hx (middleBlock_subset K π b i h)]
      simp [setBy, hxv, hx]
  let g : BitString K.card → Bool := fun γ => f (lift ρ0 K γ)
  by_cases hk : ∃ γ γ', g γ ≠ g γ'
  swap
  · push Not at hk
    rw [filter_false_of_mem fun b _ hs => hs fun α α' h1 h2 =>
      (congrArg f (hlift b α h1)).symm.trans ((hk _ _).trans (congrArg f (hlift b α' h2)))]
    simp
  let pos : Fin K.card → ℕ := fun t => rankIn (K.map π.toEmbedding) (π (embed K t))
  obtain ⟨j, -, -, hA, hB⟩ := exists_cut (f := g) (β := fun t => β (embed K t))
    (monotone_lift_add ρ0 K hf) hk pos K.card fun t => by
      simpa [pos] using rankIn_lt_card (mem_map_of_mem π.toEmbedding (embed_mem K t))
  have hconst : ∀ b (c : Bool) (R : ℕ → Prop),
      (∀ γ, (∀ t, R (pos t) → γ t = xor c (β (embed K t))) → g γ = c) →
      (∀ t, R (pos t) → embed K t ∉ middleBlock K π b i ∧
        (embed K t ∈ firstIn K π b ↔ c = false)) →
      ConstOn f (setBy β ρ0 K (firstIn K π b)) (middleBlock K π b i) := by
    intro b c R hR hK
    have hc : ∀ α, AgreesOff (middleBlock K π b i) (setBy β ρ0 K (firstIn K π b)) α → f α = c :=
      fun α hα => by
        rw [← hlift b α hα]
        refine hR _ fun t ht => ?_
        obtain ⟨hxm, hxB⟩ := hK t ht
        simp only [proj, hα _ hxm, setBy, embed_mem K t]
        cases c <;> by_cases hxv : embed K t ∈ firstIn K π b <;> simp [hxv] at hxB ⊢
    exact fun α α' h1 h2 => (hc α h1).trans (hc α' h2).symm
  have key : ∀ b, Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) → b < j ∧ j ≤ b + i := by
    intro b hs
    by_contra hc
    rcases not_and_or.1 hc with h1 | h1
    · refine hs (hconst b false (· < j) (fun γ hγ => hA γ fun t ht => by simpa using hγ t ht)
        fun t ht => ?_)
      have hxv : embed K t ∈ firstIn K π b :=
        mem_filter.2 ⟨embed_mem K t, lt_of_lt_of_le ht (Nat.le_of_not_lt h1)⟩
      exact ⟨fun hm => (mem_sdiff.1 hm).2 hxv, iff_of_true hxv rfl⟩
    · refine hs (hconst b true (j ≤ · + 1) (fun γ hγ => hB γ fun t ht => by simpa using hγ t ht)
        fun t ht => ?_)
      have hxv : embed K t ∉ firstIn K π (b + i) := fun hv => by
        have := (mem_filter.1 hv).2
        simp only [pos] at ht
        omega
      exact ⟨fun hm => hxv (mem_sdiff.1 hm).1,
        iff_of_false (fun hv => hxv (firstIn_mono K π (by omega) hv)) (by simp)⟩
  calc ((range (K.card - i + 1)).filter
        (fun b => Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b))).card
      ≤ (Ico (j - i) j).card := card_le_card fun b hb => by
        obtain ⟨h1, h2⟩ := key b (mem_filter.1 hb).2
        exact mem_Ico.2 ⟨by omega, h1⟩
    _ ≤ i := by
      rw [Nat.card_Ico]
      omega

end Core

/-! ### Permutations with prescribed parts -/

/-- Parts of the source positions: `P` (1), the first `b` of `Q \ P` (0), the rest of `Q \ P`
(2), outside `Q` (3). -/
private def srcPart (Q P : Finset (Fin n)) (b : ℕ) (p : Fin n) : ℕ :=
  if p ∈ P then 1 else if p ∈ Q then (if rankIn (Q \ P) p < b then 0 else 2) else 3

/-- Parts of the target positions: rank in `Q` below `b` (0), in `[b, b + i)` (1), above (2),
outside `Q` (3). -/
private def dstPart (Q : Finset (Fin n)) (b i : ℕ) (q : Fin n) : ℕ :=
  if q ∈ Q then (if rankIn Q q < b then 0 else if rankIn Q q < b + i then 1 else 2) else 3

/-- Part `0` of the source positions is the initial segment of `Q \ P` below `b`. -/
private theorem srcPart_eq_zero_iff {Q P : Finset (Fin n)} {b : ℕ} {p : Fin n} :
    srcPart Q P b p = 0 ↔ p ∈ initSeg (Q \ P) b := by
  simp only [srcPart, initSeg, mem_filter, mem_sdiff]
  split_ifs <;> simp_all

/-- Part `1` of the source positions is `P`. -/
private theorem srcPart_eq_one_iff {Q P : Finset (Fin n)} {b : ℕ} {p : Fin n} :
    srcPart Q P b p = 1 ↔ p ∈ P := by
  simp only [srcPart]
  split_ifs <;> simp_all

/-- Part `0` of the target positions is the initial segment of `Q` below `b`. -/
private theorem dstPart_eq_zero_iff {Q : Finset (Fin n)} {b i : ℕ} {q : Fin n} :
    dstPart Q b i q = 0 ↔ q ∈ initSeg Q b := by
  simp only [dstPart, initSeg, mem_filter]
  split_ifs <;> simp_all

/-- Part `1` of the target positions is the block of `Q` with rank in `[b, b + i)`. -/
private theorem dstPart_eq_one_iff {Q : Finset (Fin n)} {b i : ℕ} {q : Fin n} :
    dstPart Q b i q = 1 ↔ q ∈ initSeg Q (b + i) \ initSeg Q b := by
  simp only [dstPart, initSeg, mem_sdiff, mem_filter]
  split_ifs <;> simp_all

private theorem card_srcPart_eq {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card) (j : ℕ) :
    Nat.card {p // srcPart Q P b p = j} = Nat.card {q // dstPart Q b i q = j} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨hPQ, hP, hb⟩ := h
  have hQP : (Q \ P).card = Q.card - i := by rw [card_sdiff_of_subset hPQ, hP]
  rcases j with _ | _ | _ | _ | j
  · have a0 : univ.filter (fun p => srcPart Q P b p = 0) = initSeg (Q \ P) b := by
      ext p
      simp [srcPart_eq_zero_iff]
    have b0 : univ.filter (fun q => dstPart Q b i q = 0) = initSeg Q b := by
      ext q
      simp [dstPart_eq_zero_iff]
    rw [a0, b0, card_initSeg, card_initSeg, hQP]
    omega
  · have a1 : univ.filter (fun p => srcPart Q P b p = 1) = P := by
      ext p
      simp [srcPart_eq_one_iff]
    have b1 : univ.filter (fun q => dstPart Q b i q = 1) = initSeg Q (b + i) \ initSeg Q b := by
      ext q
      simp [dstPart_eq_one_iff]
    rw [a1, b1, card_sdiff_of_subset (initSeg_mono Q (by omega)), card_initSeg, card_initSeg, hP]
    omega
  · have a2 : univ.filter (fun p => srcPart Q P b p = 2) = (Q \ P) \ initSeg (Q \ P) b := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSeg, mem_sdiff]
      simp only [srcPart]
      split_ifs <;> simp_all
    have b2 : univ.filter (fun q => dstPart Q b i q = 2) = Q \ initSeg Q (b + i) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSeg, mem_sdiff]
      simp only [dstPart]
      split_ifs <;> simp_all
      omega
    simp only [a2, b2, card_sdiff_of_subset (initSeg_subset _ _), card_initSeg, hQP]
    omega
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [srcPart, dstPart]
    by_cases hpP : p ∈ P
    · have hpQ := hPQ hpP
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · have h4 : ∀ {f : Fin n → ℕ}, (∀ p, f p ≤ 3) → univ.filter (fun p => f p = j + 4) = ∅ := by
      intro f hf
      ext p
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have := hf p
      omega
    rw [h4 fun p => by
        simp only [srcPart]
        split_ifs <;> omega,
      h4 fun q => by
        simp only [dstPart]
        split_ifs <;> omega]

open scoped Classical in
/-- The reordering of positions that moves `P` into the middle block of `Q`. -/
private noncomputable def reorder (Q P : Finset (Fin n)) (b i : ℕ) : Equiv.Perm (Fin n) :=
  if h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card then
    Classical.choose (exists_apply_eq_iff_card_fiber_eq.2 (card_srcPart_eq h))
  else 1

private theorem dstPart_reorder {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card)
    (p : Fin n) : dstPart Q b i (reorder Q P b i p) = srcPart Q P b p := by
  unfold reorder
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_apply_eq_iff_card_fiber_eq.2 (card_srcPart_eq h)) p

private theorem reorder_mem_iff {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card)
    (p : Fin n) : reorder Q P b i p ∈ Q ↔ p ∈ Q := by
  have hs := dstPart_reorder h p
  simp only [dstPart, srcPart] at hs
  by_cases hpP : p ∈ P
  · have hpQ := h.1 hpP
    split_ifs at hs <;> simp_all
  · split_ifs at hs <;> simp_all

private theorem map_reorder {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card) :
    Q.map (reorder Q P b i).toEmbedding = Q := by
  ext y
  rw [mem_map_equiv]
  simpa using (reorder_mem_iff h ((reorder Q P b i).symm y)).symm

private theorem map_reorder_symm {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card) :
    Q.map (reorder Q P b i).symm.toEmbedding = Q := by
  ext y
  rw [mem_map_equiv, Equiv.symm_symm]
  exact reorder_mem_iff h y

section Swap

variable (f : BitString n → Bool) (β ρ0 : BitString n) (K : Finset (Fin n))

private theorem map_perm_trans (π τ : Equiv.Perm (Fin n)) :
    K.map (π.trans τ).toEmbedding = (K.map π.toEmbedding).map τ.toEmbedding := by
  rw [map_map]
  rfl

variable {K} {P : Finset (Fin n)} {π : Equiv.Perm (Fin n)} {b i : ℕ}

private theorem map_trans_reorder
    (h : P ⊆ K.map π.toEmbedding ∧ P.card = i ∧ b + i ≤ (K.map π.toEmbedding).card) :
    K.map (π.trans (reorder (K.map π.toEmbedding) P b i)).toEmbedding = K.map π.toEmbedding := by
  rw [map_perm_trans, map_reorder h]

private theorem map_trans_reorder_symm
    (h : P ⊆ K.map π.toEmbedding ∧ P.card = i ∧ b + i ≤ (K.map π.toEmbedding).card) :
    K.map (π.trans (reorder (K.map π.toEmbedding) P b i).symm).toEmbedding =
      K.map π.toEmbedding := by
  rw [map_perm_trans, map_reorder_symm h]

/-- Reordering moves `π⁻¹(P)` to the middle block. -/
private theorem middleBlock_trans_reorder
    (h : P ⊆ K.map π.toEmbedding ∧ P.card = i ∧ b + i ≤ (K.map π.toEmbedding).card) :
    middleBlock K (π.trans (reorder (K.map π.toEmbedding) P b i)) b i =
      P.map π.symm.toEmbedding := by
  ext x
  rw [middleBlock, mem_sdiff, mem_firstIn, mem_firstIn, map_trans_reorder h, Equiv.trans_apply,
    ← mem_sdiff, ← dstPart_eq_one_iff, dstPart_reorder h, srcPart_eq_one_iff, mem_map_equiv,
    Equiv.symm_symm]

/-- Reordering keeps the first `b` elements of `K \ π⁻¹(P)` in front. -/
private theorem firstIn_trans_reorder
    (h : P ⊆ K.map π.toEmbedding ∧ P.card = i ∧ b + i ≤ (K.map π.toEmbedding).card) :
    firstIn K (π.trans (reorder (K.map π.toEmbedding) P b i)) b =
      firstIn (K \ P.map π.symm.toEmbedding) π b := by
  have hmap : (K \ P.map π.symm.toEmbedding).map π.toEmbedding = K.map π.toEmbedding \ P := by
    ext y
    simp only [mem_map_equiv, mem_sdiff, Equiv.symm_symm, Equiv.apply_symm_apply]
  ext x
  rw [mem_firstIn, mem_firstIn, map_trans_reorder h, hmap, Equiv.trans_apply,
    ← dstPart_eq_zero_iff (i := i), dstPart_reorder h, srcPart_eq_zero_iff]

variable (K)

open scoped Classical in
private theorem sum_bad_eq (i b : ℕ) (hb : b + i ≤ K.card) :
    ∑ U ∈ K.powersetCard i, ∑ π : Equiv.Perm (Fin n),
      (if Bad f β ρ0 K U (firstIn (K \ U) π b) then 1 else 0)
    = K.card.choose i * ∑ π : Equiv.Perm (Fin n),
      (if Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) then 1 else 0) := by
  let F : Finset (Fin n) → Equiv.Perm (Fin n) → ℕ :=
    fun U π => if Bad f β ρ0 K U (firstIn (K \ U) π b) then 1 else 0
  let H : Equiv.Perm (Fin n) → ℕ :=
    fun π => if Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) then 1 else 0
  change ∑ U ∈ K.powersetCard i, ∑ π, F U π = K.card.choose i * ∑ π, H π
  have s2 : ∀ π : Equiv.Perm (Fin n), ∑ U ∈ K.powersetCard i, F U π
      = ∑ P ∈ (K.map π.toEmbedding).powersetCard i, F (P.map π.symm.toEmbedding) π := fun π => by
    rw [powersetCard_map, sum_map]
    exact sum_congr rfl fun U _ => by simp [map_map]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun π _ => s2 π]
  rw [Finset.sum_comm' (t' := univ.powersetCard i)
    (s' := fun P => univ.filter (fun π : Equiv.Perm (Fin n) => P ⊆ K.map π.toEmbedding))
    (fun _ _ => by simp)]
  have s4 : ∀ P ∈ univ.powersetCard i,
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => P ⊆ K.map π.toEmbedding),
        F (P.map π.symm.toEmbedding) π
      = ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => P ⊆ K.map π.toEmbedding), H π := by
    intro P hP
    have hcond : ∀ {π : Equiv.Perm (Fin n)}, P ⊆ K.map π.toEmbedding →
        P ⊆ K.map π.toEmbedding ∧ P.card = i ∧ b + i ≤ (K.map π.toEmbedding).card :=
      fun hπ => ⟨hπ, (mem_powersetCard.1 hP).2, by rwa [card_map]⟩
    refine Finset.sum_nbij' (fun π => π.trans (reorder (K.map π.toEmbedding) P b i))
      (fun π' => π'.trans (reorder (K.map π'.toEmbedding) P b i).symm)
      (fun π hπ => mem_filter.2 ⟨mem_univ _, by
        rw [map_trans_reorder (hcond (mem_filter.1 hπ).2)]
        exact (mem_filter.1 hπ).2⟩)
      (fun π' hπ' => mem_filter.2 ⟨mem_univ _, by
        rw [map_trans_reorder_symm (hcond (mem_filter.1 hπ').2)]
        exact (mem_filter.1 hπ').2⟩)
      (fun π hπ => by
        rw [map_trans_reorder (hcond (mem_filter.1 hπ).2)]
        ext x
        simp)
      (fun π' hπ' => by
        rw [map_trans_reorder_symm (hcond (mem_filter.1 hπ').2)]
        ext x
        simp)
      fun π hπ => by
        have hc := hcond (mem_filter.1 hπ).2
        simp only [F, H, middleBlock_trans_reorder hc, firstIn_trans_reorder hc]
  rw [Finset.sum_congr rfl s4, Finset.sum_comm' (t' := univ)
    (s' := fun π : Equiv.Perm (Fin n) => (K.map π.toEmbedding).powersetCard i)
    (fun _ _ => by simp [and_comm]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => by rw [sum_const, card_powersetCard, card_map, smul_eq_mul]

open scoped Classical in
/-- **Core of Lemma 5.2**: over all cuts `b ≤ k - i`, all `U ⊆ K` with `|U| = i` and all orderings,
there are at most `i · C(k, i) · n!` bad cases. -/
theorem sum_bad_le (hf : Monotone fun x => f (x + β)) (i : ℕ) :
    ∑ b ∈ range (K.card - i + 1), ∑ U ∈ K.powersetCard i, ∑ π : Equiv.Perm (Fin n),
      (if Bad f β ρ0 K U (firstIn (K \ U) π b) then 1 else 0)
    ≤ i * K.card.choose i * n.factorial := by
  by_cases hi : i ≤ K.card
  swap
  · rw [powersetCard_eq_empty.2 (by omega)]
    simp
  rw [Finset.sum_congr rfl fun b hb => sum_bad_eq f β ρ0 K i b (by
      have := mem_range.1 hb
      omega),
    ← Finset.mul_sum, Finset.sum_comm]
  calc K.card.choose i * ∑ π : Equiv.Perm (Fin n), ∑ b ∈ range (K.card - i + 1),
        (if Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) then 1 else 0)
      ≤ K.card.choose i * ∑ _π : Equiv.Perm (Fin n), i :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun π _ => by
          rw [← card_filter]
          exact card_bad_cuts_le f β ρ0 K hf π i)
    _ = i * K.card.choose i * n.factorial := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
        ring

end Swap


end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
