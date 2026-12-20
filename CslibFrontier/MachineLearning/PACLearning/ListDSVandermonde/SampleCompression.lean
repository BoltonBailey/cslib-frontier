/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# List Sample Compression Bounds on List-DS Dimension

Establishes universal alphabet-free upper bounds on the `L`-list Daniely–Shalev-Shwartz (DS)
dimension ([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022]; Charikar and
Pabst 2023) of concept classes admitting unordered or unlabeled `L'`-list sample compression
schemes, generalizing the Floyd–Warmuth bound [FloydWarmuth1995] to arbitrary (possibly infinite)
label spaces and list hypotheses, together with a sharp size-1 `L`-list compression witness
attaining `DS_L = L + 1`.

## Main results

- `listPseudoCube_fiber_slicing` (**Theorem 11**): fiber-slicing inequality
  `|P|_S| * (L + 1) ^ (|ι| - |S|) ≤ |P|` for every `(L + 1)`-pseudo-cube `P` and subset `S ⊆ ι`.
- `listCompression_ds_bound` (**Theorem 12**): universal alphabet-free unordered `(L', k, B)`-list
  compression bound on `L`-DS-shattered sets.
- `unlabeledListCompression_ds_bound` (**Theorem 13**): universal unlabeled `(L', k, B)`-list
  compression bound on `L`-DS-shattered sets.
- `dsDim_le_of_unlabeledCompression` (**Corollary 14**) and
  `dsDim_le_of_unlabeledListCompression`: generalized Floyd–Warmuth theorem showing that an
  unlabeled single-label size-`k` compression scheme with zero side information forces
  `dsDim C ≤ k` over arbitrary label spaces.
- `cyclicShift_listCompression_sharpness` (**Theorem 15**): explicit size-1 `L`-list compression
  witness on `Fin (L + 1) → Fin (L + 1)` attaining `DS_L = L + 1`.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [S. Floyd, M. K. Warmuth, *Sample Compression, Learnability, and the Vapnik–Chervonenkis
  Dimension*][FloydWarmuth1995]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem injOn_restrict_compl {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {F : Set (ι → β)} {σ : S → β}
    (hσ : ∀ f ∈ F, (fun x : S => f x.val) = σ) :
    Set.InjOn (fun (f : ι → β) (x : (Sᶜ : Finset ι)) => f x.val) F :=
  fun f₁ hf₁ f₂ hf₂ hEq => funext fun i => by
    by_cases hiS : i ∈ S
    · exact (congrFun ((hσ f₁ hf₁).trans (hσ f₂ hf₂).symm) ⟨i, hiS⟩)
    · exact congrFun hEq ⟨i, Finset.mem_compl.mpr hiS⟩

/-- **Theorem 11 (Fiber-Slicing Inequality for `(L + 1)`-Pseudo-Cubes):** For every finite `ι`,
arbitrary `β`, `(L + 1)`-pseudo-cube `P : Finset (ι → β)`, and subset `S : Finset ι`,
`|P.image (fun f (x : S) => f x.val)| * (L + 1) ^ (Fintype.card ι - S.card) ≤ P.card`. -/
theorem listPseudoCube_fiber_slicing {ι β : Type*} [Fintype ι] [DecidableEq β]
    {L : ℕ} (P : Finset (ι → β)) (hP : IsListPseudoCube L P) (S : Finset ι) :
    (P.image fun f (x : S) => f x.val).card * (L + 1) ^ (Fintype.card ι - S.card) ≤ P.card := by
  classical
  let proj : (ι → β) → (S → β) := fun f x => f x.val
  let Q : Finset (S → β) := P.image proj
  have hfib_ge : ∀ σ ∈ Q, (L + 1) ^ (Fintype.card ι - S.card) ≤
      (P.filter fun f => proj f = σ).card := fun σ hσ => by
    rcases Finset.mem_image.mp hσ with ⟨f₀, hf₀P, rfl⟩
    let F : Finset (ι → β) := P.filter fun f => proj f = proj f₀
    let projC : (ι → β) → ((Sᶜ : Finset ι) → β) := fun f x => f x.val
    have hinjC : Set.InjOn projC (F : Set (ι → β)) :=
      injOn_restrict_compl S fun _ hf => (Finset.mem_filter.mp hf).2
    have hFCcube : IsListPseudoCube L (F.image projC) := by
      have hFne : F.Nonempty := ⟨f₀, Finset.mem_filter.mpr ⟨hf₀P, rfl⟩⟩
      refine ⟨hFne.image projC, fun u hu x => ?_⟩
      rcases Finset.mem_image.mp hu with ⟨f, hfF, rfl⟩
      obtain ⟨T, hTP, hTcard, hTeq⟩ := hP.2 f (Finset.mem_filter.mp hfF).1 x.val
      have hTF : T ⊆ F := fun g hgT => Finset.mem_filter.mpr ⟨hTP hgT, funext fun s =>
        (hTeq g hgT s.val fun h => (Finset.mem_compl.mp x.property) (h ▸ s.property)).trans
          (congrFun (Finset.mem_filter.mp hfF).2 s)⟩
      refine ⟨T.image projC, Finset.image_subset_image hTF,
        by rwa [Finset.card_image_of_injOn (hinjC.mono (Finset.coe_subset.mpr hTF))],
        fun v hv y hy => ?_⟩
      rcases Finset.mem_image.mp hv with ⟨g, hgT, rfl⟩
      exact hTeq g hgT y.val fun h => hy (Subtype.ext h)
    calc (L + 1) ^ (Fintype.card ι - S.card)
        = (L + 1) ^ Fintype.card (Sᶜ : Finset ι) := by rw [Fintype.card_coe, Finset.card_compl]
      _ ≤ (F.image projC).card := hFCcube.pow_card_le_card
      _ = F.card := Finset.card_image_of_injOn hinjC
  calc Q.card * (L + 1) ^ (Fintype.card ι - S.card)
      = ∑ _σ ∈ Q, (L + 1) ^ (Fintype.card ι - S.card) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ σ ∈ Q, (P.filter fun f => proj f = σ).card := Finset.sum_le_sum hfib_ge
    _ = P.card := (Finset.card_eq_sum_card_fiberwise
        fun f hf => Finset.mem_image_of_mem _ hf).symm

/-- A finite family of functions `ι → β` whose coordinates lie in `h i` (each of cardinality at most
`L'`) has cardinality at most `L' ^ |ι|`. -/
private theorem card_le_pow_of_forall_mem {ι β : Type*} [Fintype ι] {L' : ℕ}
    {F : Finset (ι → β)} {h : ι → Finset β}
    (hmem : ∀ f ∈ F, ∀ x : ι, f x ∈ h x) (hcard : ∀ x : ι, (h x).card ≤ L') :
    F.card ≤ L' ^ Fintype.card ι := by
  classical
  calc F.card ≤ (Fintype.piFinset h).card :=
        Finset.card_le_card fun f hf => Fintype.mem_piFinset.mpr (hmem f hf)
    _ = ∏ x : ι, (h x).card := Fintype.card_piFinset h
    _ ≤ ∏ _x : ι, L' := Finset.prod_le_prod fun x _ => hcard x
    _ = L' ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

private theorem compression_fiber_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : ConceptClass α β} {L' k B : ℕ} (κ : UnorderedListCompressionScheme C L' k B)
    {W : Finset α} (P : Finset (W → β)) (S : Finset W) (t : Fin B) (σ : S → β) :
    (P.filter fun f => (fun z : S => f z.val) = σ ∧
      ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val).card ≤
      L' ^ (W.card - S.card) := by
  classical
  let T : Finset (α × β) := S.attach.image fun z : S => (z.val.val, σ z)
  let F := P.filter fun f => (fun z : S => f z.val) = σ ∧
      ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val
  let projC : (W → β) → ((Sᶜ : Finset W) → β) := fun f x => f x.val
  have hinj : Set.InjOn projC (F : Set (W → β)) :=
    injOn_restrict_compl S fun _ hf => (Finset.mem_filter.mp hf).2.1
  rw [← Finset.card_image_of_injOn hinj]
  have hbound := card_le_pow_of_forall_mem (F := F.image projC)
    (h := fun x : (Sᶜ : Finset W) => κ.reconstruct T t x.val.val)
    (fun _ hu x => by
      rcases Finset.mem_image.mp hu with ⟨f, hfF, rfl⟩
      have hf := (Finset.mem_filter.mp hfF).2
      have hTeq : S.image (fun z : W => (z.val, f z)) = T := Finset.ext fun ⟨a, b⟩ => by
        simp only [Finset.mem_image, Finset.mem_attach, true_and, T, ← hf.1]
        exact ⟨fun ⟨z, hzS, hEq⟩ => ⟨⟨z, hzS⟩, hEq⟩, fun ⟨⟨z, hzS⟩, hEq⟩ => ⟨z, hzS, hEq⟩⟩
      simpa only [projC, hTeq] using hf.2 x.val)
    fun x => κ.list_card_le T t x.val.val
  simpa only [Fintype.card_coe, Finset.card_compl] using hbound

private theorem compression_cell_mul_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : ConceptClass α β} {L' L k B : ℕ} (κ : UnorderedListCompressionScheme C L' k B)
    {W : Finset α} {P : Finset (W → β)} (hPcube : IsListPseudoCube L P) (S : Finset W) (t : Fin B) :
    (P.filter fun f =>
      ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val).card *
      (L + 1) ^ W.card ≤ P.card * (L' ^ (W.card - S.card) * (L + 1) ^ S.card) := by
  classical
  let proj : (W → β) → (S → β) := fun f z => f z.val
  let Q := P.image proj
  let cell := P.filter fun f =>
    ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val
  have hcell_le : cell.card ≤ Q.card * L' ^ (W.card - S.card) :=
    (Finset.card_eq_sum_card_fiberwise (f := proj) (s := cell) (t := Q)
      fun _ hf => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hf).1).trans_le <|
      (Finset.sum_le_sum fun σ _ => (Finset.card_le_card fun _ hf =>
        let ⟨hfc, hfp⟩ := Finset.mem_filter.mp hf
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfc).1, hfp,
          (Finset.mem_filter.mp hfc).2⟩).trans (compression_fiber_card_le κ P S t σ)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
  have hslice := listPseudoCube_fiber_slicing P hPcube S
  rw [Fintype.card_coe] at hslice
  have hS_le : S.card ≤ W.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using Finset.card_le_univ S
  calc cell.card * (L + 1) ^ W.card
      ≤ (Q.card * L' ^ (W.card - S.card)) * ((L + 1) ^ (W.card - S.card) * (L + 1) ^ S.card) := by
        rw [← pow_add, Nat.sub_add_cancel hS_le]
        exact Nat.mul_le_mul_right _ hcell_le
    _ ≤ P.card * (L' ^ (W.card - S.card) * (L + 1) ^ S.card) :=
        (by ring : _ = (Q.card * (L + 1) ^ (W.card - S.card)) *
          (L' ^ (W.card - S.card) * (L + 1) ^ S.card)).trans_le (Nat.mul_le_mul_right _ hslice)

private theorem exists_restrict_subset {α : Type*} [DecidableEq α] {W S₀ : Finset α}
    (hS₀W : S₀ ⊆ W) :
    ∃ S : Finset W, S.image Subtype.val = S₀ ∧ S.card = S₀.card := by
  let S : Finset W := Finset.univ.filter fun z : W => z.val ∈ S₀
  have hlift : S.image Subtype.val = S₀ := Finset.ext fun x => by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨⟨x, hS₀W hx⟩, hx, rfl⟩⟩
  exact ⟨S, hlift, (Finset.card_image_of_injective S Subtype.val_injective).symm.trans
    (congrArg Finset.card hlift)⟩

/-- **Theorem 12 (Universal Alphabet-Free `L'`-List Sample Compression Bound on `DS_L`):**
If `C : ConceptClass α β` admits an unordered `(L', k, B)`-list sample compression scheme and
`C` `L`-DS-shatters `W`, then
`(L + 1) ^ W.card ≤ B * ∑_{r ≤ k} C(W.card, r) * (L') ^ (W.card - r) * (L + 1) ^ r`. -/
theorem listCompression_ds_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : ConceptClass α β} {L' L k B : ℕ}
    (κ : UnorderedListCompressionScheme C L' k B)
    {W : Finset α} (hW : ListDSShatters L C W) :
    (L + 1) ^ W.card ≤
      B * ∑ r ∈ Finset.range (k + 1), W.card.choose r * L' ^ (W.card - r) * (L + 1) ^ r := by
  classical
  rcases hW with ⟨P, hPcube, hPmem⟩
  let subK : Finset (Finset W) := Finset.univ.filter fun S : Finset W => S.card ≤ k
  let cell (S : Finset W) (t : Fin B) : Finset (W → β) :=
    P.filter fun f => ∀ x : W, f x ∈ κ.reconstruct (S.image fun z : W => (z.val, f z)) t x.val
  have hPsub : P ⊆ (subK ×ˢ (Finset.univ : Finset (Fin B))).biUnion fun p => cell p.1 p.2 := by
    intro f hfP
    obtain ⟨c, hcC, hcf⟩ := hPmem f hfP
    obtain ⟨S₀, t, hS₀W, hS₀card, hrec⟩ := κ.compress_exists W c hcC
    obtain ⟨S, hlift, hScard⟩ := exists_restrict_subset hS₀W
    have himg : S.image (fun z : W => (z.val, f z)) = S₀.image (fun z => (z, c z)) := by
      rw [← hlift, Finset.image_image]
      exact Finset.image_congr fun z _ => Prod.ext rfl (hcf z).symm
    exact Finset.mem_biUnion.mpr ⟨(S, t),
      Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard ▸ hS₀card⟩, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hfP, fun x => himg ▸ hcf x ▸ hrec x.val x.property⟩⟩
  have hsum_subK : ∑ S ∈ subK, L' ^ (W.card - S.card) * (L + 1) ^ S.card =
      ∑ r ∈ Finset.range (k + 1), W.card.choose r * L' ^ (W.card - r) * (L + 1) ^ r := by
    rw [sum_filter_card_le_eq_sum_range (ι := W) k (fun r => L' ^ (W.card - r) * (L + 1) ^ r)]
    exact Finset.sum_congr rfl fun _ _ => by rw [Fintype.card_coe, mul_assoc]
  refine Nat.le_of_mul_le_mul_left ?_ (Finset.card_pos.mpr hPcube.1)
  calc P.card * (L + 1) ^ W.card
      ≤ (∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), (cell p.1 p.2).card) * (L + 1) ^ W.card :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hPsub).trans Finset.card_biUnion_le)
    _ = ∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), (cell p.1 p.2).card * (L + 1) ^ W.card :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)),
          P.card * (L' ^ (W.card - p.1.card) * (L + 1) ^ p.1.card) :=
          Finset.sum_le_sum fun p _ => compression_cell_mul_le κ hPcube p.1 p.2
    _ = P.card * (B * ∑ S ∈ subK, L' ^ (W.card - S.card) * (L + 1) ^ S.card) := by
          sum_ring [Finset.sum_product, Fintype.card_fin]
    _ = _ := by rw [hsum_subK]

/-- **Theorem 13 (Universal Unlabeled `L'`-List Compression Bound on `DS_L`):** If `C` admits an
unlabeled `(L', k, B)`-list sample compression scheme and `L`-DS-shatters `W`, then
`(L + 1) ^ W.card ≤ B * L' ^ W.card * ∑_{r ≤ k} C(W.card, r)`. -/
theorem unlabeledListCompression_ds_bound {α β : Type*} {C : ConceptClass α β} {L' L k B : ℕ}
    (κ : UnlabeledListCompressionScheme C L' k B)
    {W : Finset α} (hW : ListDSShatters L C W) :
    (L + 1) ^ W.card ≤
      B * L' ^ W.card * ∑ r ∈ Finset.range (k + 1), W.card.choose r := by
  classical
  rcases hW with ⟨P, hPcube, hPmem⟩
  let subK : Finset (Finset W) := Finset.univ.filter fun S : Finset W => S.card ≤ k
  let lift (S : Finset W) : Finset α := S.image Subtype.val
  let cell (S : Finset W) (t : Fin B) : Finset (W → β) :=
    P.filter fun f => ∀ x : W, f x ∈ κ.reconstruct (lift S) t x.val
  have hPsub : P ⊆ (subK ×ˢ (Finset.univ : Finset (Fin B))).biUnion fun p => cell p.1 p.2 := by
    intro f hfP
    obtain ⟨c, hcC, hcf⟩ := hPmem f hfP
    obtain ⟨S₀, t, hS₀W, hS₀card, hrec⟩ := κ.compress_exists W c hcC
    obtain ⟨S, hlift, hScard⟩ := exists_restrict_subset hS₀W
    exact Finset.mem_biUnion.mpr ⟨(S, t),
      Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard ▸ hS₀card⟩, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hfP, fun x => by
        dsimp only [lift]
        rw [← hcf x, hlift]
        exact hrec x.val x.property⟩⟩
  have hsubK_card : subK.card = ∑ r ∈ Finset.range (k + 1), W.card.choose r := by
    simpa only [subK, Finset.sum_const, smul_eq_mul, mul_one, Fintype.card_coe] using
      sum_filter_card_le_eq_sum_range (ι := W) k (fun _ => 1)
  calc (L + 1) ^ W.card
      ≤ P.card := by simpa only [Fintype.card_coe] using hPcube.pow_card_le_card
    _ ≤ ∑ p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), (cell p.1 p.2).card :=
          (Finset.card_le_card hPsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ subK ×ˢ (Finset.univ : Finset (Fin B)), L' ^ W.card :=
          Finset.sum_le_sum fun p _ => by
            simpa only [Fintype.card_coe] using card_le_pow_of_forall_mem
              (F := cell p.1 p.2) (h := fun x : W => κ.reconstruct (lift p.1) p.2 x.val)
              (fun _ hf => (Finset.mem_filter.mp hf).2) fun x => κ.list_card_le (lift p.1) p.2 x.val
    _ = (subK.card * B) * L' ^ W.card := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
    _ = B * L' ^ W.card * ∑ r ∈ Finset.range (k + 1), W.card.choose r := by
          rw [hsubK_card]
          ring

/-- **Corollary 14 (Generalized Floyd–Warmuth Theorem for Infinite-Label DS Dimension):**
Every concept class `C : ConceptClass α β` admitting an unlabeled single-label size-`k`
compression scheme with zero side information (`L' = 1, B = 1`) satisfies
`HasListDSDimLe 1 k C` [FloydWarmuth1995]. -/
theorem dsDim_le_of_unlabeledCompression {α β : Type*} {C : ConceptClass α β} {k : ℕ}
    (κ : UnlabeledListCompressionScheme C 1 k 1) :
    HasListDSDimLe 1 k C := fun W hW => by
  have hb := unlabeledListCompression_ds_bound κ hW
  simp only [one_pow, mul_one, one_mul, Nat.reduceAdd] at hb
  by_contra hgt
  have hlt := sum_range_choose_lt_two_pow (by omega : k < W.card)
  omega

/-- Canonical `dsDim` form of Corollary 14: an unlabeled single-label size-`k` compression scheme
with zero side information forces `dsDim C ≤ k` [FloydWarmuth1995]. -/
theorem dsDim_le_of_unlabeledListCompression {α β : Type*} {C : ConceptClass α β} {k : ℕ}
    (κ : UnlabeledListCompressionScheme C 1 k 1) :
    dsDim C ≤ k :=
  hasListDSDimLe_one_iff_dsDim_le.mp (dsDim_le_of_unlabeledCompression κ)

private theorem cyclicShift_forbid_exists (L : ℕ) {U : Finset (Fin (L + 1))} (hUne : U.Nonempty)
    (c : Fin (L + 1) → Fin (L + 1)) :
    ∃ t ∈ U, ∀ j ∈ U, j ≠ t →
      c j ≠ (if t < j
        then ⟨((c t).val + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ else c t) := by
  classical
  let succC (y : Fin (L + 1)) : Fin (L + 1) :=
    ⟨(y.val + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩
  by_cases hsurj : U.image c = Finset.univ
  · have hUcard : U.card = L + 1 := le_antisymm
      (by simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ U)
      (by simpa only [hsurj, Finset.card_univ, Fintype.card_fin] using
        Finset.card_image_le (f := c) (s := U))
    have hinj : Set.InjOn c (U : Set (Fin (L + 1))) :=
      Finset.injOn_of_card_image_eq (by rw [hsurj, Finset.card_univ, Fintype.card_fin, hUcard])
    refine ⟨U.max' hUne, Finset.max'_mem U hUne, fun j hjU hjt => ?_⟩
    simp only [not_lt.mpr (Finset.le_max' U j hjU), ↓reduceIte]
    exact fun hEq => hjt (hinj hjU (Finset.max'_mem U hUne) hEq)
  · let img := U.image c
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin (L + 1), y₀ ∉ img := by
      simpa only [Finset.eq_univ_iff_forall, not_forall] using hsurj
    rcases hUne.image c with ⟨y₁, hy₁⟩
    let step (k : ℕ) : Fin (L + 1) := ⟨(y₁.val + k) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩
    have hstep0 : step 0 = y₁ := Fin.ext (Nat.mod_eq_of_lt y₁.isLt)
    have hhex : ∃ k : ℕ, step k ∉ img := ⟨(L + 1) - y₁.val + y₀.val, by
      have hEq : step ((L + 1) - y₁.val + y₀.val) = y₀ := Fin.ext <| by
        have := y₁.isLt
        dsimp only [step]
        rw [show y₁.val + ((L + 1) - y₁.val + y₀.val) = y₀.val + (L + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt y₀.isLt]
      rwa [hEq]⟩
    let k := Nat.find hhex
    have hkspec : step k ∉ img := Nat.find_spec hhex
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun hk => hkspec (by rwa [hk, hstep0])
    have hy_img : step (k - 1) ∈ img := not_not.mp (Nat.find_min hhex (by omega : k - 1 < k))
    have hsucc_not : succC (step (k - 1)) ∉ img := by
      have hEq : succC (step (k - 1)) = step k := Fin.ext <| by
        dsimp only [succC, step]
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hk0]
      exact hEq ▸ hkspec
    let Uy : Finset (Fin (L + 1)) := U.filter fun i => c i = step (k - 1)
    have hUy_ne : Uy.Nonempty :=
      let ⟨i, hiU, hci⟩ := Finset.mem_image.mp hy_img
      ⟨i, Finset.mem_filter.mpr ⟨hiU, hci⟩⟩
    let t := Uy.min' hUy_ne
    have htUy : t ∈ Uy := Finset.min'_mem Uy hUy_ne
    refine ⟨t, (Finset.mem_filter.mp htUy).1, fun j hjU hjt => ?_⟩
    by_cases hlt : t < j
    · simp only [hlt, ↓reduceIte, (Finset.mem_filter.mp htUy).2]
      exact fun hEq => hsucc_not (by simpa only [succC, ← hEq] using Finset.mem_image_of_mem c hjU)
    · simp only [hlt, ↓reduceIte, (Finset.mem_filter.mp htUy).2]
      exact fun hEq => hlt
        (lt_of_le_of_ne (Finset.min'_le Uy j (Finset.mem_filter.mpr ⟨hjU, hEq⟩)) (Ne.symm hjt))

/-- **Theorem 15 (Explicit Size-1 `L`-List Compression Witness Attaining `DS_L = L + 1`):**
For every `L ≥ 1`, the full `(L + 1)`-cube on `Fin (L + 1)` both `L`-DS-shatters `Finset.univ`
and admits an explicit deterministic zero-side-information size-1 `L`-list compression scheme. -/
theorem cyclicShift_listCompression_sharpness (L : ℕ) (hL : 1 ≤ L) :
    ListDSShatters L (Set.univ : ConceptClass (Fin (L + 1)) (Fin (L + 1))) Finset.univ ∧
    Nonempty (UnorderedListCompressionScheme
      (Set.univ : ConceptClass (Fin (L + 1)) (Fin (L + 1))) L 1 1) := by
  classical
  refine ⟨⟨Finset.univ, isListPseudoCube_univ (by rw [Fintype.card_fin]),
    fun f _ => ⟨fun x => f ⟨x, Finset.mem_univ x⟩, Set.mem_univ _, fun _ => rfl⟩⟩, ?_⟩
  let forbid (t y j : Fin (L + 1)) : Fin (L + 1) :=
    if t < j then ⟨(y.val + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ else y
  let recFn (T : Finset (Fin (L + 1) × Fin (L + 1))) (_ : Fin 1) (j : Fin (L + 1)) :
      Finset (Fin (L + 1)) :=
    if h : ∃ p, T = {p} then
      let p := h.choose
      if j = p.1 then {p.2} else Finset.univ.erase (forbid p.1 p.2 j)
    else Finset.univ.erase 0
  refine ⟨⟨recFn, fun T _ j => by
    dsimp only [recFn]
    split_ifs <;> simp [hL], fun U c _ => ?_⟩⟩
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨∅, 0, Finset.empty_subset _, by simp, fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  · obtain ⟨t, htU, hcov⟩ := cyclicShift_forbid_exists L hUne c
    refine ⟨{t}, 0, Finset.singleton_subset_iff.mpr htU, by simp, fun j hjU => ?_⟩
    rw [Finset.image_singleton]
    have hexp : ∃ p : Fin (L + 1) × Fin (L + 1), ({(t, c t)} : Finset _) = {p} := ⟨(t, c t), rfl⟩
    have hch : hexp.choose = (t, c t) := (Finset.singleton_injective hexp.choose_spec).symm
    dsimp only [recFn]
    simp only [hexp, ↓reduceDIte, hch]
    by_cases hjt : j = t
    · subst hjt
      simp only [↓reduceIte, Finset.mem_singleton]
    · simp only [hjt, ↓reduceIte]
      exact Finset.mem_erase.mpr ⟨hcov j hjU hjt, Finset.mem_univ _⟩

end Cslib.MachineLearning.PACLearning
