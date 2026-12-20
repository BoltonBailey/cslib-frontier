/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.TuttePoly

/-!
# Crapo spanning-forest activity expansion and beta-invariant duality

Develops the combinatorial activity expansion of the multigraph Tutte polynomial and the
properties of Crapo's beta invariant:

* Internal and external activities `intActivity` and `extActivity` of a maximal spanning forest
  with respect to an arbitrary linear order on the edge set `E`.
* **Crapo's (1969) activity expansion** (`tuttePoly_eq_sum_activities`):
  `T_G(X, Y) = ∑ F ∈ maxForests(G), X ^ intActivity G F * Y ^ extActivity G F`, showing in
  particular that the sum is independent of the chosen linear order on `E`.
* **Crapo's (1967) beta-invariant theorem** (`betaInvariant_nonneg_and_duality`):
  `β(G) = [X] T_G(X, Y)` is nonnegative, satisfies the duality `β(G) = [Y] T_G(X, Y)` whenever
  `|E| ≥ 2`, vanishes if `G` has a loop, and vanishes if `|E| ≥ 2` and `G` has a bridge.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.intActivity`: internal activity of a spanning forest `F`.
* `Cslib.Combinatorics.TuttePolynomial.extActivity`: external activity of a spanning forest `F`.
* `Cslib.Combinatorics.TuttePolynomial.betaInvariant`: Crapo's beta invariant `[X] T_G(X, Y)`.

## Main results

* `Cslib.Combinatorics.TuttePolynomial.tuttePoly_eq_sum_activities`: Crapo's spanning-forest
  activity expansion of `tuttePoly G`.
* `Cslib.Combinatorics.TuttePolynomial.betaInvariant_nonneg_and_duality`: nonnegativity, duality
  `[X] T_G = [Y] T_G` for `|E| ≥ 2`, and vanishing on loops and bridges.

## Implementation notes

* The activity proof proceeds by induction on `|E|`, always splitting at the maximum edge `e`
  under the linear order on `E` so that internal and external activities on `G \ e` and `G / e`
  agree with those on `G` up to the single edge `e`.
* Two shared spanning-forest reindexing lemmas (`sum_maxForest_notMem_eq_deleteEdge` and
  `sum_maxForest_mem_eq_of_rank_succ`) factor out the deletion and contraction bijections across
  the loop, bridge, and ordinary cases.
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* H. H. Crapo (1967, 1969)
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

variable {V E : Type u}

/-- Internal activity of a spanning forest `F` with respect to a linear order on `E`. -/
@[expose] def intActivity [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (F : Finset E) : ℕ :=
  (F.filter fun e => ∀ e' : E, edgeRank G (F.erase e) < edgeRank G (insert e' (F.erase e)) →
    e ≤ e').card

/-- External activity of a spanning forest `F` with respect to a linear order on `E`. -/
@[expose] def extActivity [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
    (G : EdgeGraph V E) (F : Finset E) : ℕ :=
  ((univ \ F).filter fun e => ∀ f ∈ F, edgeRank G (insert e (F.erase f)) = edgeRank G F →
    e ≤ f).card

private theorem liftDelSet_erase [DecidableEq E] {e : E}
    (B : Finset {e' : E // e' ≠ e}) (x : {e' : E // e' ≠ e}) :
    liftDelSet (B.erase x) = (liftDelSet B).erase x.val :=
  Finset.map_erase _ _ _

private theorem liftDelSet_insert [DecidableEq E] {e : E}
    (B : Finset {e' : E // e' ≠ e}) (x : {e' : E // e' ≠ e}) :
    liftDelSet (insert x B) = insert x.val (liftDelSet B) :=
  Finset.map_insert _ _ _

private theorem erase_insert_liftDelSet [DecidableEq E] {e : E}
    (B : Finset {e' : E // e' ≠ e}) (x : {e' : E // e' ≠ e}) :
    (insert e (liftDelSet B)).erase x.val = insert e (liftDelSet (B.erase x)) := by
  rw [erase_insert_of_ne x.property.symm, liftDelSet_erase]

private theorem insert_insert_liftDelSet [DecidableEq E] {e : E}
    (B : Finset {e' : E // e' ≠ e}) (y : {e' : E // e' ≠ e}) :
    insert y.val (insert e (liftDelSet B)) = insert e (liftDelSet (insert y B)) := by
  rw [insert_comm, liftDelSet_insert]

private theorem card_filter_liftDelSet {e : E} (S : Finset {e' : E // e' ≠ e})
    (P : E → Prop) (Q : {e' : E // e' ≠ e} → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x ∈ S, P x.val ↔ Q x) :
    ((liftDelSet S).filter P).card = (S.filter Q).card := by
  rw [liftDelSet, Finset.filter_map, card_map]
  exact congrArg card (Finset.filter_congr hPQ)

private theorem card_filter_insert_liftDelSet [DecidableEq E] {e : E}
    (S : Finset {e' : E // e' ≠ e})
    (P : E → Prop) (Q : {e' : E // e' ≠ e} → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x ∈ S, P x.val ↔ Q x) :
    ((insert e (liftDelSet S)).filter P).card = (S.filter Q).card + if P e then 1 else 0 := by
  rw [filter_insert, ← card_filter_liftDelSet S P Q hPQ]
  split_ifs
  · rw [card_insert_of_notMem fun h => not_mem_liftDelSet S (mem_filter.mp h).1]
  · rfl

section CrapoActivity

variable [Fintype V] [DecidableEq V] [Fintype E]

private theorem edgeConn_of_isMaxForest
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F) {a b : V}
    (h : EdgeConn G univ a b) : EdgeConn G F a b := by
  classical
  have hc : compCount G F = compCount G univ := by
    have h1 := hF.rank_eq
    have h2 := compCount_le_card G F
    have h3 := compCount_le_card G univ
    unfold edgeRank at h1
    omega
  let φ : Quotient (connSetoid G F) → Quotient (connSetoid G univ) :=
    Quotient.lift (Quotient.mk _) fun _ _ hxy => Quotient.sound (edgeConn_mono (subset_univ F) hxy)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr
      ⟨fun q => Quotient.inductionOn q fun x => ⟨Quotient.mk _ x, rfl⟩, hc⟩
  exact Quotient.exact (hbij.injective (Quotient.sound h))

private theorem not_edgeConn_erase_of_isMaxForest [DecidableEq E]
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {f : E} (hfF : f ∈ F) :
    ¬ EdgeConn G (F.erase f) (G.ends f).fst (G.ends f).snd := by
  intro hc
  have h1 := edgeRank_insert G (F.erase f) f
  rw [insert_erase hfF] at h1
  simp only [hc, ↓reduceIte] at h1
  have h2 := edgeRank_le_card G (F.erase f)
  have h3 := card_erase_lt_of_mem hfF
  have h4 := hF.rank_eq
  have h5 := hF.card_eq
  omega

private theorem exists_exchange_of_isMaxForest_insert [DecidableEq E]
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {e : E} (hnl : ¬ IsLoop G e) :
    ∃ f ∈ F, edgeRank G (insert e (F.erase f)) = edgeRank G F := by
  have huv_F : EdgeConn G F (G.ends e).fst (G.ends e).snd :=
    edgeConn_of_isMaxForest hF <|
      Relation.EqvGen.rel _ _ ⟨e, mem_univ e, Or.inl Prod.mk.eta.symm⟩
  obtain ⟨S, hSF_mem, hSmin⟩ :=
    Finset.exists_min_image (F.powerset.filter fun S => EdgeConn G S (G.ends e).fst (G.ends e).snd)
      Finset.card ⟨F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, huv_F⟩⟩
  obtain ⟨hSF_pow, hSconn⟩ := mem_filter.mp hSF_mem
  have hSF : S ⊆ F := mem_powerset.mp hSF_pow
  obtain ⟨f, hfS⟩ : S.Nonempty := S.eq_empty_or_nonempty.resolve_left fun hemp =>
    hnl ((edgeConn_empty_iff G _ _).mp (hemp ▸ hSconn))
  have hfF : f ∈ F := hSF hfS
  have hS_not : ¬ EdgeConn G (S.erase f) (G.ends e).fst (G.ends e).snd := fun hc =>
    Nat.not_lt.mpr (hSmin (S.erase f) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset f S).trans hSF), hc⟩)) (card_erase_lt_of_mem hfS)
  have hf_not := not_edgeConn_erase_of_isMaxForest hF hfF
  have he_not : ¬ EdgeConn G (F.erase f) (G.ends e).fst (G.ends e).snd := by
    intro hc
    rw [← insert_erase hfS, edgeConn_insert_iff] at hSconn
    have hmono := @edgeConn_mono _ _ G _ _ (erase_subset_erase f hSF)
    rcases hSconn with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hS_not h0
    · exact hf_not (.trans _ _ _ (.symm _ _ (hmono h1)) (.trans _ _ _ hc (.symm _ _ (hmono h2))))
    · exact hf_not (.trans _ _ _ (hmono h2) (.trans _ _ _ (.symm _ _ hc) (hmono h1)))
  refine ⟨f, hfF, ?_⟩
  have h1 := edgeRank_insert G (F.erase f) f
  rw [insert_erase hfF] at h1
  simp only [hf_not, ↓reduceIte] at h1
  rw [edgeRank_insert]
  simp only [he_not, ↓reduceIte, h1]

private theorem exists_cocircuit_exchange_of_not_isBridge [DecidableEq E]
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {e : E} (heF : e ∈ F) (hnb : ¬ IsBridge G e) :
    ∃ e' : E, e' ≠ e ∧ edgeRank G (F.erase e) < edgeRank G (insert e' (F.erase e)) := by
  have hcross : ∀ a b : V, EdgeConn G (univ.erase e) a b →
      ¬ EdgeConn G (F.erase e) a b →
      ∃ e' ∈ univ.erase e, ¬ EdgeConn G (F.erase e) (G.ends e').fst (G.ends e').snd := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      intro hnc
      rcases hxy with ⟨e', he', h | h⟩
      · exact ⟨e', he', fun hc => hnc (by rwa [h] at hc)⟩
      · exact ⟨e', he', fun hc => hnc (.symm _ _ (by rwa [h] at hc))⟩
    | refl _ => exact fun hnc => absurd (.refl _) hnc
    | symm _ _ _ ih => exact fun hnc => ih fun hc => hnc (.symm _ _ hc)
    | trans x y z _ _ ih1 ih2 =>
      intro hnc
      by_cases hxy : EdgeConn G (F.erase e) x y
      · exact ih2 fun hyz => hnc (.trans _ _ _ hxy hyz)
      · exact ih1 hxy
  obtain ⟨e', he'mem, he'nc⟩ :=
    hcross _ _ (by_contra hnb) (not_edgeConn_erase_of_isMaxForest hF heF)
  refine ⟨e', (mem_erase.mp he'mem).left, ?_⟩
  rw [edgeRank_insert]
  simp [he'nc]

@[instance_reducible]
private def subLinearOrder [LinearOrder E] (e : E) : LinearOrder {e' : E // e' ≠ e} :=
  { (inferInstance : LinearOrder {e' : E // e' ≠ e}) with
    toDecidableEq := inferInstanceAs (DecidableEq {e' : E // e' ≠ e})
    compare_eq_compareOfLessAndEq := fun a b => by
      have h :=
        (inferInstance : LinearOrder {e' : E // e' ≠ e}).compare_eq_compareOfLessAndEq a b
      convert h }

attribute [local instance high] subLinearOrder

private theorem isMaxForest_liftDelSet_iff [DecidableEq E]
    {G : EdgeGraph V E} {e : E} (hr_del : edgeRank (deleteEdge G e) univ = edgeRank G univ)
    (B : Finset {e' : E // e' ≠ e}) :
    IsMaxForest G (liftDelSet B) ↔ IsMaxForest (deleteEdge G e) B := by
  have h1 := edgeRank_deleteEdge G e B
  have h2 := card_liftDelSet B
  constructor <;> intro h <;> exact ⟨by have := h.rank_eq; omega, by have := h.card_eq; omega⟩

private theorem isMaxForest_insert_liftDelSet_iff {W : Type u} [Fintype W] [DecidableEq W]
    [DecidableEq E] {G : EdgeGraph V E} {e : E} {H : EdgeGraph W {e' : E // e' ≠ e}}
    (hr_ins : ∀ S : Finset {e' : E // e' ≠ e},
      edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (hr_univ : edgeRank H univ + 1 = edgeRank G univ)
    (B : Finset {e' : E // e' ≠ e}) :
    IsMaxForest G (insert e (liftDelSet B)) ↔ IsMaxForest H B := by
  have hcard : (insert e (liftDelSet B)).card = B.card + 1 := by
    rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet]
  have hr := hr_ins B
  constructor <;> intro h <;> exact ⟨by have := h.rank_eq; omega, by have := h.card_eq; omega⟩

private theorem intActivity_liftDel_eq [LinearOrder E] {e : E}
    (hmax : ∀ x : E, x ≤ e) (G : EdgeGraph V E) (B : Finset {e' : E // e' ≠ e}) :
    intActivity (deleteEdge G e) B = intActivity G (liftDelSet B) := by
  symm
  refine card_filter_liftDelSet B _ _ fun x _ => ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · rw [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase] at hf
    exact h f.val hf
  · by_cases hfe : f = e
    · exact hfe ▸ hmax x.val
    · exact h ⟨f, hfe⟩ (by
        rwa [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase])

private theorem intActivity_insert_max_eq {W : Type u} [Fintype W] [DecidableEq W]
    [LinearOrder E] {e : E}
    (hmax : ∀ x : E, x ≤ e) (G : EdgeGraph V E) (H : EdgeGraph W {e' : E // e' ≠ e})
    (hr : ∀ S : Finset {e' : E // e' ≠ e}, edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (hr_univ : edgeRank H univ + 1 = edgeRank G univ)
    {B : Finset {e' : E // e' ≠ e}} (hB : IsMaxForest H B) :
    intActivity G (insert e (liftDelSet B)) = intActivity H B +
      if ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd then 1 else 0 := by
  unfold intActivity
  refine (card_filter_insert_liftDelSet B _ _ fun x _ =>
    ⟨fun h f hf => ?_, fun h f hf => ?_⟩).trans (congrArg (_ + ·) ?_)
  · exact h f.val (by
      rw [erase_insert_liftDelSet, insert_insert_liftDelSet, hr, hr]
      omega)
  · by_cases hfe : f = e
    · exact hfe ▸ hmax x.val
    · rw [erase_insert_liftDelSet, insert_insert_liftDelSet (B.erase x) ⟨f, hfe⟩, hr, hr] at hf
      exact h ⟨f, hfe⟩ (by omega)
  · rw [erase_insert (not_mem_liftDelSet B)]
    have hiff : (∀ f : E, edgeRank G (liftDelSet B) < edgeRank G (insert f (liftDelSet B)) →
        e ≤ f) ↔ ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := by
      refine ⟨fun hall => by_contra fun hnb => ?_, fun hbr f hf => ?_⟩
      · obtain ⟨e', he'ne, he'gt⟩ := exists_cocircuit_exchange_of_not_isBridge
          ((isMaxForest_insert_liftDelSet_iff hr hr_univ B).mpr hB) (mem_insert_self e _) hnb
        rw [erase_insert (not_mem_liftDelSet B)] at he'gt
        exact he'ne (le_antisymm (hmax e') (hall e' he'gt))
      · by_cases hfe : f = e
        · exact hfe ▸ le_rfl
        · have hsub : insert f (liftDelSet B) ⊆ univ.erase e :=
            insert_subset (mem_erase.mpr ⟨hfe, mem_univ f⟩)
              (by rw [← liftDelSet_univ e]; exact map_subset_map.mpr (subset_univ B))
          have h1 := edgeRank_mono G hsub
          have h2 := edgeRank_deleteEdge_univ_of_isBridge G hbr
          have h3 := edgeRank_insert G (liftDelSet B) e
          simp only [not_edgeConn_liftDelSet_of_isBridge G hbr B, ↓reduceIte] at h3
          have h4 := hr B
          have h5 := hB.rank_eq
          rw [edgeRank_deleteEdge, liftDelSet_univ] at h2
          omega
    simp only [hiff]

private theorem extActivity_insert_max_eq {W : Type u} [Fintype W] [DecidableEq W]
    [LinearOrder E] {e : E}
    (hmax : ∀ x : E, x ≤ e) (G : EdgeGraph V E) (H : EdgeGraph W {e' : E // e' ≠ e})
    (hr : ∀ S : Finset {e' : E // e' ≠ e}, edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (B : Finset {e' : E // e' ≠ e}) :
    extActivity G (insert e (liftDelSet B)) = extActivity H B := by
  have hsdiff : univ \ insert e (liftDelSet B) = liftDelSet (univ \ B) := by
    ext y
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_liftDelSet_iff, not_or]
    exact ⟨fun ⟨hye, hyB⟩ => ⟨⟨y, hye⟩, fun h => hyB ⟨_, h, rfl⟩, rfl⟩,
      fun ⟨x, hx, hxy⟩ => ⟨hxy ▸ x.property, fun ⟨z, hz, hzy⟩ =>
        hx (Subtype.ext (hzy.trans hxy.symm) ▸ hz)⟩⟩
  unfold extActivity
  rw [hsdiff]
  refine card_filter_liftDelSet (univ \ B) _ _ fun x _ =>
    ⟨fun h f hf heq => ?_, fun h f hf heq => ?_⟩
  · exact h f.val (mem_insert_of_mem (mem_liftDelSet_iff.mpr ⟨f, hf, rfl⟩)) (by
      rw [erase_insert_liftDelSet, insert_insert_liftDelSet, hr, hr, heq])
  · by_cases hfe : f = e
    · exact hfe ▸ hmax x.val
    · rcases mem_liftDelSet_iff.mp ((mem_insert.mp hf).resolve_left hfe) with ⟨y, hyB, rfl⟩
      rw [erase_insert_liftDelSet, insert_insert_liftDelSet, hr, hr] at heq
      exact h y hyB (by omega)

private theorem extActivity_liftDel_eq [LinearOrder E] {e : E}
    (hmax : ∀ x : E, x ≤ e) (G : EdgeGraph V E)
    (hr_del : edgeRank (deleteEdge G e) univ = edgeRank G univ)
    {B : Finset {e' : E // e' ≠ e}} (hB : IsMaxForest (deleteEdge G e) B) :
    extActivity G (liftDelSet B) = extActivity (deleteEdge G e) B +
      if (G.ends e).fst = (G.ends e).snd then 1 else 0 := by
  have hsdiff : univ \ liftDelSet B = insert e (liftDelSet (univ \ B)) := by
    ext y
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_liftDelSet_iff]
    refine ⟨fun hy => if hye : y = e then Or.inl hye else
        Or.inr ⟨⟨y, hye⟩, fun h => hy ⟨_, h, rfl⟩, rfl⟩, ?_⟩
    rintro (rfl | ⟨x, hx, rfl⟩)
    · rintro ⟨z, _, hze⟩
      exact z.property hze
    · rintro ⟨z, hz, hzx⟩
      exact hx (Subtype.ext hzx ▸ hz)
  unfold extActivity
  rw [hsdiff]
  refine (card_filter_insert_liftDelSet (univ \ B) _ _ fun x _ =>
    ⟨fun h f hf heq => ?_, fun h f hf heq => ?_⟩).trans (congrArg (_ + ·) ?_)
  · exact h f.val (mem_liftDelSet_iff.mpr ⟨f, hf, rfl⟩) (by
      rwa [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase] at heq)
  · rcases mem_liftDelSet_iff.mp hf with ⟨y, hyB, rfl⟩
    exact h y hyB (by
      rwa [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase])
  · have hiff : (∀ f ∈ liftDelSet B,
        edgeRank G (insert e ((liftDelSet B).erase f)) = edgeRank G (liftDelSet B) → e ≤ f) ↔
        (G.ends e).fst = (G.ends e).snd := by
      refine ⟨fun hall => by_contra fun hnl => ?_, fun hloop f hf heq => ?_⟩
      · obtain ⟨f, hfB, hfeq⟩ := exists_exchange_of_isMaxForest_insert
          ((isMaxForest_liftDelSet_iff hr_del B).mpr hB) hnl
        exact (fun h : f = e => not_mem_liftDelSet B (h ▸ hfB))
          (le_antisymm (hmax f) (hall f hfB hfeq))
      · rw [edgeRank_insert] at heq
        simp only [edgeConn_of_isLoop hloop, ↓reduceIte] at heq
        have h1 := edgeRank_le_card G ((liftDelSet B).erase f)
        have h2 := card_erase_lt_of_mem hf
        have h3 := hB.rank_eq
        have h4 := hB.card_eq
        rw [edgeRank_deleteEdge] at h3
        rw [card_liftDelSet] at h2
        omega
    simp only [hiff]

private theorem sum_maxForest_notMem_eq_deleteEdge [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (G : EdgeGraph V E) {e : E} (hr_del : edgeRank (deleteEdge G e) univ = edgeRank G univ)
    (f : Finset {e' : E // e' ≠ e} → M) (g : Finset E → M)
    (hfg : ∀ B, IsMaxForest (deleteEdge G e) B → f B = g (liftDelSet B)) :
    ∑ B ∈ univ.filter (IsMaxForest (deleteEdge G e)), f B =
      ∑ A ∈ univ.filter (fun A => IsMaxForest G A ∧ e ∉ A), g A :=
  Finset.sum_bij (fun B _ => liftDelSet B)
    (fun B hB => mem_filter.mpr ⟨mem_univ _,
      (isMaxForest_liftDelSet_iff hr_del B).mpr (mem_filter.mp hB).2, not_mem_liftDelSet B⟩)
    (fun _ _ _ _ h => liftDelSet_injective h)
    (fun _ hA =>
      let ⟨hA_max, heA⟩ := (mem_filter.mp hA).2
      let hlift := liftDelSet_filter_of_notMem heA
      ⟨_, mem_filter.mpr
        ⟨mem_univ _, (isMaxForest_liftDelSet_iff hr_del _).mp (hlift.symm ▸ hA_max)⟩,
        hlift⟩)
    (fun B hB => hfg B (mem_filter.mp hB).2)

private theorem sum_maxForest_mem_eq_of_rank_succ {W : Type u} [Fintype W] [DecidableEq W]
    [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (G : EdgeGraph V E) {e : E} (H : EdgeGraph W {e' : E // e' ≠ e})
    (hr_ins : ∀ S : Finset {e' : E // e' ≠ e},
      edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (hr_univ : edgeRank H univ + 1 = edgeRank G univ)
    (f : Finset {e' : E // e' ≠ e} → M) (g : Finset E → M)
    (hfg : ∀ B, IsMaxForest H B → f B = g (insert e (liftDelSet B))) :
    ∑ B ∈ univ.filter (IsMaxForest H), f B =
      ∑ A ∈ univ.filter (fun A => IsMaxForest G A ∧ e ∈ A), g A :=
  Finset.sum_bij (fun B _ => insert e (liftDelSet B))
    (fun B hB => mem_filter.mpr ⟨mem_univ _,
      (isMaxForest_insert_liftDelSet_iff hr_ins hr_univ B).mpr (mem_filter.mp hB).2,
      mem_insert_self e _⟩)
    (fun _ _ _ _ h => insert_liftDelSet_injective h)
    (fun _ hA =>
      let ⟨hA_max, heA⟩ := (mem_filter.mp hA).2
      let hlift := insert_liftDelSet_filter_of_mem heA
      ⟨_, mem_filter.mpr ⟨mem_univ _,
        (isMaxForest_insert_liftDelSet_iff hr_ins hr_univ _).mp (hlift.symm ▸ hA_max)⟩, hlift⟩)
    (fun B hB => hfg B (mem_filter.mp hB).2)

/-- **Crapo's (1969) spanning-forest activity theorem**: for any linear order on `E`,
`tuttePoly G = ∑ F ∈ univ.filter (IsMaxForest G), X ^ intActivity G F * Y ^ extActivity G F`. -/
theorem tuttePoly_eq_sum_activities [LinearOrder E] (G : EdgeGraph V E) :
    tuttePoly G = ∑ F ∈ univ.filter (IsMaxForest G),
      MvPolynomial.X 0 ^ intActivity G F * MvPolynomial.X 1 ^ extActivity G F := by
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [LinearOrder F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      tuttePoly G = ∑ B ∈ univ.filter (IsMaxForest G),
        MvPolynomial.X 0 ^ intActivity G B * MvPolynomial.X 1 ^ extActivity G B from
    this (Fintype.card E) rfl G
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    have hfilt : univ.filter (IsMaxForest G) = {∅} := by
      ext A
      simp only [mem_filter, mem_univ, true_and, mem_singleton, eq_empty_of_isEmpty A, iff_true]
      exact ⟨by simp [eq_empty_of_isEmpty], by simp [edgeRank_empty]⟩
    rw [tuttePoly_of_isEmpty, hfilt, Finset.sum_singleton]
    simp [intActivity, extActivity]
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    let e : F := univ.max' (Finset.card_pos.mp (by rw [card_univ, hcard]; omega))
    have hmax : ∀ x : F, x ≤ e := fun x => le_max' univ x (mem_univ x)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n :=
      Nat.add_right_cancel ((card_subtype_ne e).trans hcard)
    have ih_del := ih hcard' (deleteEdge G e)
    have ih_con := ih hcard' (contractEdge G e)
    by_cases hloop : IsLoop G e
    · have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)
      have hfilt : univ.filter (IsMaxForest G) =
          univ.filter (fun A => IsMaxForest G A ∧ e ∉ A) :=
        Finset.filter_congr fun _ _ => ⟨fun hA => ⟨hA, fun heA =>
          not_edgeConn_erase_of_isMaxForest hA heA (edgeConn_of_isLoop hloop)⟩, And.left⟩
      rw [tuttePoly_of_isLoop G hloop, ih_del, Finset.mul_sum, hfilt]
      refine sum_maxForest_notMem_eq_deleteEdge G hr_del _ _ fun B hB => ?_
      rw [intActivity_liftDel_eq hmax G B, extActivity_liftDel_eq hmax G hr_del hB]
      simp only [show (G.ends e).fst = (G.ends e).snd from hloop, ↓reduceIte, pow_succ]
      rw [mul_left_comm, mul_comm (MvPolynomial.X 1)]
    · by_cases hbr : IsBridge G e
      · have hr_univ := (edgeRank_deleteEdge_univ_of_isBridge G hbr).symm
        have hr_ins : ∀ S : Finset {e' : F // e' ≠ e},
            edgeRank G (insert e (liftDelSet S)) = edgeRank (deleteEdge G e) S + 1 := fun S => by
          rw [edgeRank_insert]
          simp [not_edgeConn_liftDelSet_of_isBridge G hbr S, edgeRank_deleteEdge]
        have hfilt : univ.filter (IsMaxForest G) =
            univ.filter (fun A => IsMaxForest G A ∧ e ∈ A) :=
          Finset.filter_congr fun A _ => ⟨fun hA => ⟨hA, by_contra fun heA => by
            have h1 := edgeRank_mono G (A := A) (B := univ.erase e) fun x hx =>
              mem_erase.mpr ⟨fun h => heA (h ▸ hx), mem_univ x⟩
            rw [← liftDelSet_univ e, ← edgeRank_deleteEdge] at h1
            have h2 := hA.rank_eq
            omega⟩, And.left⟩
        rw [tuttePoly_of_isBridge G hbr, ih_del, Finset.mul_sum, hfilt]
        refine sum_maxForest_mem_eq_of_rank_succ G (deleteEdge G e) hr_ins hr_univ _ _
          fun B hB => ?_
        rw [intActivity_insert_max_eq hmax G (deleteEdge G e) hr_ins hr_univ hB,
          extActivity_insert_max_eq hmax G (deleteEdge G e) hr_ins B]
        simp only [eq_true
          (show ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd from hbr),
          ↓reduceIte, pow_succ]
        rw [← mul_assoc, mul_comm (MvPolynomial.X 0)]
      · have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (by_contra hbr)
        have hr_con := edgeRank_contractEdge_univ G hloop
        have hr_ins : ∀ S : Finset {e' : F // e' ≠ e},
            edgeRank G (insert e (liftDelSet S)) = edgeRank (contractEdge G e) S + 1 := fun S =>
          (edgeRank_contractEdge G hloop S).symm
        rw [tuttePoly_of_isOrdinary G ⟨hloop, hbr⟩, ih_del, ih_con,
          ← Finset.sum_filter_add_sum_filter_not (univ.filter (IsMaxForest G)) (fun A => e ∉ A)]
        simp only [not_not, Finset.filter_filter]
        congr 1
        · refine sum_maxForest_notMem_eq_deleteEdge G hr_del _ _ fun B hB => ?_
          rw [intActivity_liftDel_eq hmax G B, extActivity_liftDel_eq hmax G hr_del hB]
          simp only [show (G.ends e).fst ≠ (G.ends e).snd from hloop, ↓reduceIte, add_zero]
        · refine sum_maxForest_mem_eq_of_rank_succ G (contractEdge G e) hr_ins hr_con _ _
            fun B hB => ?_
          rw [intActivity_insert_max_eq hmax G (contractEdge G e) hr_ins hr_con hB,
            extActivity_insert_max_eq hmax G (contractEdge G e) hr_ins B]
          simp only [show ¬ ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd from hbr,
            ↓reduceIte, add_zero]

end CrapoActivity

/-! ### Crapo's Beta Invariant and Duality -/

/-- Crapo's beta invariant `β(G) = [X] T_G(X, Y)`. -/
@[expose] noncomputable def betaInvariant [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) : ℤ :=
  (tuttePoly G).coeff (Finsupp.single 0 1)

section BetaInvariant

private theorem coeff_zero_tuttePoly_eq_zero [Fintype V] [DecidableEq V] [Fintype E]
    [Nonempty E] (G : EdgeGraph V E) :
    (tuttePoly G).coeff 0 = 0 := by
  have h0 : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := funext fun i => by fin_cases i <;> rfl
  have he := eval_tuttePoly_zero_zero G
  rwa [h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at he

private theorem betaInvariant_duality_of_two_le :
    ∀ n : ℕ, 2 ≤ n →
      ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      (tuttePoly G).coeff (Finsupp.single 0 1) = (tuttePoly G).coeff (Finsupp.single 1 1) := by
  classical
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro W F _ _ _ hcard G
    classical
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n :=
      Nat.add_right_cancel ((card_subtype_ne e).trans hcard)
    have : Nonempty {e' : F // e' ≠ e} := Fintype.card_pos_iff.mp (by omega)
    by_cases hloop : IsLoop G e
    · rw [tuttePoly_of_isLoop G hloop]
      have hL := coeff_X_one_mul_single (tuttePoly (deleteEdge G e)) 1 0
      have hR := coeff_X_one_mul_single (tuttePoly (deleteEdge G e)) 0 1
      simp only [Finsupp.single_zero, add_zero, zero_add, Nat.sub_self, ↓reduceIte,
        one_ne_zero] at hL hR
      rw [hL, hR, coeff_zero_tuttePoly_eq_zero]
    · by_cases hbr : IsBridge G e
      · rw [tuttePoly_of_isBridge G hbr]
        have hL := coeff_X_zero_mul_single (tuttePoly (deleteEdge G e)) 1 0
        have hR := coeff_X_zero_mul_single (tuttePoly (deleteEdge G e)) 0 1
        simp only [Finsupp.single_zero, add_zero, zero_add, Nat.sub_self, ↓reduceIte,
          one_ne_zero] at hL hR
        rw [hL, hR, coeff_zero_tuttePoly_eq_zero]
      · rw [tuttePoly_of_isOrdinary G ⟨hloop, hbr⟩, AddMonoidAlgebra.coeff_add,
          add_apply, add_apply]
        by_cases hn2 : 2 ≤ n
        · rw [ih hn2 hcard' (deleteEdge G e), ih hn2 hcard' (contractEdge G e)]
        · obtain ⟨f⟩ := (inferInstance : Nonempty {e' : F // e' ≠ e})
          have hsub_empty : IsEmpty {x : {e' : F // e' ≠ e} // x ≠ f} :=
            Fintype.card_eq_zero_iff.mp
              (Nat.add_right_cancel ((card_subtype_ne f).trans (hcard'.trans (by omega))))
          have hf_eq : ∀ x : {e' : F // e' ≠ e}, x = f := fun x =>
            by_contra fun h => hsub_empty.false ⟨x, h⟩
          have her_eq : univ.erase e = ({f.val} : Finset F) := by
            ext x
            simp only [mem_erase, mem_univ, and_true, mem_singleton]
            exact ⟨fun hx => congrArg Subtype.val (hf_eq ⟨x, hx⟩), fun h => h ▸ f.property⟩
          have hf_ends := (edgeConn_singleton_iff G f.val (G.ends e).fst (G.ends e).snd).mp
            (her_eq ▸ by_contra hbr)
          have hf_del_br : IsBridge (deleteEdge G e) f := by
            have her_f : (univ.erase f : Finset {e' : F // e' ≠ e}) = ∅ :=
              Finset.ext fun x => by simp [hf_eq x]
            intro hc
            rw [her_f, edgeConn_deleteEdge_iff, show liftDelSet ∅ = ∅ from rfl,
              edgeConn_empty_iff] at hc
            exact hloop <| hf_ends.elim id (fun h => h.elim
              (fun ⟨h1, h2⟩ => h1.trans (hc.trans h2.symm))
              (fun ⟨h1, h2⟩ => h1.trans (hc.symm.trans h2.symm)))
          have hf_con_loop : IsLoop (contractEdge G e) f := by
            apply Quotient.sound
            rcases hf_ends with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd h0 hloop
            · exact .rel _ _ ⟨e, mem_singleton_self e, Or.inl (Prod.ext h1 h2)⟩
            · exact .rel _ _ ⟨e, mem_singleton_self e, Or.inr (Prod.ext h1 h2)⟩
          rw [tuttePoly_of_isBridge (deleteEdge G e) hf_del_br,
            tuttePoly_of_isLoop (contractEdge G e) hf_con_loop,
            tuttePoly_of_isEmpty, tuttePoly_of_isEmpty, mul_one, mul_one]
          simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]

end BetaInvariant

/-- **Crapo's (1967) beta-invariant nonnegativity, duality, and vanishing on loops/bridges**:
`β(G) ≥ 0`, `β(G) = [Y] T_G` for `|E| ≥ 2`, `β(G) = 0` in the presence of a loop, and `β(G) = 0`
in the presence of a bridge when `|E| ≥ 2`. -/
theorem betaInvariant_nonneg_and_duality [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) :
    0 ≤ betaInvariant G ∧
      (2 ≤ Fintype.card E →
        betaInvariant G = (tuttePoly G).coeff (Finsupp.single 1 1)) ∧
      ((∃ e : E, IsLoop G e) → betaInvariant G = 0) ∧
      (2 ≤ Fintype.card E → (∃ e : E, IsBridge G e) → betaInvariant G = 0) := by
  refine ⟨coeff_tuttePoly_nonneg G _, fun h2 => betaInvariant_duality_of_two_le _ h2 rfl G, ?_, ?_⟩
  · rintro ⟨e, he⟩
    unfold betaInvariant
    rw [tuttePoly_of_isLoop G he]
    simpa using coeff_X_one_mul_single (tuttePoly (deleteEdge G e)) 1 0
  · rintro h2 ⟨e, he⟩
    have : Nonempty {e' : E // e' ≠ e} :=
      Fintype.card_pos_iff.mp (by have := card_subtype_ne e; omega)
    unfold betaInvariant
    rw [tuttePoly_of_isBridge G he]
    simpa [coeff_zero_tuttePoly_eq_zero] using
      coeff_X_zero_mul_single (tuttePoly (deleteEdge G e)) 1 0

end Cslib.Combinatorics.TuttePolynomial
