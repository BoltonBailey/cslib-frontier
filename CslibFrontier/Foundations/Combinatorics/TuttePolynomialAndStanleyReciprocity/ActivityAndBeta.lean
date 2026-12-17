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
  have hsurj : Function.Surjective
      (Quotient.lift (Quotient.mk (connSetoid G univ))
        (fun x y hxy => Quotient.sound (edgeConn_mono (subset_univ F) hxy))) :=
    fun q => Quotient.inductionOn q fun x => ⟨Quotient.mk (connSetoid G F) x, rfl⟩
  have hbij : Function.Bijective
      (Quotient.lift (Quotient.mk (connSetoid G univ))
        (fun x y hxy => Quotient.sound (edgeConn_mono (subset_univ F) hxy))) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hc⟩
  exact Quotient.exact (hbij.injective (Quotient.sound h))

private theorem not_edgeConn_erase_of_isMaxForest [DecidableEq E]
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {f : E} (hfF : f ∈ F) :
    ¬ EdgeConn G (F.erase f) (G.ends f).fst (G.ends f).snd := by
  intro hc
  have h1 := edgeRank_insert G (F.erase f) f
  rw [insert_erase hfF] at h1
  simp only [hc, ↓reduceIte] at h1
  have hle := edgeRank_le_card G (F.erase f)
  have hlt : (F.erase f).card < F.card := card_erase_lt_of_mem hfF
  have hFeq : edgeRank G F = F.card := by rw [hF.rank_eq, hF.card_eq]
  omega

private theorem exists_exchange_of_isMaxForest_insert [DecidableEq E]
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {e : E} (hnl : ¬ IsLoop G e) :
    ∃ f ∈ F, edgeRank G (insert e (F.erase f)) = edgeRank G F := by
  have huv_univ : EdgeConn G univ (G.ends e).fst (G.ends e).snd :=
    Relation.EqvGen.rel _ _ ⟨e, mem_univ e, Or.inl Prod.mk.eta.symm⟩
  have huv_F : EdgeConn G F (G.ends e).fst (G.ends e).snd := edgeConn_of_isMaxForest hF huv_univ
  -- Pick a minimal subset `S ⊆ F` connecting the endpoints of `e`.
  obtain ⟨S, hSF_mem, hSmin⟩ :=
    Finset.exists_min_image (F.powerset.filter fun S => EdgeConn G S (G.ends e).fst (G.ends e).snd)
      Finset.card ⟨F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, huv_F⟩⟩
  obtain ⟨hSF_pow, hSconn⟩ := mem_filter.mp hSF_mem
  have hSF : S ⊆ F := mem_powerset.mp hSF_pow
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, edgeConn_empty_iff] at hSconn
    exact hnl hSconn
  obtain ⟨f, hfS⟩ := hSne
  have hfF : f ∈ F := hSF hfS
  have hS_not : ¬ EdgeConn G (S.erase f) (G.ends e).fst (G.ends e).snd := by
    intro hc
    have hle := hSmin (S.erase f) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset f S).trans hSF), hc⟩)
    have hlt : (S.erase f).card < S.card := card_erase_lt_of_mem hfS
    omega
  have hf_not_conn := not_edgeConn_erase_of_isMaxForest hF hfF
  -- Since `S = insert f (S.erase f)` connects the endpoints of `e`, removing `f` from `F`
  -- disconnects them.
  have he_not_conn : ¬ EdgeConn G (F.erase f) (G.ends e).fst (G.ends e).snd := by
    intro hc
    have hins : EdgeConn G (insert f (S.erase f)) (G.ends e).fst (G.ends e).snd := by
      rwa [insert_erase hfS]
    rw [edgeConn_insert_iff] at hins
    rcases hins with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hS_not h0
    · have h1' := edgeConn_mono (erase_subset_erase f hSF) h1
      have h2' := edgeConn_mono (erase_subset_erase f hSF) h2
      exact hf_not_conn (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1')
        (Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.symm _ _ h2')))
    · have h1' := edgeConn_mono (erase_subset_erase f hSF) h1
      have h2' := edgeConn_mono (erase_subset_erase f hSF) h2
      exact hf_not_conn (Relation.EqvGen.trans _ _ _ h2'
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc) h1'))
  refine ⟨f, hfF, ?_⟩
  rw [edgeRank_insert]
  simp only [he_not_conn, ↓reduceIte]
  have h1 := edgeRank_insert G (F.erase f) f
  rw [insert_erase hfF] at h1
  simp only [hf_not_conn, ↓reduceIte] at h1
  exact h1.symm

private theorem exists_cocircuit_exchange_of_not_isBridge [DecidableEq E]
    {G : EdgeGraph V E} {F : Finset E} (hF : IsMaxForest G F)
    {e : E} (heF : e ∈ F) (hnb : ¬ IsBridge G e) :
    ∃ e' : E, e' ≠ e ∧ edgeRank G (F.erase e) < edgeRank G (insert e' (F.erase e)) := by
  have he_not_conn := not_edgeConn_erase_of_isMaxForest hF heF
  have huv_del : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := by_contra hnb
  -- Any path between the endpoints of `e` in `univ.erase e` must cross the `F.erase e` cut.
  have hcross : ∀ a b : V, EdgeConn G (univ.erase e) a b →
      ¬ EdgeConn G (F.erase e) a b →
      ∃ e' ∈ univ.erase e, ¬ EdgeConn G (F.erase e) (G.ends e').fst (G.ends e').snd := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      intro hnc
      rcases hxy with ⟨e', he', h1 | h2⟩
      · refine ⟨e', he', fun hc => hnc ?_⟩
        have hx : (G.ends e').fst = x := (Prod.ext_iff.mp h1).left
        have hy : (G.ends e').snd = y := (Prod.ext_iff.mp h1).right
        rwa [hx, hy] at hc
      · refine ⟨e', he', fun hc => hnc ?_⟩
        have hx : (G.ends e').fst = y := (Prod.ext_iff.mp h2).left
        have hy : (G.ends e').snd = x := (Prod.ext_iff.mp h2).right
        exact Relation.EqvGen.symm _ _ (by rwa [hx, hy] at hc)
    | refl _ =>
      intro hnc
      exact absurd (Relation.EqvGen.refl _) hnc
    | symm _ _ _ ih =>
      intro hnc
      exact ih (fun hc => hnc (Relation.EqvGen.symm _ _ hc))
    | trans x y z _ _ ih1 ih2 =>
      intro hnc
      by_cases hxy : EdgeConn G (F.erase e) x y
      · exact ih2 (fun hyz => hnc (Relation.EqvGen.trans _ _ _ hxy hyz))
      · exact ih1 hxy
  obtain ⟨e', he'mem, he'nc⟩ := hcross _ _ huv_del he_not_conn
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

private theorem intActivity_liftDel_eq [LinearOrder E] {e : E}
    (hmax : ∀ x : E, x ≤ e) (G : EdgeGraph V E) (B : Finset {e' : E // e' ≠ e}) :
    intActivity (deleteEdge G e) B = intActivity G (liftDelSet B) := by
  unfold intActivity
  refine Finset.card_bij (fun (x : {e' : E // e' ≠ e}) _ => x.val)
    (fun x hx => by
      obtain ⟨hxB, hx_min⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_liftDelSet_iff.mpr ⟨x, hxB, rfl⟩, fun f hf => ?_⟩
      by_cases hfe : f = e
      · subst hfe
        exact hmax x.val
      · exact hx_min ⟨f, hfe⟩ (by
          rw [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase]
          exact hf))
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => by
      obtain ⟨hyB, hy_min⟩ := mem_filter.mp hy
      rcases mem_liftDelSet_iff.mp hyB with ⟨x, hxB, rfl⟩
      refine ⟨x, mem_filter.mpr ⟨hxB, fun x' hx' => hy_min x'.val ?_⟩, rfl⟩
      rw [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase] at hx'
      exact hx')

private theorem intActivity_insert_max_eq {W : Type u} [Fintype W] [DecidableEq W]
    [LinearOrder E] {e : E}
    (hmax : ∀ x : E, x ≤ e) (G : EdgeGraph V E) (H : EdgeGraph W {e' : E // e' ≠ e})
    (hr : ∀ S : Finset {e' : E // e' ≠ e}, edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (B : Finset {e' : E // e' ≠ e}) :
    intActivity G (insert e (liftDelSet B)) = intActivity H B +
      if ∀ f : E, edgeRank G (liftDelSet B) < edgeRank G (insert f (liftDelSet B)) → e ≤ f
      then 1 else 0 := by
  unfold intActivity
  set S := (insert e (liftDelSet B)).filter fun x =>
    ∀ f : E, edgeRank G ((insert e (liftDelSet B)).erase x) <
      edgeRank G (insert f ((insert e (liftDelSet B)).erase x)) → x ≤ f
  have hcard_erase : (S.erase e).card =
      (B.filter fun x => ∀ f : {e' : E // e' ≠ e},
        edgeRank H (B.erase x) < edgeRank H (insert f (B.erase x)) → x ≤ f).card := by
    refine (Finset.card_bij (fun (x : {e' : E // e' ≠ e}) _ => x.val)
      (fun x hx => by
        obtain ⟨hxB, hx_min⟩ := mem_filter.mp hx
        refine mem_erase.mpr ⟨x.property, mem_filter.mpr
          ⟨mem_insert_of_mem (mem_liftDelSet_iff.mpr ⟨x, hxB, rfl⟩), fun f hf => ?_⟩⟩
        by_cases hfe : f = e
        · subst hfe
          exact hmax x.val
        · rw [erase_insert_liftDelSet, insert_insert_liftDelSet (B.erase x) ⟨f, hfe⟩, hr, hr] at hf
          exact hx_min ⟨f, hfe⟩ (by omega))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => by
        obtain ⟨hye, hyS⟩ := mem_erase.mp hy
        obtain ⟨hyIns, hy_min⟩ := mem_filter.mp hyS
        rcases mem_liftDelSet_iff.mp ((mem_insert.mp hyIns).resolve_left hye) with ⟨x, hxB, rfl⟩
        refine ⟨x, mem_filter.mpr ⟨hxB, fun x' hx' => hy_min x'.val ?_⟩, rfl⟩
        rw [erase_insert_liftDelSet, insert_insert_liftDelSet, hr, hr]
        omega)).symm
  change S.card = _
  by_cases heS : e ∈ S
  · have hcond : ∀ f : E, edgeRank G (liftDelSet B) < edgeRank G (insert f (liftDelSet B)) →
        e ≤ f := by
      simpa only [S, mem_filter, mem_insert_self, true_and, erase_insert (not_mem_liftDelSet B)]
        using heS
    rw [← insert_erase heS, card_insert_of_notMem (notMem_erase _ _), hcard_erase]
    simp only [eq_true hcond, ↓reduceIte]
  · have hcond : ¬ ∀ f : E, edgeRank G (liftDelSet B) < edgeRank G (insert f (liftDelSet B)) →
        e ≤ f := by
      simpa only [S, mem_filter, mem_insert_self, true_and, erase_insert (not_mem_liftDelSet B)]
        using heS
    rw [← erase_eq_of_notMem heS, hcard_erase]
    simp only [eq_false hcond, ↓reduceIte, add_zero]

private theorem extActivity_insert_max_eq {W : Type u} [Fintype W] [DecidableEq W]
    [LinearOrder E] {e : E}
    (hmax : ∀ x : E, x ≤ e) (G : EdgeGraph V E) (H : EdgeGraph W {e' : E // e' ≠ e})
    (hr : ∀ S : Finset {e' : E // e' ≠ e}, edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (B : Finset {e' : E // e' ≠ e}) :
    extActivity G (insert e (liftDelSet B)) = extActivity H B := by
  unfold extActivity
  refine (Finset.card_bij (fun (x : {e' : E // e' ≠ e}) _ => x.val)
    (fun x hx => by
      obtain ⟨hxDiff, hx_min⟩ := mem_filter.mp hx
      have hxNotB : x ∉ B := (mem_sdiff.mp hxDiff).right
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩, fun f hf heq => ?_⟩
      · rcases mem_insert.mp hmem with hxe | hmem'
        · exact x.property hxe
        · rcases mem_liftDelSet_iff.mp hmem' with ⟨y, hy, hyx⟩
          exact hxNotB (Subtype.ext hyx ▸ hy)
      · by_cases hfe : f = e
        · subst hfe
          exact hmax x.val
        · rcases mem_liftDelSet_iff.mp ((mem_insert.mp hf).resolve_left hfe) with ⟨y, hyB, rfl⟩
          rw [erase_insert_liftDelSet, insert_insert_liftDelSet, hr, hr] at heq
          exact hx_min y hyB (by omega))
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => by
      obtain ⟨hyDiff, hy_min⟩ := mem_filter.mp hy
      have hyNotIns : y ∉ insert e (liftDelSet B) := (mem_sdiff.mp hyDiff).right
      have hye : y ≠ e := fun h => hyNotIns (h.symm ▸ mem_insert_self e _)
      refine ⟨⟨y, hye⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem =>
        hyNotIns (mem_insert_of_mem (mem_liftDelSet_iff.mpr ⟨⟨y, hye⟩, hmem, rfl⟩))⟩,
        fun z hzB heq => hy_min z.val
          (mem_insert_of_mem (mem_liftDelSet_iff.mpr ⟨z, hzB, rfl⟩)) (by
            rw [erase_insert_liftDelSet, insert_insert_liftDelSet (B.erase z) ⟨y, hye⟩,
              hr, hr, heq])⟩, rfl⟩)).symm

private theorem extActivity_liftDel_eq [LinearOrder E] {e : E}
    (G : EdgeGraph V E) (B : Finset {e' : E // e' ≠ e}) :
    extActivity G (liftDelSet B) = extActivity (deleteEdge G e) B +
      if ∀ f ∈ liftDelSet B,
        edgeRank G (insert e ((liftDelSet B).erase f)) = edgeRank G (liftDelSet B) → e ≤ f
      then 1 else 0 := by
  unfold extActivity
  set S := (univ \ liftDelSet B).filter fun x =>
    ∀ f ∈ liftDelSet B, edgeRank G (insert x ((liftDelSet B).erase f)) =
      edgeRank G (liftDelSet B) → x ≤ f
  have hcard_erase : (S.erase e).card =
      ((univ \ B).filter fun x => ∀ f ∈ B,
        edgeRank (deleteEdge G e) (insert x (B.erase f)) = edgeRank (deleteEdge G e) B →
        x ≤ f).card := by
    refine (Finset.card_bij (fun (x : {e' : E // e' ≠ e}) _ => x.val)
      (fun x hx => by
        obtain ⟨hxDiff, hx_min⟩ := mem_filter.mp hx
        have hxNotB : x ∉ B := (mem_sdiff.mp hxDiff).right
        refine mem_erase.mpr ⟨x.property, mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩, fun f hf heq => ?_⟩⟩
        · rcases mem_liftDelSet_iff.mp hmem with ⟨y, hy, hyx⟩
          exact hxNotB (Subtype.ext hyx ▸ hy)
        · rcases mem_liftDelSet_iff.mp hf with ⟨y, hyB, rfl⟩
          exact hx_min y hyB (by
            rw [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase]
            exact heq))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => by
        obtain ⟨hye, hyS⟩ := mem_erase.mp hy
        obtain ⟨hyDiff, hy_min⟩ := mem_filter.mp hyS
        have hyNotLift : y ∉ liftDelSet B := (mem_sdiff.mp hyDiff).right
        refine ⟨⟨y, hye⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem =>
          hyNotLift (mem_liftDelSet_iff.mpr ⟨⟨y, hye⟩, hmem, rfl⟩)⟩,
          fun z hzB heq => hy_min z.val
            (mem_liftDelSet_iff.mpr ⟨z, hzB, rfl⟩) (by
              rw [edgeRank_deleteEdge, edgeRank_deleteEdge, liftDelSet_insert, liftDelSet_erase]
                at heq
              exact heq)⟩, rfl⟩)).symm
  change S.card = _
  by_cases heS : e ∈ S
  · have hcond : ∀ f ∈ liftDelSet B,
        edgeRank G (insert e ((liftDelSet B).erase f)) = edgeRank G (liftDelSet B) → e ≤ f := by
      simpa only [S, mem_filter, mem_sdiff, mem_univ, not_mem_liftDelSet, not_false_eq_true,
        and_self, true_and] using heS
    rw [← insert_erase heS, card_insert_of_notMem (notMem_erase _ _), hcard_erase]
    simp only [eq_true hcond, ↓reduceIte]
  · have hcond : ¬ ∀ f ∈ liftDelSet B,
        edgeRank G (insert e ((liftDelSet B).erase f)) = edgeRank G (liftDelSet B) → e ≤ f := by
      simpa only [S, mem_filter, mem_sdiff, mem_univ, not_mem_liftDelSet, not_false_eq_true,
        and_self, true_and] using heS
    rw [← erase_eq_of_notMem heS, hcard_erase]
    simp only [eq_false hcond, ↓reduceIte, add_zero]

private theorem isMaxForest_liftDelSet_iff [DecidableEq E]
    {G : EdgeGraph V E} {e : E} (hr_del : edgeRank (deleteEdge G e) univ = edgeRank G univ)
    (B : Finset {e' : E // e' ≠ e}) :
    IsMaxForest G (liftDelSet B) ↔ IsMaxForest (deleteEdge G e) B := by
  constructor
  · intro h
    exact ⟨by rw [edgeRank_deleteEdge, h.rank_eq, hr_del],
      by rw [← card_liftDelSet, h.card_eq, hr_del]⟩
  · intro h
    exact ⟨by rw [← edgeRank_deleteEdge G e B, h.rank_eq, hr_del],
      by rw [card_liftDelSet, h.card_eq, hr_del]⟩

private theorem isMaxForest_insert_liftDelSet_iff {W : Type u} [Fintype W] [DecidableEq W]
    [DecidableEq E] {G : EdgeGraph V E} {e : E} {H : EdgeGraph W {e' : E // e' ≠ e}}
    (hr_ins : ∀ S : Finset {e' : E // e' ≠ e},
      edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (hr_univ : edgeRank H univ + 1 = edgeRank G univ)
    (B : Finset {e' : E // e' ≠ e}) :
    IsMaxForest G (insert e (liftDelSet B)) ↔ IsMaxForest H B := by
  have hcard : (insert e (liftDelSet B)).card = B.card + 1 := by
    rw [card_insert_of_notMem (not_mem_liftDelSet B), card_liftDelSet]
  constructor
  · intro h
    have hr := hr_ins B
    rw [h.rank_eq] at hr
    exact ⟨by omega, by have := h.card_eq; omega⟩
  · intro h
    exact ⟨by rw [hr_ins, h.rank_eq, hr_univ], by rw [hcard, h.card_eq, hr_univ]⟩

private theorem sum_maxForest_notMem_eq_deleteEdge [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (G : EdgeGraph V E) {e : E} (hr_del : edgeRank (deleteEdge G e) univ = edgeRank G univ)
    (f : Finset {e' : E // e' ≠ e} → M) (g : Finset E → M)
    (hfg : ∀ B, IsMaxForest (deleteEdge G e) B → f B = g (liftDelSet B)) :
    ∑ B ∈ univ.filter (IsMaxForest (deleteEdge G e)), f B =
      ∑ A ∈ univ.filter (fun A => IsMaxForest G A ∧ e ∉ A), g A := by
  refine Finset.sum_bij (fun (B : Finset {e' : E // e' ≠ e}) _ => liftDelSet B)
    (fun B hB => mem_filter.mpr ⟨mem_univ _,
      (isMaxForest_liftDelSet_iff hr_del B).mpr (mem_filter.mp hB).right, not_mem_liftDelSet B⟩)
    (fun _ _ _ _ h => liftDelSet_injective h)
    (fun A hA => by
      obtain ⟨hA_max, heA⟩ := (mem_filter.mp hA).right
      let B : Finset {e' : E // e' ≠ e} := univ.filter fun y => y.val ∈ A
      have hlift : liftDelSet B = A := liftDelSet_filter_of_notMem heA
      exact ⟨B, mem_filter.mpr ⟨mem_univ _,
        (isMaxForest_liftDelSet_iff hr_del B).mp (hlift.symm ▸ hA_max)⟩, hlift⟩)
    (fun B hB => hfg B (mem_filter.mp hB).right)

private theorem sum_maxForest_mem_eq_of_rank_succ {W : Type u} [Fintype W] [DecidableEq W]
    [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (G : EdgeGraph V E) {e : E} (H : EdgeGraph W {e' : E // e' ≠ e})
    (hr_ins : ∀ S : Finset {e' : E // e' ≠ e},
      edgeRank G (insert e (liftDelSet S)) = edgeRank H S + 1)
    (hr_univ : edgeRank H univ + 1 = edgeRank G univ)
    (f : Finset {e' : E // e' ≠ e} → M) (g : Finset E → M)
    (hfg : ∀ B, IsMaxForest H B → f B = g (insert e (liftDelSet B))) :
    ∑ B ∈ univ.filter (IsMaxForest H), f B =
      ∑ A ∈ univ.filter (fun A => IsMaxForest G A ∧ e ∈ A), g A := by
  refine Finset.sum_bij (fun (B : Finset {e' : E // e' ≠ e}) _ => insert e (liftDelSet B))
    (fun B hB => mem_filter.mpr ⟨mem_univ _,
      (isMaxForest_insert_liftDelSet_iff hr_ins hr_univ B).mpr (mem_filter.mp hB).right,
      mem_insert_self e _⟩)
    (fun _ _ _ _ h => insert_liftDelSet_injective h)
    (fun A hA => by
      obtain ⟨hA_max, heA⟩ := (mem_filter.mp hA).right
      let B : Finset {e' : E // e' ≠ e} := univ.filter fun y => y.val ∈ A
      have hlift : insert e (liftDelSet B) = A := insert_liftDelSet_filter_of_mem heA
      exact ⟨B, mem_filter.mpr ⟨mem_univ _,
        (isMaxForest_insert_liftDelSet_iff hr_ins hr_univ B).mp (hlift.symm ▸ hA_max)⟩, hlift⟩)
    (fun B hB => hfg B (mem_filter.mp hB).right)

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
    rw [tuttePoly_of_isEmpty]
    have hfilt : (univ.filter (IsMaxForest G)) = {∅} := by
      ext A
      simp only [mem_filter, mem_univ, true_and, mem_singleton, eq_empty_of_isEmpty A, iff_true]
      exact ⟨by simp [eq_empty_of_isEmpty], by simp [edgeRank_empty]⟩
    rw [hfilt, Finset.sum_singleton]
    simp [intActivity, extActivity]
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    have hne : (univ : Finset F).Nonempty :=
      Finset.card_pos.mp (by rw [card_univ, hcard]; omega)
    let e : F := univ.max' hne
    have hmax : ∀ x : F, x ≤ e := fun x => le_max' univ x (mem_univ x)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e
      omega
    have ih_del := ih hcard' (deleteEdge G e)
    have ih_con := ih hcard' (contractEdge G e)
    by_cases hloop : IsLoop G e
    · -- Loop case: `e` lies in no spanning forest and is externally active for every forest.
      have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)
      have hfilt : univ.filter (IsMaxForest G) =
          univ.filter (fun A => IsMaxForest G A ∧ e ∉ A) := by
        ext A
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hA => ⟨hA, fun heA =>
          not_edgeConn_erase_of_isMaxForest hA heA (edgeConn_of_isLoop hloop)⟩, And.left⟩
      rw [tuttePoly_of_isLoop G hloop, ih_del, Finset.mul_sum, hfilt]
      refine sum_maxForest_notMem_eq_deleteEdge G hr_del _ _ fun B hB => ?_
      have hext : extActivity G (liftDelSet B) = extActivity (deleteEdge G e) B + 1 := by
        have hcond : ∀ f ∈ liftDelSet B,
            edgeRank G (insert e ((liftDelSet B).erase f)) = edgeRank G (liftDelSet B) →
            e ≤ f := by
          intro f hf heq
          exfalso
          have hcl : EdgeConn G ((liftDelSet B).erase f) (G.ends e).fst (G.ends e).snd :=
            edgeConn_of_isLoop hloop
          rw [edgeRank_insert] at heq
          simp only [hcl, ↓reduceIte] at heq
          have hle := edgeRank_le_card G ((liftDelSet B).erase f)
          have hlt : ((liftDelSet B).erase f).card < (liftDelSet B).card :=
            card_erase_lt_of_mem hf
          have hBeq : edgeRank G (liftDelSet B) = (liftDelSet B).card := by
            rw [← edgeRank_deleteEdge, card_liftDelSet, hB.rank_eq, hB.card_eq]
          omega
        simpa only [eq_true hcond, ↓reduceIte] using extActivity_liftDel_eq G B
      rw [intActivity_liftDel_eq hmax G B, hext, pow_succ, mul_left_comm,
        mul_comm (MvPolynomial.X 1)]
    · by_cases hbr : IsBridge G e
      · -- Bridge case: `e` lies in every spanning forest and is internally active for every forest.
        have hr_univ := (edgeRank_deleteEdge_univ_of_isBridge G hbr).symm
        have hr_ins : ∀ S : Finset {e' : F // e' ≠ e},
            edgeRank G (insert e (liftDelSet S)) = edgeRank (deleteEdge G e) S + 1 := fun S => by
          rw [edgeRank_insert]
          simp [not_edgeConn_liftDelSet_of_isBridge G hbr S, edgeRank_deleteEdge]
        have hfilt : univ.filter (IsMaxForest G) =
            univ.filter (fun A => IsMaxForest G A ∧ e ∈ A) := by
          ext A
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨fun hA => ⟨hA, ?_⟩, And.left⟩
          by_contra heA
          have hsub : A ⊆ univ.erase e := fun x hx =>
            mem_erase.mpr ⟨fun h => heA (h ▸ hx), mem_univ x⟩
          have hle := edgeRank_mono G hsub
          rw [← liftDelSet_univ e, ← edgeRank_deleteEdge] at hle
          have := hA.rank_eq
          omega
        rw [tuttePoly_of_isBridge G hbr, ih_del, Finset.mul_sum, hfilt]
        refine sum_maxForest_mem_eq_of_rank_succ G (deleteEdge G e) hr_ins hr_univ _ _
          fun B hB => ?_
        have hint : intActivity G (insert e (liftDelSet B)) =
            intActivity (deleteEdge G e) B + 1 := by
          have hcond : ∀ f : F,
              edgeRank G (liftDelSet B) < edgeRank G (insert f (liftDelSet B)) → e ≤ f := by
            intro f hf
            by_cases hfe : f = e
            · subst hfe
              exact le_rfl
            · exfalso
              have hsub : insert f (liftDelSet B) ⊆ univ.erase e :=
                insert_subset (mem_erase.mpr ⟨hfe, mem_univ f⟩)
                  (by rw [← liftDelSet_univ e]; exact map_subset_map.mpr (subset_univ B))
              have hle2 := edgeRank_mono G hsub
              rw [← liftDelSet_univ e, ← edgeRank_deleteEdge] at hle2
              have hBeq := hB.rank_eq
              rw [edgeRank_deleteEdge] at hBeq
              omega
          simpa only [eq_true hcond, ↓reduceIte] using
            intActivity_insert_max_eq hmax G (deleteEdge G e) hr_ins B
        rw [hint, extActivity_insert_max_eq hmax G (deleteEdge G e) hr_ins B, pow_succ,
          ← mul_assoc, mul_comm (MvPolynomial.X 0)]
      · -- Ordinary case: partition spanning forests by `e ∉ A` (`G \ e`) and `e ∈ A` (`G / e`).
        have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (by_contra hbr)
        have hr_con := edgeRank_contractEdge_univ G hloop
        have hr_ins : ∀ S : Finset {e' : F // e' ≠ e},
            edgeRank G (insert e (liftDelSet S)) = edgeRank (contractEdge G e) S + 1 := fun S =>
          (edgeRank_contractEdge G hloop S).symm
        rw [tuttePoly_of_isOrdinary G ⟨hloop, hbr⟩, ih_del, ih_con]
        have hpart : univ.filter (IsMaxForest G) =
            (univ.filter fun A => IsMaxForest G A ∧ e ∉ A) ∪
            (univ.filter fun A => IsMaxForest G A ∧ e ∈ A) := by
          ext A
          simp only [mem_union, mem_filter, mem_univ, true_and]
          tauto
        have hdisj : Disjoint (univ.filter fun A => IsMaxForest G A ∧ e ∉ A)
            (univ.filter fun A => IsMaxForest G A ∧ e ∈ A) := by
          rw [Finset.disjoint_left]
          intro A h1 h2
          exact (mem_filter.mp h1).right.right (mem_filter.mp h2).right.right
        rw [hpart, Finset.sum_union hdisj]
        congr 1
        · refine sum_maxForest_notMem_eq_deleteEdge G hr_del _ _ fun B hB => ?_
          have hF_G : IsMaxForest G (liftDelSet B) := (isMaxForest_liftDelSet_iff hr_del B).mpr hB
          have hcond : ¬ ∀ f ∈ liftDelSet B,
              edgeRank G (insert e ((liftDelSet B).erase f)) = edgeRank G (liftDelSet B) →
              e ≤ f := by
            intro hall
            obtain ⟨f, hfB, hfeq⟩ := exists_exchange_of_isMaxForest_insert hF_G hloop
            have hne : f ≠ e := fun h => not_mem_liftDelSet B (h ▸ hfB)
            exact hne (le_antisymm (hmax f) (hall f hfB hfeq))
          have hext : extActivity G (liftDelSet B) = extActivity (deleteEdge G e) B := by
            simpa only [eq_false hcond, ↓reduceIte, add_zero] using extActivity_liftDel_eq G B
          rw [intActivity_liftDel_eq hmax G B, hext]
        · refine sum_maxForest_mem_eq_of_rank_succ G (contractEdge G e) hr_ins hr_con _ _
            fun B hB => ?_
          have hF_G : IsMaxForest G (insert e (liftDelSet B)) :=
            (isMaxForest_insert_liftDelSet_iff hr_ins hr_con B).mpr hB
          have hcond : ¬ ∀ f : F,
              edgeRank G (liftDelSet B) < edgeRank G (insert f (liftDelSet B)) → e ≤ f := by
            intro hall
            obtain ⟨e', he'ne, he'gt⟩ :=
              exists_cocircuit_exchange_of_not_isBridge hF_G (mem_insert_self e _) hbr
            rw [erase_insert (not_mem_liftDelSet B)] at he'gt
            exact he'ne (le_antisymm (hmax e') (hall e' he'gt))
          have hint : intActivity G (insert e (liftDelSet B)) =
              intActivity (contractEdge G e) B := by
            simpa only [eq_false hcond, ↓reduceIte, add_zero] using
              intActivity_insert_max_eq hmax G (contractEdge G e) hr_ins B
          rw [hint, extActivity_insert_max_eq hmax G (contractEdge G e) hr_ins B]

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
  classical
  have h0 := eval_tuttePoly_zero_zero G
  have heval0 : MvPolynomial.eval ![0, 0] (tuttePoly G) = (tuttePoly G).coeff 0 := by
    rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
    · simp
    · intro d _ hd
      have hex : ∃ i : Fin 2, d i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd (Finsupp.ext fun i => hall i)
      obtain ⟨i, hi⟩ := hex
      have hprod : ∏ j : Fin 2, (![(0 : ℤ), 0] j) ^ d j = 0 := by
        refine Finset.prod_eq_zero (mem_univ i) ?_
        have hzero : ![(0 : ℤ), 0] i = 0 := by fin_cases i <;> rfl
        rw [hzero, zero_pow hi]
      rw [hprod, mul_zero]
    · intro hnot
      simp only [MvPolynomial.mem_support_iff, ne_eq, Decidable.not_not] at hnot
      simp [hnot]
  omega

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
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by
      have := card_subtype_ne e
      omega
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
        · -- Base case `|E| = 2` with an ordinary edge: the graph is a digon (`T = X + Y`).
          obtain ⟨f⟩ := (inferInstance : Nonempty {e' : F // e' ≠ e})
          have hsub_empty : IsEmpty {x : {e' : F // e' ≠ e} // x ≠ f} :=
            Fintype.card_eq_zero_iff.mp (by have := card_subtype_ne f; omega)
          have her_eq : univ.erase e = ({f.val} : Finset F) := by
            rw [← liftDelSet_univ e]
            have huniv_f : (univ : Finset {e' : F // e' ≠ e}) = {f} := by
              ext x
              simp only [mem_univ, mem_singleton, true_iff]
              by_contra hne
              exact hsub_empty.false ⟨x, hne⟩
            rw [huniv_f]
            simp [liftDelSet]
          have hconn_e : EdgeConn G {f.val} (G.ends e).fst (G.ends e).snd :=
            her_eq ▸ by_contra hbr
          have hf_ends := (edgeConn_singleton_iff G f.val (G.ends e).fst (G.ends e).snd).mp hconn_e
          have hf_del_br : IsBridge (deleteEdge G e) f := by
            have hnl_f : ¬ IsLoop G f.val := fun hlf =>
              hloop (hf_ends.elim id (fun h => h.elim
                (fun ⟨h1, h2⟩ => h1.trans (hlf.trans h2.symm))
                (fun ⟨h1, h2⟩ => h1.trans (hlf.symm.trans h2.symm))))
            have her_f : (univ.erase f : Finset {e' : F // e' ≠ e}) = ∅ := by
              ext x
              simp only [mem_erase, mem_univ, and_true, notMem_empty, iff_false]
              exact fun hne => hsub_empty.false ⟨x, hne⟩
            intro hc
            rw [her_f, edgeConn_deleteEdge_iff] at hc
            exact hnl_f ((edgeConn_empty_iff G _ _).mp hc)
          have hf_con_loop : IsLoop (contractEdge G e) f := by
            unfold IsLoop contractEdge
            dsimp only
            apply Quotient.sound
            rcases hf_ends with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd h0 hloop
            · exact Relation.EqvGen.rel _ _ ⟨e, mem_singleton_self e,
                Or.inl (Prod.ext h1 h2)⟩
            · exact Relation.EqvGen.rel _ _ ⟨e, mem_singleton_self e,
                Or.inr (Prod.ext h1 h2)⟩
          have hTdel : tuttePoly (deleteEdge G e) = MvPolynomial.X 0 := by
            rw [tuttePoly_of_isBridge (deleteEdge G e) hf_del_br,
              tuttePoly_of_isEmpty (deleteEdge (deleteEdge G e) f), mul_one]
          have hTcon : tuttePoly (contractEdge G e) = MvPolynomial.X 1 := by
            rw [tuttePoly_of_isLoop (contractEdge G e) hf_con_loop,
              tuttePoly_of_isEmpty (deleteEdge (contractEdge G e) f), mul_one]
          have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h => by
            have := DFunLike.congr_fun h 0
            simp at this
          rw [hTdel, hTcon]
          simp [MvPolynomial.coeff_X, hne01, hne01.symm]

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
